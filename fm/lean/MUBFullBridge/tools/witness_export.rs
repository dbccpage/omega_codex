// Included as a child of the pinned compact-cover module in a temporary source tree.
use super::*;
use std::io::{self, Write};

fn signed_pairs(matrix: &CMatrixS) -> String {
    let mut out = String::from("[");
    for (i, (re, im)) in matrix.re.iter().zip(&matrix.im).enumerate() {
        if i != 0 { out.push(','); }
        write!(&mut out, "[{re},{im}]").expect("string output");
    }
    out.push(']');
    out
}

fn grid(t: &BigRational) -> Result<BigInt, String> {
    let shifted = (t + BigRational::one()) * BigInt::from(16_384);
    if !shifted.is_integer() { return Err("off-grid endpoint".to_owned()); }
    Ok(shifted.to_integer())
}

// Positive integer weights for a Schur bound on the Gram matrix. Choose all
// ones if that bound is smaller than the four-step positive power iteration.
fn schur_weights(ph: &CMatrixS) -> Result<Vec<BigInt>, String> {
    let n = ph.cols;
    let mut gram = vec![vec![BigInt::zero(); n]; n];
    for (i, row) in gram.iter_mut().enumerate() {
        for (j, entry) in row.iter_mut().enumerate() {
            let (mut re, mut im) = (BigInt::zero(), BigInt::zero());
            for t in 0..ph.rows {
                let (a,b) = ph.get(t,i);
                let (c,d) = ph.get(t,j);
                re += BigInt::from(a)*c + BigInt::from(b)*d;
                im += BigInt::from(a)*d - BigInt::from(b)*c;
            }
            *entry = ceil_sqrt_bigint(&(&re*&re + &im*&im))?;
        }
    }
    let ones = vec![BigInt::one(); n];
    let multiply = |w: &[BigInt]| -> Vec<BigInt> {
        gram.iter().map(|row| row.iter().zip(w).map(|(a,b)| a*b).sum()).collect()
    };
    let mut weights = ones.clone();
    for _ in 0..4 {
        let next = multiply(&weights);
        let max = next.iter().max().ok_or("empty Gram matrix")?;
        if max.is_zero() { break; }
        weights = next.iter().map(|v| ((v * 1_000_000u32) / max).max(BigInt::one())).collect();
    }
    let weighted = multiply(&weights).iter().zip(&weights)
        .map(|(a,b)| div_ceil_bigint(a,b)).max().ok_or("empty Gram matrix")?;
    if multiply(&ones).iter().max().ok_or("empty Gram matrix")? < &weighted {
        Ok(ones)
    } else {
        Ok(weights)
    }
}

fn export_row(sub: &CertifiedSubinterval, arc: usize, row: usize, derived: bool,
              meas: &CMatrixS) -> Result<String, String> {
    let lo = parse_decimal_rational(&sub.t_lo)?;
    let hi = parse_decimal_rational(&sub.t_hi)?;
    let witness = propose_leaf_witness(sub.chart, sub.l, sub.sign, &lo, &hi, meas)?;
    let replay = verify_leaf_independently(
        sub.chart, sub.l, sub.sign, &lo, &hi, sub.depth, &witness, meas, None,
    )?;
    if replay != *sub { return Err(format!("witness differs from deposited arc {arc}, row {row}")); }
    let ObstructionWitness::Cubic { l_mat } = &witness.obstruction else {
        return Err(format!("expected cubic witness at arc {arc}, row {row}"));
    };
    let mut out = format!("{{\"arc\":{arc},\"row\":{row},\"lo\":{},\"hi\":{},\"selected\":{:?}",
                          grid(&lo)?, grid(&hi)?, witness.selected_rows);
    for (name,matrix) in [("W",&witness.w_mat),("PA",&witness.pa_mat),("V",&witness.v_mat),
                          ("PH",&witness.ph_mat),("L",l_mat)] {
        write!(&mut out, ",\"{name}\":{}", signed_pairs(matrix)).expect("string output");
    }
    if derived {
        let mid = parse_decimal_rational(&sub.t_mid)?;
        let (a0, round_err) = build_midpoint_bra_s(sub.chart, sub.l, sub.sign, &mid)?;
        let h20 = form_h_single_round_s(&witness.w_mat, meas)?;
        let h = h20.select_rows(&witness.selected_rows)?;
        let t = trace_covector_single_round_s(&witness.w_mat, &witness.v_mat)?;
        let q = pluecker_quadrics_cubic_single_round_fast(&witness.v_mat)?;
        for (name,mat) in [("A0",&a0),("H20",&h20),("T",&t),("Q",&q)] {
            write!(&mut out, ",\"{name}\":{}", signed_pairs(mat)).expect("string output");
        }
        let s = BigInt::from(S_SCALE);
        let delta = exact_chord_bound_rat(&lo,&hi,&mid)? * BigInt::from(2) +
            ceil_rational_at(&round_err,&s);
        let ph = &witness.ph_mat;
        let ph_bound = exact_ph_op_norm_upper_rat(ph)?.min(exact_frob_upper_rat(ph)?);
        for (name,quantity) in [
            ("deltaA",delta), ("roundA",round_err), ("pA",exact_pa_op_norm_upper_rat(&witness.pa_mat)?),
            ("rhoAP",exact_matmul_residual_upper_fast(&a0,&witness.pa_mat,true)?),
            ("rhoAW",exact_matmul_residual_upper_fast(&a0,&witness.w_mat,false)?),
            ("pH",ph_bound), ("rhoHP",exact_matmul_residual_upper_fast(&h,ph,true)?),
            ("rhoHV",exact_matmul_residual_upper_fast(&h,&witness.v_mat,false)?),
        ] {
            let n = (ceil_rational_at(&quantity,&s) * &s).to_integer();
            write!(&mut out, ",\"{name}\":{n}").expect("string output");
        }
        let weights: Vec<_> = schur_weights(ph)?.into_iter().map(|x| x.to_string()).collect();
        write!(&mut out, ",\"weights\":[{}]", weights.join(",")).expect("string output");
    }
    out.push('}');
    Ok(out)
}

pub(crate) fn run() -> Result<(), String> {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if args.len() != 5 { return Err("expected deposit, arc | all, start, count | all, derived | base".to_owned()); }
    let parse = |n: &str| n.parse::<usize>().map_err(|e| e.to_string());
    let data = std::fs::read(&args[0]).map_err(|e| e.to_string())?;
    if sha256_hex(&data) != "db548f56be67ffd6f3a056a890d1b49293d6d1cb3cd10ac53b8420cdde716ca7" {
        return Err("unexpected compact-cover file hash".to_owned());
    }
    let (report,_) = read_compact_cover_json(&data)?;
    let arc = if args[1] == "all" { None } else { Some(parse(&args[1])?) };
    let start = parse(&args[2])?;
    let mut rows = Vec::new();
    for (a,section) in report.arcs.iter().enumerate() {
        if arc.is_some_and(|target| target != a) { continue; }
        rows.extend(section.subintervals.iter().enumerate().map(|(r,sub)| (a,r,sub)));
    }
    let end = if args[3] == "all" { rows.len() } else {
        start.checked_add(parse(&args[3])?).ok_or("range overflow")?
    };
    if end <= start || end > rows.len() { return Err(format!("range {start}..{end} outside {} cells", rows.len())); }
    let derived = match args[4].as_str() { "derived" => true, "base" => false, _ => return Err("unknown mode".to_owned()) };
    let meas = exact_measurements_s();
    let mut out = io::BufWriter::new(io::stdout().lock());
    for &(a,r,sub) in &rows[start..end] {
        writeln!(out,"{}",export_row(sub,a,r,derived,&meas)?).map_err(|e| e.to_string())?;
    }
    out.flush().map_err(|e| e.to_string())
}
