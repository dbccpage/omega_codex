use checks_g07::check_admission_replay::{run, run_lean_driver};

const LEAN_CENSUS: &str = r#"
import WitnessedDifference.ReceiptPartnerIncidence

open WitnessedDifference.BoundaryReceipt
open WitnessedDifference.ReceiptPartnerIncidence
open OmegaCodex.IncidenceIdentity

def plain : CertifiedPair Bool where
  frame := markBytes
  receiptScope := 7
  reportScope := 7
  report := id
  licensed := ⟨rfl, rfl, fun b => ⟨b, rfl, fun _ h => h⟩⟩
  endpoint := id
  endpoint_reports _ := rfl

def sites (orientation : Nat) (i : Fin 3) : CertifiedPair Bool :=
  if orientation.testBit i.val then complement plain else plain

def physicalIndex (a : Sigma (fun _ : Fin 3 => Bool)) : Nat :=
  2 * a.1.val + a.2.toNat

def poleIndex (p : Pole (Fin 3)) : Nat :=
  2 * p.1.val + p.2.toNat

def physicalLinks : List (Nat × Nat) := [(0, 2), (2, 4), (4, 1)]

def links (kept : Nat) (a b : Sigma (fun _ : Fin 3 => Bool)) : Bool :=
  (physicalLinks.zipIdx).any (fun ((x, y), index) =>
    kept.testBit index && (physicalIndex a == x) && (physicalIndex b == y))

def poles : List (Pole (Fin 3)) :=
  (List.finRange 3).flatMap (fun i => [(i, false), (i, true)])

def pulledLinks (orientation kept : Nat) : List (Nat × Nat) :=
  poles.flatMap fun a => poles.filterMap fun b =>
    if links kept (endpointAt (sites orientation) a) (endpointAt (sites orientation) b)
    then some (poleIndex a, poleIndex b) else none

def extend (edges : List (Nat × Nat)) (reachable : List Nat) : List Nat :=
  edges.foldl (fun acc (a, b) =>
    if acc.contains a then b :: acc else if acc.contains b then a :: acc else acc)
    reachable

def completion (orientation kept : Nat) : Bool :=
  let edges := pulledLinks orientation kept
  (List.range 3).all fun i =>
    let reachable := (List.range 6).foldl (fun acc _ => extend edges acc) [2 * i]
    !(reachable.contains (2 * i + 1))

def flag (b : Bool) : Char := if b then '1' else '0'

def main : IO Unit := do
  let mut answers := #[]
  for orientation in List.range 8 do
    for p in poles do
      let site := sites orientation p.1
      let expected := Bool.xor p.2 (orientation.testBit p.1.val)
      let a := endpointAt (sites orientation) p
      answers := answers.push (flag (a.2 == expected &&
        partner site a.2 == !expected &&
        poleIndex (poleAt (sites orientation) a) == poleIndex p))
    for kept in List.range 8 do
      answers := answers.push (flag (completion orientation kept))
  IO.println (String.ofList answers.toList)
"#;

const PHYSICAL_LINKS: [(usize, usize); 3] = [(0, 2), (2, 4), (4, 1)];
const ENDPOINTS: usize = 6;

fn direct_filling_exists(kept: usize) -> bool {
    // Six occupant IDs suffice for every equality pattern on six endpoints.
    (0..ENDPOINTS.pow(ENDPOINTS as u32)).any(|mut encoded| {
        let occupied: [usize; ENDPOINTS] = std::array::from_fn(|_| {
            let occupant = encoded % ENDPOINTS;
            encoded /= ENDPOINTS;
            occupant
        });
        occupied.chunks_exact(2).all(|ends| ends[0] != ends[1])
            && PHYSICAL_LINKS
                .iter()
                .enumerate()
                .all(|(i, &(a, b))| kept & (1 << i) == 0 || occupied[a] == occupied[b])
    })
}

#[test]
fn receipt_partners_reindex_links_without_changing_completion() {
    let build = run(&[
        "lake",
        "build",
        "+WitnessedDifference.ReceiptPartnerIncidence:olean",
    ])
    .expect("build receipt partner and incidence");
    assert_eq!(build.code, Some(0), "{}{}", build.stdout, build.stderr);

    let census = run_lean_driver(LEAN_CENSUS).expect("run Lean partner and incidence census");
    let mut answers = census.trim_end().bytes();
    let expected: [bool; 8] = std::array::from_fn(direct_filling_exists);
    assert_eq!(expected, [true, true, true, true, true, true, true, false]);
    for orientation in 0..8 {
        for endpoint in 0..ENDPOINTS {
            assert_eq!(
                answers.next(),
                Some(b'1'),
                "orientation {orientation}, endpoint {endpoint}",
            );
        }
        for (kept, &has_filling) in expected.iter().enumerate() {
            assert_eq!(
                answers.next(),
                Some(b'0' + u8::from(has_filling)),
                "orientation {orientation}, kept links {kept}",
            );
        }
    }
    assert_eq!(answers.next(), None);
    println!("48 endpoint cases and 64 completion cases checked across report orientations");
}
