//! DER-9124: existing quotient, constructive instances, and actual Lean/Rust agreement.
use codex_check_common::recorded_path;
use checks_g09::lean_mutation::{gate_on, Harness, Mutation};
use codex_check_common::{repo_root, sha256_hex};
const H:Harness=Harness { prebuild:Some("WitnessedDifference.ConstructiveRationalHost"), suffix:"#print axioms WitnessedDifference.ConstructiveRationalHost.ofInt_add\n#print axioms WitnessedDifference.ConstructiveRationalHost.ofInt_neg\n#print axioms WitnessedDifference.ConstructiveRationalHost.zero_ne_one\n#print axioms WitnessedDifference.ConstructiveRationalHost.inv_ne_zero\n#print axioms WitnessedDifference.ConstructiveRationalHost.inv_inv\n#print axioms WitnessedDifference.ConstructiveRationalHost.zpow_neg\n#print axioms WitnessedDifference.ConstructiveRationalHost.le_refl\n#print axioms WitnessedDifference.ConstructiveRationalHost.le_antisymm\n#print axioms WitnessedDifference.ConstructiveRationalHost.le_total\n#print axioms WitnessedDifference.ConstructiveRationalHost.le_trans\n#print axioms WitnessedDifference.ConstructiveRationalHost.lt_iff_sub_pos\n#print axioms WitnessedDifference.ConstructiveRationalHost.field\n#print axioms WitnessedDifference.ConstructiveRationalHost.linearOrder\n#print axioms WitnessedDifference.ConstructiveRationalHost.lawfulLT\n#print axioms WitnessedDifference.ConstructiveRationalHost.orderedAdd\n#print axioms WitnessedDifference.ConstructiveRationalHost.orderedRing\n#print axioms WitnessedDifference.ConstructiveRationalHost.decidableLE\n", ..Harness::new("lean4/WitnessedDifference/ConstructiveRationalHost.lean","RationalHostMutant.lean") };
const MUTATIONS: &[Mutation] = &[
    ("ofInt_add", "theorem ofInt_add (a b : Int) : Q.ofInt (a+b)=Q.ofInt a+Q.ofInt b := by\n  raw_law", "theorem ofInt_add (a b : Int) : Q.ofInt (a+b)=Q.ofInt a-Q.ofInt b := by\n  raw_law"),
    ("ofInt_neg", "theorem ofInt_neg (a : Int) : Q.ofInt (-a) = -Q.ofInt a := rfl", "theorem ofInt_neg (a : Int) : Q.ofInt (-a) = Q.ofInt a := rfl"),
    ("zero_ne_one", "theorem zero_ne_one : (0:Q) ≠ 1 := by\n  intro h\n  have he := Quotient.exact h\n  change (0:Int)*1=1*1 at he\n  omega", "theorem zero_ne_one : (0:Q) = 1 := by\n  intro h\n  have he := Quotient.exact h\n  change (0:Int)*1=1*1 at he\n  omega"),
    ("inv_ne_zero", "theorem inv_ne_zero {a : Q} (ha : a ≠ 0) : a⁻¹ ≠ 0 := by\n  intro hi\n  have hm := Q.mul_inv_cancel a ha\n  rw [hi,Q.mul_zero] at hm\n  exact zero_ne_one hm", "theorem inv_ne_zero {a : Q} (ha : a ≠ 0) : a⁻¹ = 0 := by\n  intro hi\n  have hm := Q.mul_inv_cancel a ha\n  rw [hi,Q.mul_zero] at hm\n  exact zero_ne_one hm"),
    ("inv_inv", "theorem inv_inv (a : Q) : (a⁻¹)⁻¹ = a := by\n  by_cases ha : a=0\n  · simp only [ha,Q.inv_zero]\n  · calc\n      (a⁻¹)⁻¹ = (a⁻¹)⁻¹ * 1 := (Q.mul_one _).symm\n      _ = (a⁻¹)⁻¹ * (a⁻¹ * a) := by rw [Q.inv_mul_cancel a ha]\n      _ = ((a⁻¹)⁻¹ * a⁻¹) * a := (Q.mul_assoc _ _ _).symm\n      _ = a := by rw [Q.inv_mul_cancel (a⁻¹) (inv_ne_zero ha),Q.one_mul]", "theorem inv_inv (a : Q) : (a⁻¹)⁻¹ = 0 := by\n  by_cases ha : a=0\n  · simp only [ha,Q.inv_zero]\n  · calc\n      (a⁻¹)⁻¹ = (a⁻¹)⁻¹ * 1 := (Q.mul_one _).symm\n      _ = (a⁻¹)⁻¹ * (a⁻¹ * a) := by rw [Q.inv_mul_cancel a ha]\n      _ = ((a⁻¹)⁻¹ * a⁻¹) * a := (Q.mul_assoc _ _ _).symm\n      _ = a := by rw [Q.inv_mul_cancel (a⁻¹) (inv_ne_zero ha),Q.one_mul]"),
    ("zpow_neg", "theorem zpow_neg (a : Q) (n : Int) : zpow a (-n) = (zpow a n)⁻¹ := by\n  cases n with\n  | ofNat n =>\n      cases n with\n      | zero => rfl\n      | succ n => rfl\n  | negSucc n => exact (inv_inv (npow a (n+1))).symm\n\ninstance field : Field Q where\n  natCast := ⟨fun n => Q.ofInt (Int.ofNat n)⟩\n  intCast := ⟨Q.ofInt⟩\n  nsmul := ⟨fun n a => Q.ofInt (Int.ofNat n)*a⟩\n  zsmul := ⟨fun n a => Q.ofInt n*a⟩\n  npow := ⟨npow⟩\n  zpow := ⟨zpow⟩\n  add_assoc := Q.add_assoc\n  add_comm := Q.add_comm\n  add_zero := Q.add_zero\n  neg_add_cancel := Q.neg_add_cancel\n  mul_assoc := Q.mul_assoc\n  mul_comm := Q.mul_comm\n  mul_one := Q.mul_one\n  one_mul := Q.one_mul\n  left_distrib := Q.mul_add\n  right_distrib := Q.add_mul\n  zero_mul := Q.zero_mul\n  mul_zero := Q.mul_zero\n  pow_zero _ := rfl\n  pow_succ _ _ := rfl\n  ofNat_succ n := by\n    change Q.ofInt (Int.ofNat (n+1)) = Q.ofInt (Int.ofNat n)+Q.ofInt 1\n    have he : Int.ofNat (n+1)=Int.ofNat n+1 := rfl\n    rw [he]\n    exact ofInt_add _ _\n  sub_eq_add_neg := Q.sub_eq_add_neg\n  intCast_neg := ofInt_neg\n  neg_zsmul i a := by\n    change Q.ofInt (-i)*a= -(Q.ofInt i*a)\n    rw [ofInt_neg,Q.neg_mul]\n  div_eq_mul_inv := Q.div_def\n  zero_ne_one := zero_ne_one\n  inv_zero := Q.inv_zero\n  mul_inv_cancel := fun {a} ha => Q.mul_inv_cancel a ha\n  zpow_zero _ := rfl\n  zpow_succ _ _ := rfl\n  zpow_neg := zpow_neg", "theorem zpow_neg (a : Q) (n : Int) : zpow a (-n) = zpow a n := by\n  cases n with\n  | ofNat n =>\n      cases n with\n      | zero => rfl\n      | succ n => rfl\n  | negSucc n => exact (inv_inv (npow a (n+1))).symm\n\ninstance field : Field Q where\n  natCast := ⟨fun n => Q.ofInt (Int.ofNat n)⟩\n  intCast := ⟨Q.ofInt⟩\n  nsmul := ⟨fun n a => Q.ofInt (Int.ofNat n)*a⟩\n  zsmul := ⟨fun n a => Q.ofInt n*a⟩\n  npow := ⟨npow⟩\n  zpow := ⟨zpow⟩\n  add_assoc := Q.add_assoc\n  add_comm := Q.add_comm\n  add_zero := Q.add_zero\n  neg_add_cancel := Q.neg_add_cancel\n  mul_assoc := Q.mul_assoc\n  mul_comm := Q.mul_comm\n  mul_one := Q.mul_one\n  one_mul := Q.one_mul\n  left_distrib := Q.mul_add\n  right_distrib := Q.add_mul\n  zero_mul := Q.zero_mul\n  mul_zero := Q.mul_zero\n  pow_zero _ := rfl\n  pow_succ _ _ := rfl\n  ofNat_succ n := by\n    change Q.ofInt (Int.ofNat (n+1)) = Q.ofInt (Int.ofNat n)+Q.ofInt 1\n    have he : Int.ofNat (n+1)=Int.ofNat n+1 := rfl\n    rw [he]\n    exact ofInt_add _ _\n  sub_eq_add_neg := Q.sub_eq_add_neg\n  intCast_neg := ofInt_neg\n  neg_zsmul i a := by\n    change Q.ofInt (-i)*a= -(Q.ofInt i*a)\n    rw [ofInt_neg,Q.neg_mul]\n  div_eq_mul_inv := Q.div_def\n  zero_ne_one := zero_ne_one\n  inv_zero := Q.inv_zero\n  mul_inv_cancel := fun {a} ha => Q.mul_inv_cancel a ha\n  zpow_zero _ := rfl\n  zpow_succ _ _ := rfl\n  zpow_neg := zpow_neg"),
    ("le_refl", "theorem le_refl (a : Q) : a ≤ a := by\n  induction a using Quotient.ind\n  rename_i a\n  change a.num*a.den ≤ a.num*a.den\n  exact Int.le_refl _", "theorem le_refl (a : Q) : a < a := by\n  induction a using Quotient.ind\n  rename_i a\n  change a.num*a.den ≤ a.num*a.den\n  exact Int.le_refl _"),
    ("le_antisymm", "theorem le_antisymm {a b : Q} (hab : a ≤ b) (hba : b ≤ a) : a=b := by\n  induction a using Quotient.ind\n  induction b using Quotient.ind\n  rename_i a b\n  apply Quotient.sound\n  exact Int.le_antisymm hab hba", "theorem le_antisymm {a b : Q} (hab : a ≤ b) (hba : b ≤ a) : a≠b := by\n  induction a using Quotient.ind\n  induction b using Quotient.ind\n  rename_i a b\n  apply Quotient.sound\n  exact Int.le_antisymm hab hba"),
    ("le_total", "theorem le_total (a b : Q) : a ≤ b ∨ b ≤ a := by\n  induction a using Quotient.ind\n  induction b using Quotient.ind\n  rename_i a b\n  exact Int.le_total (a.num*b.den) (b.num*a.den)", "theorem le_total (a b : Q) : a < b ∨ b < a := by\n  induction a using Quotient.ind\n  induction b using Quotient.ind\n  rename_i a b\n  exact Int.le_total (a.num*b.den) (b.num*a.den)"),
    ("le_trans", "theorem le_trans {a b c : Q} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by\n  induction a using Quotient.ind\n  induction b using Quotient.ind\n  induction c using Quotient.ind\n  rename_i a b c\n  change a.num*b.den ≤ b.num*a.den at hab\n  change b.num*c.den ≤ c.num*b.den at hbc\n  change a.num*c.den ≤ c.num*a.den\n  have h1 := Int.mul_le_mul_of_nonneg_right hab (Int.le_of_lt c.den_pos)\n  have h2 := Int.mul_le_mul_of_nonneg_right hbc (Int.le_of_lt a.den_pos)\n  apply int_le_of_pos_mul_le b.den_pos\n  calc\n    b.den*(a.num*c.den) = (a.num*b.den)*c.den := by int_ring\n    _ ≤ (b.num*a.den)*c.den := h1\n    _ = (b.num*c.den)*a.den := by int_ring\n    _ ≤ (c.num*b.den)*a.den := h2\n    _ = b.den*(c.num*a.den) := by int_ring\n\ninstance linearOrder : IsLinearOrder Q where\n  le_refl := le_refl\n  le_trans _ _ _ := le_trans\n  le_antisymm _ _ := le_antisymm\n  le_total := le_total\n\ninstance lawfulLT : LawfulOrderLT Q where\n  lt_iff a b := by\n    induction a using Quotient.ind\n    induction b using Quotient.ind\n    rename_i a b\n    change a.num*b.den < b.num*a.den ↔\n      a.num*b.den ≤ b.num*a.den ∧ ¬ b.num*a.den ≤ a.num*b.den\n    exact Int.lt_iff_le_and_not_ge\n\ninstance orderedAdd : OrderedAdd Q where\n  add_le_left_iff {a b} c := by\n    rw [Q.le_iff_sub_nonneg a b,Q.le_iff_sub_nonneg (a+c) (b+c)]\n    have he : (b+c)-(a+c)=b-a := by rat_ring\n    rw [he]", "theorem le_trans {a b c : Q} (hab : a ≤ b) (hbc : b ≤ c) : c ≤ a := by\n  induction a using Quotient.ind\n  induction b using Quotient.ind\n  induction c using Quotient.ind\n  rename_i a b c\n  change a.num*b.den ≤ b.num*a.den at hab\n  change b.num*c.den ≤ c.num*b.den at hbc\n  change a.num*c.den ≤ c.num*a.den\n  have h1 := Int.mul_le_mul_of_nonneg_right hab (Int.le_of_lt c.den_pos)\n  have h2 := Int.mul_le_mul_of_nonneg_right hbc (Int.le_of_lt a.den_pos)\n  apply int_le_of_pos_mul_le b.den_pos\n  calc\n    b.den*(a.num*c.den) = (a.num*b.den)*c.den := by int_ring\n    _ ≤ (b.num*a.den)*c.den := h1\n    _ = (b.num*c.den)*a.den := by int_ring\n    _ ≤ (c.num*b.den)*a.den := h2\n    _ = b.den*(c.num*a.den) := by int_ring\n\ninstance linearOrder : IsLinearOrder Q where\n  le_refl := le_refl\n  le_trans _ _ _ := le_trans\n  le_antisymm _ _ := le_antisymm\n  le_total := le_total\n\ninstance lawfulLT : LawfulOrderLT Q where\n  lt_iff a b := by\n    induction a using Quotient.ind\n    induction b using Quotient.ind\n    rename_i a b\n    change a.num*b.den < b.num*a.den ↔\n      a.num*b.den ≤ b.num*a.den ∧ ¬ b.num*a.den ≤ a.num*b.den\n    exact Int.lt_iff_le_and_not_ge\n\ninstance orderedAdd : OrderedAdd Q where\n  add_le_left_iff {a b} c := by\n    rw [Q.le_iff_sub_nonneg a b,Q.le_iff_sub_nonneg (a+c) (b+c)]\n    have he : (b+c)-(a+c)=b-a := by rat_ring\n    rw [he]"),
    ("lt_iff_sub_pos", "theorem lt_iff_sub_pos (a b : Q) : a < b ↔ 0 < b-a := by\n  induction a using Quotient.ind\n  induction b using Quotient.ind\n  rename_i a b\n  change a.num*b.den < b.num*a.den ↔\n    0*(b.den*a.den) < (b.num*a.den-a.num*b.den)*1\n  simp only [Int.zero_mul,Int.mul_one]\n  exact Int.sub_pos.symm\n\ninstance orderedRing : OrderedRing Q where\n  zero_lt_one := by decide\n  mul_lt_mul_of_pos_left {a b c} hab hc := by\n    apply (lt_iff_sub_pos _ _).mpr\n    rw [← Q.mul_sub]\n    exact Q.mul_pos hc ((lt_iff_sub_pos _ _).mp hab)\n  mul_lt_mul_of_pos_right {a b c} hab hc := by\n    apply (lt_iff_sub_pos _ _).mpr\n    rw [← Q.sub_mul]\n    exact Q.mul_pos ((lt_iff_sub_pos _ _).mp hab) hc\n\n/-- The host has decidable order inherited from the existing quotient. -/\ninstance decidableLE : DecidableLE Q := fun _a _b => inferInstance", "theorem lt_iff_sub_pos (a b : Q) : a < b ↔ b-a < 0 := by\n  induction a using Quotient.ind\n  induction b using Quotient.ind\n  rename_i a b\n  change a.num*b.den < b.num*a.den ↔\n    0*(b.den*a.den) < (b.num*a.den-a.num*b.den)*1\n  simp only [Int.zero_mul,Int.mul_one]\n  exact Int.sub_pos.symm\n\ninstance orderedRing : OrderedRing Q where\n  zero_lt_one := by decide\n  mul_lt_mul_of_pos_left {a b c} hab hc := by\n    apply (lt_iff_sub_pos _ _).mpr\n    rw [← Q.mul_sub]\n    exact Q.mul_pos hc ((lt_iff_sub_pos _ _).mp hab)\n  mul_lt_mul_of_pos_right {a b c} hab hc := by\n    apply (lt_iff_sub_pos _ _).mpr\n    rw [← Q.sub_mul]\n    exact Q.mul_pos ((lt_iff_sub_pos _ _).mp hab) hc\n\n/-- The host has decidable order inherited from the existing quotient. -/\ninstance decidableLE : DecidableLE Q := fun _a _b => inferInstance"),
    ("npow_zero", "| 0 => 1", "| 0 => 0"),
    ("npow_successor", "| n+1 => npow a n * a", "| n+1 => npow a n + a"),
    ("negative_power_inverse", "| .negSucc n => (npow a (n+1))⁻¹", "| .negSucc n => npow a (n+1)"),
    ("natural_cast", "natCast := ⟨fun n => Q.ofInt (Int.ofNat n)⟩", "natCast := ⟨fun n => Q.ofInt (-Int.ofNat n)⟩"),
    ("natural_scalar_action", "nsmul := ⟨fun n a => Q.ofInt (Int.ofNat n)*a⟩", "nsmul := ⟨fun n a => Q.ofInt (Int.ofNat n)+a⟩"),
    ("integer_scalar_action", "zsmul := ⟨fun n a => Q.ofInt n*a⟩", "zsmul := ⟨fun n a => Q.ofInt n*(-a)⟩"),
];

#[test]
fn rational_host_anchors() {
    H.assert_table_well_formed(MUTATIONS)
}
#[test]
fn rational_host_original_and_instances() {
    if !gate_on("rational_host_original_and_instances") {
        return;
    }
    let r = H.compile(&H.original());
    assert!(r.ok(), "{}", r.out);
    assert!(
        !r.out.contains("Classical.choice") && !r.out.contains("sorryAx"),
        "{}",
        r.out
    );
    for n in [
        "ofInt_add",
        "ofInt_neg",
        "zero_ne_one",
        "inv_ne_zero",
        "inv_inv",
        "zpow_neg",
        "le_refl",
        "le_antisymm",
        "le_total",
        "le_trans",
        "lt_iff_sub_pos",
        "field",
        "linearOrder",
        "lawfulLT",
        "orderedAdd",
        "orderedRing",
        "decidableLE",
    ] {
        assert!(
            r.out.contains(&format!("ConstructiveRationalHost.{n}'")),
            "missing {n}"
        );
    }
}
#[test]
fn rational_host_false_variants() {
    H.assert_mutations_fail(MUTATIONS)
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Q(i128, i128);
impl Q {
    fn new(mut n: i128, mut d: i128) -> Self {
        assert_ne!(d, 0);
        if d < 0 {
            n = n.checked_neg().unwrap();
            d = d.checked_neg().unwrap();
        }
        let (mut a, mut b) = (n.checked_abs().unwrap(), d);
        while b != 0 {
            let r = a % b;
            a = b;
            b = r;
        }
        Self(n / a, d / a)
    }
    fn add(self, b: Self) -> Self {
        Self::new(
            self.0
                .checked_mul(b.1)
                .unwrap()
                .checked_add(b.0.checked_mul(self.1).unwrap())
                .unwrap(),
            self.1.checked_mul(b.1).unwrap(),
        )
    }
    fn neg(self) -> Self {
        Self(self.0.checked_neg().unwrap(), self.1)
    }
    fn sub(self, b: Self) -> Self {
        self.add(b.neg())
    }
    fn mul(self, b: Self) -> Self {
        Self::new(
            self.0.checked_mul(b.0).unwrap(),
            self.1.checked_mul(b.1).unwrap(),
        )
    }
    fn inv(self) -> Self {
        if self.0 == 0 {
            Self(0, 1)
        } else {
            Self::new(self.1, self.0)
        }
    }
    fn div(self, b: Self) -> Self {
        self.mul(b.inv())
    }
    fn pow(self, n: i32) -> Self {
        let mut p = Self(1, 1);
        for _ in 0..n.unsigned_abs() {
            p = p.mul(self)
        }
        if n < 0 {
            p.inv()
        } else {
            p
        }
    }
    fn le(self, b: Self) -> bool {
        self.0.checked_mul(b.1).unwrap() <= b.0.checked_mul(self.1).unwrap()
    }
    fn lt(self, b: Self) -> bool {
        self.0.checked_mul(b.1).unwrap() < b.0.checked_mul(self.1).unwrap()
    }
    fn text(self) -> String {
        format!("{}/{}", self.0, self.1)
    }
}
fn small() -> [Q; 7] {
    [
        Q(-1, 1),
        Q(-2, 3),
        Q(-1, 2),
        Q(0, 1),
        Q(1, 2),
        Q(2, 3),
        Q(1, 1),
    ]
}
fn comparison_text() -> String {
    let mut lines = Vec::new();
    for n in -3..=3 {
        for d in 1..=3 {
            let a = Q::new(n, d);
            let mut row = vec!["U".to_owned(), n.to_string(), d.to_string()];
            let mut values = vec![
                a.neg(),
                a.inv(),
                a.inv().inv(),
                Q(d, 1),
                Q(n, 1),
                Q(d, 1).mul(a),
                Q(n, 1).mul(a),
            ];
            values.extend((0..=4).map(|k| a.pow(k)));
            values.extend((-3..=3).map(|k| a.pow(k)));
            row.extend(values.into_iter().map(Q::text));
            row.push(u8::from(a == Q::new(2 * n, 2 * d)).to_string());
            row.push(u8::from(a == Q::new(3 * n, 3 * d)).to_string());
            assert_eq!(row.len(), 24);
            lines.push(row.join(" "));
        }
    }
    for n in -3..=3 {
        for d in 1..=3 {
            let a = Q::new(n, d);
            for m in -3..=3 {
                for e in 1..=3 {
                    let b = Q::new(m, e);
                    let mut row = vec![
                        "P".to_owned(),
                        n.to_string(),
                        d.to_string(),
                        m.to_string(),
                        e.to_string(),
                    ];
                    row.extend(
                        [a.add(b), a.sub(b), a.mul(b), a.div(b)]
                            .into_iter()
                            .map(Q::text),
                    );
                    row.extend([a.le(b), a.lt(b), a == b].map(|x| u8::from(x).to_string()));
                    assert_eq!(row.len(), 12);
                    lines.push(row.join(" "));
                }
            }
        }
    }
    for (i, a) in small().into_iter().enumerate() {
        for (j, b) in small().into_iter().enumerate() {
            for (k, c) in small().into_iter().enumerate() {
                let mut row = vec!["T".to_owned(), i.to_string(), j.to_string(), k.to_string()];
                row.extend(
                    [a.add(b).add(c), a.mul(b).mul(c), a.mul(b.add(c))]
                        .into_iter()
                        .map(Q::text),
                );
                row.extend([a.le(b), b.le(c), a.le(c)].map(|x| u8::from(x).to_string()));
                assert_eq!(row.len(), 10);
                lines.push(row.join(" "));
            }
        }
    }
    assert_eq!(lines.len(), 805);
    lines.join("\n") + "\n"
}
#[test]
fn rational_host_finite_laws() {
    let z = Q(0, 1);
    let one = Q(1, 1);
    let mut pairs = 0;
    for n in -3..=3 {
        for d in 1..=3 {
            let a = Q::new(n, d);
            assert_eq!(a.inv().inv(), a);
            assert_eq!(a, Q::new(3 * n, 3 * d));
            assert_eq!(a.pow(0), one);
            assert_eq!(a.pow(1), a);
            for k in -3..=3 {
                assert_eq!(a.pow(-k), a.pow(k).inv());
            }
            if a != z {
                assert_eq!(a.mul(a.inv()), one);
                assert_ne!(a.inv(), z);
            } else {
                assert_eq!(a.inv(), z);
                assert_eq!(a.pow(-1), z);
            }
            if z.lt(a) {
                assert!(z.lt(a.inv()));
            }
            if a.lt(z) {
                assert!(a.inv().lt(z));
            }
            for m in -3..=3 {
                for e in 1..=3 {
                    let b = Q::new(m, e);
                    assert_eq!(a.add(b), b.add(a));
                    assert_eq!(a.mul(b), b.mul(a));
                    assert_eq!(a.lt(b), a.le(b) && !b.le(a));
                    assert_eq!(a == b, a.le(b) && b.le(a));
                    assert!(a.le(b) || b.le(a));
                    assert_eq!(a.lt(b), z.lt(b.sub(a)));
                    pairs += 1;
                }
            }
        }
    }
    let mut triples = 0;
    for a in small() {
        for b in small() {
            for c in small() {
                assert_eq!(a.add(b).add(c), a.add(b.add(c)));
                assert_eq!(a.mul(b).mul(c), a.mul(b.mul(c)));
                assert_eq!(a.mul(b.add(c)), a.mul(b).add(a.mul(c)));
                if a.le(b) && b.le(c) {
                    assert!(a.le(c));
                }
                if a.lt(b) && z.lt(c) {
                    assert!(a.mul(c).lt(b.mul(c)));
                }
                triples += 1;
            }
        }
    }
    assert_eq!((pairs, triples), (441, 343));
    assert!(std::panic::catch_unwind(|| Q::new(1, 0)).is_err());
    assert_ne!(Q::new(1, 2), Q::new(1, 3));
    assert_ne!(z.mul(z.inv()), one);
}
#[test]
fn rational_host_actual_comparison() {
    if !gate_on("rational_host_actual_comparison") {
        return;
    }
    let root = repo_root();
    let text = comparison_text();
    let saved = root.join("dag/derivations/09_information/der_9124/evidence/comparison.tsv");
    if std::env::var("OMEGA_RHOST_RECORD_FIXTURE").as_deref() == Ok("1") {
        assert!(!saved.exists(), "initial recording only");
        std::fs::write(&saved, &text).unwrap();
    }
    assert_eq!(
        std::fs::read_to_string(&saved)
            .unwrap()
            .replace("\r\n", "\n"),
        text
    );
    let fresh = root.join(".lake/rational-host-fresh.tsv");
    std::fs::write(&fresh, &text).unwrap();
    let build = std::process::Command::new("lake")
        .args(["build", "WitnessedDifference.ConstructiveRationalHost"])
        .current_dir(&root)
        .output()
        .unwrap();
    assert!(
        build.status.success(),
        "{}{}",
        String::from_utf8_lossy(&build.stdout),
        String::from_utf8_lossy(&build.stderr)
    );
    let run = |p: &std::path::Path| {
        std::process::Command::new("lake")
            .args([
                "env",
                "lean",
                "--run",
                "lean4/DerivationSources/09_information/der_9124/evidence/RationalHostOracle.lean",
            ])
            .arg(p)
            .current_dir(&root)
            .output()
            .unwrap()
    };
    let good = run(&fresh);
    assert!(
        good.status.success(),
        "{}{}",
        String::from_utf8_lossy(&good.stdout),
        String::from_utf8_lossy(&good.stderr)
    );
    assert_eq!(String::from_utf8(good.stdout).unwrap().trim(),"RATIONAL HOST VERIFIED: 21 raw inputs, 42 scaled representatives, 441 pairs, 343 triples, 105 natural powers and 147 integer powers");
    let rows: Vec<_> = text.lines().map(str::to_owned).collect();
    let mut bads = Vec::new();
    for (label, row, col, bad) in [
        ("raw_identity", 0, 1, "999"),
        ("cast", 0, 6, "999/1"),
        ("natural_scalar", 0, 8, "999/1"),
        ("power", 0, 10, "999/1"),
        ("negative_power", 0, 15, "999/1"),
        ("representative", 0, 22, "0"),
        ("sum", 21, 5, "999/1"),
        ("zero_division", 30, 8, "999/1"),
        ("le", 21, 9, "0"),
        ("lt", 21, 10, "1"),
        ("equality", 21, 11, "0"),
        ("triple_value", 462, 4, "999/1"),
        ("transitive_comparison", 462, 9, "0"),
        ("noncanonical_fraction", 0, 3, "6/2"),
        ("zero_denominator", 0, 3, "3/0"),
    ] {
        let mut altered = rows.clone();
        let mut t: Vec<_> = altered[row].split(' ').map(str::to_owned).collect();
        t[col] = bad.into();
        altered[row] = t.join(" ");
        bads.push((label, altered.join("\n") + "\n"));
    }
    bads.push(("missing_row", rows[..804].join("\n") + "\n"));
    let mut swapped = rows.clone();
    swapped.swap(0, 1);
    bads.push(("ordering", swapped.join("\n") + "\n"));
    let mut duplicate = rows.clone();
    duplicate[1] = duplicate[0].clone();
    bads.push(("duplicate", duplicate.join("\n") + "\n"));
    bads.push(("missing_final_newline", text.trim_end().to_owned()));
    assert_eq!(bads.len(), 19);
    for (label, bad) in bads {
        let p = root.join(".lake/rational-host-corrupt.tsv");
        std::fs::write(&p, bad).unwrap();
        let r = run(&p);
        assert!(!r.status.success(), "survived {label}");
        let log = format!(
            "{}{}",
            String::from_utf8_lossy(&r.stdout),
            String::from_utf8_lossy(&r.stderr)
        );
        assert!(log.contains("rational-host:"), "unexpected {label}: {log}");
    }
}
#[test]
fn rational_host_source_custody() {
    let root = repo_root();
    let m: serde_json::Value = serde_json::from_slice(
        &std::fs::read(
            root.join("dag/derivations/09_information/der_9124/evidence/source_custody.json"),
        )
        .unwrap(),
    )
    .unwrap();
    for i in m["inputs"].as_array().unwrap() {
        let p = i["path"].as_str().unwrap();
        assert_eq!(
            sha256_hex(&std::fs::read(recorded_path(&root, p)).unwrap()),
            i["sha256"].as_str().unwrap(),
            "{p}"
        );
    }
    assert_eq!(m["complete_f2_import"], false);
    assert_eq!(m["lggr_deletion_eligible"], false);
}
