//! DER-9123: constructive ordered-field support, with literal host assumptions.
use checks_g09::lean_mutation::{gate_on, Harness, Mutation};
use codex_check_common::{repo_root, sha256_hex};
const H:Harness=Harness {
    prebuild:Some("WitnessedDifference.ConstructiveOrderedField"),
    suffix:"#print axioms WitnessedDifference.ConstructiveOrderedField.decidableEq\n#print axioms WitnessedDifference.ConstructiveOrderedField.decidableLT\n#print axioms WitnessedDifference.ConstructiveOrderedField.addAssociative\n#print axioms WitnessedDifference.ConstructiveOrderedField.addCommutative\n#print axioms WitnessedDifference.ConstructiveOrderedField.mulAssociative\n#print axioms WitnessedDifference.ConstructiveOrderedField.mulCommutative\n",
    ..Harness::new("lean4/WitnessedDifference/ConstructiveOrderedField.lean","OrderedFieldBasisMutant.lean")
};
const MUTATIONS: &[Mutation] = &[
    ("le_of_not_le", "theorem le_of_not_le {a b : R} (h : ¬ a ≤ b) : b ≤ a :=\n  (le_total (a:=a) (b:=b)).resolve_left h", "theorem le_of_not_le {a b : R} (h : ¬ a ≤ b) : a ≤ b :=\n  (le_total (a:=a) (b:=b)).resolve_left h"),
    ("lt_of_not_le", "theorem lt_of_not_le {a b : R} (h : ¬ a ≤ b) : b < a :=\n  lt_iff_le_and_not_ge.mpr ⟨le_of_not_le h,h⟩", "theorem lt_of_not_le {a b : R} (h : ¬ a ≤ b) : a < b :=\n  lt_iff_le_and_not_ge.mpr ⟨le_of_not_le h,h⟩"),
    ("le_of_not_lt", "theorem le_of_not_lt {a b : R} (h : ¬ a < b) : b ≤ a := by\n  by_cases hba : b ≤ a\n  · exact hba\n  · exact False.elim (h (lt_of_not_le hba))", "theorem le_of_not_lt {a b : R} (h : ¬ a < b) : a ≤ b := by\n  by_cases hba : b ≤ a\n  · exact hba\n  · exact False.elim (h (lt_of_not_le hba))"),
    ("lt_of_le_of_ne", "theorem lt_of_le_of_ne {a b : R} (hle : a ≤ b) (hne : a ≠ b) : a < b :=\n  lt_iff_le_and_not_ge.mpr ⟨hle,fun h => hne (le_antisymm hle h)⟩", "theorem lt_of_le_of_ne {a b : R} (hle : a ≤ b) (hne : a ≠ b) : b < a :=\n  lt_iff_le_and_not_ge.mpr ⟨hle,fun h => hne (le_antisymm hle h)⟩"),
    ("not_lt_of_le", "theorem not_lt_of_le {a b : R} (h : a ≤ b) : ¬ b < a :=\n  fun hn => (lt_iff_le_and_not_ge.mp hn).2 h\n\ninstance decidableEq : DecidableEq R := fun a b =>\n  if hab : a ≤ b then\n    if hba : b ≤ a then isTrue (le_antisymm hab hba)\n    else isFalse (fun he => hba (he ▸ le_refl a))\n  else isFalse (fun he => hab (he ▸ le_refl a))\n\ninstance decidableLT : DecidableLT R := fun a b =>\n  decidable_of_iff (a ≤ b ∧ ¬ b ≤ a) lt_iff_le_and_not_ge.symm", "theorem not_lt_of_le {a b : R} (h : a ≤ b) : ¬ a < b :=\n  fun hn => (lt_iff_le_and_not_ge.mp hn).2 h\n\ninstance decidableEq : DecidableEq R := fun a b =>\n  if hab : a ≤ b then\n    if hba : b ≤ a then isTrue (le_antisymm hab hba)\n    else isFalse (fun he => hba (he ▸ le_refl a))\n  else isFalse (fun he => hab (he ▸ le_refl a))\n\ninstance decidableLT : DecidableLT R := fun a b =>\n  decidable_of_iff (a ≤ b ∧ ¬ b ≤ a) lt_iff_le_and_not_ge.symm"),
    ("mul_nonneg", "theorem mul_nonneg {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a*b := by\n  by_cases haz : a ≤ 0\n  · have he := le_antisymm ha haz\n    rw [← he,Semiring.zero_mul]\n    exact le_refl 0\n  · by_cases hbz : b ≤ 0\n    · have he := le_antisymm hb hbz\n      rw [← he,Semiring.mul_zero]\n      exact le_refl 0\n    · exact Preorder.le_of_lt (OrderedRing.mul_pos (lt_of_not_le haz) (lt_of_not_le hbz))", "theorem mul_nonneg {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) : a*b ≤ 0 := by\n  by_cases haz : a ≤ 0\n  · have he := le_antisymm ha haz\n    rw [← he,Semiring.zero_mul]\n    exact le_refl 0\n  · by_cases hbz : b ≤ 0\n    · have he := le_antisymm hb hbz\n      rw [← he,Semiring.mul_zero]\n      exact le_refl 0\n    · exact Preorder.le_of_lt (OrderedRing.mul_pos (lt_of_not_le haz) (lt_of_not_le hbz))"),
    ("sub_mul", "theorem sub_mul (a b c : R) : (a-b)*c = a*c-b*c := by\n  simp only [Ring.sub_eq_add_neg,Semiring.right_distrib,Ring.neg_mul]", "theorem sub_mul (a b c : R) : (a-b)*c = a*c+b*c := by\n  simp only [Ring.sub_eq_add_neg,Semiring.right_distrib,Ring.neg_mul]"),
    ("mul_sub", "theorem mul_sub (a b c : R) : a*(b-c) = a*b-a*c := by\n  simp only [Ring.sub_eq_add_neg,Semiring.left_distrib,Ring.mul_neg]", "theorem mul_sub (a b c : R) : a*(b-c) = a*b+a*c := by\n  simp only [Ring.sub_eq_add_neg,Semiring.left_distrib,Ring.mul_neg]"),
    ("mul_le_right", "theorem mul_le_right {a b c : R} (hab : a ≤ b) (hc : 0 ≤ c) : a*c ≤ b*c := by\n  have hs := mul_nonneg (OrderedAdd.sub_nonneg_iff.mpr hab) hc\n  rw [sub_mul] at hs\n  exact OrderedAdd.sub_nonneg_iff.mp hs", "theorem mul_le_right {a b c : R} (hab : a ≤ b) (hc : 0 ≤ c) : b*c ≤ a*c := by\n  have hs := mul_nonneg (OrderedAdd.sub_nonneg_iff.mpr hab) hc\n  rw [sub_mul] at hs\n  exact OrderedAdd.sub_nonneg_iff.mp hs"),
    ("mul_le_left", "theorem mul_le_left {a b c : R} (hab : a ≤ b) (hc : 0 ≤ c) : c*a ≤ c*b := by\n  simpa only [CommRing.mul_comm] using mul_le_right hab hc", "theorem mul_le_left {a b c : R} (hab : a ≤ b) (hc : 0 ≤ c) : c*b ≤ c*a := by\n  simpa only [CommRing.mul_comm] using mul_le_right hab hc"),
    ("mul_nonpos_of_nonneg_of_nonpos", "theorem mul_nonpos_of_nonneg_of_nonpos {a b : R} (ha : 0 ≤ a) (hb : b ≤ 0) : a*b ≤ 0 := by\n  simpa only [Semiring.mul_zero] using mul_le_left hb ha", "theorem mul_nonpos_of_nonneg_of_nonpos {a b : R} (ha : 0 ≤ a) (hb : b ≤ 0) : a*b < 0 := by\n  simpa only [Semiring.mul_zero] using mul_le_left hb ha"),
    ("mul_nonpos_of_nonpos_of_nonneg", "theorem mul_nonpos_of_nonpos_of_nonneg {a b : R} (ha : a ≤ 0) (hb : 0 ≤ b) : a*b ≤ 0 := by\n  simpa only [Semiring.zero_mul] using mul_le_right ha hb", "theorem mul_nonpos_of_nonpos_of_nonneg {a b : R} (ha : a ≤ 0) (hb : 0 ≤ b) : a*b < 0 := by\n  simpa only [Semiring.zero_mul] using mul_le_right ha hb"),
    ("mul_nonneg_of_nonpos_of_nonpos", "theorem mul_nonneg_of_nonpos_of_nonpos {a b : R} (ha : a ≤ 0) (hb : b ≤ 0) : 0 ≤ a*b := by\n  have ht := mul_nonneg (OrderedAdd.neg_nonneg_iff.mpr ha) (OrderedAdd.neg_nonneg_iff.mpr hb)\n  simpa only [Ring.neg_mul,Ring.mul_neg,AddCommGroup.neg_neg] using ht", "theorem mul_nonneg_of_nonpos_of_nonpos {a b : R} (ha : a ≤ 0) (hb : b ≤ 0) : a*b ≤ 0 := by\n  have ht := mul_nonneg (OrderedAdd.neg_nonneg_iff.mpr ha) (OrderedAdd.neg_nonneg_iff.mpr hb)\n  simpa only [Ring.neg_mul,Ring.mul_neg,AddCommGroup.neg_neg] using ht"),
    ("inv_pos", "theorem inv_pos {a : R} (ha : 0 < a) : 0 < a⁻¹ := by\n  by_cases hi : a⁻¹ ≤ 0\n  · have hm := mul_nonpos_of_nonneg_of_nonpos (Preorder.le_of_lt ha) hi\n    rw [Field.mul_inv_cancel (Preorder.ne_of_gt ha)] at hm\n    exact False.elim (not_lt_of_le hm OrderedRing.zero_lt_one)\n  · exact lt_of_not_le hi\n\ninstance addAssociative : Std.Associative (fun a b : R => a+b) := ⟨Semiring.add_assoc⟩\ninstance addCommutative : Std.Commutative (fun a b : R => a+b) := ⟨Semiring.add_comm⟩\ninstance mulAssociative : Std.Associative (fun a b : R => a*b) := ⟨Semiring.mul_assoc⟩\ninstance mulCommutative : Std.Commutative (fun a b : R => a*b) := ⟨CommRing.mul_comm⟩", "theorem inv_pos {a : R} (ha : 0 < a) : a⁻¹ < 0 := by\n  by_cases hi : a⁻¹ ≤ 0\n  · have hm := mul_nonpos_of_nonneg_of_nonpos (Preorder.le_of_lt ha) hi\n    rw [Field.mul_inv_cancel (Preorder.ne_of_gt ha)] at hm\n    exact False.elim (not_lt_of_le hm OrderedRing.zero_lt_one)\n  · exact lt_of_not_le hi\n\ninstance addAssociative : Std.Associative (fun a b : R => a+b) := ⟨Semiring.add_assoc⟩\ninstance addCommutative : Std.Commutative (fun a b : R => a+b) := ⟨Semiring.add_comm⟩\ninstance mulAssociative : Std.Associative (fun a b : R => a*b) := ⟨Semiring.mul_assoc⟩\ninstance mulCommutative : Std.Commutative (fun a b : R => a*b) := ⟨CommRing.mul_comm⟩"),
    ("sub_add_sub_cancel", "theorem sub_add_sub_cancel (a b c : R) : (a-b)+(b-c)=a-c := by\n  simp only [Ring.sub_eq_add_neg]\n  rw [Semiring.add_assoc,← Semiring.add_assoc (-b),AddCommGroup.neg_add_cancel,AddCommMonoid.zero_add]", "theorem sub_add_sub_cancel (a b c : R) : (a-b)+(b-c)=a+c := by\n  simp only [Ring.sub_eq_add_neg]\n  rw [Semiring.add_assoc,← Semiring.add_assoc (-b),AddCommGroup.neg_add_cancel,AddCommMonoid.zero_add]"),
    ("add_sub_add", "theorem add_sub_add (x a y b : R) : (x-a)+(y-b)=(x+y)-(a+b) := by\n  simp only [Ring.sub_eq_add_neg,AddCommGroup.neg_add]\n  ac_rfl", "theorem add_sub_add (x a y b : R) : (x-a)+(y-b)=(x+y)+(a+b) := by\n  simp only [Ring.sub_eq_add_neg,AddCommGroup.neg_add]\n  ac_rfl"),
    ("product_sub", "theorem product_sub (x a y b : R) : (x-a)*y+a*(y-b)=x*y-a*b := by\n  rw [sub_mul,mul_sub]\n  exact sub_add_sub_cancel _ _ _", "theorem product_sub (x a y b : R) : (x-a)*y+a*(y-b)=x*y+a*b := by\n  rw [sub_mul,mul_sub]\n  exact sub_add_sub_cancel _ _ _"),
    ("product_error", "theorem product_error (x a y b : R) :\n    (x-a)*(y-b)+(x-a)*b+(y-b)*a=x*y-a*b := by\n  rw [← Semiring.left_distrib,AddCommGroup.sub_add_cancel]\n  rw [CommRing.mul_comm (y-b) a]\n  exact product_sub x a y b", "theorem product_error (x a y b : R) :\n    (x-a)*(y-b)+(x-a)*b+(y-b)*a=x*y+a*b := by\n  rw [← Semiring.left_distrib,AddCommGroup.sub_add_cancel]\n  rw [CommRing.mul_comm (y-b) a]\n  exact product_sub x a y b"),
    ("quotient_add", "theorem quotient_add (x y h : R) : x/h+y/h=(x+y)/h := by\n  simp only [Field.div_eq_mul_inv,Semiring.right_distrib]", "theorem quotient_add (x y h : R) : x/h+y/h=(x-y)/h := by\n  simp only [Field.div_eq_mul_inv,Semiring.right_distrib]"),
    ("quotient_product_sub", "theorem quotient_product_sub (x a y b h : R) :\n    ((x-a)/h)*y+a*((y-b)/h)=(x*y-a*b)/h := by\n  simp only [Field.div_eq_mul_inv]\n  calc\n    (x-a)*h⁻¹*y+a*((y-b)*h⁻¹) = ((x-a)*y+a*(y-b))*h⁻¹ := by\n      rw [Semiring.right_distrib]\n      ac_rfl\n    _ = (x*y-a*b)*h⁻¹ := by rw [product_sub]", "theorem quotient_product_sub (x a y b h : R) :\n    ((x-a)/h)*y+a*((y-b)/h)=(x*y+a*b)/h := by\n  simp only [Field.div_eq_mul_inv]\n  calc\n    (x-a)*h⁻¹*y+a*((y-b)*h⁻¹) = ((x-a)*y+a*(y-b))*h⁻¹ := by\n      rw [Semiring.right_distrib]\n      ac_rfl\n    _ = (x*y-a*b)*h⁻¹ := by rw [product_sub]"),
    ("sub_nonpos", "theorem sub_nonpos {a b : R} (hab : a ≤ b) : a-b ≤ 0 := by\n  have ht := OrderedAdd.add_le_left hab (-b)\n  simpa only [Ring.sub_eq_add_neg,AddCommGroup.add_neg_cancel] using ht", "theorem sub_nonpos {a b : R} (hab : a ≤ b) : 0 ≤ a-b := by\n  have ht := OrderedAdd.add_le_left hab (-b)\n  simpa only [Ring.sub_eq_add_neg,AddCommGroup.add_neg_cancel] using ht"),
    ("neg_lt_neg", "theorem neg_lt_neg {a b : R} (hab : a < b) : -b < -a :=\n  OrderedAdd.neg_lt_iff.mpr (by simpa only [AddCommGroup.neg_neg] using hab)", "theorem neg_lt_neg {a b : R} (hab : a < b) : -a < -b :=\n  OrderedAdd.neg_lt_iff.mpr (by simpa only [AddCommGroup.neg_neg] using hab)"),
];

#[test]
fn foundation_anchors() {
    H.assert_table_well_formed(MUTATIONS)
}
#[test]
fn foundation_original_and_instances() {
    if !gate_on("foundation_original_and_instances") {
        return;
    }
    let result = H.compile(&H.original());
    assert!(result.ok(), "{}", result.out);
    assert!(
        !result.out.contains("sorryAx") && !result.out.contains("Classical.choice"),
        "{}",
        result.out
    );
    for name in [
        "decidableEq",
        "decidableLT",
        "addAssociative",
        "addCommutative",
        "mulAssociative",
        "mulCommutative",
    ] {
        assert!(
            result
                .out
                .contains(&format!("ConstructiveOrderedField.{name}'")),
            "missing {name}"
        );
    }
}
#[test]
fn foundation_false_variants() {
    H.assert_mutations_fail(MUTATIONS)
}
// A bounded, independent exact rational oracle. All operands here have
// numerator magnitude <=2 and denominator <=2; the largest expression has
// four factors. i128 overflow is excluded by that explicit finite domain.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Q(i128, i128);
impl Q {
    fn new(mut n: i128, mut d: i128) -> Self {
        assert_ne!(d, 0);
        if d < 0 {
            n = -n;
            d = -d;
        }
        let (mut a, mut b) = (n.abs(), d);
        while b != 0 {
            let r = a % b;
            a = b;
            b = r;
        }
        Self(n / a, d / a)
    }
    fn add(self, b: Self) -> Self {
        Self::new(self.0 * b.1 + b.0 * self.1, self.1 * b.1)
    }
    fn neg(self) -> Self {
        Self(-self.0, self.1)
    }
    fn sub(self, b: Self) -> Self {
        self.add(b.neg())
    }
    fn mul(self, b: Self) -> Self {
        Self::new(self.0 * b.0, self.1 * b.1)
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
    fn le(self, b: Self) -> bool {
        self.0 * b.1 <= b.0 * self.1
    }
    fn lt(self, b: Self) -> bool {
        self.0 * b.1 < b.0 * self.1
    }
}
#[test]
fn foundation_exact_rational_laws() {
    let v = [
        Q(-2, 1),
        Q(-1, 1),
        Q(-1, 2),
        Q(0, 1),
        Q(1, 2),
        Q(1, 1),
        Q(2, 1),
    ];
    let z = Q(0, 1);
    let mut pairs = 0;
    let mut triples = 0;
    let mut quadruples = 0;
    let mut quotient_cases = 0;
    for &a in &v {
        for &b in &v {
            assert_eq!(a == b, a.le(b) && b.le(a));
            assert_eq!(a.lt(b), a.le(b) && !b.le(a));
            if !a.le(b) {
                assert!(b.le(a) && b.lt(a));
            }
            if !a.lt(b) {
                assert!(b.le(a));
            }
            if a.le(b) && a != b {
                assert!(a.lt(b));
            }
            if a.le(b) {
                assert!(!b.lt(a));
                assert!(a.sub(b).le(z));
            }
            if a.lt(b) {
                assert!(b.neg().lt(a.neg()));
            }
            if z.le(a) && z.le(b) {
                assert!(z.le(a.mul(b)));
            }
            if z.le(a) && b.le(z) {
                assert!(a.mul(b).le(z));
            }
            if a.le(z) && z.le(b) {
                assert!(a.mul(b).le(z));
            }
            if a.le(z) && b.le(z) {
                assert!(z.le(a.mul(b)));
            }
            if z.lt(a) {
                assert!(z.lt(a.inv()));
            }
            pairs += 1;
            for &c in &v {
                assert_eq!(a.sub(b).mul(c), a.mul(c).sub(b.mul(c)));
                assert_eq!(a.mul(b.sub(c)), a.mul(b).sub(a.mul(c)));
                assert_eq!(a.sub(b).add(b.sub(c)), a.sub(c));
                if a.le(b) && z.le(c) {
                    assert!(a.mul(c).le(b.mul(c)));
                    assert!(c.mul(a).le(c.mul(b)));
                }
                assert_eq!(a.div(c).add(b.div(c)), a.add(b).div(c));
                triples += 1;
                for &d in &v {
                    assert_eq!(a.sub(b).add(c.sub(d)), a.add(c).sub(b.add(d)));
                    let want = a.mul(c).sub(b.mul(d));
                    assert_eq!(a.sub(b).mul(c).add(b.mul(c.sub(d))), want);
                    assert_eq!(
                        a.sub(b)
                            .mul(c.sub(d))
                            .add(a.sub(b).mul(d))
                            .add(c.sub(d).mul(b)),
                        want
                    );
                    for &h in &v {
                        assert_eq!(
                            a.sub(b).div(h).mul(c).add(b.mul(c.sub(d).div(h))),
                            want.div(h)
                        );
                        quotient_cases += 1;
                    }
                    quadruples += 1;
                }
            }
        }
    }
    assert_eq!(
        (pairs, triples, quadruples, quotient_cases),
        (49, 343, 2401, 16807)
    );
    assert_eq!(z.inv(), z); // explicit Field convention, not a nonzero division theorem
                            // Removing the sign or strictness hypotheses produces concrete failures.
    assert!(Q(-1, 1).inv().lt(z));
    let (a, b, c) = (z, Q(1, 1), Q(-1, 1));
    assert!(a.le(b) && !a.mul(c).le(b.mul(c)));
    assert!(a.le(a) && !a.lt(a));
    assert!(!z.lt(z.inv()));
}
#[test]
fn foundation_custody() {
    let root = repo_root();
    let m: serde_json::Value = serde_json::from_slice(
        &std::fs::read(
            root.join("dag/derivations/09_information/der_9123/evidence/source_custody.json"),
        )
        .unwrap(),
    )
    .unwrap();
    for item in m["inputs"].as_array().unwrap() {
        let p = item["path"].as_str().unwrap();
        assert_eq!(
            sha256_hex(&std::fs::read(root.join(p)).unwrap()),
            item["sha256"].as_str().unwrap(),
            "{p}"
        );
    }
    assert_eq!(m["source_claim"], "LGGR-PI-F2 prerequisite only");
    assert_eq!(m["complete_f2_import"], false);
    assert_eq!(m["lggr_deletion_eligible"], false);
}
