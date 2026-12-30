import Gln.AnabelianGeometry.Foundations.ModuliSpaces.TowerGroups.PairStatements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ConstantCusps.GeometricSubgroup

namespace PadicSections
namespace G
namespace LabelledCurveModuli
open B HR
noncomputable section
variable {p : ℕ} {K : Type} [Field K]

theorem pow_pow_mul_eq_self_of_pow_pow_eq₄ {R : Type} [Monoid R] {x : R} {n : ℕ} (h : x ^ p ^ n = x) (k : ℕ) : x ^ p ^ (n * k) = x := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, h]

theorem sub_mem_constants₂ [Fact p.Prime] [CharP (HE.Cl K) p] {x y : HE.Cl K} (hx : x ∈ HE.kSet (K := K) p)
    (hy : y ∈ HE.kSet (K := K) p) : x - y ∈ HE.kSet (K := K) p := by
  obtain ⟨n, hn, hxn⟩ := hx
  obtain ⟨m, hm, hym⟩ := hy
  refine ⟨n * m, Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)), ?_⟩
  rw [sub_pow_char_pow, pow_pow_mul_eq_self_of_pow_pow_eq₄ hxn, mul_comm, pow_pow_mul_eq_self_of_pow_pow_eq₄ hym]

theorem valuation_constant_eq_one₆ [Fact p.Prime] {u : ValuationSubring (HE.Cl K)} {x : HE.Cl K} (hx : x ∈ HE.kSet (K := K) p) (h0 : x ≠ 0) :
    u.valuation x = 1 := by
  obtain ⟨n, hn, hxn⟩ := hx
  have hp : 2 ≤ p ^ n := by
    have := (Fact.out : p.Prime).two_le
    calc 2 ≤ p := this
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ n := Nat.pow_le_pow_right (by omega) hn
  have hv0 : u.valuation x ≠ 0 := by simpa using h0
  have h1 : u.valuation x ^ (p ^ n - 1) = 1 := by
    have : u.valuation x ^ (p ^ n - 1) * u.valuation x = 1 * u.valuation x := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega), one_mul, ← map_pow, hxn]
    exact mul_right_cancel₀ hv0 this
  exact (pow_eq_one_iff.1 h1).resolve_right (by omega)

theorem valuation_lt_one_iff_eq_zero_or_mem_inv_notMem (w : ValuationSubring (HE.Cl K)) (x : HE.Cl K) :
    w.valuation x < 1 ↔ x = 0 ∨ (x ∈ w ∧ x⁻¹ ∉ w) := by
  by_cases h0 : x = 0
  · simp [h0]
  simp only [h0, false_or]
  rw [← ValuationSubring.valuation_le_one_iff, ← ValuationSubring.valuation_le_one_iff, map_inv₀]
  have hv : w.valuation x ≠ 0 := by simpa using h0
  rw [inv_le_one₀ (zero_lt_iff.2 hv)]
  constructor
  · intro h
    exact ⟨h.le, not_le.2 h⟩
  · rintro ⟨h1, h2⟩
    exact lt_of_le_of_ne h1 (fun e => h2 e.ge)

theorem exists_residue_approx_constant [Fact p.Prime] [CharP (HE.Cl K) p] (w : ValuationSubring (HE.Cl K)) {d : ℕ}
    (hd : HE.DegIs p w d) {c : HE.Cl K} (hc : c ∈ HE.kSet (K := K) p) (hcd : c ^ p ^ d = c) :
    ∃ a : K, algebraMap K (HE.Cl K) a ∈ w ∧ w.valuation (c - algebraMap K _ a) < 1 := by
  classical
  set v := HE.below w with hvdef
  let ι : v →+* w :=
    { toFun := fun x => ⟨algebraMap K (HE.Cl K) x, x.2⟩
      map_one' := by ext; simp
      map_mul' := fun a b => by ext; simp
      map_zero' := by ext; simp
      map_add' := fun a b => by ext; simp }
  have hι : IsLocalHom ι := by
    constructor
    intro x hx
    obtain ⟨z, hz⟩ := hx.exists_right_inv
    have hz' : algebraMap K (HE.Cl K) (x : K) * (z : HE.Cl K) = 1 := congrArg Subtype.val hz
    have hx0 : (x : K) ≠ 0 := by
      intro h; rw [h, map_zero, zero_mul] at hz'; exact zero_ne_one hz'
    have hzi : (z : HE.Cl K) = algebraMap K (HE.Cl K) ((x : K)⁻¹) := by
      rw [map_inv₀]; exact eq_inv_of_mul_eq_one_right hz'
    have hmem : (x : K)⁻¹ ∈ v := by
      show algebraMap K (HE.Cl K) ((x : K)⁻¹) ∈ w
      rw [← hzi]; exact z.2
    have h1 : x * ⟨_, hmem⟩ = 1 := by ext; simp [hx0]
    exact ⟨⟨x, ⟨_, hmem⟩, h1, by rw [mul_comm]; exact h1⟩, rfl⟩
  let ψ := IsLocalRing.ResidueField.map ι
  have hcard : Nat.card (IsLocalRing.ResidueField v) = p ^ d := hd
  have hfin : Finite (IsLocalRing.ResidueField v) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  have hq1 : 1 < p ^ d := by rw [← hcard]; exact Finite.one_lt_card
  let _ := Fintype.ofFinite (IsLocalRing.ResidueField v)
  have hcw : c ∈ w := by
    by_cases h0 : c = 0
    · rw [h0]; exact w.zero_mem
    · rw [← ValuationSubring.valuation_le_one_iff, valuation_constant_eq_one₆ hc h0]
  set r := IsLocalRing.residue w ⟨c, hcw⟩ with hr
  have hrq : r ^ p ^ d = r := by
    rw [hr, ← map_pow]; congr 1; ext; simp [hcd]
  have hψq : ∀ t, ψ t ^ p ^ d = ψ t := by
    intro t
    rw [← map_pow, ← hcard, Nat.card_eq_fintype_card, FiniteField.pow_card]
  have hrange : ∃ t, ψ t = r := by
    by_contra hno
    push Not at hno
    let f : Polynomial (IsLocalRing.ResidueField w) := Polynomial.X ^ p ^ d - Polynomial.X
    have hf0 : f ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero _ hq1
    have hfd : f.natDegree = p ^ d := FiniteField.X_pow_card_sub_X_natDegree_eq _ hq1
    have hsub : insert r (Finset.univ.image ψ) ⊆ f.roots.toFinset := by
      intro s hs
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hf0]
      simp only [Polynomial.IsRoot, f, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
      rcases Finset.mem_insert.1 hs with h | h
      · rw [h, hrq, sub_self]
      · obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 h
        rw [hψq, sub_self]
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simpa using fun t => hno t), Finset.card_image_of_injective _ ψ.injective,
      Finset.card_univ, ← Nat.card_eq_fintype_card, hcard] at h1
    have h2 := (Multiset.toFinset_card_le f.roots).trans (Polynomial.card_roots' f)
    omega
  obtain ⟨t, ht⟩ := hrange
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective t
  refine ⟨a, a.2, ?_⟩
  rw [IsLocalRing.ResidueField.map_residue, hr] at ht
  have hm : (⟨c, hcw⟩ : w) - ι a ∈ IsLocalRing.maximalIdeal w := by
    rw [← Ideal.Quotient.eq]; exact ht.symm
  exact (ValuationSubring.valuation_lt_one_iff w _).1 hm

theorem stabilizer_fixes_constants_of_degree [Fact p.Prime] [CharP (HE.Cl K) p] (w : ValuationSubring (HE.Cl K)) {d : ℕ}
    (hd : HE.DegIs p w d) (ρ : HE.GK K) (hρ : ∀ a, ρ a ∈ w ↔ a ∈ w) {c : HE.Cl K}
    (hc : c ∈ HE.kSet (K := K) p) (hcd : c ^ p ^ d = c) : ρ c = c := by
  obtain ⟨a, -, ha⟩ := exists_residue_approx_constant w hd hc hcd
  set z := c - algebraMap K (HE.Cl K) a with hz
  have hρz : ρ z = ρ c - algebraMap K (HE.Cl K) a := by rw [hz, map_sub, AlgEquiv.commutes]
  have hlt : w.valuation (ρ z) < 1 := by
    rw [valuation_lt_one_iff_eq_zero_or_mem_inv_notMem] at ha ⊢
    rcases ha with h | ⟨h1, h2⟩
    · left; rw [h, map_zero]
    · right; refine ⟨(hρ z).2 h1, fun h3 => h2 ?_⟩
      rw [← map_inv₀] at h3; exact (hρ _).1 h3
  have hdiff : ρ c - c = ρ z - z := by rw [hρz, hz]; ring
  have hlt2 : w.valuation (ρ c - c) < 1 := by
    rw [hdiff]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hlt ha)
  by_contra hne
  have hk : ρ c - c ∈ HE.kSet (K := K) p := sub_mem_constants₂ (ConstantFixingSubgroup.kSet_map p ρ hc) hc
  rw [valuation_constant_eq_one₆ hk (sub_ne_zero.2 hne)] at hlt2
  exact lt_irrefl _ hlt2

theorem add_mem_constants [Fact p.Prime] [CharP (HE.Cl K) p] {x y : HE.Cl K} (hx : x ∈ HE.kSet (K := K) p)
    (hy : y ∈ HE.kSet (K := K) p) : x + y ∈ HE.kSet (K := K) p := by
  obtain ⟨n, hn, hxn⟩ := hx
  obtain ⟨m, hm, hym⟩ := hy
  refine ⟨n * m, Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)), ?_⟩
  rw [add_pow_char_pow, pow_pow_mul_eq_self_of_pow_pow_eq₄ hxn, mul_comm, pow_pow_mul_eq_self_of_pow_pow_eq₄ hym]

theorem mul_mem_constants {x y : HE.Cl K} (hx : x ∈ HE.kSet (K := K) p)
    (hy : y ∈ HE.kSet (K := K) p) : x * y ∈ HE.kSet (K := K) p := by
  obtain ⟨n, hn, hxn⟩ := hx
  obtain ⟨m, hm, hym⟩ := hy
  refine ⟨n * m, Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)), ?_⟩
  rw [mul_pow, pow_pow_mul_eq_self_of_pow_pow_eq₄ hxn, mul_comm n m, pow_pow_mul_eq_self_of_pow_pow_eq₄ hym]

def constantsSubfieldCharP [Fact p.Prime] [CharP (HE.Cl K) p] : Subfield (HE.Cl K) where
  carrier := HE.kSet (K := K) p
  mul_mem' := mul_mem_constants
  one_mem' := ⟨1, le_rfl, one_pow _⟩
  add_mem' := add_mem_constants
  zero_mem' := ⟨1, le_rfl, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)⟩
  neg_mem' := fun {x} hx => by
    have := sub_mem_constants₂ (K := K) ⟨1, le_rfl, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)⟩ hx
    simpa using this
  inv_mem' := fun x hx => by
    obtain ⟨n, hn, hxn⟩ := hx
    exact ⟨n, hn, by rw [inv_pow, hxn]⟩

theorem mem_constants_of_mem_constantField [Fact p.Prime] [CharP (HE.Cl K) p] {x : HE.Cl K} (hx : x ∈ kF (K := K) p) :
    x ∈ HE.kSet (K := K) p :=
  (Subfield.closure_le (t := constantsSubfieldCharP (K := K) (p := p))).2 (fun _ h => h) hx

end
end LabelledCurveModuli
end G
end PadicSections
