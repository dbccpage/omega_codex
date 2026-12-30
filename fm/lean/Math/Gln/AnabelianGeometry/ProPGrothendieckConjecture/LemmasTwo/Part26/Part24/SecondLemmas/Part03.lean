import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part23
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part24.FirstLemmas.Part13

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
open Multiplicative
section
variable {p : ℕ} [Fact p.Prime] {P : Type} [Group P] [TopologicalSpace P]
theorem mem_homClassModule_iff {E : P → ℤ_[p]} : E ∈ HomClassModule p ↔ Continuous E ∧ ∀ a b, E (a * b) = E a + E b := by
  refine ⟨fun h => Submodule.span_induction (p := fun E _ => Continuous E ∧ ∀ a b, E (a * b) = E a + E b) (fun _ h => h) ⟨continuous_const, fun _ _ => (add_zero _).symm⟩
    (fun x y _ _ a b => ⟨a.1.add b.1, fun u w => by simp only [Pi.add_apply, a.2, b.2]; ring⟩)
    (fun t x _ a => ⟨a.1.const_smul t, fun u w => by simp only [Pi.smul_apply, a.2, smul_add]⟩) h, fun h => Submodule.subset_span h⟩
theorem nf_tr [IsTopologicalGroup P] (O : Subgroup P) (oO : IsOpen (O : Set P)) [O.FiniteIndex] (hn : ¬ p ∣ O.index) {E E' : P → ℤ_[p]} (hE : E ∈ HomClassModule p) (hE' : E' ∈ HomClassModule p)
    (h : CupProductVanishes (P := O) (fun d => E d) fun d => E' d) : CupProductVanishes E E' := by
  obtain ⟨cE, aE⟩ := mem_homClassModule_iff.1 hE
  obtain ⟨cE', aE'⟩ := mem_homClassModule_iff.1 hE'
  obtain ⟨f, cf, hf⟩ := h
  have iE : ∀ a, E a⁻¹ = -E a := fun a => by
    have h1 : E 1 = 0 := by have := aE 1 1; rw [mul_one] at this; linear_combination -this
    have := aE a a⁻¹; rw [mul_inv_cancel, h1] at this; linear_combination -this
  have iE' : ∀ a, E' a⁻¹ = -E' a := fun a => by
    have h1 : E' 1 = 0 := by have := aE' 1 1; rw [mul_one] at this; linear_combination -this
    have := aE' a a⁻¹; rw [mul_inv_cancel, h1] at this; linear_combination -this
  have : DiscreteTopology (P ⧸ O) := QuotientGroup.discreteTopology oO
  have : Fintype (P ⧸ O) := Subgroup.fintypeQuotientOfFiniteIndex
  let σ : P ⧸ O → P := Quotient.out
  have sq : ∀ (x : P) (q : P ⧸ O), x • q = ((x * σ q : P) : P ⧸ O) := fun x q => by
    conv_lhs => rw [← QuotientGroup.out_eq' q]
    rfl
  have mw : ∀ x q, (σ (x • q))⁻¹ * x * σ q ∈ O := fun x q => by
    rw [mul_assoc, ← QuotientGroup.eq]
    show (σ (x • q) : P ⧸ O) = ((x * σ q : P) : P ⧸ O)
    rw [QuotientGroup.out_eq', sq]
  let φ : P → P ⧸ O → ℤ_[p] := fun x q => E (σ (x • q)) * (E' (σ (x • q)) - E' x) + (E x - E (σ (x • q))) * E' (σ q) - f ⟨_, mw x q⟩
  have key : ∀ x y q, φ (x * y) q = φ x (y • q) + φ y q - E x * E' y := fun x y q => by
    have e : (⟨_, mw (x * y) q⟩ : O) = ⟨_, mw x (y • q)⟩ * ⟨_, mw y q⟩ := Subtype.ext (by
      show (σ ((x * y) • q))⁻¹ * (x * y) * σ q = (σ (x • y • q))⁻¹ * x * σ (y • q) * ((σ (y • q))⁻¹ * y * σ q)
      rw [mul_smul]; group)
    simp only [φ]
    rw [e, hf, mul_smul]
    simp only [aE, aE', iE, iE']
    ring
  have cφ : ∀ q, Continuous fun x => φ x q := fun q => by
    have c1 : Continuous fun x : P => σ (x • q) := continuous_of_discreteTopology.comp (by
      have : (fun x : P => x • q) = fun x => ((x * σ q : P) : P ⧸ O) := funext fun x => sq x q
      rw [this]; exact QuotientGroup.continuous_mk.comp (continuous_mul_const _))
    exact (((cE.comp c1).mul ((cE'.comp c1).sub cE')).add ((cE.sub (cE.comp c1)).mul continuous_const)).sub (cf.comp (((c1.inv.mul continuous_id).mul continuous_const).subtype_mk _))
  obtain ⟨u, hu⟩ : ∃ u : ℤ_[p], u * (O.index : ℤ_[p]) = 1 := by
    have : IsUnit (O.index : ℤ_[p]) := PadicInt.isUnit_iff.2 (by
      by_contra c
      exact hn ((PadicInt.norm_int_lt_one_iff_dvd (p := p) O.index).1 (lt_of_le_of_ne (PadicInt.norm_le_one _) (by simpa using c)) |> Int.natCast_dvd_natCast.1))
    exact ⟨_, this.val_inv_mul⟩
  refine ⟨fun x => -u * ∑ q, φ x q, continuous_const.mul (continuous_finsetSum _ fun q _ => cφ q), fun x y => ?_⟩
  have s1 : ∑ q, φ x (y • q) = ∑ q, φ x q := Equiv.sum_comp (MulAction.toPerm y) fun q => φ x q
  have s2 : ∑ q, φ (x * y) q = ∑ q, φ x q + ∑ q, φ y q - O.index * (E x * E' y) := by
    simp only [key, Finset.sum_sub_distrib, Finset.sum_add_distrib, s1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [Subgroup.index, Nat.card_eq_fintype_card]
  show -u * ∑ q, φ (x * y) q = -u * ∑ q, φ x q + -u * ∑ q, φ y q + E x * E' y
  rw [s2]; linear_combination (E x * E' y) * hu
end
theorem nf_eq {R M : Type} [CommRing R] [IsDomain R] [AddCommGroup M] [Module R M] (ω ω' : LinearMap.BilinForm R M) (h : ∀ a b, ω a b = 0 → ω' a b = 0) {x₀ y₀ : M} (n : ω x₀ y₀ ≠ 0)
    (e : ω' x₀ y₀ = ω x₀ y₀) : ω' = ω := by
  have a1 : ∀ b, ω' x₀ b = ω x₀ b := fun b => by
    have := h x₀ (ω x₀ y₀ • b - ω x₀ b • y₀) (by simp [mul_comm])
    simp only [map_sub, map_smul, smul_eq_mul, e] at this
    exact mul_left_cancel₀ n (by linear_combination this)
  have a2 : ∀ x b, ω x₀ b ≠ 0 → ω' x b = ω x b := fun x b nb => by
    have := h (ω x₀ b • x - ω x b • x₀) b (by simp [mul_comm])
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, a1] at this
    exact mul_left_cancel₀ nb (by linear_combination this)
  refine LinearMap.ext₂ fun x b => ?_
  by_cases c : ω x₀ b = 0
  · have := a2 x (b + y₀) (by rw [map_add, c, zero_add]; exact n)
    rw [map_add, map_add, a2 x y₀ n] at this
    exact add_right_cancel this
  · exact a2 x b c
end ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
