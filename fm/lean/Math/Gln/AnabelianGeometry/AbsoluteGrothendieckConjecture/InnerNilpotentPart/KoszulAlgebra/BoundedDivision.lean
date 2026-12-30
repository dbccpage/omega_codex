import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InnerNilpotentPart.KoszulAlgebra.GridFunctions

namespace AbsoluteGrothendieck.InnerNilpotentPart.KoszulAlgebra
open AbsoluteGrothendieck.SenOperatorDepthTwo.K AbsoluteGrothendieck.SenOperatorDepthTwo.E
noncomputable section
variable {p : ℕ} [Fact p.Prime] {h k : ℕ}

theorem exists_eq_sum_rootsOfUnity_pow (k : ℕ) (G : ZMod (p ^ k) → ℂ_[p]) :
    ∃ (u w : ZMod (p ^ k) → ℂ_[p]), (∀ b, u b ^ p ^ k = 1) ∧ ∀ j, G j = ∑ b, w b * u b ^ j.val := by
  classical
  obtain ⟨ω, hω⟩ := exists_isPrimitiveRoot_prime_pow_complexPadic (p := p) k
  have hp : ∀ n : ℕ, (ω ^ n) ^ p ^ k = 1 := fun n => by rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow]
  have hN : ((p ^ k : ℕ) : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (pow_pos (Fact.out : p.Prime).pos k).ne'
  refine ⟨fun b => ω ^ b.val, fun b => ∑ i : ZMod (p ^ k),
    ((p ^ k : ℕ) : ℂ_[p])⁻¹ * G i * ((ω ^ i.val) ^ b.val)⁻¹, fun b => hp _, fun j => ?_⟩
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  have : ∀ i : ZMod (p ^ k), ∑ b : ZMod (p ^ k),
      ((p ^ k : ℕ) : ℂ_[p])⁻¹ * G i * ((ω ^ i.val) ^ b.val)⁻¹ * (ω ^ b.val) ^ j.val =
      if i = j then G j else 0 := by
    intro i
    have e : ∀ b : ZMod (p ^ k), ((p ^ k : ℕ) : ℂ_[p])⁻¹ * G i * ((ω ^ i.val) ^ b.val)⁻¹ * (ω ^ b.val) ^ j.val =
        ((p ^ k : ℕ) : ℂ_[p])⁻¹ * G i * (((ω ^ i.val) ^ b.val)⁻¹ * (ω ^ j.val) ^ b.val) := fun b => by
      rw [← pow_mul ω b.val, ← pow_mul ω j.val, mul_comm b.val]; ring
    simp only [e]
    rw [← Finset.mul_sum, sum_zmod_root_of_unity_orthogonality p k (hp _) (hp _)]
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl, if_pos rfl]; field_simp
    · rw [if_neg hij, if_neg, mul_zero]
      intro h'
      exact hij (ZMod.val_injective _ (hω.pow_inj (ZMod.val_lt i) (ZMod.val_lt j) h'))
  simp only [this]
  simp

theorem exists_bounded_div_sub_one {B : ℝ} {f : (Fin h → ℂ_[p]) → ℂ_[p]} (hf : hasBoundedGridCoeffs k B f) (m : Fin h) :
    ∃ e : (Fin h → ℂ_[p]) → ℂ_[p], hasBoundedGridCoeffs k B e ∧
      (∀ ζ, IsTorsionGridPoint p k ζ → f ζ - f (Function.update ζ m 1) = (ζ m - 1) * e ζ) ∧
      ∀ ζ, IsTorsionGridPoint p k ζ → (∀ u : ℂ_[p], u ^ p ^ k = 1 → f (Function.update ζ m u) = 0) → e ζ = 0 := by
  have hB := rep_nonneg hf
  obtain ⟨c, hc, ev⟩ := hf
  have key : ∀ ζ, IsTorsionGridPoint p k ζ → ∀ u : ℂ_[p], u ^ p ^ k = 1 → f (Function.update ζ m u) =
      ∑ a, u ^ (a m).val * (gridMonomial ζ (Function.update a m 0) * c a) := by
    intro ζ hζ u hu
    rw [ev _ (isTorsionGridPoint_update hζ m hu), groupRingEvalAtRoots]
    refine Finset.sum_congr rfl fun a _ => ?_
    have := mon_update ζ m u a
    unfold gridMonomial at this ⊢
    rw [this]; ring
  refine ⟨fun ζ => ∑ a, ∑ j ∈ Finset.range (a m).val,
    ζ m ^ j * (gridMonomial ζ (Function.update a m 0) * c a), ?_, fun ζ hζ => ?_, fun ζ hζ h0 => ?_⟩
  · refine hasBoundedGridCoeffs_sum _ hB fun a => hasBoundedGridCoeffs_sum _ hB fun j => hasBoundedGridCoeffs_pow_mul (hasBoundedGridCoeffs_gridMonomial_mul ?_ _) m j
    exact hasBoundedGridCoeffs_congr (hasBoundedGridCoeffs_const (c a)) (hc a) fun _ _ => rfl
  · have h1 := key ζ hζ (ζ m) (hζ m)
    rw [Function.update_eq_self] at h1
    rw [h1, key ζ hζ 1 (one_pow _), ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_mul, ← mul_assoc (ζ m - 1), mul_geom_sum, one_pow]; ring
  · obtain ⟨u, w, hu, hw⟩ := exists_eq_sum_rootsOfUnity_pow k (fun i : ZMod (p ^ k) => ∑ j ∈ Finset.range i.val, ζ m ^ j)
    have e1 : ∀ a : Fin h → ZMod (p ^ k), ∑ j ∈ Finset.range (a m).val,
        ζ m ^ j * (gridMonomial ζ (Function.update a m 0) * c a) =
        ∑ b, w b * (u b ^ (a m).val * (gridMonomial ζ (Function.update a m 0) * c a)) := fun a => by
      rw [← Finset.sum_mul, hw (a m), Finset.sum_mul]
      exact Finset.sum_congr rfl fun b _ => by ring
    simp only [e1]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [← Finset.mul_sum, ← key ζ hζ _ (hu b), h0 _ (hu b), mul_zero]

theorem aug_set {B : ℝ} (S : Finset (Fin h)) : ∀ f : (Fin h → ℂ_[p]) → ℂ_[p], hasBoundedGridCoeffs k B f →
    ∃ e : Fin h → (Fin h → ℂ_[p]) → ℂ_[p], (∀ m, hasBoundedGridCoeffs k B (e m)) ∧
      ∀ ζ, IsTorsionGridPoint p k ζ → f ζ - f (S.piecewise 1 ζ) = ∑ m ∈ S, (ζ m - 1) * e m ζ := by
  induction S using Finset.induction_on with
  | empty => exact fun f hf => ⟨fun _ => f, fun _ => hf, fun ζ _ => by simp⟩
  | insert m S hm ih =>
    intro f hf
    obtain ⟨d, hd, e1, -⟩ := exists_bounded_div_sub_one hf m
    have hR : hasBoundedGridCoeffs k B (fun ζ => f (Function.update ζ m 1)) :=
      hasBoundedGridCoeffs_congr (hasBoundedGridCoeffs_sub hf (hasBoundedGridCoeffs_sub_one_mul hd m)) le_rfl fun ζ hζ => by rw [← e1 ζ hζ]; ring
    obtain ⟨e, he, e2⟩ := ih _ hR
    refine ⟨Function.update e m d, fun l => ?_, fun ζ hζ => ?_⟩
    · by_cases hl : l = m
      · subst hl; rw [Function.update_self]; exact hd
      · rw [Function.update_of_ne hl]; exact he l
    · have e3 : ∑ l ∈ S, (ζ l - 1) * Function.update e m d l ζ = ∑ l ∈ S, (ζ l - 1) * e l ζ :=
        Finset.sum_congr rfl fun l hl => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hl hm)]
      rw [Finset.sum_insert hm, Function.update_self, e3, ← e2 ζ hζ, ← e1 ζ hζ, Finset.piecewise_insert]
      simp

end
end AbsoluteGrothendieck.InnerNilpotentPart.KoszulAlgebra
