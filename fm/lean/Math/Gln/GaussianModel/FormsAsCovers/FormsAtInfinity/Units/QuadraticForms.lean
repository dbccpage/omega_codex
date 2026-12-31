import Mathlib
set_option linter.unusedSectionVars false

noncomputable section

set_option maxSynthPendingDepth 3

namespace FormsAsCovers.Infinity.Unit

open Complex

theorem exists_products {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) : ∃ (k : ℕ) (a b : Fin k → V →ₗ[ℝ] ℝ),
    (∀ x y, B x y = ∑ i, a i x * b i y) ∧ (∀ x, (∀ y, B x y = 0) → ∀ i, a i x = 0) ∧ ∀ y, (∀ x, B x y = 0) → ∀ i, b i y = 0 := by
  have : Module.Free ℝ (LinearMap.range B) := Module.Free.of_divisionRing ℝ (LinearMap.range B)
  let e := Module.finBasis ℝ (LinearMap.range B)
  refine ⟨_, fun i => e.coord i ∘ₗ B.rangeRestrict, fun i => e i, fun x y => ?_, fun x h i => ?_, fun y h i => ?_⟩
  · simpa [-Module.Basis.sum_repr] using congrArg (fun f => f.1 y) (e.sum_repr (B.rangeRestrict x)).symm
  · rw [LinearMap.comp_apply, show B.rangeRestrict x = 0 from Subtype.ext (LinearMap.ext h), map_zero]
  · obtain ⟨x, k⟩ := (e i).2; simp only [← k, h]

variable {W : Type} [AddCommGroup W] [Module ℂ W] [Module ℝ W] [IsScalarTower ℝ ℂ W] [FiniteDimensional ℂ W] [FiniteDimensional ℝ W]

theorem harmonic_dual (Λ : (W × W → ℝ) →ₗ[ℝ] ℝ) {r : W} (ζ₀ : W →ₗ[ℂ] ℂ) (z : ζ₀ r = 1)
    (h : ∀ ζ : W →ₗ[ℂ] ℂ, ζ r = 1 → ∀ c : ℂ, Λ (fun x => ((c * ζ x.1).re + (ζ x.2).re) ^ 2 - (normSq c + 1) * (ζ x.2).re ^ 2) = 0)
    (A B C : W →ₗ[ℝ] W →ₗ[ℝ] ℝ) (phase : ∀ w, B w (I • r) = 0 ∧ C w (I • r) = 0 ∧ C (I • r) w = 0)
    (h1 : ∀ w, A w w + A (I • w) (I • w) + C w w + C (I • w) (I • w) = 0) (h2 : ∀ w v, B w v - B (I • w) (I • v) = B v w - B (I • v) (I • w)) :
    Λ (fun x => A x.1 x.1 + 2 * B x.1 x.2 + C x.2 x.2) = 0 := by
  have comb {f g k : W × W → ℝ} (p : Λ f = 0) (q : Λ g = 0) (a b : ℝ) (e : ∀ x, k x = a * f x + b * g x) : Λ k = 0 := by
    rw [show k = a • f + b • g from funext e]; simp [p, q]
  have sum {k : ℕ} (f : Fin k → W × W → ℝ) : Λ (fun x => ∑ i, f i x) = ∑ i, Λ (f i) := by rw [← map_sum, Finset.sum_fn]
  have re (ℓ : W →ₗ[ℝ] ℝ) : ∃ ζ : W →ₗ[ℂ] ℂ, ∀ w, ℓ w = (ζ w).re := ⟨Module.Dual.extendRCLike ℓ, fun w => (Module.Dual.re_extendRCLike_apply (𝕜 := ℂ) ℓ w).symm⟩
  choose ext hext using re
  have turn (η : W →ₗ[ℂ] ℂ) : ∃ (c : ℂ) (ζ : W →ₗ[ℂ] ℂ), (ζ r).im = 0 ∧ η = c • ζ := by
    by_cases e : η r = 0
    · exact ⟨1, η, by simp [e], by simp⟩
    · exact ⟨η r, (η r)⁻¹ • η, by simp [e, -mul_im], by simp [e]⟩
  replace h (ζ : W →ₗ[ℂ] ℂ) (s : ℝ) (n : s ≠ 0) (e : ζ r = s) (c : ℂ) : Λ (fun x => ((c * ζ x.1).re + (ζ x.2).re) ^ 2 - (normSq c + 1) * (ζ x.2).re ^ 2) = 0 := by
    have := h (((s⁻¹ : ℝ) : ℂ) • ζ) (by simp [e, n]) c
    exact comb this this (s ^ 2) 0 fun x => by simp [-ofReal_inv]; field_simp
  replace h (ζ : W →ₗ[ℂ] ℂ) (e : (ζ r).im = 0) (c : ℂ) : Λ (fun x => ((c * ζ x.1).re + (ζ x.2).re) ^ 2 - (normSq c + 1) * (ζ x.2).re ^ 2) = 0 := by
    by_cases n : (ζ r).re = 0; swap
    · exact h ζ _ n (Complex.ext rfl e) c
    have k (s : ℝ) (o : s ≠ 0) := h (ζ + (s : ℂ) • ζ₀) s o (by simp [z, Complex.ext_iff, e, n]) c
    exact comb (comb (k 1 (by simp)) (k 2 (by simp)) 3 (-3) fun _ => rfl) (k 3 (by simp)) 1 1 fun x => by simp; ring
  have two (ζ : W →ₗ[ℂ] ℂ) (e : (ζ r).im = 0) (c : ℂ) : Λ (fun x => (c * ζ x.1).re ^ 2 - normSq c * (ζ x.2).re ^ 2) = 0 :=
    comb (h ζ e c) (h ζ e (-c)) (1 / 2) (1 / 2) fun x => by simp; ring
  have turned (η : W →ₗ[ℂ] ℂ) : Λ (fun x => (η x.1).re ^ 2 - (η x.1).im ^ 2) = 0 := by
    obtain ⟨c, ζ, e, rfl⟩ := turn η
    exact comb (two ζ e c) (two ζ e (I * c)) 1 (-1) fun x => by simp; ring
  have first (A : W →ₗ[ℝ] W →ₗ[ℝ] ℝ) : Λ (fun x => A x.1 x.1 - A (I • x.1) (I • x.1)) = 0 := by
    obtain ⟨k, a, b, e, -⟩ := exists_products A
    simp only [e, ← Finset.sum_sub_distrib]; rw [sum]
    exact Finset.sum_eq_zero fun i _ => comb (turned (ext (a i) + ext (b i))) (turned (ext (a i) - ext (b i))) (1 / 4) (-1 / 4) fun x => by simp [hext]; ring
  have second : Λ (fun x => C x.1 x.1 - C x.2 x.2) = 0 := by
    obtain ⟨k, a, b, e, p, q⟩ := exists_products C
    simp only [e, ← Finset.sum_sub_distrib]; rw [sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    have p : (ext (a i) r).im = 0 := by simpa [hext] using p _ (fun w => (phase w).2.2) i
    have q : (ext (b i) r).im = 0 := by simpa [hext] using q _ (fun w => (phase w).2.1) i
    exact comb (two (ext (a i) + ext (b i)) (by simp [p, q]) 1) (two (ext (a i) - ext (b i)) (by simp [p, q]) 1) (1 / 4) (-1 / 4) fun x => by simp [hext]; ring
  suffices Λ (fun x => B x.1 x.2) = 0 from
    comb (comb (first A) (first C) (1 / 2) (1 / 2) fun _ => rfl) (comb second this (-1) 2 fun _ => rfl) 1 1 fun x => by linarith [h1 x.1]
  let Ω : (W →ₗ[ℂ] ℂ) →+ (W →ₗ[ℂ] ℂ) →+ ℝ := .mk' (fun η => .mk' (fun ζ => Λ fun x => (η x.1).re * (ζ x.2).re) fun _ _ => by rw [← map_add]; congr 1; ext; simp; ring)
    fun _ _ => by ext; simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply, ← map_add]; congr 1; ext; simp; ring
  have hΩ (η ζ) : Ω η ζ = Λ fun x => (η x.1).re * (ζ x.2).re := rfl
  clear_value Ω
  have alt (ζ : W →ₗ[ℂ] ℂ) (e : (ζ r).im = 0) (c : ℂ) : Ω (c • ζ) ζ = 0 := (hΩ _ _).trans (comb (h ζ e c) (h ζ e (-c)) (1 / 4) (-1 / 4) fun x => by simp; ring)
  have anti (η ζ : W →ₗ[ℂ] ℂ) (p : (η r).im = 0) (q : (ζ r).im = 0) (c : ℂ) : Ω (c • η) ζ = -Ω (c • ζ) η := by
    have := alt (η + ζ) (by simp [p, q]) c
    simp only [smul_add, map_add, AddMonoidHom.add_apply, alt _ p, alt _ q] at this; linarith
  let T : (W →ₗ[ℂ] ℂ) →+ (W →ₗ[ℂ] ℂ) →+ ℝ := .mk' (fun η => .mk' (fun ζ => Ω (ζ r • η) ζ₀ + Ω η (ζ - ζ r • ζ₀)) fun _ _ => by simp [add_smul]; ring) fun _ _ => by ext; simp; ring
  have hT (η ζ) : T η ζ = Ω (ζ r • η) ζ₀ + Ω η (ζ - ζ r • ζ₀) := rfl
  clear_value T
  have same (η ζ : W →ₗ[ℂ] ℂ) (e : (ζ r).im = 0) : Ω η ζ = T η ζ := by
    have : Ω (ζ r • η) ζ₀ = Ω η (ζ r • ζ₀) := by rw [hΩ, hΩ]; congr 1; ext; simp [e]; ring
    rw [hT, map_sub, this]; ring
  have bal (c : ℂ) (η ζ) : T (c • η) ζ = T η (c • ζ) := by
    obtain ⟨d, η, e, rfl⟩ := turn η
    rw [hT, hT, smul_smul c, anti _ (ζ - ζ r • ζ₀) e (by simp [z]), anti _ (c • ζ - _) e (by simp [z]), LinearMap.smul_apply, smul_eq_mul]
    congrm Ω ?_ _ + -Ω ?_ _ <;> module
  have self (η) : T η η = 0 := by
    obtain ⟨d, η, e, rfl⟩ := turn η
    rw [← bal, ← same _ _ e, smul_smul, alt _ e]
  obtain ⟨k, a, b, e, -, q⟩ := exists_products B
  simp only [e] at h2 ⊢; rw [sum]; simp only [hext, ← hΩ] at h2 ⊢
  rw [Finset.sum_congr rfl fun i _ => same (ext (a i)) (ext (b i)) (by simpa [hext] using q _ (fun w => (phase w).1) i)]
  have sym (w v) : (∑ i, ext (a i) w * ext (b i) v).re = (∑ i, ext (b i) w * ext (a i) v).re := by simpa [mul_comm] using h2 w v
  replace sym (w) : ∑ i, ext (a i) w • ext (b i) = ∑ i, ext (b i) w • ext (a i) := by
    ext v; simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    exact Complex.ext (sym w v) (by simpa only [map_smul, smul_eq_mul, mul_assoc, ← Finset.mul_sum, I_mul_re, neg_inj] using sym (I • w) v)
  let f := Module.finBasis ℂ W
  have expand (η ζ : Fin k → W →ₗ[ℂ] ℂ) : ∑ i, T (η i) (ζ i) = ∑ j, T (f.coord j) (∑ i, η i (f j) • ζ i) := by
    simp only [map_sum, ← bal]; rw [Finset.sum_comm]
    simp only [← AddMonoidHom.finsetSum_apply, ← map_sum, f.sum_dual_apply_smul_coord]
  have e1 : ∑ i, T (ext (a i)) (ext (b i)) = ∑ i, T (ext (b i)) (ext (a i)) := by rw [expand, expand]; simp only [sym]
  have e2 := Finset.sum_eq_zero (s := .univ) fun i _ => self (ext (a i) + ext (b i))
  simp only [map_add, AddMonoidHom.add_apply, self, add_zero, zero_add, Finset.sum_add_distrib] at e2
  linarith

end FormsAsCovers.Infinity.Unit
