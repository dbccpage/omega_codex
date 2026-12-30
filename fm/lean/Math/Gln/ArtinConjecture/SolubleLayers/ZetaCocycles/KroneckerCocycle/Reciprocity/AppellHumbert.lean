import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ThetaFunctionsDefs
noncomputable section
open Matrix Complex
open scoped Real
namespace ArtinSoluble.Z.K.Recip
variable {J : Type} [Fintype J] {L : Submodule ℤ (J → ℂ)}

theorem char_eq_exp {χ : (J → ℂ) → ℂ} (hd : DifferentiableAt ℂ χ 0) (h0 : χ 0 = 1) (h : ∀ x y, χ (x + y) = χ x * χ y) (v : J → ℂ) :
    χ v = exp (fderiv ℂ χ 0 v) := by
  set l := fderiv ℂ χ 0
  let g := fun v => χ v * exp ((-l) v)
  have g0 : HasFDerivAt g (0 : (J → ℂ) →L[ℂ] ℂ) 0 := (hd.hasFDerivAt.mul (-l).hasFDerivAt.cexp).congr_fderiv (by simp [h0, l])
  have g1 : ∀ x, HasFDerivAt g (0 : (J → ℂ) →L[ℂ] ℂ) x := fun x => by
    have e : (fun y => g (y - x) * g x) = g := funext fun y => by
      simp only [g]; rw [mul_mul_mul_comm, ← h, ← exp_add, ← map_add, sub_add_cancel]
    have : HasFDerivAt (fun y => g (y - x)) (0 : (J → ℂ) →L[ℂ] ℂ) x := (hasFDerivAt_comp_sub x).2 (by rwa [sub_self])
    simpa only [e, smul_zero] using this.mul_const (g x)
  have := is_const_of_fderiv_eq_zero (fun x => (g1 x).differentiableAt) (fun x => (g1 x).fderiv) v 0
  simpa [g, h0, Complex.exp_neg, mul_inv_eq_one₀] using this

theorem exists_exp {e : (J → ℂ) → ℂ} (hd : DifferentiableAt ℂ e 0) (h0 : e 0 ≠ 0) (h : ∀ v w, e (v + w) * e (v - w) = e v ^ 2) :
    ∃ l : (J → ℂ) →L[ℂ] ℂ, ∀ v, e v = e 0 * exp (l v) := by
  refine ⟨_, fun v => (inv_mul_eq_iff_eq_mul₀ h0).1 (char_eq_exp (hd.const_mul _) (inv_mul_cancel₀ h0) (fun x y => ?_) v)⟩
  have k : ∀ x y, e x * e y = e ((2 : ℂ)⁻¹ • (x + y)) ^ 2 := fun x y => by
    rw [← h _ ((2 : ℂ)⁻¹ • (x - y))]; congr 2 <;> module
  field_simp
  rw [k, k]; simp

theorem exp_inj {l l' : (J → ℂ) →L[ℂ] ℂ} (h : ∀ v, exp (l v) = exp (l' v)) : l = l' := by
  have := (l.hasFDerivAt (x := 0)).cexp
  simp only [h] at this
  simpa using this.unique l'.hasFDerivAt.cexp

theorem exists_extend (hL : IsLat L) {W : Type} [AddCommGroup W] [Module ℝ W] (f : L →+ W) :
    ∃ B : (J → ℂ) →ₗ[ℝ] W, ∀ l : L, B l = f l := by
  have := hL.discrete; have : IsZLattice ℝ L := ⟨hL.span⟩
  let b := Module.Free.chooseBasis ℤ L
  let B := (b.ofZLatticeBasis ℝ L).constr ℝ fun i => f (b i)
  have : B.toAddMonoidHom.toIntLinearMap ∘ₗ L.subtype = f.toIntLinearMap := b.ext fun i =>
    (congrArg B (b.ofZLatticeBasis_apply ℝ L i).symm).trans (Module.Basis.constr_basis _ _ _ _)
  exact ⟨B, LinearMap.congr_fun this⟩

theorem exists_herm (B : (J → ℂ) → (J → ℂ) →L[ℂ] ℂ) (h : ∀ l v, (B l v).re = (B v l).re) :
    ∃ (H : Matrix J J ℂ) (q : (J → ℂ) → ℂ), H.IsHermitian ∧ (∀ l v, π * (herm H v l).im = (B l v).im - (B v l).im) ∧
      (∀ z, AnalyticAt ℂ q z) ∧ (∀ (c : ℂ) v, q (c • v) = c ^ 2 * q v) ∧
      ∀ l v, B l l + (B l v + B l v) + q (v + l) = π * herm H v l + π * herm H l l / 2 + q v := by
  classical
  have r2 : ∀ l v, (B (I • l) v).re = -(B v l).im := fun l v => by rw [h]; simp
  have r4 : ∀ l v, (B (I • l) v).im = (B (I • v) l).im := fun l v => by simpa using h (I • l) (I • v)
  obtain ⟨P, Q, hP, hQ, hI, hB⟩ : ∃ P Q : (J → ℂ) → (J → ℂ) →L[ℂ] ℂ, (∀ l v, star (P l v) = P v l) ∧ (∀ l v, Q l v = Q v l) ∧
      (∀ l v, (P l v).im = (B l v).im - (B v l).im) ∧ ∀ l v, B l v = (P l v + Q l v) / 2 := by
    refine ⟨fun l => B l + I • B (I • l), fun l => B l - I • B (I • l), fun l v => ?_, fun l v => ?_, fun l v => ?_, fun l v => ?_⟩
    · apply Complex.ext <;> simp [r2, r4 l v, h l v]; ring
    · apply Complex.ext <;> simp [r2, r4 l v, h l v]; ring
    · simp [r2]; ring
    · simp
  have ex : ∀ (f : (J → ℂ) →L[ℂ] ℂ) v, f v = ∑ i, v i * f (Pi.single i 1) := fun f v => by
    conv_lhs => rw [pi_eq_sum_univ' v]
    simp
  let H : Matrix J J ℂ := .of fun i j => P (Pi.single j 1) (Pi.single i 1) / π
  have hH : ∀ l v, π * herm H v l = P l v := fun l v => by
    rw [ex (P l) v, herm, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hP _ l, ex _ l]
    simp only [mulVec, dotProduct, star_sum, Finset.mul_sum, star_mul', hP, H, of_apply, Pi.star_apply]
    exact Finset.sum_congr rfl fun j _ => by field_simp
  refine ⟨H, fun v => -2⁻¹ * Q v v, ?_, fun l v => by rw [← hI, ← hH]; simp, fun z => analyticAt_const.mul ?_, fun c v => ?_, fun l v => ?_⟩
  · ext i j; simp only [conjTranspose_apply, H, of_apply, star_div₀, hP]; simp
  · have : ∀ v, Q v v = ∑ i, v i * Q (Pi.single i 1) v := fun v => by rw [ex]; simp only [hQ v]
    simp only [this]
    exact Finset.analyticAt_fun_sum _ fun i _ => ((ContinuousLinearMap.proj (R := ℂ) i).analyticAt z).mul ((Q _).analyticAt z)
  · simp only [map_smul, hQ (c • v) v, smul_eq_mul]; ring
  · simp only [hH, hB, map_add, hQ (v + l) v, hQ (v + l) l, hQ v l]; ring

theorem appell (hL : IsLat L) (e : L → (J → ℂ) → ℂ) (hd : ∀ l, DifferentiableAt ℂ (e l) 0) (h0 : e 0 0 = 1)
    (hs : ∀ l v w, e l (v + w) * e l (v - w) = e l v ^ 2) (hc : ∀ l m v, e (l + m) v = e l (v + m) * e m v)
    (hn : ∀ l, e (-l) 0 = e l 0) :
    ∃ (H : Matrix J J ℂ) (q : (J → ℂ) → ℂ), H.IsHermitian ∧ (∀ a ∈ L, ∀ b ∈ L, ∃ m : ℤ, (herm H a b).im = 2 * m) ∧
      (∀ z, AnalyticAt ℂ q z) ∧ (∀ (c : ℂ) v, q (c • v) = c ^ 2 * q v) ∧
      ∀ (l : L) v, e l v ^ 2 * exp (q (v + l)) = exp (π * herm H v l + π * herm H l l / 2) * exp (q v) := by
  have inv : ∀ l : L, e l (-l) * e l 0 = 1 := fun l => by simpa [h0, hn] using (hc l (-l) 0).symm
  have ne : ∀ l, e l 0 ≠ 0 := fun l => right_ne_zero_of_mul_eq_one (inv l)
  choose f hf using fun l => exists_exp (hd l) (ne l) (hs l)
  have h1 : ∀ l m, e (l + m) 0 = e l 0 * e m 0 * exp (f l m) := fun l m => by rw [hc, zero_add, hf l m]; ring
  obtain ⟨B, hB⟩ := exists_extend hL (.mk' f fun l m => exp_inj fun v => mul_left_cancel₀ (ne (l + m)) (by
    rw [← hf, h1, hc, hf l (v + m), hf m v]; simp [exp_add]; ring))
  replace hB : ∀ l : L, B l = f l := hB
  have int : ∀ l m : L, ∃ n : ℤ, B l m = B m l + n * (2 * π * I) := fun l m =>
    exp_eq_exp_iff_exists_int.1 (mul_left_cancel₀ (mul_ne_zero (ne l) (ne m)) (by rw [hB, hB, ← h1, add_comm, h1]; ring))
  have sp : ∀ v, (∀ l ∈ L, (B l v).re = (B v l).re) → ∀ l, (B v l).re = (B l v).re := fun v h l => by
    have hl : l ∈ Submodule.span ℝ (L : Set (J → ℂ)) := hL.span ▸ trivial
    induction hl using Submodule.span_induction with
    | mem x hx => exact (h x hx).symm
    | zero => simp
    | add x y _ _ a b => simp [a, b]
    | smul c x _ a => simp [a]
  obtain ⟨H, q, hH, hI, ha, hq, key⟩ := exists_herm B fun v => sp v fun l hl => sp l (fun m hm => by
    obtain ⟨n, e⟩ := int ⟨m, hm⟩ ⟨l, hl⟩; rw [e]; simp) v
  refine ⟨H, q, hH, fun a ha b hb => ?_, ha, hq, fun l v => ?_⟩
  · obtain ⟨n, e⟩ := int ⟨b, hb⟩ ⟨a, ha⟩
    exact ⟨n, mul_left_cancel₀ Real.pi_ne_zero (by rw [hI, e]; simp; ring)⟩
  · have := inv l
    rw [hf l (-l), map_neg, Complex.exp_neg, mul_right_comm, mul_inv_eq_one₀ (exp_ne_zero _)] at this
    rw [← exp_add, ← key, hB, exp_add, exp_add, exp_add, hf l v, ← this]; ring

end ArtinSoluble.Z.K.Recip
