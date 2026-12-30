import Gln.ArtinConjecture.GaloisFields.Analysis.RayForm.Additivity
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGalois.RayForm
open ArtinGalois.Z
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [NumberField K] {N : ℕ}

def slots (X : Setup K N) (b : X.ι ≃ Fin X.q ⊕ Fin X.q' ⊕ Unit) (e' : Fin X.q → X.H) (x' : X.H)
    (u : Fin X.q' → X.H) (r : ℝ) : X.ι → X.H × X.H := fun i =>
  Sum.elim (fun j => (e' j, (0 : X.H))) (Sum.elim (fun j => ((0 : X.H), r • u j)) fun _ => ((0 : X.H), x')) (b i)

def kernelSummand (X : Setup K N) (b : X.ι ≃ Fin X.q ⊕ Fin X.q' ⊕ Unit) (φ : Setup.Test (K := K) (N := N)) (a a' : FiniteAdelicGeneralLinear₂ K N)
    (e' : Fin X.q → X.H) (x x' : X.H) (u : Fin X.q' → X.H) (v' v : X.δ → ℂ) (r : ℝ) (l : GL (Fin N) K) : ℂ :=
  φ (a⁻¹ * iK K N l * a').val * cexp (-∑ σ : X.Φ, (X.u x (r • x') l σ * l.val.map σ.1).trace) *
    (Matrix.of fun i j : X.ι => X.du x (r • x') l (slots X b e' x' u r i) j.1 j.2.1 j.2.2).det *
    (v' ⬝ᵥ X.Q x (r • x') l *ᵥ v)

lemma kerI_summ_expansion (X : Setup K N) (b : X.ι ≃ Fin X.q ⊕ Fin X.q' ⊕ Unit) (φ : Setup.Test (K := K) (N := N))
    (a a' : FiniteAdelicGeneralLinear₂ K N) (e' : Fin X.q → X.H) (x x' : X.H) (u : Fin X.q' → X.H) (v' v : X.δ → ℂ) (r : ℝ) :
    rayIntegrand X b φ a a' e' x x' u v' v r = ∑' l, kernelSummand X b φ a a' e' x x' u v' v r l := rfl

lemma summable_summ (X : Setup K N) (hP : PullbackHasSum)
    {P : ∀ σ, Matrix (Fin N) (Fin N) ℂ → Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ} (hPol : X.IsPol P)
    {φ : Setup.Test (K := K) (N := N)} (hφ : X.IsTest φ) (b : X.ι ≃ Fin X.q ⊕ Fin X.q' ⊕ Unit) (a a' : FiniteAdelicGeneralLinear₂ K N)
    (e' : Fin X.q → X.H) {x x' : X.H} (hx : x ∈ X.cone) (hx' : x' ∈ X.cone) (u : Fin X.q' → X.H)
    (v' v : X.δ → ℂ) {r : ℝ} (hr : 0 < r) : Summable (kernelSummand X b φ a a' e' x x' u v' v r) :=
  ((((hP K N X).2 P φ a a' v' v hPol hφ).2 x hx (r • x') (ArtinGaloisProofs.ThetaIntegralHolomorphy.smul_cone X hr hx')).2
    (slots X b e' x' u r)).summable

lemma slots_update (X : Setup K N) (b : X.ι ≃ Fin X.q ⊕ Fin X.q' ⊕ Unit) (e' : Fin X.q → X.H) (x' : X.H)
    (u : Fin X.q' → X.H) (r : ℝ) (j : Fin X.q') (p : X.H) :
    slots X b e' x' (Function.update u j p) r =
      Function.update (slots X b e' x' u r) (b.symm (.inr (.inl j))) ((0 : X.H), r • p) := by
  funext i
  by_cases hi : i = b.symm (.inr (.inl j))
  · subst hi
    simp [slots]
  · rw [Function.update_of_ne hi]
    simp only [slots]
    rcases hb : b i with k | k | _
    · rfl
    · have hk : k ≠ j := fun h => hi (by rw [← h, ← hb, Equiv.symm_apply_apply])
      simp [Function.update_of_ne hk]
    · rfl

lemma matrix_of_du_update_eq_updateRow (X : Setup K N) (x y : X.H) (l : GL (Fin N) K) (W : X.ι → X.H × X.H) (i₀ : X.ι)
    (w : X.H × X.H) :
    (Matrix.of fun i j : X.ι => X.du x y l (Function.update W i₀ w i) j.1 j.2.1 j.2.2) =
      (Matrix.of fun i j : X.ι => X.du x y l (W i) j.1 j.2.1 j.2.2).updateRow i₀
        (fun j => X.du x y l w j.1 j.2.1 j.2.2) := by
  ext i k
  by_cases h : i = i₀
  · subst h; simp [Matrix.updateRow_apply]
  · simp [Matrix.updateRow_apply, h]

lemma du_zero_prod_add (X : Setup K N) (x y : X.H) (l : GL (Fin N) K) (p p' : X.H) :
    X.du x y l ((0 : X.H), p + p') = X.du x y l ((0 : X.H), p) + X.du x y l ((0 : X.H), p') := by
  funext σ
  simp only [Setup.du, Pi.add_apply, Pi.zero_apply, hmR_add, hmR_zero, Matrix.add_mul, Matrix.mul_zero,
    Matrix.zero_mul, sub_zero]

lemma du_zero_prod_smul (X : Setup K N) (x y : X.H) (l : GL (Fin N) K) (c : ℝ) (p : X.H) :
    X.du x y l ((0 : X.H), c • p) = c • X.du x y l ((0 : X.H), p) := by
  funext σ
  simp only [Setup.du, Pi.smul_apply, Pi.zero_apply, hmR_smul, hmR_zero, Matrix.smul_mul, Matrix.mul_zero,
    Matrix.zero_mul, sub_zero]

section ids
variable (X : Setup K N) (b : X.ι ≃ Fin X.q ⊕ Fin X.q' ⊕ Unit) (φ : Setup.Test (K := K) (N := N)) (a a' : FiniteAdelicGeneralLinear₂ K N)
  (e' : Fin X.q → X.H) (x x' : X.H) (v' : X.δ → ℂ) (r : ℝ) (l : GL (Fin N) K)

lemma summ_update_add (u : Fin X.q' → X.H) (j : Fin X.q') (p p' : X.H) (v : X.δ → ℂ) :
    kernelSummand X b φ a a' e' x x' (Function.update u j (p + p')) v' v r l =
      kernelSummand X b φ a a' e' x x' (Function.update u j p) v' v r l +
        kernelSummand X b φ a a' e' x x' (Function.update u j p') v' v r l := by
  have e : (fun k : X.ι => X.du x (r • x') l ((0 : X.H), r • (p + p')) k.1 k.2.1 k.2.2) =
      (fun k => X.du x (r • x') l ((0 : X.H), r • p) k.1 k.2.1 k.2.2) +
        (fun k => X.du x (r • x') l ((0 : X.H), r • p') k.1 k.2.1 k.2.2) := by
    funext k; rw [smul_add, du_zero_prod_add]; rfl
  simp only [kernelSummand, slots_update, matrix_of_du_update_eq_updateRow, e, Matrix.det_updateRow_add]
  ring

lemma summ_update_smul (u : Fin X.q' → X.H) (j : Fin X.q') (c : ℝ) (p : X.H) (v : X.δ → ℂ) :
    kernelSummand X b φ a a' e' x x' (Function.update u j (c • p)) v' v r l =
      c * kernelSummand X b φ a a' e' x x' (Function.update u j p) v' v r l := by
  have e : (fun k : X.ι => X.du x (r • x') l ((0 : X.H), r • (c • p)) k.1 k.2.1 k.2.2) =
      (c : ℂ) • (fun k => X.du x (r • x') l ((0 : X.H), r • p) k.1 k.2.1 k.2.2) := by
    funext k; rw [smul_comm, du_zero_prod_smul]; simp [Complex.real_smul]
  simp only [kernelSummand, slots_update, matrix_of_du_update_eq_updateRow, e, Matrix.det_updateRow_smul]
  ring

lemma summ_eq_zero_of_eq (u : Fin X.q' → X.H) (j k : Fin X.q') (hjk : j ≠ k) (huk : u j = u k) (v : X.δ → ℂ) :
    kernelSummand X b φ a a' e' x x' u v' v r l = 0 := by
  have hne : b.symm (.inr (.inl j)) ≠ b.symm (.inr (.inl k)) := by simpa using hjk
  have hd : (Matrix.of fun i j : X.ι => X.du x (r • x') l (slots X b e' x' u r i) j.1 j.2.1 j.2.2).det = 0 :=
    Matrix.det_zero_of_row_eq hne (by ext m; simp [slots, huk])
  simp only [kernelSummand, hd, mul_zero, zero_mul]

lemma summ_add_right (u : Fin X.q' → X.H) (v w : X.δ → ℂ) :
    kernelSummand X b φ a a' e' x x' u v' (v + w) r l =
      kernelSummand X b φ a a' e' x x' u v' v r l + kernelSummand X b φ a a' e' x x' u v' w r l := by
  simp only [kernelSummand, Matrix.mulVec_add, dotProduct_add]
  ring

lemma summ_smul_right (u : Fin X.q' → X.H) (c : ℂ) (v : X.δ → ℂ) :
    kernelSummand X b φ a a' e' x x' u v' (c • v) r l = c * kernelSummand X b φ a a' e' x x' u v' v r l := by
  simp only [kernelSummand, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
  ring

end ids

theorem rayLin : RayLin := by
  intro h1a h1b h2 hP K _ _ N X b φ z' hφ hz' x' hx' a'
  obtain ⟨P, hPol⟩ := (hP K N X).1
  have hs := fun a e' {x} (hx : x ∈ X.cone) u v' v {r} (hr : 0 < r) =>
    summable_summ X hP hPol hφ b a a' e' hx hx' u v' v hr
  refine ⟨fun u j p p' v => ?_, fun u j c p v => ?_, fun u j k hjk huk v => ?_, fun u v w => ?_, fun u c v => ?_⟩
  · refine rayForm_add X h1a h1b h2 hP hPol hφ b z' hz'.1 hx' a' _ _ _ v v v fun a e' x hx v' r hr => ?_
    rw [kerI_summ_expansion, kerI_summ_expansion, kerI_summ_expansion, ← Summable.tsum_add (hs a e' hx _ v' v hr) (hs a e' hx _ v' v hr)]
    exact tsum_congr fun l => summ_update_add X b φ a a' e' x x' v' r l u j p p' v
  · refine rayForm_smul X b z' x' a' _ _ v v (c : ℂ) fun a e' x v' r => ?_
    rw [kerI_summ_expansion, kerI_summ_expansion, ← tsum_mul_left]
    exact tsum_congr fun l => summ_update_smul X b φ a a' e' x x' v' r l u j c p v
  · rw [rayForm_eq]
    refine Finset.sum_eq_zero fun c' _ => ?_
    simp only [kerI_summ_expansion, summ_eq_zero_of_eq X b φ _ a' _ _ x' _ _ _ u j k hjk huk, tsum_zero, integral_zero]
  · refine rayForm_add X h1a h1b h2 hP hPol hφ b z' hz'.1 hx' a' u u u _ _ _ fun a e' x hx v' r hr => ?_
    rw [kerI_summ_expansion, kerI_summ_expansion, kerI_summ_expansion, ← Summable.tsum_add (hs a e' hx u v' v hr) (hs a e' hx u v' w hr)]
    exact tsum_congr fun l => summ_add_right X b φ a a' e' x x' v' r l u v w
  · refine rayForm_smul X b z' x' a' u u _ _ c fun a e' x v' r => ?_
    rw [kerI_summ_expansion, kerI_summ_expansion, ← tsum_mul_left]
    exact tsum_congr fun l => summ_smul_right X b φ a a' e' x x' v' r l u c v

end ArtinGalois.RayForm
