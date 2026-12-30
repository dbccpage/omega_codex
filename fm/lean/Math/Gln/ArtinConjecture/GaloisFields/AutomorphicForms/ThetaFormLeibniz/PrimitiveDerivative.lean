import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaFormLeibniz.PrimitiveDecay
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K ArtinGalois.Z ArtinGalois.QuotientStokesForms
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.OmegaLeibnizReindex
open ArtinGalois.ThetaKernelLeibniz

variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)
  (φ : Setup.Test (K := K) (N := N)) (η : X.ValuedDifferentialForm X.q) (a : FiniteAdelicGeneralLinear₂ K N) (x : X.H)
  (Ω : FiniteAdelicGeneralLinear₂ K N → X.H × X.H → (X.H × X.H) [⋀^Fin (Fintype.card X.ι + X.q)]→L[ℝ] (X.δ → ℂ))
  (hΩw : ∀ a', ∀ p ∈ X.cone ×ˢ X.cone, ∀ W, ((cN X : ℕ) : ℂ) • omW X φ η a a' p W =
      Ω a' p (fun k => W ((eι X).symm (finSumFinEquiv.symm k))))

def V1 : Fin (Fintype.card X.ι) → X.H × X.H := fun j => ((0 : X.H), X.e ((Fintype.equivFin X.ι).symm j))

include hΩw in
lemma fderiv_omI_eq_inv_cN_smul (hx : x ∈ X.cone) (v : Fin (X.q + 1) → X.H) (z : X.Z) (hz : z.1 ∈ X.cone)
    (hd : DifferentiableAt ℝ (Ω z.2.out) (x, z.1)) (i : Fin (X.q + 1)) :
    fderiv ℝ (fun y => omI X φ η y a (i.removeNth v) z) x (v i) =
      ((cN X : ℕ) : ℂ)⁻¹ • fderiv ℝ (Ω z.2.out) (x, z.1) (V2 X v i) (Fin.append (V1 X) (i.removeNth (V2 X v))) := by
  have hU : (fun k => (Sum.elim (fun j => ((0 : X.H), X.e j)) (fun j => ((i.removeNth v) j, (0 : X.H))))
      ((eι X).symm (finSumFinEquiv.symm k))) = Fin.append (V1 X) (i.removeNth (V2 X v)) := by
    funext k
    refine Fin.addCases (fun j => ?_) (fun j => ?_) k
    · simp [eι, V1]
    · simp [eι, V2, Fin.removeNth]
  have heq : (fun y => omI X φ η y a (i.removeNth v) z) =ᶠ[nhds x]
      fun y => ((cN X : ℕ) : ℂ)⁻¹ • Ω z.2.out (y, z.1) (Fin.append (V1 X) (i.removeNth (V2 X v))) := by
    filter_upwards [(ArtinGaloisProofs.StabilizerFiniteness.cone_open X).mem_nhds hx] with y hy
    rw [omI_eq, ← hU, ← hΩw z.2.out (y, z.1) ⟨hy, hz⟩, smul_smul, inv_mul_cancel₀ (cN_cast_ne_zero X), one_smul]
  rw [heq.fderiv_eq, fderiv_fun_const_smul (diff_left (Ω z.2.out) x z.1 hd _), ContinuousLinearMap.smul_apply,
    fderiv_left (Ω z.2.out) x z.1 hd]
  rfl

include hΩw in
lemma β_ident (hΩs : ∀ a', ContDiffOn ℝ ∞ (Ω a') (X.cone ×ˢ X.cone))
    (hΩcl : ∀ a', ∀ p ∈ X.cone ×ˢ X.cone, extDeriv (Ω a') p = 0) (hx : x ∈ X.cone) {n : ℕ}
    (hn : Fintype.card X.ι = n + 1) (h : Fintype.card X.ι + X.q = n + (X.q + 1)) (v : Fin (X.q + 1) → X.H)
    (k : X.δ) (z : X.Z) (hz : z.1 ∈ X.cone) :
    (∑ i : Fin (X.q + 1), (-1 : ℤ) ^ i.val • fderiv ℝ (fun y => omI X φ η y a (i.removeNth v) z) x (v i)) k =
      extDeriv (fun y => βL X h v k (Ω z.2.out (x, y))) z.1
        fun i => X.e (((finCongr hn.symm).trans (Fintype.equivFin X.ι).symm) i) := by
  obtain ⟨hd, hfd⟩ := β_hasFDeriv X x Ω hΩs hx h v k z.2.out hz
  have hdβ : DifferentiableAt ℝ (fun y => βL X h v k (Ω z.2.out (x, y))) z.1 :=
    diff_right_form (Ω z.2.out) (βL X h v k) x z.1 hd
  simp only [fderiv_omI_eq_inv_cN_smul X φ η a x Ω hΩw hx v z hz hd]
  rw [extDeriv_apply hdβ]
  have hap : ∀ (u : Fin n → X.H) (m : X.H), fderiv ℝ (fun y => βL X h v k (Ω z.2.out (x, y)) u) z.1 m =
      βL X h v k (fderiv ℝ (Ω z.2.out) (x, z.1) (0, m)) u := fun u m => by
    rw [fderiv_continuousAlternatingMap_apply_const_apply hdβ, hfd]
  simp only [hap]
  simp only [βL_apply]
  have hsum : ∑ i : Fin (X.q + 1), (-1 : ℤ) ^ (i : ℕ) • (((cN X : ℕ) : ℂ)⁻¹ •
      fderiv ℝ (Ω z.2.out) (x, z.1) (V2 X v i) (Fin.append (V1 X) (i.removeNth (V2 X v)))) =
      ((cN X : ℕ) : ℂ)⁻¹ • ∑ i : Fin (X.q + 1), (-1 : ℤ) ^ (i : ℕ) •
        fderiv ℝ (Ω z.2.out) (x, z.1) (V2 X v i) (Fin.append (V1 X) (i.removeNth (V2 X v))) := by
    rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _
  rw [hsum, core' hn h (Ω z.2.out) (x, z.1) hd (hΩcl z.2.out (x, z.1) ⟨hx, hz⟩) (V1 X) (V2 X v)]
  rw [Finset.smul_sum, ← Finset.sum_neg_distrib, Finset.smul_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [fill_apply, Pi.smul_apply, Pi.neg_apply]
  have hG : fderiv ℝ (Ω z.2.out) (x, z.1) (0, X.e (((finCongr hn.symm).trans (Fintype.equivFin X.ι).symm) j))
      (PrimitiveArgumentVectors X h v (j.removeNth fun i => X.e (((finCongr hn.symm).trans (Fintype.equivFin X.ι).symm) i))) =
      fderiv ℝ (Ω z.2.out) (x, z.1) (V1 X (Fin.cast hn.symm j))
        (fun k' => Fin.append (j.removeNth fun t => V1 X (Fin.cast hn.symm t)) (V2 X v) (Fin.cast h k')) := rfl
  rw [hG]
  generalize (fderiv ℝ (Ω z.2.out) (x, z.1) (V1 X (Fin.cast hn.symm j))
    (fun k' => Fin.append (j.removeNth fun t => V1 X (Fin.cast hn.symm t)) (V2 X v) (Fin.cast h k'))) k = t
  simp only [cst, zsmul_eq_mul, Complex.real_smul, smul_eq_mul]
  push_cast
  have hc : ((cN X : ℕ) : ℂ) ≠ 0 := cN_cast_ne_zero X
  field_simp

end ArtinGaloisProofs.OmegaLeibnizReindex
