import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.RayFormClosed.DifferentialSmooth
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K
open scoped Classical ContDiff ComplexOrder Topology
noncomputable section
namespace ArtinGaloisProofs.RayFormClosedness
open ArtinGalois.Z ArtinGalois.RayForm

variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

def slotOf (k : Fin (X.q + X.q')) : Fin X.q ⊕ Fin X.q' ⊕ Unit :=
  if h : k.val < X.q then .inl ⟨k.val, h⟩ else .inr (.inl ⟨k.val - X.q, by have := k.isLt; omega⟩)

lemma slotOf_ne (k : Fin (X.q + X.q')) : slotOf X k ≠ .inr (.inr ()) := by
  unfold slotOf; split_ifs <;> simp

lemma slotOf_inj : Function.Injective (slotOf X) := by
  intro k1 k2 h
  unfold slotOf at h
  apply Fin.ext
  split_ifs at h with h1 h2 h2 <;> simp at h <;> omega

variable (b : X.ι ≃ Fin X.q ⊕ Fin X.q' ⊕ Unit)

lemma slot_ne (k : Fin (X.q + X.q')) : b.symm (slotOf X k) ≠ radialIndex X b := by
  intro h
  exact slotOf_ne X k (b.symm.injective h)

def eb : Fin (X.q + X.q') ≃ {j : X.ι // j ≠ radialIndex X b} :=
  Equiv.ofBijective (fun k => ⟨b.symm (slotOf X k), slot_ne X b k⟩) ⟨fun k1 k2 h =>
    slotOf_inj X (b.symm.injective (congrArg Subtype.val h)), fun ⟨j, hj⟩ => by
      rcases hb : b j with i | i | u
      · refine ⟨⟨i.val, by omega⟩, Subtype.ext ?_⟩
        simp only [slotOf, i.isLt, dif_pos]
        rw [← hb, Equiv.symm_apply_apply]
      · refine ⟨⟨X.q + i.val, by omega⟩, Subtype.ext ?_⟩
        simp only [slotOf, show ¬ (X.q + i.val < X.q) by omega, dif_neg, not_false_eq_true, Nat.add_sub_cancel_left]
        rw [← hb, Equiv.symm_apply_apply]
      · exact absurd (by rw [radialIndex, ← hb, Equiv.symm_apply_apply]) hj⟩

lemma coe_slotEquiv (k : Fin (X.q + X.q')) : (eb X b k : X.ι) = b.symm (slotOf X k) := rfl

section om
variable (h1a : T1a) (h1b : ThetaDecayAtZero) (hP : PullbackHasSum)
  {P : ∀ σ, Matrix (Fin N) (Fin N) ℂ → Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ} (hPol : X.IsPol P)
  {φ : Setup.Test (K := K) (N := N)} (hφ : X.IsTest φ)

def PulledBackRayForm (a a' : FiniteAdelicGeneralLinear₂ K N) (v' v : X.δ → ℂ) (p : X.H × X.H) : (X.H × X.H) [⋀^Fin (X.q + X.q')]→L[ℝ] ℂ :=
  (@rho X.ι _ _ _ (radialIndex X b) (eb X b) h1a h1b ⟨radialIndex X b⟩ _ ((hP K N X).2 P φ a a' v' v hPol hφ).1
    (formOnPairs X p)).compContinuousLinearMap (fderiv ℝ (formOnPairs X) p)

include hP hPol hφ in
lemma formOnPairs_mem_domain (a a' : FiniteAdelicGeneralLinear₂ K N) (v' v : X.δ → ℂ) {p : X.H × X.H} (hp : p ∈ O2 X) : formOnPairs X p ∈ Dom X.ι :=
  (((hP K N X).2 P φ a a' v' v hPol hφ).2 p.1 hp.1 p.2 hp.2).1

lemma pulledBackRayForm_apply (a a' : FiniteAdelicGeneralLinear₂ K N) (v' v : X.δ → ℂ) {p : X.H × X.H} (hp : p ∈ O2 X)
    (W : Fin (X.q + X.q') → X.H × X.H) :
    PulledBackRayForm X b h1a h1b hP hPol hφ a a' v' v p W =
      ray (radialIndex X b) (X.frac P φ a a' v' v) (formOnPairs X p) (Aof (radialIndex X b) (eb X b) (fun k => X.formDerivative p.1 p.2 (W k))) := by
  unfold PulledBackRayForm
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, (hasFDerivAt_formOnPairs X hp.1).fderiv,
    @rho_apply X.ι _ _ _ (radialIndex X b) (eb X b) h1a h1b ⟨radialIndex X b⟩ _ _ _ (formOnPairs_mem_domain X hP hPol hφ a a' v' v hp)]
  rfl

lemma extDeriv_pulledBackRayForm (h2 : T2) (a a' : FiniteAdelicGeneralLinear₂ K N) (v' v : X.δ → ℂ) {p : X.H × X.H} (hp : p ∈ O2 X) :
    extDeriv (PulledBackRayForm X b h1a h1b hP hPol hφ a a' v' v) p = 0 := by
  have hD := formOnPairs_mem_domain X hP hPol hφ a a' v' v hp
  have hcd : ContDiffAt ℝ ∞ (formOnPairs X) p := (contDiffOn_formOnPairs X).contDiffAt ((isOpen_pairDomain X).mem_nhds hp)
  unfold PulledBackRayForm
  rw [extDeriv_pullback (@rho_diff X.ι _ _ _ (radialIndex X b) (eb X b) h1a h1b ⟨radialIndex X b⟩ _ _ h2 _ hD) hcd (by simp),
    @rho_closed X.ι _ _ _ (radialIndex X b) (eb X b) h1a h1b ⟨radialIndex X b⟩ _ _ h2 _ hD]
  ext; simp

lemma contDiffOn_pulledBackRayForm (hH : ArtinGalois.QuotientStokesForms.HolomorphicImpliesSmooth) (h2 : T2) (a a' : FiniteAdelicGeneralLinear₂ K N) (v' v : X.δ → ℂ) :
    ContDiffOn ℝ ∞ (PulledBackRayForm X b h1a h1b hP hPol hφ a a' v' v) (O2 X) := by
  refine contDiffOn_of_forall_eval _ fun W => ?_
  have hg := ((hP K N X).2 P φ a a' v' v hPol hφ).1
  have hOm : IsOpen (Dom X.ι ×ˢ (Set.univ : Set (X.ι → X.ι → X.ι → ℂ))) := ArtinGaloisProofs.ThetaSmoothness.dom_open.prod isOpen_univ
  haveI : Nonempty X.ι := ⟨radialIndex X b⟩
  have hRC : ContDiffOn ℝ ∞ (fun z : EEi X => ray (radialIndex X b) (X.frac P φ a a' v' v) z.1 z.2)
      (Dom X.ι ×ˢ Set.univ) :=
    (hH (EEi X) _ _ hOm ((h2 h1a h1b) X.ι _ hg (radialIndex X b)).1).restrict_scalars ℝ
  have hin : ContDiffOn ℝ ∞ (fun p : X.H × X.H =>
      ((formOnPairs X p, Aof (radialIndex X b) (eb X b) (fun k => X.formDerivative p.1 p.2 (W k))) : EEi X)) (O2 X) := by
    refine (contDiffOn_formOnPairs X).prodMk (contDiffOn_pi.2 fun j => ?_)
    by_cases h : j = radialIndex X b
    · simp only [Aof, h, dif_pos]; exact contDiffOn_const
    · simp only [Aof, h, dif_neg, not_false_eq_true]
      exact contDiffOn_pi.2 fun i => contDiffOn_pi.2 fun l => contDiffOn_dform X _ i l
  refine (hRC.comp hin fun p hp => ⟨formOnPairs_mem_domain X hP hPol hφ a a' v' v hp, Set.mem_univ _⟩).congr fun p hp => ?_
  rw [pulledBackRayForm_apply X b h1a h1b hP hPol hφ a a' v' v hp]
  rfl

end om
end ArtinGaloisProofs.RayFormClosedness
