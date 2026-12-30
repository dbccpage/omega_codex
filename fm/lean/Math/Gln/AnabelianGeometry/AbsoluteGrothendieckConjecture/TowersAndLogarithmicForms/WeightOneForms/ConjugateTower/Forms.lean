import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.WeightOneForms.ConjugateTower.LinearForms

namespace AbsoluteGrothendieck.CrossedProductTowers.OM
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {A : Arith X} (T : Pre A) (f : ArithSemidirectProduct₂ A)

theorem conjugatePretower_coordinate₃ : ((conjugatePretower₃ T f).x : T.KK) = T.x := by
  show algebraMap (RatFunc (Qb p)) T.KK (ratFuncCoeffAutomorphism _ RatFunc.X) = _
  rw [ratFuncCoeffAutomorphism_X]
  rfl

theorem isHom_comp_kernelConj_symm (V V' : Subgroup X.F) (hV : ∀ v', v' ∈ V' → (omK A f).symm v' ∈ V) (l : X.F → ℤ_[p])
    (hl : IsHom p V l) : IsHom p V' fun v' => l ((omK A f).symm v') :=
  ⟨hl.1.comp (continuous_kernelConj_symm A f).continuousOn hV, fun x hx y hy => by
    simp only [map_mul]; exact hl.2 _ (hV x hx) _ (hV y hy)⟩

theorem om_isHomComp (V V' : Subgroup X.F) (hV : ∀ v, v ∈ V → omK A f v ∈ V') (l : X.F → ℤ_[p])
    (hl : IsHom p V' l) : IsHom p V fun v => l (omK A f v) :=
  ⟨hl.1.comp (continuous_kernelConj₂ A f).continuousOn hV, fun x hx y hy => by
    simp only [map_mul]; exact hl.2 _ (hV x hx) _ (hV y hy)⟩

theorem absGalois_smul_vec_one (σ : padicAbsGaloisGroup p) : (fun i => σ • (![1] : Fin 1 → ℂ_[p]) i) = ![1] := by
  funext i
  fin_cases i
  show galoisExtendCompletion σ 1 = 1
  exact map_one _

theorem conjugatePretower_geometricAction (d : X.F) (z : T.KK) : (conjugatePretower₃ T f).a d z = T.a ((omK A f).symm d) z := conjBarePretower_geometricAction T f d z

theorem logFormPullbackAt_single_transport (hE : EmbeddingStatement p) (hN : EtaEmbeddingNaturality p) {KK KK' Γ Γ' : Type} [iF : Field KK] [iK : Algebra (Qb p) KK]
    [iF' : Field KK'] [iK' : Algebra (Qb p) KK'] (σ : padicAbsGaloisGroup p) (φ : KK ≃+* KK')
    (hφ : ∀ s, φ (algebraMap (Qb p) KK s) = algebraMap (Qb p) KK' (σ s)) (x : KK) (x' : KK') (hx : φ x = x')
    (act : Γ → KK → KK) (act' : Γ' → KK' → KK') (Q : Set Γ) (Q' : Set Γ') (t : Γ' → Γ)
    (hQ : ∀ d, d ∈ Q' → t d ∈ Q) (hact : ∀ d z, act' d (φ z) = φ (act (t d) z)) {h : ℕ}
    (c c' : Fin h → ℂ_[p]) (hc : ∀ i, c' i = chi p σ * σ • c i) (P : Γ → Fin h → ℤ_[p]) (P' : Γ' → Fin h → ℤ_[p])
    (hP : ∀ d, P' d = P (t d)) (g : KK) (g' : KK') (hg : φ g = g')
    (hD : LogFormPullbackAt p x act Q c P ![1] ![g]) : LogFormPullbackAt p x' act' Q' c' P' ![1] ![g'] := by
  have H := logFormPullbackAt_semilinear_transport hE hN σ φ hφ x act act' Q Q' t hQ hact c P ![1] ![g] hD
  rw [absGalois_smul_vec_one] at H
  have e1 : c' = fun i => chi p σ * σ • c i := funext hc
  have e2 : P' = fun d => P (t d) := funext hP
  have e3 : (![g'] : Fin 1 → KK') = fun i => φ (![g] i) := by funext i; fin_cases i; exact hg.symm
  subst hx e1 e2
  rw [e3]
  exact H

theorem conjugatePretower_form_of_form (hE : EmbeddingStatement p) (hN : EtaEmbeddingNaturality p) (V V' : Subgroup X.F) (w w' : X.F → ℂ_[p])
    (hr : ConjugateCharacterRel A f V V' w w') (g : T.KK) (hg : T.IsFormOfHomomorphism V w g) : (conjugatePretower₃ T f).IsFormOfHomomorphism V' w' g := by
  obtain ⟨h, c, P, hP, hw, hD⟩ := hg
  have hV' : ∀ v', v' ∈ V' ↔ (omK A f).symm v' ∈ V := fun v' => by
    rw [← (hr _).1, MulEquiv.apply_symm_apply]
  refine ⟨h, fun i => chi p (omS f) * omS f • c i, fun v' => P ((omK A f).symm v'),
    fun i => isHom_comp_kernelConj_symm f V V' (fun v' hv' => (hV' v').1 hv') _ (hP i), fun v' hv' => ?_, ?_⟩
  · rw [form_chi_mul_smul, ← hw _ ((hV' v').1 hv'), ← (hr _).2, MulEquiv.apply_symm_apply]
  · exact logFormPullbackAt_single_transport (KK' := (conjugatePretower₃ T f).KK) (iF' := (conjugatePretower₃ T f).iF) (iK' := (conjugatePretower₃ T f).iK) hE hN (omS f) (RingEquiv.refl T.KK)
      (fun s => by
        show _ = algebraMap (Qb p) T.KK ((omS f)⁻¹ (omS f s))
        rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]; rfl)
      T.x (conjugatePretower₃ T f).x (conjugatePretower_coordinate₃ T f).symm T.a (conjugatePretower₃ T f).a (T.D ⊓ V) ((conjugatePretower₃ T f).D ⊓ V') (omK A f).symm
      (fun d hd => ⟨(mem_conjBarePretower_geometric_iff T f d).1 hd.1, (hV' d).1 hd.2⟩) (fun d z => conjBarePretower_geometricAction T f d z) c _ (fun i => rfl) P _
      (fun d => rfl) g g rfl hD

theorem form_of_conjugatePretower_form (hE : EmbeddingStatement p) (hN : EtaEmbeddingNaturality p) (V V' : Subgroup X.F) (w w' : X.F → ℂ_[p])
    (hr : ConjugateCharacterRel A f V V' w w') (g : T.KK) (hg : (conjugatePretower₃ T f).IsFormOfHomomorphism V' w' g) : T.IsFormOfHomomorphism V w g := by
  obtain ⟨h, c, P, hP, hw, hD⟩ := hg
  refine ⟨h, fun i => chi p (omS f)⁻¹ * (omS f)⁻¹ • c i, fun v => P (omK A f v),
    fun i => om_isHomComp f V V' (fun v hv => (hr v).1.2 hv) _ (hP i), fun v hv => ?_, ?_⟩
  · rw [form_chi_mul_smul, ← hw _ ((hr v).1.2 hv), (hr v).2, chi_inv_mul_inv_smul_chi_mul_smul]
  · exact logFormPullbackAt_single_transport (KK := (conjugatePretower₃ T f).KK) (KK' := T.KK) (iF := (conjugatePretower₃ T f).iF) (iK := (conjugatePretower₃ T f).iK) hE hN (omS f)⁻¹ (RingEquiv.refl T.KK)
      (fun s => rfl) (conjugatePretower₃ T f).x T.x (conjugatePretower_coordinate₃ T f) (conjugatePretower₃ T f).a T.a ((conjugatePretower₃ T f).D ⊓ V') (T.D ⊓ V) (omK A f)
      (fun d hd => ⟨(mem_conjBarePretower_geometric_iff T f _).2 (by rw [MulEquiv.symm_apply_apply]; exact hd.1), (hr d).1.2 hd.2⟩)
      (fun d z => ((conjugatePretower_geometricAction T f (omK A f d) z).trans
        (congrArg (fun y => T.a y z) (MulEquiv.symm_apply_apply (omK A f) d))).symm)
      c _ (fun i => rfl) P _ (fun d => rfl) g g rfl hD

end
end AbsoluteGrothendieck.CrossedProductTowers.OM
