import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.WeightOneForms.ConjugateTower.Forms
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.WeightOneForms.ConjugateTower.Defs
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.WeightOneForms.ConjugateTower.Homomorphisms

namespace AbsoluteGrothendieck.CrossedProductTowers.OM
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (T : PreAtEveryPrime A) (f : ArithSemidirectProduct₂AtEveryPrime A)

theorem conjugatePretower_coordinate₃_atEveryPrime : ((conjugatePretower₃AtEveryPrime T f).x : T.KK) = T.x := by
  show algebraMap (RatFunc (Qb p)) T.KK (ratFuncCoeffAutomorphism _ RatFunc.X) = _
  rw [ratFuncCoeffAutomorphism_X]
  rfl

theorem isHom_comp_kernelConj_symm_atEveryPrime (V V' : Subgroup X.F) (hV : ∀ v', v' ∈ V' → (omKAtEveryPrime A f).symm v' ∈ V) (l : X.F → ℤ_[p])
    (hl : IsHom p V l) : IsHom p V' fun v' => l ((omKAtEveryPrime A f).symm v') :=
  ⟨hl.1.comp (continuous_kernelConj_symm_atEveryPrime A f).continuousOn hV, fun x hx y hy => by
    simp only [map_mul]; exact hl.2 _ (hV x hx) _ (hV y hy)⟩

theorem om_isHomComp_atEveryPrime (V V' : Subgroup X.F) (hV : ∀ v, v ∈ V → omKAtEveryPrime A f v ∈ V') (l : X.F → ℤ_[p])
    (hl : IsHom p V' l) : IsHom p V fun v => l (omKAtEveryPrime A f v) :=
  ⟨hl.1.comp (continuous_kernelConj₂_atEveryPrime A f).continuousOn hV, fun x hx y hy => by
    simp only [map_mul]; exact hl.2 _ (hV x hx) _ (hV y hy)⟩

theorem conjugatePretower_geometricAction_atEveryPrime (d : X.F) (z : T.KK) : (conjugatePretower₃AtEveryPrime T f).a d z = T.a ((omKAtEveryPrime A f).symm d) z := conjBarePretower_geometricAction_atEveryPrime T f d z

theorem conjugatePretower_form_of_form_atEveryPrime (hE : EmbeddingStatement p) (hN : EtaEmbeddingNaturality p) (V V' : Subgroup X.F) (w w' : X.F → ℂ_[p])
    (hr : ConjugateCharacterRelAtEveryPrime A f V V' w w') (g : T.KK) (hg : T.IsFormOfHomomorphism V w g) : (conjugatePretower₃AtEveryPrime T f).IsFormOfHomomorphism V' w' g := by
  obtain ⟨h, c, P, hP, hw, hD⟩ := hg
  have hV' : ∀ v', v' ∈ V' ↔ (omKAtEveryPrime A f).symm v' ∈ V := fun v' => by
    rw [← (hr _).1, MulEquiv.apply_symm_apply]
  refine ⟨h, fun i => chi p (omSAtEveryPrime f) * omSAtEveryPrime f • c i, fun v' => P ((omKAtEveryPrime A f).symm v'),
    fun i => isHom_comp_kernelConj_symm_atEveryPrime f V V' (fun v' hv' => (hV' v').1 hv') _ (hP i), fun v' hv' => ?_, ?_⟩
  · rw [form_chi_mul_smul, ← hw _ ((hV' v').1 hv'), ← (hr _).2, MulEquiv.apply_symm_apply]
  · exact logFormPullbackAt_single_transport (KK' := (conjugatePretower₃AtEveryPrime T f).KK) (iF' := (conjugatePretower₃AtEveryPrime T f).iF) (iK' := (conjugatePretower₃AtEveryPrime T f).iK) hE hN (omSAtEveryPrime f) (RingEquiv.refl T.KK)
      (fun s => by
        show _ = algebraMap (Qb p) T.KK ((omSAtEveryPrime f)⁻¹ (omSAtEveryPrime f s))
        rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]; rfl)
      T.x (conjugatePretower₃AtEveryPrime T f).x (conjugatePretower_coordinate₃_atEveryPrime T f).symm T.a (conjugatePretower₃AtEveryPrime T f).a (T.D ⊓ V) ((conjugatePretower₃AtEveryPrime T f).D ⊓ V') (omKAtEveryPrime A f).symm
      (fun d hd => ⟨(mem_conjBarePretower_geometric_iff_atEveryPrime T f d).1 hd.1, (hV' d).1 hd.2⟩) (fun d z => conjBarePretower_geometricAction_atEveryPrime T f d z) c _ (fun i => rfl) P _
      (fun d => rfl) g g rfl hD

theorem form_of_conjugatePretower_form_atEveryPrime (hE : EmbeddingStatement p) (hN : EtaEmbeddingNaturality p) (V V' : Subgroup X.F) (w w' : X.F → ℂ_[p])
    (hr : ConjugateCharacterRelAtEveryPrime A f V V' w w') (g : T.KK) (hg : (conjugatePretower₃AtEveryPrime T f).IsFormOfHomomorphism V' w' g) : T.IsFormOfHomomorphism V w g := by
  obtain ⟨h, c, P, hP, hw, hD⟩ := hg
  refine ⟨h, fun i => chi p (omSAtEveryPrime f)⁻¹ * (omSAtEveryPrime f)⁻¹ • c i, fun v => P (omKAtEveryPrime A f v),
    fun i => om_isHomComp_atEveryPrime f V V' (fun v hv => (hr v).1.2 hv) _ (hP i), fun v hv => ?_, ?_⟩
  · rw [form_chi_mul_smul, ← hw _ ((hr v).1.2 hv), (hr v).2, chi_inv_mul_inv_smul_chi_mul_smul]
  · exact logFormPullbackAt_single_transport (KK := (conjugatePretower₃AtEveryPrime T f).KK) (KK' := T.KK) (iF := (conjugatePretower₃AtEveryPrime T f).iF) (iK := (conjugatePretower₃AtEveryPrime T f).iK) hE hN (omSAtEveryPrime f)⁻¹ (RingEquiv.refl T.KK)
      (fun s => rfl) (conjugatePretower₃AtEveryPrime T f).x T.x (conjugatePretower_coordinate₃_atEveryPrime T f) (conjugatePretower₃AtEveryPrime T f).a T.a ((conjugatePretower₃AtEveryPrime T f).D ⊓ V') (T.D ⊓ V) (omKAtEveryPrime A f)
      (fun d hd => ⟨(mem_conjBarePretower_geometric_iff_atEveryPrime T f _).2 (by rw [MulEquiv.symm_apply_apply]; exact hd.1), (hr d).1.2 hd.2⟩)
      (fun d z => ((conjugatePretower_geometricAction_atEveryPrime T f (omKAtEveryPrime A f d) z).trans
        (congrArg (fun y => T.a y z) (MulEquiv.symm_apply_apply (omKAtEveryPrime A f) d))).symm)
      c _ (fun i => rfl) P _ (fun d => rfl) g g rfl hD

end

end AbsoluteGrothendieck.CrossedProductTowers.OM
