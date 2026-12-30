import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.HeckeOperators
import Gln.ArtinConjecture.GaloisFields.Families.SemilinearTransport.WeylData
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField ArtinGalois.Fam
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CoefficientTransportOperators
open DworkFamily.St (Ql)
variable {B : Base}

def cc (B : Base) : Ql B.p →+* Ql B.p :=
  (B.iC.symm : ℂ →+* Ql B.p).comp ((starRingEnd ℂ).comp (B.iC : Ql B.p →+* ℂ))

lemma cc_cc (x : Ql B.p) : cc B (cc B x) = x := by simp [cc]

lemma cc_pos : Pos (cc B) := by
  intro ι _ x h i
  have h' := congrArg (fun z => (B.iC z).re) h
  simp [cc, Complex.mul_re] at h'
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))).1 h' i (Finset.mem_univ i)
  have h1 : B.iC (x i) = 0 :=
    Complex.normSq_eq_zero.1 (by rw [Complex.normSq_apply]; exact h0)
  simpa using h1

variable {D : Datum B} (W : LowestWeightDataChoice D (basic D)) (W0 : BasicWeightData D)

lemma exists_galoisEquivariant_inverse_on_VS : ∃ (F : AmbientWeightTensorSpace W →ₗ[Ql B.p] AmbientWeightTensorSpace (WFb W0)) (G : AmbientWeightTensorSpace (WFb W0) →ₗ[Ql B.p] AmbientWeightTensorSpace W),
    (∀ x ∈ WeylModuleTensorSpan W, F x ∈ WeylModuleTensorSpan (WFb W0) ∧ G (F x) = x ∧ ∀ γ, F (weylModuleRationalRepresentation D W γ x) = weylModuleRationalRepresentation D (WFb W0) γ (F x)) ∧
    ∀ y ∈ WeylModuleTensorSpan (WFb W0), G y ∈ WeylModuleTensorSpan W ∧ F (G y) = y := by
  choose F G h1 h2 using fun τ : D.F →+* Ql B.p => weyl_iso (cc B) (W τ) (WFb W0 τ) cc_cc cc_pos
  refine ⟨PiTensorProduct.map fun i : Fac D => F i.tau, PiTensorProduct.map fun i : Fac D => G i.tau, fun x hx => ?_,
    fun y hy => ?_⟩
  · refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨f, hf, rfl⟩
      refine ⟨?_, ?_, fun γ => ?_⟩
      · rw [PiTensorProduct.map_tprod]
        exact Submodule.subset_span ⟨_, fun i => (h1 i.tau _ (hf i)).1, rfl⟩
      · rw [PiTensorProduct.map_tprod, PiTensorProduct.map_tprod]
        exact congrArg _ (funext fun i => (h1 i.tau _ (hf i)).2.1)
      · simp only [weylModuleRationalRepresentation, WeylModulePadicRepresentation, MonoidHom.comp_apply, PiTensorProduct.mapMonoidHom_apply, PiTensorProduct.map_tprod]
        exact congrArg _ (funext fun i => (h1 i.tau _ (hf i)).2.2 _)
    · exact ⟨by simp, by simp, fun γ => by simp⟩
    · intro a b _ _ ha hb
      refine ⟨?_, ?_, fun γ => ?_⟩
      · rw [map_add]; exact add_mem ha.1 hb.1
      · rw [map_add, map_add, ha.2.1, hb.2.1]
      · simp only [map_add, ha.2.2 γ, hb.2.2 γ]
    · intro r a _ ha
      refine ⟨?_, ?_, fun γ => ?_⟩
      · rw [map_smul]; exact Submodule.smul_mem _ r ha.1
      · rw [map_smul, map_smul, ha.2.1]
      · simp only [map_smul, ha.2.2 γ]
  · refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨f, hf, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [PiTensorProduct.map_tprod]
        exact Submodule.subset_span ⟨_, fun i => (h2 i.tau _ (hf i)).1, rfl⟩
      · rw [PiTensorProduct.map_tprod, PiTensorProduct.map_tprod]
        exact congrArg _ (funext fun i => (h2 i.tau _ (hf i)).2.1)
    · exact ⟨by simp, by simp⟩
    · intro a b _ _ ha hb
      exact ⟨by rw [map_add]; exact add_mem ha.1 hb.1, by rw [map_add, map_add, ha.2, hb.2]⟩
    · intro r a _ ha
      exact ⟨by rw [map_smul]; exact Submodule.smul_mem _ r ha.1, by rw [map_smul, map_smul, ha.2]⟩

theorem mod_iso {Mp : Type} [AddCommGroup Mp] [Module (Ql B.p) Mp]
    (σp : Representation (Ql B.p) (GL (Fin D.N) D.K) Mp) (k : Mp ≃ₗ[Ql B.p] WeylModuleTensorSpan (WFb W0)) (hk : IsPadicCoefficientModule W0 σp k)
    {M : Type} [AddCommGroup M] [Module ℂ M] (σ : Representation ℂ (GL (Fin D.N) D.K) M)
    (hσ : ArtinGalois.CuspidalCohomologyInputs.SigOfV D (basic D) σ) :
    ∃ s : Mp ≃+ M, (∀ (a : Ql B.p) x, s (a • x) = B.iC a • s x) ∧ ∀ γ x, s (σp γ x) = σ γ (s x) := by
  obtain ⟨W, e, he1, he2⟩ := hσ
  obtain ⟨F, G, hF, hG⟩ := exists_galoisEquivariant_inverse_on_VS W W0
  let t : M ≃+ Mp :=
    { toFun := fun m => k.symm ⟨F (e m), (hF _ (e m).2).1⟩
      invFun := fun x => e.symm ⟨G (k x), (hG _ (k x).2).1⟩
      left_inv := fun m => by
        apply e.injective
        apply Subtype.ext
        simp [(hF _ (e m).2).2.1]
      right_inv := fun x => by
        apply k.injective
        apply Subtype.ext
        simp [(hG _ (k x).2).2]
      map_add' := fun m m' => by
        apply k.injective
        apply Subtype.ext
        simp }
  have kt : ∀ m, ((k (t m) : WeylModuleTensorSpan (WFb W0)) : AmbientWeightTensorSpace (WFb W0)) = F (e m) := fun m =>
    congrArg Subtype.val (k.apply_symm_apply _)
  refine ⟨t.symm, fun a x => ?_, fun γ x => ?_⟩
  · apply t.injective
    rw [t.apply_symm_apply]
    apply k.injective
    apply Subtype.ext
    rw [kt, he1, RingEquiv.symm_apply_apply, F.map_smul, ← kt, t.apply_symm_apply, k.map_smul]
    rfl
  · apply t.injective
    rw [t.apply_symm_apply]
    apply k.injective
    apply Subtype.ext
    rw [kt, he2, (hF _ (e _).2).2.2, ← kt, t.apply_symm_apply]
    exact hk γ x

end ArtinGaloisProofs.CoefficientTransportOperators
end
