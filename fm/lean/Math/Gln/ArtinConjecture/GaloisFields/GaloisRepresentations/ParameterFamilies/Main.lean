import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.BrauerOrthogonality
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ParameterFamilies.ClassAtEmbedding
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ParameterFamilyRepresentations
open ArtinGalois.Par (HasRealParameter₂ HasComplexParameter₂ RealParameter₄ ComplexParameter₅ Fam IsSameParameterFamily InfEq IsLocallyIsomorphicFamily)
open ArchimedeanWeilGroup (Cls trR trC)
variable {F : Type} [Field F] [NumberField F]

theorem part1 (φ : Fam F) : ∃ ψ, IsSameParameterFamily φ ψ :=
  ⟨⟨φ.fin, fun τ => (model φ τ).choose⟩,
    (famX_iff_iso_and_class φ _).2 ⟨fun v => iso_refl _, fun τ => (model φ τ).choose_spec⟩⟩

theorem part2 (n : ℕ) (ψ : AutomorphicRepresentation.Fam F n) (hu : ∀ᶠ v in cofinite, (ψ.fin v).Unr)
    (hW : ∀ τ, ∃ b l u, ArchimedeanLanglandsParameter.IsOrderedWeightBasis (n := n) (ψ.inf τ) b l u)
    (hc : ∀ τ P, HasComplexParameter₂ (ψ.inf τ) P → HasComplexParameter₂ (ψ.inf ((starRingEnd ℂ).comp τ)) (P.map fun c => (-c.1, c.2)))
    (hR : ∀ τ, ComplexEmbedding.IsReal τ → ∃ P, HasRealParameter₂ (ψ.inf τ) P) :
    ∃ (φ : Fam F) (h : n = φ.n), IsSameParameterFamily φ (h ▸ ψ) := by
  have hC : ∀ τ, ∃ P, HasComplexParameter₂ (ψ.inf τ) P := fun τ =>
    let ⟨b, l, u, h⟩ := hW τ; ⟨_, b, l, u, h, rfl⟩
  have hR' : ∀ w : InfinitePlace F, w.IsReal → ∃ P, HasRealParameter₂ (ψ.inf w.embedding) P := fun w hw =>
    hR _ (InfinitePlace.isReal_iff.1 hw)
  refine ⟨⟨n, ψ.fin, fun w hw => (hR' w hw).choose, fun w _ => (hC w.embedding).choose, fun w hw => ?_, fun w hw => ?_, hu⟩,
    rfl, fun v => iso_refl _, fun τ hw => ?_, fun τ hw => ?_⟩
  · have h := class_of_isRealParameter (hR' w hw).choose_spec
    have e := ((ArchimedeanWeilGroup.wAll.w4a F _ _ _ _ h).2.1).symm.trans (ArchimedeanWeilGroup.w5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _)
    simp only [Module.finrank_pi, Fintype.card_fin, Nat.cast_inj] at e
    exact e.symm
  · obtain ⟨b, l, u, -, e⟩ := (hC w.embedding).choose_spec
    rw [e, sum_single]
    simp
  · have key : ∀ σ : F →+* ℂ, τ = σ → ∀ P, HasRealParameter₂ (ψ.inf σ) P → HasRealParameter₂ (ψ.inf τ) P := by rintro σ rfl P h; exact h
    exact key _ (InfinitePlace.embedding_mk_eq_of_isReal (re_of hw)).symm _ (hR' _ hw).choose_spec
  · have key : ∀ σ : F →+* ℂ, τ = σ → ∀ P, HasComplexParameter₂ (ψ.inf σ) P → HasComplexParameter₂ (ψ.inf τ) P := by rintro σ rfl P h; exact h
    split_ifs with q
    · exact key _ q _ (hC _).choose_spec
    · rcases InfinitePlace.embedding_mk_eq τ with r | r
      · exact absurd r.symm q
      · refine key _ ?_ _ (hc _ _ (hC _).choose_spec)
        rw [r]
        exact RingHom.ext fun a => (Complex.conj_conj (τ a)).symm

theorem part3 (φ φ' : Fam F) (h : φ.n = φ'.n) (ψ ψ' : AutomorphicRepresentation.Fam F φ.n) (hψ : IsSameParameterFamily φ ψ) (hψ' : IsSameParameterFamily φ' (h ▸ ψ')) :
    (IsLocallyIsomorphicFamily φ φ' ↔ ψ.Iso ψ') ∧ (ArtinGalois.Par.Dual φ φ' ↔ CompletedLFunctionResults.IsDualParameterFamily ψ ψ') := by
  obtain ⟨n', fin', re', co', d1', d2', u'⟩ := φ'
  dsimp only at h
  subst h
  obtain ⟨hf, hi⟩ := (famX_iff_iso_and_class φ ψ).1 hψ
  obtain ⟨hf', hi'⟩ := (famX_iff_iso_and_class _ _).1 hψ'
  have W2 := fun τ => ArchimedeanWeilGroup.w2 F τ
  constructor
  · refine ⟨fun ⟨he, hn, hv⟩ => ⟨fun v => iso_trans (iso_trans (iso_symm (hf v)) (hv v)) (hf' v), fun τ => ?_⟩,
      fun ⟨hv, hτ⟩ => ⟨infEq_of φ _ ψ'.inf (fun τ => cls_transport (hi τ) (hτ τ)) hi', rfl,
        fun v => iso_trans (iso_trans (hf v) (hv v)) (iso_symm (hf' v))⟩⟩
    exact W2 τ _ _ _ _ _ (hi τ) (cat_congr he τ ▸ hi' τ)
  · refine ⟨fun ⟨hn, hv, hR, hC⟩ => ⟨fun v => dual_iso (hf v) (hf' v) (hv v), fun τ => ?_⟩,
      fun ⟨hv, hτ⟩ => ?_⟩
    · exact W2 τ _ _ _ _ _ (hi' τ) (cls_dual (hi τ) (cat_dual hR hC τ))
    · let δ : Fam F := ⟨φ.n, φ.fin, fun w hw => ArtinGalois.Par.dualReal (φ.re w hw), fun w hw => ArtinGalois.Par.dualComplex (φ.co w hw),
        fun w hw => ?_, fun w hw => ?_, φ.unr⟩
      · have e := infEq_of δ _ ψ'.inf
          (fun τ => cls_transport (cls_dual (hi τ) (cat_dual (φ' := δ) (fun _ _ => rfl) (fun _ _ => rfl) τ))
            (equiv_symm (hτ τ))) hi'
        exact ⟨rfl, fun v => dual_iso (iso_symm (hf v)) (iso_symm (hf' v)) (hv v),
          fun w hw => (congrFun (congrFun e.1 w) hw).symm, fun w hw => (congrFun (congrFun e.2 w) hw).symm⟩
      · refine Eq.trans ?_ (φ.dimR w hw)
        simp only [ArtinGalois.Par.dualReal, SymmetricPowerDeduction.Loc.dualP]
        refine congrArg _ ((Multiset.map_map _ _ _).trans (Multiset.map_congr rfl fun a _ => ?_))
        rcases a with ⟨⟨e, t⟩ | ⟨k, t⟩, y⟩ <;> rfl
      · simp [ArtinGalois.Par.dualComplex, φ.dimC]

theorem part4 (φ φ' η : Fam F) (ψ : AutomorphicRepresentation.Fam F φ.n) (ψ' : AutomorphicRepresentation.Fam F φ'.n) (hψ : IsSameParameterFamily φ ψ) (hψ' : IsSameParameterFamily φ' ψ')
    (ht : ArtinGalois.Par.IsTensorFamily₃ φ φ' η) : ∃ (h : φ.n * φ'.n = η.n) (χ : AutomorphicRepresentation.Fam F (φ.n * φ'.n)), ψ.IsTensorFamily ψ' χ ∧ IsSameParameterFamily η (h ▸ χ) := by
  obtain ⟨hv, hR, hC⟩ := ht
  obtain ⟨hf, hi⟩ := (famX_iff_iso_and_class φ ψ).1 hψ
  obtain ⟨hf', hi'⟩ := (famX_iff_iso_and_class φ' ψ').1 hψ'
  have h : φ.n * φ'.n = η.n := by
    obtain ⟨τ⟩ : Nonempty (F →+* ℂ) := inferInstance
    have e := cat_mul_cat_eq_cat_tensor hR hC τ 1 (one_mem _)
    rw [Pi.mul_apply, cat_one, cat_one, cat_one] at e
    exact_mod_cast e
  obtain ⟨N, fin, re, co, d1, d2, u⟩ := η
  dsimp only at h hv
  subst h
  obtain ⟨χ, hχ⟩ := part1 (⟨_, fin, re, co, d1, d2, u⟩ : Fam F)
  refine ⟨rfl, ⟨fin, χ.inf⟩, ⟨fun v => isTensor_congr_iso (hf v) (hf' v) (hv v), fun τ => ?_⟩,
    (famX_iff_iso_and_class _ _).2 ⟨fun v => iso_refl _, ((famX_iff_iso_and_class _ _).1 hχ).2⟩⟩
  have A := ArchimedeanWeilGroup.wAll.w4a F τ _ (ψ.inf τ) _ (hi τ)
  have T := (A.2.2.2.2 _ (ψ'.inf τ)).2 _ (hi' τ)
  have T' := (ArchimedeanWeilGroup.wAll.w4a F τ _ _ _ T).1 _ (cat_mul_cat_eq_cat_tensor hR hC τ)
  exact ArchimedeanWeilGroup.w2 F τ _ _ _ _ _ (((famX_iff_iso_and_class _ _).1 hχ).2 τ) T'

theorem parameter_family_exists_rep : ArtinGalois.EN.FamilyExistenceComparisonClaim := by
  unfold ArtinGalois.EN.FamilyExistenceComparisonClaim ArtinGalois.AutomorphicParameterComparison.FamilyExistenceComparison
  intro F _ _
  exact ⟨part1, part2, part3, part4⟩

end ArtinGaloisProofs.ParameterFamilyRepresentations
namespace ArtinGalois.ComparisonReductions
theorem familyExistenceOfLocalGlobal_holds : ArtinGalois.ComparisonReductions.FamilyExistenceOfLocalGlobal := by
  unfold ArtinGalois.ComparisonReductions.FamilyExistenceOfLocalGlobal
  exact fun _ => ArtinGaloisProofs.ParameterFamilyRepresentations.parameter_family_exists_rep
end ArtinGalois.ComparisonReductions
end
