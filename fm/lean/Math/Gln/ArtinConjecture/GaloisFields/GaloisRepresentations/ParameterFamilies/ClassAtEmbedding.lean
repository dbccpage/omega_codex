import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ParameterFamilies.ArchimedeanDuals
set_option autoImplicit false
open NumberField Complex
open scoped Classical Quaternion
noncomputable section
namespace ArtinGaloisProofs.ParameterFamilyRepresentations
open ArtinGalois.Par (HasRealParameter₂ HasComplexParameter₂ RealParameter₄ ComplexParameter₅ Fam IsSameParameterFamily InfEq)
open ArchimedeanWeilGroup (Cls trR trC InC InJ)
open ArchimedeanWeilGroup.WeilGroupStructure
open ArchimedeanLanglandsParameter (W IsOrderedWeightBasis complexQuasiCharacter)
variable {F : Type} [Field F] [NumberField F]

def conjParamAtEmbedding (τ : F →+* ℂ) (P : ComplexParameter₅) : ComplexParameter₅ :=
  if τ = (InfinitePlace.mk τ).embedding then P else P.map fun c => (-c.1, c.2)

theorem map_neg_fst_involutive (P : ComplexParameter₅) : (P.map fun c => (-c.1, c.2)).map (fun c => (-c.1, c.2)) = P := by
  simp [Multiset.map_map, Function.comp_def]

theorem conjParamAtEmbedding_inj (τ : F →+* ℂ) {P Q : ComplexParameter₅} (h : conjParamAtEmbedding τ P = conjParamAtEmbedding τ Q) : P = Q := by
  unfold conjParamAtEmbedding at h
  split_ifs at h
  · exact h
  · rw [← map_neg_fst_involutive P, ← map_neg_fst_involutive Q, h]

theorem conjParamAtEmbedding_dual (τ : F →+* ℂ) (P : ComplexParameter₅) : conjParamAtEmbedding τ (ArtinGalois.Par.dualComplex P) = ArtinGalois.Par.dualComplex (conjParamAtEmbedding τ P) := by
  unfold conjParamAtEmbedding ArtinGalois.Par.dualComplex
  split_ifs
  · rfl
  · simp [Multiset.map_map, Function.comp_def]

theorem conjParamAtEmbedding_tenC (τ : F →+* ℂ) (P Q : ComplexParameter₅) : conjParamAtEmbedding τ (ArtinGalois.Par.tensorComplex P Q) = ArtinGalois.Par.tensorComplex (conjParamAtEmbedding τ P) (conjParamAtEmbedding τ Q) := by
  unfold conjParamAtEmbedding ArtinGalois.Par.tensorComplex
  split_ifs
  · rfl
  · simp only [Multiset.map_bind, Multiset.bind_map, Multiset.map_map, Function.comp_def]
    refine Multiset.bind_congr fun a _ => Multiset.map_congr rfl fun b _ => ?_
    simp [add_comm]

theorem re_of {τ : F →+* ℂ} (h : (InfinitePlace.mk τ).IsReal) : ComplexEmbedding.IsReal τ :=
  InfinitePlace.isReal_mk_iff.1 h

theorem not_re {τ : F →+* ℂ} (h : ¬ (InfinitePlace.mk τ).IsReal) : ¬ ComplexEmbedding.IsReal τ :=
  fun t => h (InfinitePlace.isReal_mk_iff.2 t)

def cat (φ : Fam F) (τ : F →+* ℂ) : ℍˣ → ℂ :=
  if h : (InfinitePlace.mk τ).IsReal then trR (φ.re _ h)
  else trC (conjParamAtEmbedding τ (φ.co _ (InfinitePlace.not_isReal_iff_isComplex.1 h)))

theorem cat_re (φ : Fam F) {τ : F →+* ℂ} (h : (InfinitePlace.mk τ).IsReal) : cat φ τ = trR (φ.re _ h) := dif_pos h

theorem cat_co (φ : Fam F) {τ : F →+* ℂ} (h : (InfinitePlace.mk τ).IsComplex) :
    cat φ τ = trC (conjParamAtEmbedding τ (φ.co _ h)) := dif_neg (InfinitePlace.not_isReal_iff_isComplex.2 h)

theorem famX_iff_iso_and_class (φ : Fam F) (ψ : AutomorphicRepresentation.Fam F φ.n) :
    IsSameParameterFamily φ ψ ↔ (∀ v, (φ.fin v).Iso (ψ.fin v)) ∧ ∀ τ, Cls (ψ.inf τ) (cat φ τ) := by
  refine and_congr Iff.rfl ⟨fun ⟨hR, hC⟩ τ => ?_, fun h => ⟨fun τ hw => ?_, fun τ hw => ?_⟩⟩
  · by_cases hw : (InfinitePlace.mk τ).IsReal
    · rw [cat_re φ hw]; exact class_of_isRealParameter (hR τ hw)
    · rw [cat_co φ (InfinitePlace.not_isReal_iff_isComplex.1 hw)]
      exact class_of_isComplexParameter (not_re hw) (hC τ _)
  · exact isRealParameter_of_class (re_of hw) (cat_re φ hw ▸ h τ)
  · exact isComplexParameter_of_class (P := conjParamAtEmbedding τ (φ.co _ hw)) (cat_co φ hw ▸ h τ)

theorem infEq_of {n : ℕ} (φ φ' : Fam F) (a : ∀ τ : F →+* ℂ, Representation ℂ (W τ) (Fin n → ℂ))
    (h : ∀ τ, Cls (a τ) (cat φ τ)) (h' : ∀ τ, Cls (a τ) (cat φ' τ)) : InfEq φ φ' := by
  refine ⟨funext fun w => funext fun hw => ?_, funext fun w => funext fun hw => ?_⟩
  all_goals obtain ⟨τ, rfl⟩ : ∃ τ, InfinitePlace.mk τ = w := ⟨_, InfinitePlace.mk_embedding w⟩
  · exact real_parameter_unique_of_class (re_of hw) (cat_re φ hw ▸ h τ) (cat_re φ' hw ▸ h' τ)
  · exact conjParamAtEmbedding_inj τ (complex_parameter_unique_of_class (cat_co φ hw ▸ h τ) (cat_co φ' hw ▸ h' τ))

theorem cat_congr {φ φ' : Fam F} (h : InfEq φ φ') (τ : F →+* ℂ) : cat φ τ = cat φ' τ := by
  unfold cat
  simp only [h.1, h.2]

theorem model (φ : Fam F) (τ : F →+* ℂ) : ∃ ρ : Representation ℂ (W τ) (Fin φ.n → ℂ), Cls ρ (cat φ τ) := by
  have E := ArchimedeanWeilGroup.wAll.w3e.2.2.1 F τ φ.n
  by_cases hw : (InfinitePlace.mk τ).IsReal
  · rw [cat_re φ hw]; exact E.1 (re_of hw) _ (φ.dimR _ hw)
  · rw [cat_co φ (InfinitePlace.not_isReal_iff_isComplex.1 hw)]
    refine E.2 (not_re hw) _ ?_
    unfold conjParamAtEmbedding
    split_ifs <;> simp [φ.dimC]

theorem cat_one (φ : Fam F) (τ : F →+* ℂ) : cat φ τ 1 = φ.n := by
  obtain ⟨ρ, h⟩ := model φ τ
  simpa using (ArchimedeanWeilGroup.wAll.w4a F τ _ ρ _ h).2.1

theorem cls_transport {τ : F →+* ℂ} {V V' : Type} [AddCommMonoid V] [Module ℂ V] [AddCommMonoid V'] [Module ℂ V']
    {ρ : Representation ℂ (W τ) V} {ρ' : Representation ℂ (W τ) V'} {c : ℍˣ → ℂ} (h : Cls ρ c)
    (e : Nonempty (ρ.Equiv ρ')) : Cls ρ' c :=
  ((ArchimedeanWeilGroup.wAll.w4a F τ V ρ c h).2.2.2.2 V' ρ').1 e

theorem equiv_symm {τ : F →+* ℂ} {V V' : Type} [AddCommMonoid V] [Module ℂ V] [AddCommMonoid V'] [Module ℂ V']
    {ρ : Representation ℂ (W τ) V} {ρ' : Representation ℂ (W τ) V'} (e : Nonempty (ρ.Equiv ρ')) :
    Nonempty (ρ'.Equiv ρ) := e.map fun e => e.symm

theorem cat_dual {φ φ' : Fam F} (hR : ∀ w hw, φ'.re w hw = ArtinGalois.Par.dualReal (φ.re w hw))
    (hC : ∀ w hw, φ'.co w hw = ArtinGalois.Par.dualComplex (φ.co w hw)) (τ : F →+* ℂ) (x : ℍˣ) (hx : x ∈ W τ) :
    cat φ τ x⁻¹ = cat φ' τ x := by
  by_cases hw : (InfinitePlace.mk τ).IsReal
  · rw [cat_re φ hw, cat_re φ' hw, hR, traceReal_inv_eq_dual]
  · have hc := InfinitePlace.not_isReal_iff_isComplex.1 hw
    rw [cat_co φ hc, cat_co φ' hc, hC, conjParamAtEmbedding_dual, traceComplex_inv_eq_dual _ (inC_of_not_isRealEmbedding (not_re hw) ⟨x, hx⟩)]

theorem cat_mul_cat_eq_cat_tensor {φ φ' η : Fam F} (hR : ∀ w hw, η.re w hw = ArtinGalois.Par.tensorReal (φ.re w hw) (φ'.re w hw))
    (hC : ∀ w hw, η.co w hw = ArtinGalois.Par.tensorComplex (φ.co w hw) (φ'.co w hw)) (τ : F →+* ℂ) (x : ℍˣ) (hx : x ∈ W τ) :
    (cat φ τ * cat φ' τ) x = cat η τ x := by
  rw [Pi.mul_apply]
  by_cases hw : (InfinitePlace.mk τ).IsReal
  · rw [cat_re φ hw, cat_re φ' hw, cat_re η hw, hR]
    exact (ArchimedeanWeilGroup.w5.1 _ _ x (W_cases τ ⟨x, hx⟩)).symm
  · have hc := InfinitePlace.not_isReal_iff_isComplex.1 hw
    rw [cat_co φ hc, cat_co φ' hc, cat_co η hc, hC, conjParamAtEmbedding_tenC]
    exact (ArchimedeanWeilGroup.w5.2.1 _ _ x (inC_of_not_isRealEmbedding (not_re hw) ⟨x, hx⟩)).symm

end ArtinGaloisProofs.ParameterFamilyRepresentations
end
