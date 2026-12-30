import Gln.Functoriality.TensorProducts.Transport.FieldIsomorphismModules
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.ArchimedeanWeights
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.GaloisTransport
import Gln.Functoriality.Statements.AutomorphicForms.IsobaricSums.Statement
import Gln.Functoriality.Statements.AutomorphicForms.ModelComparison.Archimedean
import Gln.Functoriality.Statements.AutomorphicForms.Parameters.LocalComponent
import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.CuspidalTransfers
import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.ParameterExistence
import Gln.Functoriality.Statements.ArchimedeanParameters.StandardModules
import Gln.Functoriality.Statements.ArchimedeanParameters.CuspFormStatement
import Gln.Functoriality.Statements.ArchimedeanWeilGroups.ClassDeterminesRepresentation
open NumberField Matrix
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FontaineMazurTheory.FieldIsomorphismLocalComponents
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands WBC
open SymplecticTransfer (rt)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepComparison (Fa IsSubquotientLocalComponent SubquotientReceivesModule StdAt)
open ArchimedeanWeilGroup (IsStandardRealParameter IsStandardComplexParameter RealParameter₃ ComplexParameter₄)
open FontaineMazurTheory.FieldIsomorphismModules (th mem_transportSubmodule comp_mem comp_mem_iff rightTranslate_comp_conjugate lieDeriv_comp_conjugate conjugate_symm_realInclusion conjugate_symm_complexInclusion conjugate_symm_finiteInclusion)
variable {K : Type} [Field K] [NumberField K] {L : Type} [Field L] [NumberField L] (σ : K ≃+* L) {n : ℕ}

theorem pull_pull {v : AdelicSymplecticBasics.Pl K} {w : AdelicSymplecticBasics.Pl L} (c : AdelicSymplecticBasics.Fv K v ≃+* AdelicSymplecticBasics.Fv L w)
    (ρ : Rp (GLv (Fin n) v)) : AutomorphicRepresentationsGL.Ld.pull c (AutomorphicRepresentationsGL.Ld.pull c.symm ρ) = ρ := by
  cases ρ with
  | mk Y π =>
    show (⟨Y, (π.comp (AutomorphicRepresentationsGL.Ld.gm c.symm)).comp (AutomorphicRepresentationsGL.Ld.gm c)⟩ : Rp _) = ⟨Y, π⟩
    congr 1
    exact MonoidHom.ext fun g => congrArg π (AutomorphicRepresentationsGL.Ld.gm_gm (c := c.symm) g)

theorem localComponent_transportSubmodule {W V : Submodule ℂ (Fa K n)} {w : AdelicSymplecticBasics.Pl L} {ρ : Rp (GLv (Fin n) (plE σ w))}
    (h : IsSubquotientLocalComponent W V (plE σ w) ρ.π) : IsSubquotientLocalComponent (FontaineMazurTheory.pu σ W) (FontaineMazurTheory.pu σ V) w (AutomorphicRepresentationsGL.Ld.pull (completionTransportEquiv σ w).symm ρ).π := by
  obtain ⟨T, ⟨y0, hy0⟩, hT⟩ := h
  refine ⟨(LinearMap.funLeft ℂ ℂ (cjG σ.symm)) ∘ₗ T, ⟨y0, fun hm => hy0 ((comp_mem_iff σ).1 hm)⟩,
    fun y => ⟨comp_mem σ (hT y).1, fun g => ?_⟩⟩
  have := comp_mem σ ((hT y).2 (GeneralLinearGroup.map (completionTransportEquiv σ w).symm.toRingHom g))
  show T (ρ.π (GeneralLinearGroup.map (completionTransportEquiv σ w).symm.toRingHom g) y) ∘ cjG σ.symm -
    rt (finitePlaceEmbeddingGL w g) (T y ∘ cjG σ.symm) ∈ FontaineMazurTheory.pu σ W
  rw [rightTranslate_comp_conjugate, conjugate_symm_finiteInclusion]; exact this

theorem th_comp_jR (w : RP L) : (th σ n).comp (jR w) = jR (rpE σ w) := MonoidHom.ext fun g => conjugate_symm_realInclusion σ w g

theorem th_comp_jC (w : CP L) :
    (th σ n).comp (jC w) = (jC (cpE σ w)).comp (GeneralLinearGroup.map (tau σ w)) :=
  MonoidHom.ext fun g => conjugate_symm_complexInclusion σ w g

theorem recv_tr {W V : Submodule ℂ (Fa K n)} {𝕜 : Type} [RCLike 𝕜] {j : RamanujanSelberg.GLFin n 𝕜 →* RamanujanSelberg.GK L n}
    {M : Set (RamanujanSelberg.GLFin n 𝕜 → ℂ)} (h : SubquotientReceivesModule W V ((th σ n).comp j) M) : SubquotientReceivesModule (FontaineMazurTheory.pu σ W) (FontaineMazurTheory.pu σ V) j M := by
  obtain ⟨T, ⟨f, hf, hT0⟩, hT⟩ := h
  refine ⟨(LinearMap.funLeft ℂ ℂ (cjG σ.symm)) ∘ₗ T, ⟨f, hf, fun hm => hT0 ((comp_mem_iff σ).1 hm)⟩,
    fun f hf => ⟨comp_mem σ (hT f hf).1, fun k hk => ?_, fun X => ?_⟩⟩
  · show T (rt k f) ∘ cjG σ.symm - rt (j k) (T f ∘ cjG σ.symm) ∈ FontaineMazurTheory.pu σ W
    rw [rightTranslate_comp_conjugate]; exact comp_mem σ ((hT f hf).2.1 k hk)
  · show T (lieDerivativeAlong (.id _) X f) ∘ cjG σ.symm - lieDerivativeAlong j X (T f ∘ cjG σ.symm) ∈ FontaineMazurTheory.pu σ W
    rw [lieDeriv_comp_conjugate]; exact comp_mem σ ((hT f hf).2.2 X)

theorem realStandard_mono {R R' : Set (GL (Fin n) ℝ → ℂ) → Prop} {φ : RealParameter₃} (h : IsStandardRealParameter R φ) (f : ∀ M, R M → R' M) : IsStandardRealParameter R' φ := by
  obtain ⟨β, a, ε, h1, h2, h3, h4⟩ := h
  exact ⟨β, a, ε, h1, h2, h3, f _ h4⟩

theorem complexStandard_mono {R R' : Set (GL (Fin n) ℂ → ℂ) → Prop} {φ : ComplexParameter₄} (h : IsStandardComplexParameter R φ) (f : ∀ M, R M → R' M) : IsStandardComplexParameter R' φ := by
  obtain ⟨a, h1, h2, h3⟩ := h
  exact ⟨a, h1, h2, f _ h3⟩

def reT (re : RP K → RealParameter₃) : RP L → RealParameter₃ := fun w => re (rpE σ w)
def coT (co : CP K → ComplexParameter₄) : CP L → ComplexParameter₄ := fun w =>
  if tau σ w = RingHom.id ℂ then co (cpE σ w) else AdmissibleField.In.cjC (co (cpE σ w))

theorem conj_ne_id : starRingEnd ℂ ≠ RingHom.id ℂ := fun h => by
  have := congrArg (fun f : ℂ →+* ℂ => f Complex.I) h
  simp [Complex.ext_iff] at this
  linarith

theorem stdAt_tr {W V : Submodule ℂ (Fa K n)} {re : RP K → RealParameter₃} {co : CP K → ComplexParameter₄} (h : ∀ w, StdAt W V w re co)
    (w : InfinitePlace L) : StdAt (FontaineMazurTheory.pu σ W) (FontaineMazurTheory.pu σ V) w (reT σ re) (coT σ co) := by
  refine ⟨fun hw => ?_, fun hw => ?_⟩
  · have hS := (h (rpE σ ⟨w, hw⟩).1).1 (rpE σ ⟨w, hw⟩).2
    refine realStandard_mono hS fun M hM => recv_tr σ ?_
    rw [th_comp_jR]; exact hM
  · have hS := (h (cpE σ ⟨w, hw⟩).1).2 (cpE σ ⟨w, hw⟩).2
    have e := th_comp_jC σ (n := n) ⟨w, hw⟩
    rcases tau_or σ ⟨w, hw⟩ with t | t
    · have c : coT σ co ⟨w, hw⟩ = co (cpE σ ⟨w, hw⟩) := if_pos t
      rw [c]
      refine complexStandard_mono hS fun M hM => recv_tr σ ?_
      have e1 : (GeneralLinearGroup.map (RingHom.id ℂ) : GL (Fin n) ℂ →* _) = MonoidHom.id _ :=
        MonoidHom.ext fun g => FieldIsomorphismModules.map_id_gl g
      rw [e, t, e1, MonoidHom.comp_id]; exact hM
    · have c : coT σ co ⟨w, hw⟩ = AdmissibleField.In.cjC (co (cpE σ ⟨w, hw⟩)) := if_neg (t ▸ conj_ne_id)
      rw [c]
      refine complexStandard_mono (ArchimedeanWeilGroup.ArchStandardModuleDictionary.standardComplex_comp_conj _ hS) fun M hM => recv_tr σ ?_
      rw [e, t]; exact hM

theorem parameterAtEmbedding_of_isReal (re : RP K → RealParameter₃) (co : CP K → ComplexParameter₄) {τ : K →+* ℂ} (h : (InfinitePlace.mk τ).IsReal) :
    AutomorphicRepComparison.atK re co τ = restrictRealParameterToComplex (re ⟨_, h⟩) := dif_pos h

theorem parameterAtEmbedding_complex (re : RP K → RealParameter₃) (co : CP K → ComplexParameter₄) (w : CP K) : AutomorphicRepComparison.atK re co (coE w) = co w := by
  have e : InfinitePlace.mk (coE w) = w.1 := InfinitePlace.mk_embedding _
  rw [AutomorphicRepComparison.atK, dif_neg (e ▸ InfinitePlace.not_isReal_iff_isComplex.2 w.2), if_pos (by rw [e]; rfl)]
  exact congrArg _ (Subtype.ext e)

theorem parameterAtEmbedding_conj_complex (re : RP K → RealParameter₃) (co : CP K → ComplexParameter₄) (w : CP K) :
    AutomorphicRepComparison.atK re co (AutomorphicRepresentationsGL.GaloisRepresentationBasics.conjugateEmbedding₄ (coE w)) = AdmissibleField.In.cjC (co w) := by
  have e : InfinitePlace.mk (AutomorphicRepresentationsGL.GaloisRepresentationBasics.conjugateEmbedding₄ (coE w)) = w.1 :=
    (InfinitePlace.mk_conjugate_eq _).trans (InfinitePlace.mk_embedding _)
  have c := InfinitePlace.not_isReal_iff_isComplex.2 w.2
  rw [AutomorphicRepComparison.atK, dif_neg (e ▸ c), if_neg (by rw [e]; exact fun h => c (InfinitePlace.isReal_iff.2 h))]
  exact congrArg (fun w => AdmissibleField.In.cjC (co w)) (Subtype.ext e)

theorem conjParameter_conjParameter₅ (x : ComplexParameter₄) : AdmissibleField.In.cjC (AdmissibleField.In.cjC x) = x := by
  simp [AdmissibleField.In.cjC, Multiset.map_map]

theorem parameterAtEmbedding_conj (re : RP K → RealParameter₃) (co : CP K → ComplexParameter₄) (τ : K →+* ℂ) :
    AutomorphicRepComparison.atK re co (AutomorphicRepresentationsGL.GaloisRepresentationBasics.conjugateEmbedding₄ τ) = AdmissibleField.In.cjC (AutomorphicRepComparison.atK re co τ) := by
  rcases AutomorphicRepresentationsGL.GaloisRepresentationBasics.emb_cases τ with h | ⟨w, rfl | rfl⟩
  · rw [show AutomorphicRepresentationsGL.GaloisRepresentationBasics.conjugateEmbedding₄ τ = τ from InfinitePlace.isReal_mk_iff.1 h, parameterAtEmbedding_of_isReal re co h]
    exact (AutomorphicRepresentationsGL.GaloisRepresentationBasics.res_sym _).symm
  · rw [parameterAtEmbedding_complex, parameterAtEmbedding_conj_complex]
  · rw [show AutomorphicRepresentationsGL.GaloisRepresentationBasics.conjugateEmbedding₄ (AutomorphicRepresentationsGL.GaloisRepresentationBasics.conjugateEmbedding₄ (coE w)) = coE w from RingHom.ext fun a => by simp, parameterAtEmbedding_complex, parameterAtEmbedding_conj_complex, conjParameter_conjParameter₅]

theorem parameterAtEmbedding_comp (re : RP K → RealParameter₃) (co : CP K → ComplexParameter₄) (τ : L →+* ℂ) :
    AutomorphicRepComparison.atK re co (τ.comp σ.toRingHom) = AutomorphicRepComparison.atK (reT σ re) (coT σ co) τ := by
  have C : ∀ w : CP L, AutomorphicRepComparison.atK re co ((coE w).comp σ.toRingHom) = coT σ co w := fun w => by
    have t := complexEmbedding_transport σ w
    rcases tau_or σ w with h | h
    · rw [h] at t
      rw [show (coE w).comp σ.toRingHom = coE (cpE σ w) from RingHom.ext fun a => (t a).symm, parameterAtEmbedding_complex]
      exact (if_pos h).symm
    · rw [h] at t
      rw [show (coE w).comp σ.toRingHom = AutomorphicRepresentationsGL.GaloisRepresentationBasics.conjugateEmbedding₄ (coE (cpE σ w)) from RingHom.ext fun a => (t a).symm, parameterAtEmbedding_conj_complex]
      exact (if_neg (h ▸ conj_ne_id)).symm
  rcases AutomorphicRepresentationsGL.GaloisRepresentationBasics.emb_cases τ with h | ⟨w, rfl | rfl⟩
  · rw [parameterAtEmbedding_of_isReal _ _ h, parameterAtEmbedding_of_isReal (τ := τ.comp σ.toRingHom) _ _ (rpE σ ⟨_, h⟩).2]; rfl
  · rw [parameterAtEmbedding_complex, C w]
  · rw [parameterAtEmbedding_conj_complex, ← C w, ← parameterAtEmbedding_conj]; rfl
end FontaineMazurTheory.FieldIsomorphismLocalComponents
