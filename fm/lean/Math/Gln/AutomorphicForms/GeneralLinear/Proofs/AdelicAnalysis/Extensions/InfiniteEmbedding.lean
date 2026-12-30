import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Extensions.CompletionMap

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory InfinitePlace
open scoped Classical Topology ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.AdelicExtensionEmbedding
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis

variable {k k' : Type} [Field k] [NumberField k] [Field k'] [NumberField k'] [Algebra k k']

def evR (u : {u : InfinitePlace k // IsReal u}) : EE k →ₐ[ℝ] ℝ :=
  (Pi.evalAlgHom ℝ (fun _ : {u : InfinitePlace k // IsReal u} => ℝ) u).comp (AlgHom.fst ℝ _ _)
def evC (u : {u : InfinitePlace k // IsComplex u}) : EE k →ₐ[ℝ] ℂ :=
  (Pi.evalAlgHom ℝ (fun _ : {u : InfinitePlace k // IsComplex u} => ℂ) u).comp (AlgHom.snd ℝ _ _)
theorem realPlaceEval_apply (u : {u : InfinitePlace k // IsReal u}) (x : EE k) : evR u x = x.1 u := rfl
theorem complexPlaceEval_apply (u : {u : InfinitePlace k // IsComplex u}) (x : EE k) : evC u x = x.2 u := rfl

def evE (φ : k →+* ℂ) : EE k →ₐ[ℝ] ℂ :=
  if hr : IsReal (mk φ) then Complex.ofRealAm.comp (evR ⟨mk φ, hr⟩)
  else if (mk φ).embedding = φ then evC ⟨mk φ, not_isReal_iff_isComplex.1 hr⟩
  else (Complex.conjAe : ℂ →ₐ[ℝ] ℂ).comp (evC ⟨mk φ, not_isReal_iff_isComplex.1 hr⟩)

theorem embeddingEval_mixedEmbedding (φ : k →+* ℂ) (x : k) : evE φ (mixedEmbedding k x) = φ x := by
  unfold evE
  split_ifs with hr he
  · show ((evR ⟨mk φ, hr⟩ (mixedEmbedding k x) : ℝ) : ℂ) = _
    rw [realPlaceEval_apply, mixedEmbedding.mixedEmbedding_apply_isReal, embedding_of_isReal_apply,
      embedding_mk_eq_of_isReal (isReal_mk_iff.1 hr)]
  · rw [complexPlaceEval_apply, mixedEmbedding.mixedEmbedding_apply_isComplex, he]
  · show conj (evC _ (mixedEmbedding k x)) = _
    rw [complexPlaceEval_apply, mixedEmbedding.mixedEmbedding_apply_isComplex, (embedding_mk_eq φ).resolve_left he]
    simp

theorem norm_embeddingEval (φ : k →+* ℂ) (x : EE k) : ‖evE φ x‖ = mixedEmbedding.normAtPlace (mk φ) x := by
  unfold evE
  split_ifs with hr he
  · rw [mixedEmbedding.normAtPlace_apply_of_isReal hr]
    show ‖((evR ⟨mk φ, hr⟩ x : ℝ) : ℂ)‖ = _
    rw [realPlaceEval_apply, Complex.norm_real]
  · rw [mixedEmbedding.normAtPlace_apply_of_isComplex (not_isReal_iff_isComplex.1 hr), complexPlaceEval_apply]
  · rw [mixedEmbedding.normAtPlace_apply_of_isComplex (not_isReal_iff_isComplex.1 hr)]
    show ‖conj (evC _ x)‖ = _
    rw [complexPlaceEval_apply, RCLike.norm_conj]

variable (k k') in
def iE : EE k →ₐ[ℝ] EE k' :=
  AlgHom.prod (Pi.algHom ℝ _ fun u => evR ⟨u.1.comap (algebraMap k k'), u.2.comap _⟩)
    (Pi.algHom ℝ _ fun u => evE (u.1.embedding.comp (algebraMap k k')))

theorem mk_comp (u : InfinitePlace k') : mk (u.embedding.comp (algebraMap k k')) = u.comap (algebraMap k k') := by
  rw [← comap_mk, mk_embedding]

theorem emb_real (u : InfinitePlace k) (φ : k →+* ℂ) (h : mk φ = u) (hr : IsReal u) : u.embedding = φ := by
  subst h; exact embedding_mk_eq_of_isReal (isReal_mk_iff.1 hr)

theorem iE_mixedEmbedding_eq_mixedEmbedding_algebraMap (x : k) : iE k k' (mixedEmbedding k x) = mixedEmbedding k' (algebraMap k k' x) := by
  refine Prod.ext (funext fun u => ?_) (funext fun u => ?_)
  · show evR _ (mixedEmbedding k x) = _
    rw [realPlaceEval_apply, mixedEmbedding.mixedEmbedding_apply_isReal, mixedEmbedding.mixedEmbedding_apply_isReal]
    apply Complex.ofReal_injective
    rw [embedding_of_isReal_apply, embedding_of_isReal_apply, emb_real _ _ (mk_comp u.1) (u.2.comap _)]
    rfl
  · show evE _ (mixedEmbedding k x) = _
    rw [embeddingEval_mixedEmbedding, mixedEmbedding.mixedEmbedding_apply_isComplex]; rfl

theorem normAtPlace_iE_eq_normAtPlace_comap (u : InfinitePlace k') (x : EE k) :
    mixedEmbedding.normAtPlace u (iE k k' x) = mixedEmbedding.normAtPlace (u.comap (algebraMap k k')) x := by
  by_cases hr : IsReal u
  · rw [mixedEmbedding.normAtPlace_apply_of_isReal hr, mixedEmbedding.normAtPlace_apply_of_isReal (hr.comap _)]; rfl
  · rw [mixedEmbedding.normAtPlace_apply_of_isComplex (not_isReal_iff_isComplex.1 hr), ← mk_comp, ← norm_embeddingEval]; rfl

theorem norm_iE_eq_norm (x : EE k) : ‖iE k k' x‖ = ‖x‖ := by
  rw [mixedEmbedding.norm_eq_sup'_normAtPlace, mixedEmbedding.norm_eq_sup'_normAtPlace]
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun u _ => ?_
    rw [normAtPlace_iE_eq_normAtPlace_comap]
    exact Finset.le_sup' (fun w => mixedEmbedding.normAtPlace w x) (Finset.mem_univ _)
  · refine Finset.sup'_le _ _ fun u _ => ?_
    obtain ⟨u', rfl⟩ := comap_surjective (K := k') u
    show mixedEmbedding.normAtPlace (u'.comap (algebraMap k k')) x ≤ _
    rw [← normAtPlace_iE_eq_normAtPlace_comap]
    exact Finset.le_sup' (fun w => mixedEmbedding.normAtPlace w (iE k k' x)) (Finset.mem_univ _)

theorem continuous_mixedSpaceEmbedding : Continuous (iE k k') :=
  (AddMonoidHomClass.isometry_of_norm (iE k k') norm_iE_eq_norm).continuous

end GeneralLinearForms.Proofs₂.AdelicExtensionEmbedding
