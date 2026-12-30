import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.RamifiedTwist

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.RealInfinitePlaces
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters

theorem tr_pi (ι : Type) [Fintype ι] (x : ι → ℝ) : Algebra.trace ℝ (ι → ℝ) x = ∑ i, x i := by
  rw [Algebra.trace_eq_matrix_trace (Pi.basisFun ℝ ι)]
  simp [Matrix.trace, Algebra.leftMulMatrix_eq_repr_mul]

theorem ddR : dd ℝ = 1 := Module.finrank_self ℝ

variable {k : Type} [Field k] [NumberField k]

theorem e_eq (w : InfinitePlace k) (h : w.IsReal) (e : w.Completion ≃+* ℝ) (y : w.Completion) :
    e y = InfinitePlace.Completion.extensionEmbeddingOfIsReal h y := by
  have h1 : (e.toRingHom.comp (InfinitePlace.Completion.ringEquivRealOfIsReal h).symm.toRingHom) = RingHom.id ℝ := Subsingleton.elim _ _
  have h2 := RingHom.congr_fun h1 (InfinitePlace.Completion.ringEquivRealOfIsReal h y)
  have h3 : e ((InfinitePlace.Completion.ringEquivRealOfIsReal h).symm (InfinitePlace.Completion.ringEquivRealOfIsReal h y)) =
      InfinitePlace.Completion.ringEquivRealOfIsReal h y := h2
  rw [RingEquiv.symm_apply_apply] at h3
  exact h3

variable [IsTotallyReal k]

theorem hR (w : InfinitePlace k) : w.IsReal := IsTotallyReal.isReal w

instance instIsEmptySubtypeInfinitePlaceIsComplex : IsEmpty {w : InfinitePlace k // w.IsComplex} := ⟨fun w => (InfinitePlace.not_isComplex_iff_isReal.2 (hR w.1)) w.2⟩

theorem emb_mk (τ : k →+* ℂ) : (InfinitePlace.mk τ).embedding = τ :=
  InfinitePlace.embedding_mk_eq_of_isReal (IsTotallyReal.complexEmbedding_isReal τ)

variable (k) in
def pe : (k →+* ℂ) ≃ InfinitePlace k where
  toFun τ := InfinitePlace.mk τ
  invFun w := w.embedding
  left_inv τ := emb_mk τ
  right_inv w := InfinitePlace.mk_embedding w

variable (k) in
def RealPlacesRingEquiv : EE k ≃+* ((k →+* ℂ) → ℝ) where
  toFun x τ := x.1 ⟨InfinitePlace.mk τ, hR _⟩
  invFun y := (fun w => y w.1.embedding, fun _ => 0)
  left_inv x := Prod.ext (funext fun w => congrArg x.1 (Subtype.ext (InfinitePlace.mk_embedding w.1))) (Subsingleton.elim _ _)
  right_inv y := funext fun τ => congrArg y (emb_mk τ)
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

theorem sum_isReal_eq_sum_embeddings {M : Type} [AddCommMonoid M] (f : {w : InfinitePlace k // w.IsReal} → M) : ∑ w, f w = ∑ τ : k →+* ℂ, f ⟨InfinitePlace.mk τ, hR _⟩ :=
  (Equiv.sum_comp ((pe k).trans (Equiv.subtypeUnivEquiv hR).symm) f).symm

theorem trace_eq_sum_realPlacesRingEquiv (x : EE k) : Algebra.trace ℝ (EE k) x = ∑ τ, RealPlacesRingEquiv k x τ := by
  rw [Algebra.trace_prod_apply, tr_pi, Subsingleton.elim x.2 0, map_zero, add_zero, sum_isReal_eq_sum_embeddings]
  rfl

theorem psi_infinite_eq_prod_real_places (hp : AdelicAnalysis.St_psi) (x : EE k) : RankinSelbergDefinitions.psi (infiniteInclusion x) = ∏ τ, ek (RealPlacesRingEquiv k x τ) := by
  have h1 : IsIntegralAdele₂ (infiniteInclusion x) := fun v => by
    have : pv v (infiniteInclusion x) = 0 := rfl
    rw [this, norm_zero]; exact zero_le_one
  have h2 : pinf (infiniteInclusion x) = x := (InfiniteAdeleRing.ringEquiv_mixedSpace k).apply_symm_apply x
  simp only [ek]
  rw [(hp k).2.2.2.2 _ h1, h2, ee, trace_eq_sum_realPlacesRingEquiv, ← Complex.exp_sum]
  congr 1
  rw [Complex.ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [ddR]; push_cast; simp only [RCLike.re_to_real]; ring

theorem nrm_eq (x : EE k) : mixedEmbedding.norm x = ∏ τ, md (RealPlacesRingEquiv k x τ) := by
  rw [mixedEmbedding.norm_apply, ← Equiv.prod_comp (pe k)]
  refine Finset.prod_congr rfl fun τ _ => ?_
  rw [mixedEmbedding.normAtPlace_apply_of_isReal (hR _), md, ddR, InfinitePlace.mult, if_pos (hR _)]; rfl

variable (k) in
def RealPlacesData (hp : AdelicAnalysis.St_psi) : UniformInfinitePlaces k ℝ (k →+* ℂ) where
  E := RealPlacesRingEquiv k
  cont := continuous_pi fun τ => show Continuous (fun x : EE k => x.1 ⟨InfinitePlace.mk τ, hR _⟩) from (continuous_apply _).comp continuous_fst
  conti := show Continuous (fun y : (k →+* ℂ) → ℝ => ((fun w => y w.1.embedding, fun _ => 0) : EE k)) from
    Continuous.prodMk (continuous_pi fun w => continuous_apply w.1.embedding) continuous_const
  psi := psi_infinite_eq_prod_real_places hp
  nrm := nrm_eq

theorem key (hp : AdelicAnalysis.St_psi) (τ : k →+* ℂ) (e : (InfinitePlace.mk τ).Completion ≃+* ℝ) (x : ℝ) :
    (infiniteInclusion ((RealPlacesData k hp).s τ x) : Ad k) = (Pi.single (M := fun w : InfinitePlace k => w.Completion) (InfinitePlace.mk τ) (e.symm x), 0) := by
  refine Prod.ext ?_ rfl
  have h1 : (infiniteInclusion ((RealPlacesData k hp).s τ x) : Ad k).1 = (InfiniteAdeleRing.ringEquiv_mixedSpace k).symm ((RealPlacesRingEquiv k).symm (Pi.single τ x)) := rfl
  rw [h1]
  rw [RingEquiv.symm_apply_eq, InfiniteAdeleRing.ringEquiv_mixedSpace_apply]
  refine Prod.ext (funext fun w' => ?_) (Subsingleton.elim _ _)
  show (Pi.single τ x : (k →+* ℂ) → ℝ) w'.1.embedding = _
  by_cases h : w'.1 = InfinitePlace.mk τ
  · obtain ⟨w'', hw''⟩ := w'
    subst h
    simp only [Pi.single_eq_same, emb_mk]
    rw [← e_eq _ _ e, e.apply_symm_apply]
  · have h2 : w'.1.embedding ≠ τ := fun h3 => h (by rw [← h3, InfinitePlace.mk_embedding])
    simp only [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h2, map_zero]

theorem main : AdelicAnalysis.St_psi → TotallyRealArchimedeanIdentification := by
  intro hp k _ _ _
  refine ⟨RealPlacesData k hp, fun n τ => ⟨MonoidHom.ext fun g => Units.ext (Matrix.ext fun a b => rfl), fun e => ?_⟩⟩
  refine MonoidHom.ext fun g => Units.ext (Matrix.ext fun a b => ?_)
  have h1 : (jA (RealPlacesData k hp) τ g).val = 1 + (((1 : Matrix (Fin n) (Fin n) (EE k)) + (g.val - 1).map ((RealPlacesData k hp).s τ)) - 1).map infiniteInclusion := rfl
  rw [h1, add_sub_cancel_left]
  simp only [Matrix.add_apply, Matrix.map_apply, key hp τ e]
  rfl

end GeneralLinearForms.Proofs₂.RealInfinitePlaces
