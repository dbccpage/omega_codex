import Gln.ArtinConjecture.GaloisFields.Statements.Occurrence.Basic
import Gln.ArtinConjecture.GaloisFields.Families.CoefficientLattice.FactorPlaces
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.IsobaricEigensystems.SystemsAreIsobaric
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Weights.HighestWeightModule
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.EmbeddingsAndPlaces
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
open NumberField Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.WeightConventionPairing
open ArtinGalois.Fam
open DworkFamily.St (Ql)
variable {B : Base} {D : Datum B}

lemma res_bij : Function.Bijective (Fac.res (D := D)) := by
  refine ⟨ArtinGaloisProofs.NormalizedDiagonalPreservesLattice.res_injective, fun σ => ?_⟩
  obtain ⟨t, ht, hx, -⟩ := DefiniteUnitaryGroup.ex_ext σ
  exact ⟨⟨⟨DefiniteUnitaryGroup.placeOfEmbedding₄ σ, DefiniteUnitaryGroup.prime_mem_embeddingIdeal σ⟩, t, ht⟩, RingHom.ext hx⟩

lemma bijective_pe : Function.Bijective (pe (B := B) (D := D)) :=
  ⟨fun e e' h => RingHom.ext fun x => B.iC.symm.injective (RingHom.congr_fun h x),
    fun σ => ⟨(B.iC : Ql B.p →+* ℂ).comp σ, RingHom.ext fun x => B.iC.symm_apply_apply (σ x)⟩⟩

variable (D) in
def embeddingEquivFactor : (D.K →+* ℂ) ≃ Fac D :=
  (Equiv.ofBijective _ bijective_pe).trans (Equiv.ofBijective _ (res_bij (D := D))).symm

lemma embeddingEquivFactor_res (e : D.K →+* ℂ) : (embeddingEquivFactor D e).res = pe e :=
  (Equiv.ofBijective _ (res_bij (D := D))).apply_symm_apply (pe e)

lemma restrict_embedding_conjugate (e : D.K →+* ℂ) : rs D.hFK (pe (ComplexEmbedding.conjugate e)) = rs D.hFK (pe e) := by
  have h := IsTotallyReal.complexEmbedding_isReal (e.comp (IntermediateField.inclusion D.hFK).toRingHom)
  rw [ComplexEmbedding.isReal_iff] at h
  exact RingHom.ext fun x => congrArg B.iC.symm (RingHom.congr_fun h x)

lemma not_up_conjugate_of_up (e : D.K →+* ℂ) (h : (embeddingEquivFactor D e).Up) : ¬ (embeddingEquivFactor D (ComplexEmbedding.conjugate e)).Up := by
  intro h'
  have h1 := h.2
  have h2 := h'.2
  rw [embeddingEquivFactor_res] at h1 h2
  refine IsTotallyComplex.complexEmbedding_not_isReal (e.comp (IntermediateField.inclusion D.hEK).toRingHom) ?_
  rw [ComplexEmbedding.isReal_iff]
  exact RingHom.ext fun x => B.iC.symm.injective (RingHom.congr_fun (h2.trans h1.symm) x)

lemma up_of_above {e : D.K →+* ℂ} {τ : D.F →+* Ql B.p} (h : D.Above (pe e) τ) :
    (embeddingEquivFactor D e).Up ∧ (embeddingEquivFactor D e).tau = τ := by
  have ht : (embeddingEquivFactor D e).tau = τ := by rw [Fac.tau, embeddingEquivFactor_res]; exact h.1
  refine ⟨?_, ht⟩
  rw [Fac.Up, embeddingEquivFactor_res, ht]
  exact h

lemma tau_conj (e : D.K →+* ℂ) : (embeddingEquivFactor D (ComplexEmbedding.conjugate e)).tau = (embeddingEquivFactor D e).tau := by
  rw [Fac.tau, Fac.tau, embeddingEquivFactor_res, embeddingEquivFactor_res, restrict_embedding_conjugate]

def coefficientHighestWeight (lam : RegularWeightTuple D) (e : D.K →+* ℂ) : Fin D.N → ℤ := hwt (embeddingEquivFactor D e).Up (lam.l (embeddingEquivFactor D e).tau)

lemma highestWeight_antitone₂ {n : ℕ} (up : Prop) {a : Fin n → ℤ} (h : StrictMono a) : Antitone (hwt up a) := by
  by_cases hu : up
  · rw [hwt, if_pos hu]; exact fun i k hik => h.monotone (Fin.rev_le_rev.2 hik)
  · rw [hwt, if_neg hu]; exact fun i k hik => neg_le_neg (h.monotone hik)

section tensor
variable [Fintype (Fac D)] {lam : RegularWeightTuple D} (W : LowestWeightDataChoice D lam)

abbrev ProductBasisIndex : Type := ∀ i : Fac D, Fin (wd (W i.tau))
def Phi (q : ProductBasisIndex W) : AmbientWeightTensorSpace W →ₗ[Ql B.p] Ql B.p :=
  PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra (Ql B.p) (Fac D) (Ql B.p)).compLinearMap fun i => wc (W i.tau) (q i))
def ProductBasisVector (q : ProductBasisIndex W) : AmbientWeightTensorSpace W := PiTensorProduct.tprod (Ql B.p) fun i => (wb (W i.tau) (q i)).1

lemma Phi_tprod (q : ProductBasisIndex W) (f : ∀ i : Fac D, TensorPowerDetModel (Ql B.p) D.N (W i.tau).m) :
    Phi W q (PiTensorProduct.tprod (Ql B.p) f) = ∏ i, wc (W i.tau) (q i) (f i) := by
  simp [Phi]

lemma Tb_mem_VS (q : ProductBasisIndex W) : ProductBasisVector W q ∈ WeylModuleTensorSpan W := Submodule.subset_span ⟨_, fun i => (wb (W i.tau) (q i)).2, rfl⟩

lemma coordinate_tensorBasis (q r : ProductBasisIndex W) : Phi W q (ProductBasisVector W r) = if q = r then 1 else 0 := by
  rw [ProductBasisVector, Phi_tprod]
  rcases eq_or_ne q r with rfl | h
  · simp [wc_wb_eq_ite]
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    rw [if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [wc_wb_eq_ite, if_neg hi])

lemma expandQ {x : AmbientWeightTensorSpace W} (hx : x ∈ WeylModuleTensorSpan W) : x = ∑ q, Phi W q x • ProductBasisVector W q := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro y ⟨f, hf, rfl⟩
    have e : f = fun i => ∑ r, wc (W i.tau) r (f i) • (wb (W i.tau) r).1 := funext fun i => by
      have := congrArg Subtype.val ((wb (W i.tau)).sum_repr ⟨f i, hf i⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul] at this
      conv_lhs => rw [← this]
      exact Finset.sum_congr rfl fun r _ => by rw [← weightCoord_eq_repr]
    conv_lhs => rw [e, MultilinearMap.map_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [MultilinearMap.map_smul_univ, Phi_tprod]
    rfl
  · simp
  · intro y z _ _ hy hz
    conv_lhs => rw [hy, hz]
    simp only [map_add, add_smul, Finset.sum_add_distrib]
  · intro c y _ hy
    conv_lhs => rw [hy]
    simp only [map_smul, smul_eq_mul, mul_smul, Finset.smul_sum]

lemma coordinate_action_eq_sum_prod (γ : GL (Fin D.N) D.K) (p : ProductBasisIndex W) {x : AmbientWeightTensorSpace W} (hx : x ∈ WeylModuleTensorSpan W) :
    Phi W p (weylModuleRationalRepresentation D W γ x) = ∑ q, (∏ i, highestWeightRepMatrix (W i.tau) (embeddingFactorHom D i (diagonalPadicEmbedding D γ)) (p i) (q i)) * Phi W q x := by
  conv_lhs => rw [expandQ W hx, map_sum, map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [map_smul, map_smul, smul_eq_mul, mul_comm]
  congr 1
  simp only [weylModuleRationalRepresentation, WeylModulePadicRepresentation, ProductBasisVector, MonoidHom.comp_apply, PiTensorProduct.mapMonoidHom_apply, PiTensorProduct.map_tprod,
    Phi_tprod]
  rfl

lemma factorComponent_padicEmbedding (e : D.K →+* ℂ) (γ : GL (Fin D.N) D.K) :
    embeddingFactorHom D (embeddingEquivFactor D e) (diagonalPadicEmbedding D γ) = psi B.iC (embeddingEquivFactor D e).Up (Matrix.GeneralLinearGroup.map e γ) := by
  have h : Matrix.GeneralLinearGroup.map (embeddingEquivFactor D e).2.1 ((Pi.evalMonoidHom _ (embeddingEquivFactor D e).1) (diagonalPadicEmbedding D γ)) =
      Matrix.GeneralLinearGroup.map B.iC.symm.toRingHom (Matrix.GeneralLinearGroup.map e γ) := by
    ext a b
    exact RingHom.congr_fun (embeddingEquivFactor_res e) (γ.val a b)
  by_cases hu : (embeddingEquivFactor D e).Up
  · simp only [embeddingFactorHom, psi, if_pos hu, MonoidHom.comp_apply]; exact h
  · simp only [embeddingFactorHom, psi, if_neg hu, MonoidHom.comp_apply]; rw [h]

variable (D) in
def sE : AutomorphicRepresentationsGL.CP D.K × Bool ≃ (D.K →+* ℂ) :=
  Equiv.ofBijective (fun x => if x.2 then ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE x.1) else AutomorphicRepresentationsGL.coE x.1) <| by
    have hne : ∀ i : AutomorphicRepresentationsGL.CP D.K, ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i) ≠ AutomorphicRepresentationsGL.coE i := fun i h =>
      IsTotallyComplex.complexEmbedding_not_isReal (AutomorphicRepresentationsGL.coE i) (ComplexEmbedding.isReal_iff.2 h)
    have hm : ∀ x : AutomorphicRepresentationsGL.CP D.K × Bool,
        InfinitePlace.mk (if x.2 then ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE x.1) else AutomorphicRepresentationsGL.coE x.1) = x.1.1 := by
      rintro ⟨i, _ | _⟩ <;> simp [AutomorphicRepresentationsGL.coE, InfinitePlace.mk_embedding, InfinitePlace.mk_conjugate_eq]
    refine ⟨fun x y h => ?_, fun τ => ?_⟩
    · have h1 : x.1 = y.1 := Subtype.ext ((hm x).symm.trans ((congrArg InfinitePlace.mk h).trans (hm y)))
      obtain ⟨i, b⟩ := x
      obtain ⟨k, c⟩ := y
      obtain rfl : i = k := h1
      cases b <;> cases c
      · rfl
      · exact absurd h.symm (by simpa using hne i)
      · exact absurd h (by simpa using hne i)
      · rfl
    · rcases InfinitePlace.mk_eq_iff.1 (InfinitePlace.mk_embedding (InfinitePlace.mk τ)) with h | h
      · exact ⟨(⟨_, IsTotallyComplex.isComplex _⟩, false), h⟩
      · exact ⟨(⟨_, IsTotallyComplex.isComplex _⟩, true), h⟩

variable (lam) in
def complexWeightModels : ArtinGalois.RCt.WeightWithModels D.K D.N where
  a := coefficientHighestWeight lam
  anti e := highestWeight_antitone₂ _ (lam.mono _)
  d i := wd (W (embeddingEquivFactor D (AutomorphicRepresentationsGL.coE i)).tau)
  d' i := wd (W (embeddingEquivFactor D (ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i))).tau)
  ξ i := xi (W (embeddingEquivFactor D (AutomorphicRepresentationsGL.coE i)).tau) B.iC (embeddingEquivFactor D (AutomorphicRepresentationsGL.coE i)).Up
  ξ' i := xi (W (embeddingEquivFactor D (ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i))).tau) B.iC
    (embeddingEquivFactor D (ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i))).Up
  hw i := isHighestWeight_xi _ _ _
  hw' i := isHighestWeight_xi _ _ _

def idx : (complexWeightModels lam W).δ ≃ ProductBasisIndex W :=
  ({ toFun := fun p => fun x => match x with
        | (i, false) => (p i).1
        | (i, true) => (p i).2
     invFun := fun q i => (q (i, false), q (i, true))
     left_inv := fun p => rfl
     right_inv := fun q => funext fun x => by obtain ⟨i, _ | _⟩ := x <;> rfl } :
    (complexWeightModels lam W).δ ≃ ∀ x : AutomorphicRepresentationsGL.CP D.K × Bool, Fin (wd (W (embeddingEquivFactor D (sE D x)).tau))).trans
  (Equiv.piCongrLeft (fun i : Fac D => Fin (wd (W i.tau))) ((sE D).trans (embeddingEquivFactor D)))

lemma idx_apply (p : (complexWeightModels lam W).δ) (i : AutomorphicRepresentationsGL.CP D.K) :
    idx W p (embeddingEquivFactor D (sE D (i, false))) = (p i).1 ∧ idx W p (embeddingEquivFactor D (sE D (i, true))) = (p i).2 := by
  constructor
  · exact Equiv.piCongrLeft_apply_apply (fun i : Fac D => Fin (wd (W i.tau))) ((sE D).trans (embeddingEquivFactor D)) _ (i, false)
  · exact Equiv.piCongrLeft_apply_apply (fun i : Fac D => Fin (wd (W i.tau))) ((sE D).trans (embeddingEquivFactor D)) _ (i, true)

lemma ent_eq (γ : GL (Fin D.N) D.K) (p q : (complexWeightModels lam W).δ) :
    (complexWeightModels lam W).ent (fun i => Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) γ) p q =
      B.iC (∏ i, highestWeightRepMatrix (W i.tau) (embeddingFactorHom D i (diagonalPadicEmbedding D γ)) (idx W p i) (idx W q i)) := by
  rw [map_prod, ← Fintype.prod_equiv ((sE D).trans (embeddingEquivFactor D)) _ _ fun x => rfl, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fintype.prod_bool, mul_comm]
  simp only [Equiv.trans_apply, (idx_apply W p i).1, (idx_apply W p i).2, (idx_apply W q i).1, (idx_apply W q i).2,
    factorComponent_padicEmbedding]
  congr 1

end tensor

lemma isWt {lam : RegularWeightTuple D} {V : Type} [AddCommGroup V] [Module ℂ V] {σ : Representation ℂ (GL (Fin D.N) D.K) V}
    (hσ : ArtinGalois.CuspidalCohomologyInputs.SigOfV D lam σ) : ArtinGalois.RCt.IsWt (coefficientHighestWeight lam) σ := by
  haveI := Fintype.ofFinite (Fac D)
  obtain ⟨W, e, he, hact⟩ := hσ
  let Λ : V →ₗ[ℂ] ((complexWeightModels lam W).δ → ℂ) :=
    { toFun := fun v p => B.iC (Phi W (idx W p) (e v).1)
      map_add' := fun u v => by funext p; simp
      map_smul' := fun z v => by funext p; simp [he] }
  have hinj : Function.Injective Λ := fun u v h => by
    apply e.injective
    apply Subtype.ext
    rw [expandQ W (e u).2, expandQ W (e v).2]
    refine Finset.sum_congr rfl fun q _ => ?_
    obtain ⟨p, rfl⟩ := (idx W).surjective q
    rw [B.iC.injective (congrFun h p)]
  have hsur : Function.Surjective Λ := fun z => by
    refine ⟨e.symm ⟨∑ q, B.iC.symm (z ((idx W).symm q)) • ProductBasisVector W q,
      Submodule.sum_mem _ fun q _ => Submodule.smul_mem _ _ (Tb_mem_VS W q)⟩, ?_⟩
    funext p
    show B.iC (Phi W (idx W p) (e (e.symm _)).1) = z p
    rw [e.apply_symm_apply]
    simp [coordinate_tensorBasis]
  refine ⟨complexWeightModels lam W, LinearEquiv.ofBijective Λ ⟨hinj, hsur⟩, rfl, fun γ v p => ?_⟩
  show B.iC (Phi W (idx W p) (e (σ γ v)).1) = ∑ q, _ * B.iC (Phi W (idx W q) (e v).1)
  rw [hact, coordinate_action_eq_sum_prod W γ _ (e v).2, map_sum, ← Fintype.sum_equiv (idx W) _ _ fun q => rfl]
  exact Finset.sum_congr rfl fun q _ => by rw [map_mul, ent_eq]

end ArtinGaloisProofs.WeightConventionPairing
