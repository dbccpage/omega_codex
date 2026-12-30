import Gln.ArtinConjecture.GaloisFields.Statements.Occurrence.WeightsFixedVectors
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Weights.EigenvectorWeight
import Gln.ArtinConjecture.GaloisFields.Families.CoefficientLattice.FactorPlaces
import Gln.ArtinConjecture.GaloisFields.Families.HomotopyActions.GaloisCompositionExact
import Gln.Functoriality.SmallRank.ClassFieldTheory.AlgebraicCharacters.HodgeTateCharacters
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField
open scoped Classical Matrix
noncomputable section
namespace ArtinGaloisProofs.WeightsAbovePlaces
open ArtinGalois.Fam ArtinGalois.CuspidalCohomologyInputs
open DworkFamily.St (Fld Qb Zb Ql)

section mat
variable {L : Type} [Field L] {n : ℕ}

def w0 : GL (Fin n) L :=
  ⟨(1 : Matrix (Fin n) (Fin n) L).submatrix Fin.rev id, (1 : Matrix (Fin n) (Fin n) L).submatrix Fin.rev id,
    by ext i j; simp [Matrix.mul_apply, Matrix.one_apply, Fin.rev_eq_iff],
    by ext i j; simp [Matrix.mul_apply, Matrix.one_apply, Fin.rev_eq_iff]⟩

theorem w0_sq : (w0 : GL (Fin n) L) * w0 = 1 := Units.ext (w0 : GL (Fin n) L).mul_inv

theorem w0_conj (g : GL (Fin n) L) (i j : Fin n) : (w0 * g * w0).val i j = g.val i.rev j.rev := by
  have e : ∀ k, (k.rev = j) ↔ (k = j.rev) := fun k => Fin.rev_eq_iff
  simp [w0, Matrix.mul_apply, Matrix.one_apply, e]

theorem upper_inv {g : GL (Fin n) L} (h : g.val.BlockTriangular id) :
    (g⁻¹).val.BlockTriangular id ∧ ∀ i, (g⁻¹).val i i = (g.val i i)⁻¹ := by
  have hi : (g⁻¹).val.BlockTriangular id := by
    rw [Matrix.coe_units_inv]
    have := g.invertible
    exact Matrix.blockTriangular_inv_of_blockTriangular h
  refine ⟨hi, fun i => eq_inv_of_mul_eq_one_left ?_⟩
  have h1 := congrFun (congrFun g.inv_mul i) i
  rw [Matrix.one_apply_eq, Matrix.mul_apply, Finset.sum_eq_single i] at h1
  · exact h1
  · intro k _ hk
    rcases lt_or_gt_of_ne hk with l | l
    · rw [hi l, zero_mul]
    · rw [h l, mul_zero]
  · simp

theorem weyl_up [CharZero L] {a : Fin n → ℤ} (W : WeylData L n a) {g : GL (Fin n) L} (h : g.val.BlockTriangular id) :
    W.ξ g (W.ξ w0 W.v) = (∏ i, g.val i i ^ a i.rev) • W.ξ w0 W.v := by
  have e : g * w0 = w0 * (w0 * g * w0) := by rw [← mul_assoc, ← mul_assoc, w0_sq, one_mul]
  have hl : W.ξ (w0 * g * w0) W.v = (∏ i, g.val i i ^ a i.rev) • W.v := by
    show tensorPowerDetRep L n W.m W.k _ W.v = _
    rw [W.lw _ fun i j hij => by rw [w0_conj]; exact h (Fin.rev_lt_rev.2 hij)]
    congr 1
    exact Fintype.prod_equiv Fin.revPerm _ _ fun i => by simp [w0_conj]
  rw [← Module.End.mul_apply, ← map_mul, e, map_mul, Module.End.mul_apply, hl, map_smul]

theorem weyl_dn [CharZero L] {a : Fin n → ℤ} (W : WeylData L n a) {g : GL (Fin n) L} (h : g.val.BlockTriangular id) :
    W.ξ (inverseTransposeHom₄ g) W.v = (∏ i, g.val i i ^ (-a i)) • W.v := by
  show tensorPowerDetRep L n W.m W.k _ W.v = _
  rw [W.lw _ fun i j hij => by show (g⁻¹).val j i = 0; exact (upper_inv h).1 hij]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  show (g⁻¹).val i i ^ a i = _
  rw [(upper_inv h).2 i, inv_zpow']

theorem weyl_top_ne [CharZero L] {a : Fin n → ℤ} (W : WeylData L n a) : W.ξ w0 W.v ≠ 0 := fun h => W.ne <| by
  have := congrArg (W.ξ w0) h
  rwa [← Module.End.mul_apply, ← map_mul, w0_sq, map_one, Module.End.one_apply, map_zero] at this

end mat

variable {B : Base} {D : Datum B}

local instance facFintype : Fintype (Fac D) :=
  @Fintype.ofFinite _ ArtinGaloisProofs.NormalizedDiagonalPreservesLattice.finFac

def cF (i : Fac D) : D.K →+* ℂ := B.iC.toRingHom.comp i.res

theorem pe_cF_eq_res (i : Fac D) : pe (cF i) = i.res := RingHom.ext fun x => B.iC.symm_apply_apply _

theorem bijective_cF : Function.Bijective (cF (D := D)) := by
  refine ⟨fun i j h => ArtinGaloisProofs.NormalizedDiagonalPreservesLattice.res_injective (by rw [← pe_cF_eq_res i, ← pe_cF_eq_res j, h]), fun τ => ?_⟩
  obtain ⟨v, σ, hσ⟩ := WeilDeligneTheory.R.exists_ellAdicCharacterLocal (pe τ : D.K →+* Ql B.p)
  have hp : (B.p : 𝓞 D.K) ∈ v.asIdeal := by
    by_contra hn
    obtain ⟨a, ha, b, hb, e⟩ := Ideal.isCoprime_iff_exists.1 (Ideal.isCoprime_iff_sup_eq.2
      (v.isMaximal.out.2 (v.asIdeal ⊔ Ideal.span {(B.p : 𝓞 D.K)}) (lt_of_le_of_ne le_sup_left fun e =>
        hn (e ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))))
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 hb
    have h2 : ‖pe τ (((B.p : 𝓞 D.K) * c : 𝓞 D.K) : D.K)‖ < 1 := by
      push_cast
      rw [map_mul, norm_mul, map_natCast]
      exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) WeilDeligneTheory.R.norm_l_lt (WeilDeligneTheory.R.norm_int _ c)
    have := (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (hσ.lt ha) h2)
    rw [← map_add, ← map_add, e] at this
    simp at this
  refine ⟨⟨⟨v, hp⟩, ⟨σ, hσ.1⟩⟩, RingHom.ext fun x => ?_⟩
  show B.iC (σ (algebraMap D.K _ x)) = τ x
  rw [show σ (algebraMap D.K _ x) = pe τ x from RingHom.congr_fun hσ.2 x]
  exact B.iC.apply_symm_apply _

def mW (lam : RegularWeightTuple D) (τ : D.K →+* ℂ) (a : Fin D.N) : ℤ :=
  if D.Above (pe τ) (rs D.hFK (pe τ)) then lam.l (rs D.hFK (pe τ)) a.rev else -lam.l (rs D.hFK (pe τ)) a

set_option maxHeartbeats 800000 in
theorem sig_eig {lam : RegularWeightTuple D} (W : LowestWeightDataChoice D lam) : ∃ u ∈ WeylModuleTensorSpan W, u ≠ 0 ∧ ∀ γ : GL (Fin D.N) D.K,
    γ.val.BlockTriangular id →
      weylModuleRationalRepresentation D W γ u = (∏ i : Fac D, ∏ a, i.res (γ.val a a) ^ mW lam (cF i) a) • u := by
  let f : ∀ i : Fac D, TensorPowerDetModel (Ql B.p) D.N (W i.tau).m := fun i =>
    if i.Up then (W i.tau).ξ w0 (W i.tau).v else (W i.tau).v
  have hS : ∀ i, f i ∈ (W i.tau).S := fun i => by
    simp only [f]; split_ifs
    · exact (W i.tau).stab _ _ (W i.tau).vS
    · exact (W i.tau).vS
  refine ⟨PiTensorProduct.tprod _ f, Submodule.subset_span ⟨f, hS, rfl⟩,
    ArtinGaloisProofs.GaloisHomotopyComposition.tprod_ne_zero f fun i => ?_, fun γ hγ => ?_⟩
  · simp only [f]; split_ifs
    · exact weyl_top_ne _
    · exact (W i.tau).ne
  · have key : ∀ i : Fac D, (W i.tau).ξ (embeddingFactorHom D i (diagonalPadicEmbedding D γ)) (f i) =
        (∏ a, i.res (γ.val a a) ^ mW lam (cF i) a) • f i := fun i => by
      have hm : ∀ g, (∀ a b, g.val a b = i.res (γ.val a b)) → (g : GL (Fin D.N) (Ql B.p)).val.BlockTriangular id :=
        fun g hg a b hab => by rw [hg, hγ hab, map_zero]
      have em : Matrix.GeneralLinearGroup.map i.2.1 (diagonalPadicEmbedding D γ i.1) = Matrix.GeneralLinearGroup.map i.res γ :=
        Units.ext rfl
      have ed : ∀ a, mW lam (cF i) a = if i.Up then lam.l i.tau a.rev else -lam.l i.tau a := fun a => by
        simp only [mW, pe_cF_eq_res]; rfl
      simp only [ed, f, embeddingFactorHom]
      split_ifs
      · show (W i.tau).ξ (Matrix.GeneralLinearGroup.map i.2.1 (diagonalPadicEmbedding D γ i.1)) _ = _
        rw [em, weyl_up _ (hm _ fun a b => rfl)]; rfl
      · show (W i.tau).ξ (inverseTransposeHom₄ (Matrix.GeneralLinearGroup.map i.2.1 (diagonalPadicEmbedding D γ i.1))) _ = _
        rw [em, weyl_dn _ (hm _ fun a b => rfl)]; rfl
    show PiTensorProduct.map (fun i => (W i.tau).ξ (embeddingFactorHom D i (diagonalPadicEmbedding D γ))) (PiTensorProduct.tprod _ f) = _
    rw [PiTensorProduct.map_tprod]
    simp only [key]
    exact MultilinearMap.map_smul_univ _ _ _

theorem wt_eq {lam : RegularWeightTuple D} {V : Type} [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (GL (Fin D.N) D.K) V)
    (hS : SigOfV D lam σ) {l : ArtinGalois.RCt.WeightWithModels D.K D.N} (el : V ≃ₗ[ℂ] (l.δ → ℂ))
    (hl : ∀ γ v p, el (σ γ v) p = ∑ q, l.ent (fun i => Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) γ) p q * el v q)
    [IsTotallyComplex D.K] : l.a = mW lam := by
  obtain ⟨W, e, he1, he2⟩ := hS
  obtain ⟨u, hu, hu0, hev⟩ := sig_eig W
  let y := e.symm ⟨u, hu⟩
  have ey : ((e y : ↥(WeylModuleTensorSpan W)) : AmbientWeightTensorSpace W) = u := by simp [y]
  have hy : el y ≠ 0 := fun h => hu0 <| by
    rw [← ey, show y = 0 from el.map_eq_zero_iff.1 h, map_zero]; rfl
  have hσ : ∀ γ : GL (Fin D.N) D.K, γ.val.BlockTriangular id →
      σ γ y = (∏ τ : D.K →+* ℂ, ∏ a, τ (γ.val a a) ^ mW lam τ a) • y := fun γ hγ => by
    refine e.injective (Subtype.ext ?_)
    rw [he2, he1, ey, hev γ hγ]
    congr 1
    rw [← Fintype.prod_bijective cF bijective_cF (fun i => ∏ a, cF i (γ.val a a) ^ mW lam (cF i) a) _ fun i => rfl]
    simp only [map_prod, map_zpow₀, cF, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      RingEquiv.symm_apply_apply]
  let J := AutomorphicRepresentationsGL.CP D.K ⊕ AutomorphicRepresentationsGL.CP D.K
  let ej : J → (D.K →+* ℂ) := Sum.elim AutomorphicRepresentationsGL.coE fun i => ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i)
  have hej : Function.Bijective ej := by
    refine ⟨?_, fun τ => ?_⟩
    · rintro (i | i) (j | j) h <;> simp only [ej, Sum.elim_inl, Sum.elim_inr, AutomorphicRepresentationsGL.coE] at h
      all_goals have h' := congrArg InfinitePlace.mk h
      all_goals simp only [InfinitePlace.mk_conjugate_eq, InfinitePlace.mk_embedding] at h'
      all_goals obtain rfl := Subtype.ext h'
      · rfl
      · exact absurd h.symm (InfinitePlace.isComplex_iff.1 i.2)
      · exact absurd h (InfinitePlace.isComplex_iff.1 i.2)
      · rfl
    · let i : AutomorphicRepresentationsGL.CP D.K := ⟨InfinitePlace.mk τ, IsTotallyComplex.isComplex _⟩
      rcases InfinitePlace.mk_eq_iff.1 (InfinitePlace.mk_embedding (InfinitePlace.mk τ)) with h | h
      · exact ⟨.inl i, h⟩
      · exact ⟨.inr i, h⟩
  let dd : J → ℕ := Sum.elim l.d l.d'
  let ξ : ∀ j : J, GL (Fin D.N) ℂ →* WeilDeligneTheory.Mat (dd j) ℂ := fun j => match j with
    | .inl i => l.ξ i
    | .inr i => l.ξ' i
  let E : (∀ j, Fin (dd j)) ≃ l.δ :=
    { toFun := fun p i => (p (.inl i), p (.inr i))
      invFun := fun p j => match j with
        | .inl i => (p i).1
        | .inr i => (p i).2
      left_inv := fun p => by funext j; cases j <;> rfl
      right_inv := fun p => rfl }
  refine eig_wt ej hej l.a ξ (fun j => by cases j; exacts [l.hw _, l.hw' _]) (mW lam) (fun p => el y (E p))
    (fun h => hy (funext fun p => by simpa using congrFun h (E.symm p))) fun γ hγ p => ?_
  have := hl γ y (E p)
  rw [hσ γ hγ, map_smul, Pi.smul_apply, smul_eq_mul, ← E.sum_comp] at this
  rw [this]
  refine Finset.sum_congr (Finset.ext fun _ => by simp) fun q _ => congrArg (· * _) ?_
  rw [Fintype.prod_sum_type, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  show _ = l.ξ i _ _ _ * l.ξ' i _ _ _
  congr 2

end ArtinGaloisProofs.WeightsAbovePlaces
