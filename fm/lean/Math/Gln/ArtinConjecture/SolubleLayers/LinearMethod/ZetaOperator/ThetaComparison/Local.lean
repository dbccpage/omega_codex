import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.ThetaComparison.Polynomiality
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.Kernel.Fractions
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.Properties
noncomputable section
open Matrix
namespace ArtinSoluble.L.Op.ThetaComparison
set_option linter.unusedSectionVars false
open Loc
open C.Rec ArtinSoluble.L.Op.Ker
variable {p : ℕ} [Fact p.Prime] {k J : Type} [Field k] [NumberField k] [Fintype J] [DecidableEq J] {𝔈 : Curve p} (Q : Quad p k 𝔈) (s : Bool)

def vecAt {d d'} (A : Bool → Matrix J J ℂ_[p]) (x : Data p J d d') : M p J := (A s).det⁻¹ •
  𝔈.cls s (Q.ι ∘ x.Ψ) (fun z => x.R.eval₂ Q.ι (A (!s) *ᵥ fun i => 𝔈.coord s (!s) (z i))) (linSubst (A s)⁻¹ᵀ (x.P.map Q.ι))

theorem ok_polynomial_entries {d d'} (A : Matrix J J ℂ_[p]) (x : Data p J d d') :
    𝔈.Ok s (Q.ι ∘ x.Ψ) fun z => x.R.eval₂ Q.ι (A *ᵥ fun i => 𝔈.coord s (!s) (z i)) := by
  refine Curve.ok_of_mem_hol ⟨x.cc.smooth.comp _, x.cc.compact.comp_left (map_zero _)⟩ ?_
  simp only [← MvPolynomial.eval_map, ← eval_linSubst]
  induction linSubst A (x.R.map Q.ι) using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.eval_C]; exact Disc.const_mem trivial
  | add P Q h k => simp only [map_add]; exact add_mem h k
  | mul_X P i h => simp only [map_mul, MvPolynomial.eval_X]; exact mul_mem h (𝔈.coord_mem _ _ i)

theorem map_inv' {R S : Type} [Field R] [Field S] (f : R →+* S) (A : Matrix J J R) : A⁻¹.map f = (A.map f)⁻¹ := by
  rw [inv_def, inv_def, ← f.mapMatrix_apply A, ← f.map_det, ← f.map_adjugate]
  ext; simp

theorem pull_vecAt {d d'} {A : Bool → Matrix J J ℂ_[p]} {C : Matrix J J (Q2 p)} (hC : IsUnit C) {E : Bool → Matrix J J ℂ}
    (hE : ∀ t, (E t).map Q.ι = A t * C.map (e2 t)) (x : Data p J d d') : ∃ x' : Data p J d d', 𝔈.pull C (vecAt Q s A x) = x'.vec Q s ∧
      ∀ y u z, x'.fn y u z = (E s).det⁻¹ * x.fn (C *ᵥ y) (u ᵥ* (E s)⁻¹) (E (!s) *ᵥ z) := by
  have c : IsCc (x.Ψ ∘ C.mulVec) := by
    obtain ⟨g, rfl⟩ := hC
    let e : (J → Q2 p) ≃ₜ (J → Q2 p) := ⟨⟨g.val.mulVec, g⁻¹.val.mulVec, fun _ => by simp, fun _ => by simp⟩,
      continuous_const.matrix_mulVec continuous_id, continuous_const.matrix_mulVec continuous_id⟩
    exact ⟨x.cc.smooth.comp_continuous e.continuous, x.cc.compact.comp_homeomorph e⟩
  refine ⟨⟨(E s).det⁻¹ • x.Ψ ∘ C.mulVec, _, _, (Ker.cc _).smul_mem _ c, homog_linSubst (E s)⁻¹ᵀ x.hP, homog_linSubst (E !s) x.hR⟩, ?_,
    fun y u z => by simp [Data.fn, eval_linSubst, mulVec_transpose, mul_assoc]⟩
  rw [vecAt, map_smul, Curve.pull_cls (ok_polynomial_entries Q s _ x) hC, smul_smul, Data.vec, Data.vec_smul Q s c, map_inv₀, Q.ι.map_det, (e2 (p := p) s).map_det,
    RingHom.mapMatrix_apply, AlgHom.mapMatrix_apply, hE, det_mul, mul_inv]
  refine congrArg _ (congrArg₂ (𝔈.cls s _ · ·) (funext fun z => ?_) (MvPolynomial.funext fun u => ?_))
  · rw [eval₂_linSubst, hE, ← mulVec_mulVec]
    refine congrArg (fun u => x.R.eval₂ Q.ι (A (!s) *ᵥ u)) (funext fun i => ?_)
    simp [Curve.coord, Curve.lin, 𝔈.q_smul, mulVec, dotProduct, Finset.mul_sum, mul_left_comm]
  · simp only [eval_linSubst, MvPolynomial.eval_map, eval₂_linSubst, transpose_map, map_inv', hE,
      show C⁻¹.map (e2 s) = (C.map (e2 s))⁻¹ from map_inv' (e2 (p := p) s).toRingHom C, Matrix.mul_inv_rev, transpose_mul, mulVec_mulVec]

section
variable {I : J → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]

theorem det_blocks {R : Type} [CommRing R] (A : ∀ v, Matrix (I v) (I v) R) : (blockDiagonal' A).det = ∏ v, (A v).det := by
  let _ : LinearOrder J := LinearOrder.lift' _ (Fintype.equivFin J).injective
  rw [(blockTriangular_blockDiagonal' A).det_fintype]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← det_submatrix_equiv_self (Equiv.sigmaSubtype i).symm]
  congr 1; ext a b
  exact blockDiagonal'_apply_eq A i a b

theorem blocks_mulVec {R : Type} [CommRing R] (A : ∀ v, Matrix (I v) (I v) R) (u v) :
    (blockDiagonal' A *ᵥ u) ∘ Sigma.mk v = A v *ᵥ u ∘ Sigma.mk v := by
  ext; simp [mulVec, dotProduct, Fintype.sum_sigma, blockDiagonal'_apply]

theorem exists_sigma {d d' : J → ℕ} (A : ∀ v, Bool → Matrix (I v) (I v) ℂ_[p]) (hA : ∀ v, (A v s).det ≠ 0) (x : ∀ v, Data p (I v) (d v) (d' v)) :
    ∃ x' : Data p (Σ v, I v) (∑ v, d v) (∑ v, d' v),
      (∀ a, vecAt Q s (fun t => blockDiagonal' (A · t)) x' a = ∏ v, vecAt Q s (A v) (x v) (subPole (Sigma.mk v) a)) ∧
      ∀ y u z, x'.fn y u z = ∏ v, (x v).fn (y ∘ Sigma.mk v) (u ∘ Sigma.mk v) (z ∘ Sigma.mk v) := by
  have c : IsCc fun y : (Σ v, I v) → Q2 p => ∏ v, (x v).Ψ (y ∘ Sigma.mk v) := by
    refine ⟨?_, .intro ((isCompact_univ_pi fun v => (x v).cc.compact).image (f := fun y (i : Σ v, I v) => y i.1 i.2) (by fun_prop)) fun y =>
      not_imp_comm.1 fun n => ⟨fun v => y ∘ Sigma.mk v, fun v _ => subset_closure (Finset.prod_ne_zero_iff.1 n v (Finset.mem_univ v)), rfl⟩⟩
    rw [← Finset.prod_fn]
    exact Finset.prod_induction _ IsLocallyConstant (fun _ _ h k => h.mul k) .one fun v _ => (x v).cc.smooth.comp_continuous (Pi.continuous_precomp _)
  refine ⟨⟨_, ∏ v, (x v).P.rename (Sigma.mk v), ∏ v, (x v).R.rename (Sigma.mk v), c, .prod _ _ _ fun v _ => (x v).hP.rename_isHomogeneous,
    .prod _ _ _ fun v _ => (x v).hR.rename_isHomogeneous⟩, fun a => ?_, by simp [Data.fn, Finset.prod_mul_distrib, MvPolynomial.eval_rename]⟩
  have i : (blockDiagonal' (A · s))⁻¹ = blockDiagonal' fun v => (A v s)⁻¹ :=
    inv_eq_left_inv (by simp [← blockDiagonal'_mul, hA, ← Pi.one_def])
  have o (v) := ok_polynomial_entries Q s (A v !s) (x v)
  simp only [vecAt, ZeroAtInftyContinuousMap.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_inv_distrib, det_blocks]
  rw [← Curve.cls_sigma o, i, blockDiagonal'_transpose, show Q.ι ∘ _ = _ from funext fun _ => map_prod Q.ι _ _]
  refine congrArg _ (congrArg₂ (𝔈.cls s _ · · a) (funext fun z => ?_) (MvPolynomial.funext fun u => ?_))
  · simp only [MvPolynomial.eval₂_prod, MvPolynomial.eval₂_rename, blocks_mulVec]; rfl
  · simp only [map_prod, eval_linSubst, MvPolynomial.eval_rename, MvPolynomial.map_rename, blocks_mulVec]

end

variable {K : PField p} [FiniteDimensional ℚ_[p] K] {N : ℕ} (F : Model 𝔈 K) {𝒱 : Weight N} {w : Emb p K → ℤ} {s}

theorem exists_local (hw : ∀ σ i, 1 ≤ 𝒱.wt i + w σ ↔ side σ = s) {Φ : GL (Fin N) K → ℂ} (hΦ : IsCc Φ) (a b : Emb p K → 𝒱.d) :
    ∃ (d d' : ℕ) (x : Data p (F.Idx N) d d'), d = ∑ i, (deg 𝒱 (w (F.emb (s, i))) - N * N) ∧ d' = ∑ i, -deg 𝒱 (w (F.emb (!s, i))) ∧
      vecAt Q s (F.jac · N) x = F.tM s 𝒱 (algHom w) (Q.ι ∘ Φ) a b ∧
      ∀ l (U Z : Fin F.a → Matrix (Fin N) (Fin N) ℂ), (IsUnit l → ∀ i, (Z i).det ≠ 0) →
        x.fn (F.vec l) (fun i => U i.1 i.2.2 i.2.1) (fun i => Z i.1 i.2.1 i.2.2) = ext0 Φ l *
          ((∏ i, fin 𝒱 (w (F.emb (s, i))) (U i) (a (F.emb (s, i))) (b (F.emb (s, i)))) *
            ∏ i, offTypeSymbol 𝒱 (w (F.emb (!s, i))) (Z i) (a (F.emb (!s, i))) (b (F.emb (!s, i)))) := by
  choose n f hn hf ef using fun i => exists_fin 𝒱 (w := w (F.emb (s, i))) (by simp [hw]) (a (F.emb (s, i))) (b (F.emb (s, i)))
  choose m g hm hg eg using fun i => exists_offTypeSymbol 𝒱 (w := w (F.emb (!s, i))) (by simp [hw]) (a (F.emb (!s, i))) (b (F.emb (!s, i)))
  have c := LocalModelProperties.isCc_extendByZeroFromUnits hΦ
  have v (l : Matrix (Fin N) (Fin N) K) : F.vecHomeo.symm (F.vec l) = l := F.vecHomeo.symm_apply_apply l
  refine ⟨_, _, ⟨ext0 Φ ∘ F.vecHomeo.symm, ∏ i, (f i).rename fun e => (i, e.2, e.1), ∏ i, (g i).rename fun e => (i, e),
    ⟨c.smooth.comp_continuous F.vecHomeo.symm.continuous, c.compact.comp_homeomorph _⟩, .prod _ _ _ fun i _ => (hf i).rename_isHomogeneous,
    .prod _ _ _ fun i _ => (hg i).rename_isHomogeneous⟩, by simp only [Nat.cast_sum, hn], by simp only [Nat.cast_sum, hm], ?_, fun l U Z h => ?_⟩
  swap
  · simp only [Data.fn, Function.comp_apply, v, map_prod, MvPolynomial.eval_rename]
    by_cases u : IsUnit l
    · simp only [← ef _ (.id ℂ), ← eg _ (.id ℂ) _ (h u _)]; rfl
    · simp only [LocalModelProperties.extendByZeroFromUnits_of_not_isUnit Φ u, zero_mul]
  have e : ext0 (Q.ι ∘ Φ) = (Q.ι ∘ ext0 Φ ∘ F.vecHomeo.symm) ∘ F.vec :=
    LocalModelProperties.extendByZeroFromUnits_eq (by simp [v, LocalModelProperties.extendByZeroFromUnits_val]) fun l u => by simp [v, LocalModelProperties.extendByZeroFromUnits_of_not_isUnit Φ u]
  rw [vecAt, ← Model.cls_eq (ok_polynomial_entries Q s _ _), ← e, Model.tM, sm, (isAlg_algHom w).2, div_self',
    show (fun g : GL (Fin N) K => (Q.ι ∘ Φ) g / ((1 : Kˣ →ₜ* ℂ_[p]ˣ) g.det : ℂ_[p])) = Q.ι ∘ Φ from funext fun _ => div_one _]
  refine DFunLike.congr ?_ (MvPolynomial.funext fun u => ?_)
  · let D : (𝔈.disc (F.Idx N)).hol := ∏ i, det (.of fun r c => ⟨_, F.coord_mem s (F.emb (!s, i)) r c⟩)
    have hD (z) : D.1 z = ∏ i, (F.coord s (F.emb (!s, i)) z).det := by
      let φ : (𝔈.disc (F.Idx N)).hol →+* ℂ_[p] := ⟨⟨⟨(·.1 z), rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩
      exact (map_prod φ _ _).trans (Fintype.prod_congr _ _ fun i => φ.map_det _)
    refine (Model.ok_ext0_num ⟨hΦ.smooth.comp _, hΦ.compact.comp_left (map_zero Q.ι)⟩ _ _).congr_right D.2 (fun l h => ?_) fun z h => ?_
    · obtain ⟨l, rfl⟩ := not_imp_comm.1 (LocalModelProperties.extendByZeroFromUnits_of_not_isUnit _) h
      simp [hD, F.coord_pt, Finset.prod_eq_zero_iff, LocalModelProperties.det_at_ne]
    have : (F.jac (!s) N *ᵥ fun i => 𝔈.coord s (!s) (z i)) = fun i => F.coord s (F.emb (!s, i.1)) z i.2.1 i.2.2 := funext fun i => by
      rw [mulVec, dotProduct, Fintype.sum_prod_type]; simp [Model.jac, F.coord_eq_sum]
    rw [hD, Finset.prod_ne_zero_iff] at h
    simp only [this, MvPolynomial.eval₂_prod, MvPolynomial.eval₂_rename, Model.num, LocalModelProperties.eval_poly]
    exact Finset.prod_congr rfl fun i m => (eg i Q.ι _ (h i m)).trans (mul_comm _ _)
  · simp only [Model.weightDetPolynomial, map_prod, MvPolynomial.map_rename, MvPolynomial.eval_rename]
    refine Fintype.prod_congr _ _ fun i => ?_
    obtain ⟨A, hA⟩ : ∃ A : Matrix (Fin N) (Fin N) ℂ_[p], (u ∘ fun e : Fin N × Fin N => (i, e.2, e.1)) = fun e => A e.1 e.2 :=
      ⟨.of fun r c => u (i, c, r), rfl⟩
    rw [hA, map_mul, LocalModelProperties.eval_poly, MvPolynomial.eval_map, ef, map_pow, RingHom.map_det, mvPolynomialX_mapMatrix_eval]
    exact mul_comm _ _

end ArtinSoluble.L.Op.ThetaComparison
