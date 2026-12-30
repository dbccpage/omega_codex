import Gln.ArtinConjecture.AllFields.EveryField.Operators.TameConstantTerm.LocalVectorProduct
import Gln.ArtinConjecture.AllFields.EveryField.Operators.TameConstantTerm.Coordinates
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 2000
noncomputable section
open scoped Classical
open Matrix Filter NumberField Function IsLocalRing
namespace ArtinAllFields.EF.Op
open Ch ArtinAllFields.Cx
open ArtinSoluble.L.Loc (Curve Model Z2)
open ArtinSoluble.L.Op (Quad Periods Idx Good)
open ArtinSoluble.C.Rec (Pole)
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈} {K : IntermediateField ℚ ArtinSoluble.Qb} [NumberField K] [Algebra k K]
  {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → ArtinSoluble.L.PField p} [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {F : ∀ v, Model 𝔈 (𝒦 v)} {N a b : ℕ}
  [NeZero N] [NeZero a] [NeZero b]

namespace Tm
attribute [-simp] Module.Basis.equivFun_symm_apply Module.Basis.equivFun_apply mem_co
variable {R : Type} [CommRing R]

section
variable {K J L I : Type} [Field K] [Algebra k K] [Fintype J] [DecidableEq J] [Fintype L] [DecidableEq L] [Nontrivial L] [Fintype I] [DecidableEq I]
  (o : J ≃ L ⊕ I ⊕ I) (e : Module.Basis L k (SquareMatrix₁₃ a K × SquareMatrix₁₃ b K)) (f : Module.Basis I k (Matrix (Fin a) (Fin b) K)) (q : k)

structure Adapted (B : Module.Basis J k (SquareMatrix₁₃ (a + b) K)) (𝔯 : CurvedCycle.Rad k L I) : Prop where
  ne : q ≠ 0
  eq : ∀ w : L ⊕ I ⊕ I → k, B.equivFun.symm (w ∘ o) = blk (fromBlocks (e.equivFun.symm (w ∘ .inl)).1 (q • f.equivFun.symm ((w ∘ .inr) ∘ .inl))
    (f.equivFun.symm ((w ∘ .inr) ∘ .inr))ᵀ (e.equivFun.symm (w ∘ .inl)).2)
  α : ∀ i c, 𝔯.α i *ᵥ c = q⁻¹ • f.equivFun (f i * (e.equivFun.symm c).2)
  β : ∀ i c, 𝔯.β i *ᵥ c = e.equivFun (f i * (f.equivFun.symm c)ᵀ, 0)

theorem exists_adapted (q0 : q ≠ 0) : ∃ B 𝔯, Adapted o e f q B 𝔯 := by
  have ex {A B : Type} [Fintype A] (g : (A → k) → B → k) (h : IsLinearMap k g) : ∃ C : Matrix B A k, ∀ c, C *ᵥ c = g c := ⟨_, h.mk'.toMatrix'_mulVec⟩
  choose α hα using fun i => ex (fun c => q⁻¹ • f.equivFun (f i * (e.equivFun.symm c).2)) ⟨by simp [Matrix.mul_add], fun c _ => by simp [smul_comm c q⁻¹]⟩
  choose β hβ using fun i => ex (fun c => e.equivFun (f i * (f.equivFun.symm c)ᵀ, 0))
    ⟨fun _ _ => by rw [← map_add]; simp [Matrix.mul_add], fun _ _ => by rw [← map_smul]; simp⟩
  let Θ : (L ⊕ I ⊕ I → k) ≃ₗ[k] Matrix (Fin a ⊕ Fin b) (Fin a ⊕ Fin b) K :=
    { toFun := fun w => fromBlocks (e.equivFun.symm (w ∘ .inl)).1 (q • f.equivFun.symm ((w ∘ .inr) ∘ .inl)) (f.equivFun.symm ((w ∘ .inr) ∘ .inr))ᵀ (e.equivFun.symm (w ∘ .inl)).2
      invFun := fun x => Sum.elim (e.equivFun (x.toBlocks₁₁, x.toBlocks₂₂)) (Sum.elim (f.equivFun (q⁻¹ • x.toBlocks₁₂)) (f.equivFun x.toBlocks₂₁ᵀ))
      map_add' := by simp [Pi.add_comp, fromBlocks_add]
      map_smul' := fun c _ => by simp [Pi.smul_comp, fromBlocks_smul, smul_comm c q]
      left_inv := fun _ => by simp [q0]
      right_inv := fun _ => by simp [q0, fromBlocks_toBlocks] }
  refine ⟨.ofEquivFun ((LinearEquiv.funCongrLeft k k o).symm ≪≫ₗ Θ ≪≫ₗ blk.toLinearEquiv.restrictScalars k).symm,
    ⟨α, β, fun i j => ext_iff_mulVec.2 fun c => by rw [← mulVec_mulVec, hα, hβ]; simp⟩, q0, fun w => ?_, hα, hβ⟩
  rw [Module.Basis.equivFun_ofEquivFun]
  exact congrArg (fun x => blk (Θ x)) ((LinearEquiv.funCongrLeft k k o).symm_apply_apply w)

variable {o e f q} {B : Module.Basis J k (SquareMatrix₁₃ (a + b) K)} {𝔯 : CurvedCycle.Rad k L I} (h : Adapted o e f q B 𝔯)
include h

theorem Adapted.up (l y) : B.equivFun.symm (up o l y) = tri (e.equivFun.symm l) (q • f.equivFun.symm y) := by simp [Tm.up, h.eq, tri]

theorem Adapted.ν {γ : Matrix J J k} {m} (hγ : ∀ l, γ *ᵥ B.equivFun l = B.equivFun (tri 1 (f.equivFun.symm m) * l)) : γ = (1 + 𝔯.ν m).submatrix o o := by
  refine ext_iff_mulVec.2 ((o.injective.surjective_comp_right (γ := k)).forall.2 fun w => B.equivFun.symm.injective ?_)
  have := hγ (B.equivFun.symm (w ∘ o))
  have n : 𝔯.ν m *ᵥ w = Sum.elim (∑ i, m i • 𝔯.β i *ᵥ (w ∘ .inr) ∘ .inr) (Sum.elim (∑ i, m i • 𝔯.α i *ᵥ w ∘ .inl) 0) := by
    simp only [CurvedCycle.Rad.ν, sum_mulVec, smul_mulVec]
    ext (_ | _ | _) <;> simp [mulVec, dotProduct]
  rw [LinearEquiv.apply_symm_apply] at this
  rw [this, submatrix_mulVec_equiv, comp_assoc, o.self_comp_symm, comp_id, h.eq, h.eq, tri, ← map_mul, add_mulVec, n, f.equivFun_symm_apply m]
  simp [fromBlocks_multiply, Pi.add_comp, h.α, h.β, Prod.fst_sum, Prod.snd_sum, Matrix.sum_mul, Finset.smul_sum, smul_comm q (m _), h.ne]

theorem Adapted.sub {T : Set L} (n : T ≠ ∅) : (above k (e '' T)).comap B.equivFun.symm.toLinearMap = co k (zs o T) := by
  refine Submodule.ext ((o.injective.surjective_comp_right (γ := k)).forall.2 fun w => ?_)
  have mem (u) : e.equivFun.symm u ∈ Submodule.span k (e '' T) ↔ ∀ j ∉ T, u j = 0 := by
    obtain ⟨x, rfl⟩ := e.equivFun.surjective u
    rw [LinearEquiv.symm_apply_apply, e.mem_span_image, Finsupp.support_subset_iff]; rfl
  rw [Submodule.mem_comap, LinearEquiv.coe_coe, h.eq, mem_above, mem_coordSubspace_iff_coords_eq_zero]
  simp [tri, mt Set.eq_empty_of_forall_notMem n, ← and_assoc, mem, eq_comm (a := (0 : Matrix _ _ K)), funext_iff]
end

variable (F a b) in
def oo : Idx F (a + b) ≃ (Idx F a ⊕ Idx F b) ⊕ LocalVectorIndex F a b ⊕ LocalVectorIndex F a b where
  toFun | ⟨v, i, r, c⟩ => match finSumFinEquiv.symm r, finSumFinEquiv.symm c with
    | .inl r, .inl c => .inl (.inl ⟨v, i, r, c⟩)
    | .inr r, .inr c => .inl (.inr ⟨v, i, r, c⟩)
    | .inl r, .inr c => .inr (.inl ⟨v, i, r, c⟩)
    | .inr r, .inl c => .inr (.inr ⟨v, i, c, r⟩)
  invFun
    | .inl (.inl ⟨v, i, r, c⟩) => ⟨v, i, r.castAdd b, c.castAdd b⟩
    | .inl (.inr ⟨v, i, r, c⟩) => ⟨v, i, r.natAdd a, c.natAdd a⟩
    | .inr (.inl ⟨v, i, r, c⟩) => ⟨v, i, r.castAdd b, c.natAdd a⟩
    | .inr (.inr ⟨v, i, c, r⟩) => ⟨v, i, r.natAdd a, c.castAdd b⟩
  left_inv := fun ⟨v, i, r, c⟩ => by induction r using Fin.addCases <;> induction c using Fin.addCases <;> simp
  right_inv := by rintro ((⟨v, i, r, c⟩ | ⟨v, i, r, c⟩) | ⟨v, i, r, c⟩ | ⟨v, i, r, c⟩) <;> simp

theorem component_reindex_eq_fromBlocks (w : _ → R) (v i) : at' (w ∘ oo F a b) v i =
    blk (fromBlocks (at' ((w ∘ .inl) ∘ .inl) v i) (at' ((w ∘ .inr) ∘ .inl) v i) (at' ((w ∘ .inr) ∘ .inr) v i)ᵀ (at' ((w ∘ .inl) ∘ .inr) v i)) := by
  ext r c; induction r using Fin.addCases <;> induction c using Fin.addCases <;> simp [at', oo, blk]

def at2 (u : Idx F a ⊕ Idx F b → R) (v) (i : Fin (F v).a) : SquareMatrix₁₃ a R × SquareMatrix₁₃ b R := (at' (u ∘ .inl) v i, at' (u ∘ .inr) v i)

theorem at_up (u : _ → R) (v) : at' (up (oo F a b) u 0) v = fun i => tri (at2 u v i) 0 := funext (component_reindex_eq_fromBlocks _ v)

variable (𝔰 : Stage Q K F) (s : Bool) {e : Module.Basis (Idx F a ⊕ Idx F b) k (SquareMatrix₁₃ a K × SquareMatrix₁₃ b K)} {f : Module.Basis (LocalVectorIndex F a b) k (Matrix (Fin a) (Fin b) K)} {q : k}
  {B : Module.Basis (Idx F (a + b)) k (SquareMatrix₁₃ (a + b) K)} {𝔯 : CurvedCycle.Rad k (Idx F a ⊕ Idx F b) (LocalVectorIndex F a b)} (h : Adapted (oo F a b) e f q B 𝔯)

variable (a b) in
abbrev em2 := two (em a a 𝔰 s) (em b b 𝔰 s)

include h
theorem Adapted.matrixInBasis_eq_fromBlocks_submatrix : mx (em _ _ 𝔰 s) B =
    (fromBlocks (mx (em2 a b 𝔰 s) e) 0 0 (fromBlocks (sg Q s q • mx (em a b 𝔰 s) f) 0 0 (mx (em a b 𝔰 s) f))).submatrix (oo F a b) (oo F a b) := by
  refine ext_rat (sg Q s) (((oo F a b).injective.surjective_comp_right (γ := k)).forall.2 fun w => at_ext fun v i => ?_)
  rw [matrixInBasis_mulVec, h.eq, submatrix_mulVec_equiv, comp_assoc (sg Q s), comp_assoc w (oo F a b), Equiv.self_comp_symm, comp_id, component_reindex_eq_fromBlocks, at_em]
  simp only [fromBlocks_mulVec, zero_mulVec, add_zero, zero_add, smul_mulVec, comp_assoc (sg Q s), matrixInBasis_mulVec, ← LinearMap.map_smulₛₗ, Sum.elim_comp_inl, Sum.elim_comp_inr]
  exact congrArg blk (fromBlocks_map _ _ _ _ (eb 𝔰 s v i))

variable {𝔰 s} {x : Dat p (Idx F (a + b))} {T : ∀ v, DominantFunction (F v) (a + b)} (d : DatOn s (em _ _ 𝔰) B x (tΨ 𝔰 T) (tP T) (tR T))
include d

theorem Adapted.eval_P_mul_det_eq_prod {u U} (hU : U ᵥ* mx (em2 a b 𝔰 s) e = sg Q s ∘ u) :
    sg Q s q ^ Fintype.card (LocalVectorIndex F a b) * (mx (em2 a b 𝔰 s) e).det * (x.P.eval (Tm.up (oo F a b) (sg Q s ∘ u) 0) * sg Q s (of fun i => (𝔯.β i)ᵀ *ᵥ u).det) =
      ∏ v, evalAt (T v).P (fun i => tri (at2 U v i) 0) * ∏ i, (at2 U v i).1.det ^ b := by
  have pp := d.P (Tm.up (oo F a b) U 0)
  rw [show Tm.up (oo F a b) U 0 ᵥ* _ = Tm.up (oo F a b) (sg Q s ∘ u) 0 by
    rw [h.matrixInBasis_eq_fromBlocks_submatrix, submatrix_vecMul_equiv]; simp [Tm.up, comp_assoc, vecMul_fromBlocks, hU], h.matrixInBasis_eq_fromBlocks_submatrix] at pp
  simp only [det_submatrix_equiv_self, det_fromBlocks_zero₂₁, det_smul, tP, at_up] at pp
  have : (sg Q s).mapMatrix (of fun i => (𝔯.β i)ᵀ *ᵥ u) = (mx (em a b 𝔰 s) f)ᵀ * (km (n := b) (fun v i => (at2 U v i).1) (fun _ _ => 1) * mx (em a b 𝔰 s) f) := by
    ext i j
    have c := h.β i (Pi.single j 1)
    rw [mulVec_single_one, show f.equivFun.symm (Pi.single j 1) = f j by simp [f.equivFun_symm_apply]] at c
    change sg Q s ((𝔯.β i).col j ⬝ᵥ u) = em a b 𝔰 s (f i) ⬝ᵥ km _ _ *ᵥ em a b 𝔰 s (f j)
    have dot {m n} (u w : LocalVectorIndex F m n → ℂ_[p]) : u ⬝ᵥ w = ∑ v, ∑ i, (at' u v i * (at' w v i)ᵀ).trace := by
      simp only [dotProduct, Fintype.sum_sigma, Fintype.sum_prod_type]; rfl
    rw [dotProduct_comm, RingHom.map_dotProduct, ← hU, ← dotProduct_mulVec, matrixInBasis_mulVec, c, LinearEquiv.symm_apply_apply, dotProduct_block]
    simp only [two, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_comp_inl, Sum.elim_comp_inr, map_zero, dotProduct_zero, add_zero]
    simp only [dot, component_blockKronecker_mulVec, at_em, Matrix.map_mul, transpose_one, Matrix.mul_one, at2]
    refine Fintype.sum_congr _ _ fun v => Fintype.sum_congr _ _ fun i => ?_
    rw [← trace_transpose]; simp only [transpose_mul, transpose_transpose, transpose_map, Matrix.mul_assoc]
  rw [Finset.prod_mul_distrib, ← pp, RingHom.map_det, this]
  simp only [det_mul, det_transpose, det_blockKronecker, det_one, one_pow, mul_one]; ring

theorem Adapted.eval_R_mul_det_eq_prod {z Z} (hZ : mx (em2 a b 𝔰 !s) e *ᵥ sg Q (!s) ∘ z = Z) :
    sg Q (!s) q ^ Fintype.card (LocalVectorIndex F a b) * (x.R.eval (Tm.up (oo F a b) (sg Q (!s) ∘ z) 0) * sg Q (!s) (of fun i => 𝔯.α i *ᵥ z).det) =
      ∏ v, evalAt (T v).R (fun i => tri (at2 Z v i) 0) * ∏ i, (at2 Z v i).2.det ^ a := by
  rw [d.R, show mx _ B *ᵥ _ = Tm.up (oo F a b) Z 0 by
    rw [h.matrixInBasis_eq_fromBlocks_submatrix, submatrix_mulVec_equiv]; simp [Tm.up, comp_assoc, fromBlocks_mulVec, hZ], Finset.prod_mul_distrib, mul_left_comm]
  simp only [tR, at_up]
  have u := isUnit_em 𝔰 (!s) B
  simp only [isUnit_iff_isUnit_det, h.matrixInBasis_eq_fromBlocks_submatrix, det_submatrix_equiv_self, det_fromBlocks_zero₂₁, IsUnit.mul_iff] at u
  have t : q • (of fun i => 𝔯.α i *ᵥ z) = (f.toMatrix fun i => f i * (e.equivFun.symm z).2)ᵀ := by
    simp only [h.α]; exact funext fun i => smul_inv_smul₀ h.ne _
  have c : mx (em a b 𝔰 !s) (fun i => f i * (e.equivFun.symm z).2) = km (m := a) (fun _ _ => 1) (fun v i => (at2 Z v i).2ᵀ) * mx (em a b 𝔰 !s) f := by
    refine Matrix.ext fun i j => congrFun (?_ : em a b 𝔰 (!s) _ = km _ _ *ᵥ em a b 𝔰 (!s) (f j)) i
    refine at_ext fun v i => ?_
    simp only [component_blockKronecker_mulVec, at_em, Matrix.map_mul, Matrix.one_mul, ← hZ, matrixInBasis_mulVec]; rfl
  refine congrArg _ (u.2.2.mul_left_cancel ?_)
  rw [← map_pow, ← map_mul, ← det_smul, t, det_transpose, RingHom.map_det, ← det_mul, RingHom.mapMatrix_apply, matrixInBasis_mul_toMatrix, c, det_mul, det_blockKronecker, mul_comm]
  simp only [det_one, one_pow, one_mul, det_transpose]

end ArtinAllFields.EF.Op.Tm
