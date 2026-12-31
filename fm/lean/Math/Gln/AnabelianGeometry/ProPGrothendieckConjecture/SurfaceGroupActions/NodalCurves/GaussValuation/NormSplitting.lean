import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.GaussValuation.ConstantReduction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.GaussValuation.Statement

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open scoped Classical
section
variable {e ι : Type} [Field e] [Fintype ι] (F : ι → Type) [∀ i, Field (F i)] [∀ i, Algebra e (F i)] [∀ i, FiniteDimensional e (F i)]
def PiSplitAtAlgEquiv (i : ι) : (∀ j, F j) ≃ₐ[e] F i × ∀ j : {j // j ≠ i}, F j :=
  { Equiv.piSplitAt i F with map_mul' := fun _ _ => rfl, map_add' := fun _ _ => rfl, commutes' := fun _ => rfl }
theorem algebraNorm_pi_eq_prod (x : ∀ j, F j) : Algebra.norm e x = ∏ i, Algebra.norm e (x i) := by
  conv_lhs => rw [← Finset.univ_prod_mulSingle x, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h1 : PiSplitAtAlgEquiv (e := e) F i (Pi.mulSingle i (x i)) = (x i, 1) :=
    Prod.ext (Pi.mulSingle_eq_same i (x i)) (funext fun j => Pi.mulSingle_eq_of_ne j.2 (x i))
  have h2 : Algebra.lmul e _ ((x i, 1) : F i × ∀ j : {j // j ≠ i}, F j) = LinearMap.prodMap (Algebra.lmul e _ (x i)) LinearMap.id :=
    LinearMap.ext fun y => Prod.ext rfl (one_mul y.2)
  rw [← Algebra.norm_eq_of_algEquiv (PiSplitAtAlgEquiv (e := e) F i), h1, Algebra.norm_apply, h2, LinearMap.det_prodMap, LinearMap.det_id, mul_one, Algebra.norm_apply]
theorem algebraTrace_pi_eq_sum (x : ∀ j, F j) : Algebra.trace e _ x = ∑ i, Algebra.trace e _ (x i) := by
  conv_lhs => rw [← Finset.univ_sum_single x, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : PiSplitAtAlgEquiv (e := e) F i (Pi.single i (x i)) = (x i, 0) :=
    Prod.ext (Pi.single_eq_same i (x i)) (funext fun j => Pi.single_eq_of_ne j.2 (x i))
  rw [← Algebra.trace_eq_of_algEquiv (PiSplitAtAlgEquiv (e := e) F i), h1, Algebra.trace_prod_apply, map_zero, add_zero]
end
section
variable {K k : Type} [Field K] [Field k] {O : ValuationSubring K} {π : K → k} (h : IsResidueMap₂ O π) (c ρ : K)
def GaussReductionGraph : Subring (RatFunc K × RatFunc k) where
  carrier := {p | G0 O π c ρ p.1 p.2}
  mul_mem' := h.g0_mul
  add_mem' := h.g0_add
  neg_mem' := h.g0_neg
  zero_mem' := h.g0_zero
  one_mem' := by simpa [h.one] using h.g0_C (c := c) (ρ := ρ) O.one_mem
include h
theorem gaussReduction_det_and_trace {n : ℕ} (A : Matrix (Fin n) (Fin n) (RatFunc K)) (A' : Matrix (Fin n) (Fin n) (RatFunc k)) (hA : ∀ i l, G0 O π c ρ (A i l) (A' i l)) :
    G0 O π c ρ A.det A'.det ∧ G0 O π c ρ A.trace A'.trace := by
  let N : Matrix (Fin n) (Fin n) (GaussReductionGraph h c ρ) := Matrix.of fun i l => ⟨(A i l, A' i l), hA i l⟩
  have e1 : (N.det.1).1 = A.det := ((RingHom.fst _ _).comp (GaussReductionGraph h c ρ).subtype).map_det N
  have e2 : (N.det.1).2 = A'.det := ((RingHom.snd _ _).comp (GaussReductionGraph h c ρ).subtype).map_det N
  have e3 : (N.trace.1).1 = A.trace := map_sum ((RingHom.fst _ _).comp (GaussReductionGraph h c ρ).subtype) _ _
  have e4 : (N.trace.1).2 = A'.trace := map_sum ((RingHom.snd _ _).comp (GaussReductionGraph h c ρ).subtype) _ _
  exact ⟨e1 ▸ e2 ▸ N.det.2, e3 ▸ e4 ▸ N.trace.2⟩
end
theorem ga2_of_ga1_gb3 (H1 : GaussValueGroupApproximation) (H3 : DegreesAndIntegralBasis) : GaussValuationsDefectless := by
  intro K _ _ _ k _ _ _ O π h M I c ρ Φ hρ j
  obtain ⟨-, -, a3, a4⟩ := H1 K k O π h M I c ρ Φ hρ
  obtain ⟨b1, b2, b, hb⟩ := H3 K k O π h M I c ρ Φ hρ j
  refine ⟨b1, b2, ⟨b, hb⟩, fun f hf => ?_⟩
  let red : M.F → ∀ v : {v // Φ.i v = j}, (Φ.F v).F := fun g v => Φ.r v g
  have hbl : ∀ l v, Φ.i v = j → b l ∈ Φ.R v := fun l => (hb _).1.2 fun m => by
    rw [b.repr_self, Finsupp.single_apply]
    split_ifs
    · exact ⟨_, (GaussReductionGraph h (c j) (ρ j)).one_mem⟩
    · exact ⟨_, h.g0_zero⟩
  have key : ∀ g (u' : Fin M.deg → RatFunc k), (∀ l, G0 O π (c j) (ρ j) (b.repr g l) (u' l)) → red g = ∑ l, u' l • red (b l) := fun g u' hu => by
    funext ⟨v, hv⟩
    subst hv
    have t := fun l => (a4 v _ _).1 (hu l)
    rw [Finset.sum_apply]
    change Φ.r v g = ∑ l, u' l • Φ.r v (b l)
    conv_lhs => rw [← b.sum_repr g]
    simp only [Algebra.smul_def]
    rw [(Φ.rs v).sum _ _ fun l _ => mul_mem (t l).1 (hbl l v rfl)]
    exact Finset.sum_congr rfl fun l _ => by rw [(Φ.rs v).mul _ (t l).1 _ (hbl l v rfl), (t l).2]
  have hs : ⊤ ≤ Submodule.span (RatFunc k) (Set.range fun l => red (b l)) := fun y _ => by
    obtain ⟨g, hg⟩ := a3 j fun v => if hv : Φ.i v = j then y ⟨v, hv⟩ else 0
    choose u' hu using (hb g).1.1 fun v hv => (hg v hv).1
    have : y = red g := funext fun v => ((hg v v.2).2.trans (dif_pos v.2)).symm
    rw [this, key g u' hu]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  have hc : Fintype.card (Fin M.deg) = Module.finrank (RatFunc k) (∀ v : {v // Φ.i v = j}, (Φ.F v).F) := by
    rw [Fintype.card_fin, Module.finrank_pi_fintype, ← b1]
    exact Finset.sum_subtype _ (by simp) fun v => (Φ.F v).deg
  let b' := basisOfTopLeSpanOfCardEqFinrank _ hs hc
  have hb' : ∀ l, b' l = red (b l) := fun l => congrFun (coe_basisOfTopLeSpanOfCardEqFinrank _ hs hc) l
  have hm : ∀ i l, G0 O π (c j) (ρ j) (Algebra.leftMulMatrix b f i l) (Algebra.leftMulMatrix b' (red f) i l) := fun i l => by
    choose u' hu using (hb (f * b l)).1.1 fun v hv => mul_mem (hf v hv) (hbl l v hv)
    have e : red f * b' l = red (f * b l) := by
      rw [hb']; exact funext fun v => ((Φ.rs v).mul _ (hf v v.2) _ (hbl l v v.2)).symm
    rw [Algebra.leftMulMatrix_eq_repr_mul, Algebra.leftMulMatrix_eq_repr_mul, e, key _ u' hu]
    simp only [← hb']
    rw [b'.repr_sum_self]
    exact hu i
  have := gaussReduction_det_and_trace h _ _ _ _ hm
  rw [← Algebra.norm_eq_matrix_det, ← Algebra.norm_eq_matrix_det, ← Algebra.trace_eq_matrix_trace, ← Algebra.trace_eq_matrix_trace, algebraNorm_pi_eq_prod, algebraTrace_pi_eq_sum] at this
  rw [Finset.prod_subtype (p := fun v => Φ.i v = j) _ (by simp), Finset.sum_subtype (p := fun v => Φ.i v = j) _ (by simp)]
  exact this
end ProPGrothendieck.NodalCurveReduction
