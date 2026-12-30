import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.CommonKernel
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.ProperCurves.RowIdentity
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.ProperCurves.CohomologyCoordinates
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.ProperCurves.FirstOrderTerm
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.ProperCurves.CocycleFamily
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.ProperCurves.EqualKernels
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.Weights.Determinant
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.DiscBounds.TateWeightVectors

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter PowerSeries ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Matrix Pointwise
theorem y0_max {C T U : Type} [Field C] {r : ℕ} (F : T → U → Fin r → C) (h : ∃ t u k, F t u k ≠ 0) : ∃ (n : ℕ) (t : T) (u : Fin (n + 1) → U) (J : Fin (n + 1) → Fin r),
    (Matrix.of fun a b => F t (u a) (J b)).det ≠ 0 ∧ ∀ t (u : Fin (n + 2) → U) (J : Fin (n + 2) → Fin r), (Matrix.of fun a b => F t (u a) (J b)).det = 0 := by
  by_contra! H
  have k : ∀ n, ∃ (t : T) (u : Fin (n + 1) → U) (J : Fin (n + 1) → Fin r), (Matrix.of fun a b => F t (u a) (J b)).det ≠ 0 := fun n => by
    induction n with
    | zero => obtain ⟨t, u, k, h⟩ := h; exact ⟨t, fun _ => u, fun _ => k, by simpa using h⟩
    | succ n ih => obtain ⟨t, u, J, a⟩ := ih; exact H n t u J a
  obtain ⟨t, u, J, a⟩ := k r
  obtain ⟨b, c, n, e⟩ := Fintype.exists_ne_map_eq_of_card_lt J (by simp)
  exact a (Matrix.det_zero_of_column_eq n fun _ => by simp [e])
theorem y0_spec {B C U : Type} [CommRing B] [IsDomain B] [Field C] (ev : B →+* C) {r n : ℕ} (F : U → Fin r → B) (u : Fin n → U) (J : Fin n → Fin r) (d : (Matrix.of fun a b => ev (F (u a) (J b))).det ≠ 0)
    (z : ∀ (u : Fin (n + 1) → U) (J : Fin (n + 1) → Fin r), (Matrix.of fun a b => F (u a) (J b)).det = 0) {c : B} (c0 : c ≠ 0) {w : Fin r → B} (m : c • w ∈ Submodule.span B (Set.range F))
    {v : Fin r → C} (o : ∀ a, ∑ k, v k * ev (F a k) = 0) : ∑ k, v k * ev (w k) = 0 := by
  let M : (Fin r → B) → Fin r → Matrix (Fin (n + 1)) (Fin (n + 1)) B := fun w k => .of fun a b => (Fin.cons w (F ∘ u) : _ → Fin r → B) a ((Fin.cons k J : _ → Fin r) b)
  have e1 : ∀ w k, (M w k).det = ∑ b : Fin (n + 1), (-1) ^ (b : ℕ) * w ((Fin.cons k J : _ → Fin r) b) * ((M 0 k).submatrix .succ b.succAbove).det := fun w k => Matrix.det_succ_row_zero _
  have e2 : ∀ k, (M w k).det = 0 := fun k => by
    have : ∀ w ∈ Submodule.span B (Set.range F), (M w k).det = 0 := fun w m => by
      induction m using Submodule.span_induction with
      | mem x o =>
        obtain ⟨a, rfl⟩ := o
        convert z (Fin.cons a u) (Fin.cons k J) using 2
        ext b b'
        cases b using Fin.cases <;> rfl
      | zero => simp [e1]
      | add x y _ _ a b => rw [e1] at a b ⊢; simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib, a, b, add_zero]
      | smul g x _ a => rw [e1] at a ⊢; simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ g, mul_assoc g, ← Finset.mul_sum, a, mul_zero]
    have a := this _ m
    rw [e1] at a ⊢
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, mul_assoc c, ← Finset.mul_sum] at a
    exact (mul_eq_zero.1 a).resolve_left c0
  let G : Fin (n + 1) → B := fun a => (Matrix.of fun a' b => (Fin.cons w (F ∘ u) : _ → Fin r → B) (a.succAbove a') (J b)).det
  have e3 : ∀ k, ev (w k) * ev (G 0) + ∑ a : Fin n, (-1) ^ (a + 1 : ℕ) * ev (F (u a) k) * ev (G a.succ) = 0 := fun k => by
    have : ∑ a : Fin (n + 1), (-1) ^ (a : ℕ) * (Fin.cons w (F ∘ u) : _ → Fin r → B) a k * G a = 0 := (Matrix.det_succ_column_zero _).symm.trans (e2 k)
    simpa [Fin.sum_univ_succ] using congrArg ev this
  have g0 : ev (G 0) ≠ 0 := fun e => d (e ▸ (ev.map_det _).symm)
  refine (mul_eq_zero.1 ?_).resolve_right g0
  have : ∑ k, v k * (ev (w k) * ev (G 0) + ∑ a : Fin n, (-1) ^ (a + 1 : ℕ) * ev (F (u a) k) * ev (G a.succ)) = 0 := by simp [e3]
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum] at this
  rw [Finset.sum_comm, Finset.sum_eq_zero (s := Finset.univ) (f := fun a : Fin n => _), add_zero] at this
  · simpa only [Finset.sum_mul, mul_assoc] using this
  · intro a _
    rw [← mul_zero ((-1) ^ (a + 1 : ℕ) * ev (G a.succ)), ← o (u a), Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
theorem y0_alg {T B : Type} [CommRing T] [CommRing B] {r : ℕ} (g : T →+* B) (P : Matrix (Fin r) (Fin r) T) (f : Fin r → T) (a : Fin r → B) (D : B) (h : ∀ k, D * g (f k) = ∑ j, a j * g (P j k)) (j) :
    D * g ((f ᵥ* P.adjugate) j) = a j * g P.det := by
  have : D • (g ∘ f) = a ᵥ* P.map g := funext h
  have e := congrFun (congrArg (· ᵥ* (P.map g).adjugate) this) j
  simp only [Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.smul_vecMul, Matrix.vecMul_smul, Matrix.vecMul_one, Pi.smul_apply, smul_eq_mul] at e
  rw [RingHom.map_vecMul, show P.adjugate.map g = _ from g.map_adjugate P, g.map_det, mul_comm (a j)]
  exact e
variable {p : ℕ} [Fact p.Prime]
theorem y0_det {r : ℕ} (P : Matrix (Fin r) (Fin r) ℂ_[p]⟦X⟧) (Y : ℂ_[p] → Matrix (Fin r) (Fin r) ℂ_[p]) (h : ∀ i j, (P i j, fun z => Y z i j) ∈ k2T p) (d : ∀ z, ‖z‖ < (p : ℝ)⁻¹ → (Y z).det = 0) : P.det = 0 := by
  let M : Matrix (Fin r) (Fin r) (k2T p) := fun i j => ⟨_, h i j⟩
  exact (((RingHom.fst _ _).comp (k2T p).subtype).map_det M).symm.trans (seriesOnDisc_fst_eq M.det.2 (zero_mem _) fun z o =>
    (((Pi.evalRingHom _ z).comp ((RingHom.snd _ _).comp (k2T p).subtype)).map_det M).trans (d z o))
theorem y0_c1 {f} (m : f ∈ k2T p) {K : ℝ} (h : ∀ z, ‖z‖ < (p : ℝ)⁻¹ → ‖f.2 z‖ ≤ ‖z‖ * (‖z‖ * K)) (K0 : 0 ≤ K) : coeff 1 f.1 = 0 := by
  obtain ⟨⟨M, b⟩, e⟩ := m
  by_contra n
  have n := norm_pos_iff.2 n
  obtain ⟨z, z0, z1⟩ := NormedField.exists_norm_lt ℂ_[p] (lt_min (k2_p0 (p := p)) (show 0 < ‖coeff 1 f.1‖ / (K + 1) by positivity))
  rw [lt_min_iff, lt_div_iff₀ (by positivity)] at z1
  have : ‖coeff 1 f.1‖ * ‖z‖ ^ 1 ≤ ‖z‖ * (‖z‖ * K) := mp_max b z1.1 (fun w o => by
    rw [e w (o.trans_lt z1.1)]
    exact (h w (o.trans_lt z1.1)).trans (by gcongr)) 1
  rw [pow_one, mul_comm] at this
  nlinarith [le_of_mul_le_mul_left this z0]
variable {X : ClosedCurveField p} {Y : ClosedProPSurfaceGroup p} (A : Cu X Y.Q) {O : Subgroup Y.Q} {s : X.Au} {κ : MulAut Y.Q}
theorem weightOne_galois_twist (ch : SubgroupLayerCondition O) (g : A.IsCompatibleAutomorphismPair s κ) {l} (w : A.HasWeight₂ O 1 l) : A.HasWeight₂ O 1 fun u => galoisExtendCompletion (X.res s)⁻¹ (l (κ u)) := by
  obtain ⟨z, S, f, h⟩ := w
  refine ⟨d1_mono le_rfl (dp_gal (galoisExtendCompletion_continuous _) (dp_comp ch g.1 z)) fun u _ => by simp, s.symm '' S, f.image _, fun s' m κ' g' u o => ?_⟩
  have := h (s * s' * s⁻¹) (mem_Fx_iff_forall_apply_eq.2 fun x a => (congrArg s (mem_Fx_iff_forall_apply_eq.1 m _ ⟨x, a, rfl⟩)).trans (s.apply_symm_apply x)) _ (galoisAction_mul (galoisAction_mul g g') (galois_action_graph_inv g)) _ ((ch κ g.1 u).2 o)
  rw [show (κ * κ' * κ⁻¹) (κ u) = κ (κ' u) by simp, map_mul X.χ, map_mul X.χ, map_inv, mul_inv_cancel_comm, map_mul, map_mul, map_inv] at this
  change (X.res s)⁻¹ • l (κ (κ' u)) = _ * X.res s' • (X.res s)⁻¹ • l (κ u)
  rw [this, k2_m, pow_one, galois_smul_zC, ← galois_mul_smul_complex, ← galois_mul_smul_complex, mul_assoc, inv_mul_cancel_left]
variable (O) in
def weightOneKernelSet : Set Y.Q := {u ∈ O | ∀ N : OpenNormalSubgroup Y.Q, SubgroupLayerCondition N.toSubgroup → ∀ (k : ℕ) l, u ^ k ∈ N → A.HasWeight₂ N.toSubgroup 1 l → l (u ^ k) = 0}
theorem y0_st (ch : SubgroupLayerCondition O) (g : A.IsCompatibleAutomorphismPair s κ) {u} (m : u ∈ weightOneKernelSet A O) : κ u ∈ weightOneKernelSet A O := ⟨(ch κ g.1 u).2 m.1, fun N c k l a w => by
  rw [← map_pow] at a ⊢
  exact (_root_.map_eq_zero _).1 (m.2 N c k _ ((c κ g.1 _).1 a) (weightOne_galois_twist A c g w))⟩
theorem y0_kl (ch : SubgroupLayerCondition O) (o : IsOpen (O : Set Y.Q)) {u} (m : u ∈ weightOneKernelSet A O) : u ∈ CommonHomKernel O {l | A.HasWeight₂ O 1 l} :=
  ⟨m.1, fun l w _ => by simpa using m.2 ⟨⟨O, o⟩, normal_of_ch ch⟩ ch 1 l (pow_mem m.1 1) w⟩
end ProPGrothendieck.HyperbolicCurves
