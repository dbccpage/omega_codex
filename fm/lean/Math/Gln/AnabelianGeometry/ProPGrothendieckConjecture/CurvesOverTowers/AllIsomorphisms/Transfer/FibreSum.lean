import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.AllIsomorphisms.Transfer.Cosets
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.AllIsomorphisms.InvarianceNearIdentity
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.FibreSums.ConstantFibreSum
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Assembly.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Inertia.Generators

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Topology Pointwise
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {A : CurveWithCusps X} {e : X.Au → ℤ_[p]} {f : X.Ω} {ι : Type} [Fintype ι] {q : ι → X.Au}
variable (hp : p ≠ 2) (z : IsClassWithoutForm A e) (hf : Transcendental (Qb p) f) (hG : ∀ i, q i ∈ X.PointwiseFixingSubgroup (insert f X.ConstantField₃)) (hq : ∀ s ∈ X.PointwiseFixingSubgroup (insert f X.ConstantField₃), ∃! i, (q i)⁻¹ * s ∈ A.J)
include hp z hf hG hq
theorem rc_zero : ∀ s ∈ X.PointwiseFixingSubgroup (insert f X.ConstantField₃), rcT A.J q e s = 0 := by
  refine FibreSums.unramified_character_on_line_eq_zero (lp_cg padicSimpson_w0) hp hf (fun s m s' m' => rc_add hG hq z.1.1 m m') (fun ε e0 => ?_) fun V v s m k => ?_
  · obtain ⟨H, o, h⟩ := z.1.2.2 (Metric.closedBall 0 ε) (Metric.closedBall_mem_nhds _ e0)
    obtain ⟨S, fS, hS⟩ := o.2.1
    refine ⟨⋃ i, q i '' S, Set.finite_iUnion fun i => fS.image _, fun s a m => ?_⟩
    have k i : (q i)⁻¹ * (s * q i) ∈ H := hS _ (mem_Fx_iff_forall_apply_eq.2 fun x hx => by
      rcases hx with hx | ⟨c, rfl⟩
      · rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, mem_Fx_iff_forall_apply_eq.1 a _ (Set.mem_iUnion.2 ⟨i, x, hx, rfl⟩)]; exact (q i).symm_apply_apply x
      · rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, (mem_Fx_insert_Cs_iff.1 (hG i)).2, (mem_Fx_insert_Cs_iff.1 m).2]; exact (mem_Fx_insert_Cs_iff.1 (inv_mem (hG i))).2 c)
    rw [rc_co hG hq m fun i => o.1 (k i)]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg e0.le fun i _ => by simpa using h _ (k i)
  · obtain ⟨n, n0, h⟩ := exists_pow_conj_mem_core hG hq m
    have := coset_transfer_pow hG hq z.1.1 m n
    rw [rc_co hG hq (pow_mem m n) h, Finset.sum_eq_zero fun i _ => eq_zero_of_mem_J_of_smul_place_eq hp z (Pl_smul_valuationSubring v (q i)⁻¹) (h i) (by
      rw [mul_smul, mul_smul, smul_inv_smul, MulAction.mem_stabilizer_iff.1 (pow_mem (MulAction.mem_stabilizer_iff.2 k) n)])] at this
    exact (smul_eq_zero.1 this.symm).resolve_left n0
theorem rc_key {V : X.ValuationRings} (v : IsPlaceTrivialOnConstants ℚ_[p] V) {g a : X.Au} (c : ∀ i, (q i)⁻¹ * (g * q i * g⁻¹) ∈ A.J) (aG : a ∈ X.PointwiseFixingSubgroup (insert f X.ConstantField₃)) (ha : ∀ i, (q i)⁻¹ * (a * q i) ∈ A.J) (k : (a * g) • V = V) {u : ι → X.Au}
    (hu : ∀ i, u i ∈ A.J ∧ (u i * g) • (q i)⁻¹ • V = (q i)⁻¹ • V) : ∑ i, e (u i) = ∑ i, e ((q i)⁻¹ * (g * q i * g⁻¹)) := by
  have T := rc_zero hp z hf hG hq a aG
  rw [rc_co hG hq aG ha] at T
  have E i : e (u i) = e ((q i)⁻¹ * (a * q i)) + e ((q i)⁻¹ * (g * q i * g⁻¹)) := by
    have m := mul_mem (hu i).1 (inv_mem (c i))
    have := eq_zero_of_mem_J_of_smul_place_eq hp z (Pl_smul_valuationSubring v (q i)⁻¹) (mul_mem m (inv_mem (ha i))) (by
      rw [show u i * ((q i)⁻¹ * (g * q i * g⁻¹))⁻¹ * ((q i)⁻¹ * (a * q i))⁻¹ = u i * g * (q i)⁻¹ * (a * g)⁻¹ * q i by group, mul_smul, mul_smul, mul_smul, smul_inv_smul, inv_smul_eq_iff.2 k.symm, (hu i).2])
    rw [z.1.1 _ m _ (inv_mem (ha i)), z.1.1 _ (hu i).1 _ (inv_mem (c i)), vertexHom_map_inv z.1 (c i), vertexHom_map_inv z.1 (ha i)] at this
    linear_combination this
  simp_rw [E]
  rw [Finset.sum_add_distrib, T, zero_add]
omit hp z hf hG hq
theorem rc_of : SumsOverFibres := by
  intro p _ X hp A e f ι _ q V W z hf hJ hG hq v w
  obtain ⟨S, fS, eJ, -⟩ := A.lv
  have fR : (insert f (⋃ i, q i '' S)).Finite := (Set.finite_iUnion fun i => fS.image _).insert f
  obtain ⟨S1, f1, h1⟩ := Nr_exists_mul_smul_place_eq hp ⟨X.PointwiseFixingSubgroup (insert f (⋃ i, q i '' S) ∪ X.ConstantField₃), ∅, ⟨_, fR, rfl, f, Set.mem_insert _ _, hf⟩, fun _ h => h.elim, ⟨∅, Set.finite_empty, fun _ h => h.elim⟩⟩ v
  obtain ⟨S2, f2, h2⟩ := Nr_exists_mul_smul_place_eq hp ⟨X.PointwiseFixingSubgroup (insert f (⋃ i, q i '' S) ∪ X.ConstantField₃), ∅, ⟨_, fR, rfl, f, Set.mem_insert _ _, hf⟩, fun _ h => h.elim, ⟨∅, Set.finite_empty, fun _ h => h.elim⟩⟩ w
  refine ⟨S ∪ insert f (⋃ i, q i '' S) ∪ (S1 ∪ S2), (fS.union fR).union (f1.union f2), fun g m u w' h => ?_⟩
  obtain ⟨a, a1, a2⟩ := h1 g (Fx_le_Fx_of_subset (fun _ y => .inr (.inl y)) m)
  obtain ⟨b, b1, b2⟩ := h2 g (Fx_le_Fx_of_subset (fun _ y => .inr (.inr y)) m)
  have N : ∀ a ∈ X.PointwiseFixingSubgroup (insert f (⋃ i, q i '' S) ∪ X.ConstantField₃), a ∈ X.PointwiseFixingSubgroup (insert f X.ConstantField₃) ∧ ∀ i, (q i)⁻¹ * (a * q i) ∈ A.J := fun a ha => by
    have a0 : a ∈ X.PointwiseFixingSubgroup (insert f X.ConstantField₃) := Fx_le_Fx_of_subset (Set.insert_subset (.inl (Set.mem_insert _ _)) Set.subset_union_right) ha
    refine ⟨a0, fun i => eJ ▸ mem_Fx_iff_forall_apply_eq.2 fun x hx => ?_⟩
    rcases hx with hx | ⟨c, rfl⟩
    · rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, mem_Fx_iff_forall_apply_eq.1 ha _ (.inl (.inr (Set.mem_iUnion.2 ⟨i, x, hx, rfl⟩)))]; exact (q i).symm_apply_apply x
    · rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, (mem_Fx_insert_Cs_iff.1 (hG i)).2, (mem_Fx_insert_Cs_iff.1 a0).2]; exact (mem_Fx_insert_Cs_iff.1 (inv_mem (hG i))).2 c
  have c : ∀ i, (q i)⁻¹ * (g * q i * g⁻¹) ∈ A.J := fun i => eJ ▸ mem_Fx_iff_forall_apply_eq.2 fun x hx => by
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, AlgEquiv.mul_apply]
    rcases hx with hx | ⟨c, rfl⟩
    · rw [mem_Fx_iff_forall_apply_eq.1 (inv_mem m) x (.inl (.inl hx)), mem_Fx_iff_forall_apply_eq.1 m _ (.inl (.inr (.inr (Set.mem_iUnion.2 ⟨i, x, hx, rfl⟩))))]; exact (q i).symm_apply_apply x
    · rw [← c_res_eq_apply_c, (mem_Fx_insert_Cs_iff.1 (hG i)).2, c_res_eq_apply_c, show g (g⁻¹ (X.c c)) = X.c c from g.apply_symm_apply _]; exact (mem_Fx_insert_Cs_iff.1 (inv_mem (hG i))).2 c
  exact (rc_key hp z hf hG hq v c (N a a1).1 (N a a1).2 a2 fun i => ⟨(h i).1, (h i).2.2.1⟩).trans (rc_key hp z hf hG hq w c (N b b1).1 (N b b1).2 b2 fun i => ⟨(h i).2.1, (h i).2.2.2⟩).symm
end ProPGrothendieck.CurvesOverTowers
