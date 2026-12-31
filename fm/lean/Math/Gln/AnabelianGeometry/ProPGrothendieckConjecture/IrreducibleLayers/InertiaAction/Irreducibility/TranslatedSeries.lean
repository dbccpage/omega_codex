import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Statements.Irreducibility
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Lemmas.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.StableSubspaces
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.Blocks.GeneratedRelation

noncomputable section
namespace ProPGrothendieck.IR.LogKillsPowerClasses
open Filter Topology Matrix Module MvPowerSeries
open scoped MvPowerSeries.WithPiTopology
theorem s1_cpt {R A : Type} [CommRing R] [CommRing A] [TopologicalSpace R] [TopologicalSpace A] [CompactSpace R] [IsTopologicalRing A] {φ : R →+* A} (c : Continuous φ) {s : Set A} (f : s.Finite)
    {m : ℕ} (m0 : 0 < m) (h : ∀ x ∈ s, x ^ m = 1) : IsCompact (Subring.closure (Set.range φ ∪ s) : Set A) := by
  let _ := φ.toAlgebra
  have : ContinuousSMul R A := ⟨(c.comp continuous_fst).mul continuous_snd⟩
  have := Submodule.isCompact_of_fg (fg_adjoin_of_finite (R := R) f fun x o => IsIntegral.of_pow m0 (h x o ▸ isIntegral_one))
  exact (Algebra.adjoin_eq_ring_closure (R := R) s) ▸ this
theorem s1_rk {K I : Type} [Field K] [Fintype I] {V : I → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] [∀ i, Module.Finite K (V i)] {h : ℕ} (h0 : 0 < h) (d : ∀ i, finrank K (V i) = h)
    (A : Fin (Fintype.card I * h ^ 2) → ∀ i, End K (V i)) {c : I → K} (c0 : c ≠ 0) (e : ∀ a b, ∑ i, c i * LinearMap.trace _ _ (A b i * A a i) = 0) :
    (of fun a b => ∑ i, LinearMap.trace _ _ (A b i * A a i)).det = 0 := by
  classical
  obtain ⟨j, hj⟩ := Function.ne_iff.1 c0
  obtain ⟨w, w1, w0⟩ := Fintype.not_linearIndependent_iff.1 fun l : LinearIndependent K fun a (i : {i // i ≠ j}) => A a i => by
    have := l.fintype_card_le_finrank
    simp only [finrank_pi_fintype, finrank_linearMap, d, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← sq] at this
    exact (Fintype.card_subtype_lt (p := (· ≠ j)) (x := j) (by simp)).not_ge (Nat.le_of_mul_le_mul_right this (by positivity))
  refine exists_vecMul_eq_zero_iff.1 ⟨w, Function.ne_iff.2 w0, funext fun b => ?_⟩
  have z : ∀ (u : I → K), ∑ a, w a * ∑ i, u i * LinearMap.trace _ _ (A b i * A a i) = u j * LinearMap.trace _ _ (A b j * ∑ a, w a • A a j) := fun u => by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_eq_single j (fun i _ n => ?_) (by simp)]
    · simp [Finset.mul_sum, mul_left_comm]
    have := congrArg (fun B => u i * LinearMap.trace _ _ (A b i * B)) (congrFun w1 ⟨i, n⟩)
    simpa [Finset.mul_sum, mul_left_comm] using this
  have a := z c
  simp only [e, mul_zero, Finset.sum_const_zero] at a
  simpa [vecMul, dotProduct, (mul_eq_zero.1 a.symm).resolve_left hj] using z 1
variable {p : ℕ} [hp : Fact p.Prime] {I J : Type} [Finite I] [Finite J]
theorem s1_pt (c : J → I → ℂ_[p]) {n : ℕ} (hc : ∀ j i, c j i ^ p ^ n = 1) : ∃ (A : Type) (_ : CommRing A) (ι : A →+* SurfaceGroupOuterActions.PS p I) (E : J → MvPowerSeries I ℤ_[p] →+* A),
    (∀ j, Continuous (ι.comp (E j)) ∧ ∀ i, ι (E j (1 + X i)) = C (c j i) * (1 + X i)) ∧ ∀ G, ι G ≠ 0 → ∃ (F : A →+* ℂ_[p]) (a : I → ℂ_[p]) (l : ℕ), (∀ i, a i ^ p ^ l = 1) ∧ F G ≠ 0 ∧
      ∀ j, Continuous (F.comp (E j)) ∧ ∀ i, F (E j (1 + X i)) = c j i * a i := by
  let B : Subring ℂ_[p] :=
    { carrier := Metric.closedBall 0 1
      mul_mem' := fun u v => mem_closedBall_zero_iff.2 ((norm_mul_le _ _).trans (mul_le_one₀ (mem_closedBall_zero_iff.1 u) (norm_nonneg _) (mem_closedBall_zero_iff.1 v)))
      one_mem' := by simp
      add_mem' := fun u v => mem_closedBall_zero_iff.2 ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le (mem_closedBall_zero_iff.1 u) (mem_closedBall_zero_iff.1 v)))
      zero_mem' := by simp
      neg_mem' := fun u => by simpa using u }
  have : CompleteSpace B := (Metric.isClosed_closedBall (x := (0 : ℂ_[p])) (ε := 1)).completeSpace_coe
  have := isLinearTopology_of_norm_le_one (S := B) fun x => mem_closedBall_zero_iff.1 x.2
  have l : ∀ j i, ‖c j i - 1‖ < 1 := fun j i => HyperbolicCurves.norm_sub_one_lt_one_of_pow_prime_pow₃ (e := n) (by simp [hc])
  have K := s1_cpt (continuous_padicInt_to_padicComplex₃ (p := p)) (Set.finite_range c.uncurry) (pow_pos hp.out.pos n) (by rintro _ ⟨x, rfl⟩; exact hc _ _)
  have le : Subring.closure (Set.range (zC p) ∪ Set.range c.uncurry) ≤ B := Subring.closure_le.2 (by
    rintro _ (⟨z, rfl⟩ | ⟨x, rfl⟩)
    · exact mem_closedBall_zero_iff.2 ((norm_algebraMap' ℂ_[p] z.1).trans_le z.2)
    · simpa [Function.uncurry] using add_mem (show _ ∈ B from mem_closedBall_zero_iff.2 (l x.1 x.2).le) B.one_mem)
  have m := Subring.subset_closure (s := Set.range (zC p) ∪ Set.range c.uncurry)
  generalize Subring.closure (Set.range (zC p) ∪ Set.range c.uncurry) = S at K le m
  have : CompleteSpace S := K.isClosed.completeSpace_coe
  have := isLinearTopology_of_norm_le_one (S := S) fun x => mem_closedBall_zero_iff.1 (le x.2)
  let φ : ℤ_[p] →+* S := (zC p).codRestrict S fun z => m (.inl ⟨z, rfl⟩)
  let z : J → I → S := fun j i => ⟨c j i, m (.inr ⟨(j, i), rfl⟩)⟩
  have he : ∀ j, HasEval fun i => (C (z j i) * (1 + X i) - 1 : MvPowerSeries I S) := fun j => ⟨fun k => LinearTopology.isTopologicallyNilpotent_of_constantCoeff (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by
    simpa using l j k)), by simp [Filter.cofinite_eq_bot]⟩
  have c' : Continuous ((C : S →+* MvPowerSeries I S).comp φ) := WithPiTopology.continuous_C.comp (continuous_padicInt_to_padicComplex₃.subtype_mk _)
  have cE : ∀ j, Continuous (eval₂Hom c' (he j)) := fun j => coe_eval₂Hom c' (he j) ▸ continuous_eval₂ c' (he j)
  have xE : ∀ j i, eval₂Hom c' (he j) (1 + X i) = C (z j i) * (1 + X i) := fun j i => by rw [map_add, map_one, coe_eval₂Hom, eval₂_X, add_sub_cancel]
  refine ⟨_, _, map S.subtype, fun j => eval₂Hom c' (he j), fun j => ⟨(continuous_map_of_continuous_ringHom (f := S.subtype) continuous_subtype_val).comp (cE j), fun i => by rw [xE]; simp [z]⟩, fun G G0 => ?_⟩
  by_contra! h
  have := Fintype.ofFinite I
  let e := Fintype.equivFin I
  have p1 : (1 : ℝ) < p := Nat.one_lt_cast.2 hp.out.one_lt
  choose μ hμ using fun k => HasEnoughRootsOfUnity.exists_primitiveRoot ℂ_[p] (p ^ (k + 1))
  have h1 k : ‖μ k - 1‖ < 1 := HyperbolicCurves.norm_sub_one_lt_one_of_pow_prime_pow₃ (e := k + 1) (by simp [(hμ k).pow_eq_one])
  have h2 : Tendsto (‖μ · - 1‖) atTop (𝓝 1) := by
    simp only [SurfaceGroupOuterActions.C.norm_primitiveRoot_sub_one₂ (hμ _)]
    simpa using (tendsto_const_nhds (x := (p : ℝ))).rpow (((tendsto_pow_atTop_atTop_of_one_lt p1).atTop_mul_const (sub_pos.2 p1)).const_div_atTop (-1)) (.inl (by positivity))
  let E := Finsupp.equivFunOnFinite.trans (e.arrowCongr (.refl ℕ))
  have := coeff_eq_zero_of_hasSum_zero_of_compact h1 h2 K (fun t => (coeff (E.symm t) G).1) (fun _ => Subtype.prop _) fun k => by
    have hb : HasEval fun i => (⟨μ (k (e i)) - 1, mem_closedBall_zero_iff.2 (h1 _).le⟩ : B) := ⟨fun i => tendsto_pow_atTop_nhds_zero_of_norm_lt_one (h1 _), by simp [Filter.cofinite_eq_bot]⟩
    have ci : Continuous (Subring.inclusion le) := continuous_subtype_val.subtype_mk _
    have o : B.subtype.comp (eval₂Hom ci hb) G = 0 := by_contra fun o => by
      obtain ⟨j, q⟩ := h _ (fun i => μ (k (e i))) (Finset.univ.sup k + 1) (fun i => (hμ _).pow_eq_one_iff_dvd _ |>.2 (pow_dvd_pow _ (Nat.succ_le_succ (Finset.le_sup (Finset.mem_univ _))))) o
      obtain ⟨i, q⟩ := q (continuous_subtype_val.comp ((coe_eval₂Hom ci hb ▸ continuous_eval₂ ci hb).comp (cE j)))
      refine q ?_
      rw [xE, RingHom.comp_apply, map_mul, map_add, map_one, coe_eval₂Hom, eval₂_X, eval₂_C]
      simp [z]
    rw [← o, ← E.hasSum_iff, RingHom.comp_apply, coe_eval₂Hom]
    refine Eq.subst (motive := (HasSum · _)) (funext fun t => ?_) ((hasSum_eval₂ ci hb G).map B.subtype continuous_subtype_val)
    simp only [Function.comp, E.symm_apply_apply, ← e.prod_comp]
    simp [E, Finsupp.prod_fintype]
  exact G0 (MvPowerSeries.ext fun d => by simpa using congrFun this (E d))
end ProPGrothendieck.IR.LogKillsPowerClasses
