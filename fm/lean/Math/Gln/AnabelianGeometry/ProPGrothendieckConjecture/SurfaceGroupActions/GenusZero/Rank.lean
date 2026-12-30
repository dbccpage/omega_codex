import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusZero.Steps.Part16
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.InnerDerivations

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing
section
variable {p : ℕ} [Fact p.Prime] {X : Fr p} (M : MarkedLineFrame X)
theorem Rk_of_Rk_frameMap {y c j} (h : HasOrbitRank₂ (M.f y) c j) : HasOrbitRank₂ y c j := by
  obtain ⟨u, g, a, b⟩ := h
  refine ⟨fun i => ⟨M.φ (u i), M.auxiliaryFullCondition.2.2.2.1 ⟨_, (u i).2, rfl⟩⟩, fun i => g i ∘ M.f, fun i => ⟨Pl_comap_comp M.f M.con.2.1 (a i).1, fun y z => by simp [(a i).2 (M.f y)]⟩, ?_⟩
  simpa only [ActionLogarithm₂, Function.comp, ← map_pow, M.auxiliaryFullCondition.2.1] using b
theorem genusZero_markSys : CuspedSurfaceGroupWeights.MarkSys p (g := 0) Fin.elim0 Fin.elim0 (Fin.cons (M.v none (.ofAdd 1)) (M.B.z ∘ M.e') : Fin (M.k + 1) → M.B.Q) := by
  have := M.big
  refine ⟨by omega, by omega, by simpa [CuspedSurfaceGroupWeights.rel, List.ofFn_succ, Function.comp_def] using M.gen.2.1, fun P _ _ hP a b ξ h => ?_⟩
  obtain ⟨t, ⟨t1, t2⟩, u⟩ := M.B.fr P hP fun i => ξ (M.e'.symm i).succ
  have t3 : ∀ c, t (M.B.z (M.e' c)) = ξ c.succ := fun c => by simpa using congrFun t2 (M.e' c)
  refine ⟨t, ⟨t1, fun i => i.elim0, fun i => i.elim0, Fin.cases ?_ t3⟩, fun t' h' => u t' ⟨h'.1, funext fun i => by simpa using h'.2.2.2 (M.e'.symm i).succ⟩⟩
  have e := congrArg t M.gen.2.1
  simp only [map_mul, map_one, map_list_prod, List.map_ofFn, Function.comp_def, t3] at e
  simp only [CuspedSurfaceGroupWeights.rel, List.ofFn_zero, List.prod_nil, one_mul, List.ofFn_succ, List.prod_cons] at h
  exact mul_right_cancel (e.trans h.symm)
theorem cyc_v_subset_S (c) : (ProcyclicUniformWeights.Cyc (M.v c (.ofAdd 1)) : Set M.B.Q) ⊆ M.S :=
  fun _ m => Set.mem_iUnion.2 ⟨c, Subgroup.topologicalClosure_minimal _ (t := (M.v c).range) (Subgroup.zpowers_le_of_mem ⟨_, rfl⟩) (isCompact_range (M.con.1 c).2).isClosed m⟩
end
theorem OZ_of_AN_RP_GZ_GK_LG_GW : LogarithmConvergenceBounds₂ → FamiliesFromGenerators₂ → GoodThickeningExists → BoundedOrbitDichotomy → MovedFamilyDerivationProperty → MarkedInducedFamilyExists → MarkedLoopsGood := by
  intro _ rp gz gk lg gw p _ X M O y hy j
  obtain h | ⟨i, h⟩ := gk p X (M.f y)
  · exact (h j).imp fun _ => Rk_of_Rk_frameMap M
  obtain ⟨d, k, r, D, fa, sc, de, U, tr⟩ := gw p M.B _ _ _ _ _ O y (genusZero_markSys M) fun z c m => hy z c (by
    obtain ⟨e, m⟩ := Set.mem_iUnion.1 m
    induction e using Fin.cases with
    | zero => exact cyc_v_subset_S M none m
    | succ e => exact cyc_v_subset_S M (some e) (by rwa [(M.gen.1 e).2.1]))
  choose U hU using U
  have ki := (kf_in fa (U 0)).1
  have de' : IsFamilyDerivation r fun q => D q - (U 0 * r q - r q * U 0) := ⟨fun k l I => (de.1 k l I).sub (ki.1 k l I), fun x y => by simp only [de.2, map_mul]; noncomm_ring⟩
  obtain ⟨ρ, ⟨f, g⟩, -⟩ := rp.1 p X _ _ (fun i => r ((M.e.symm i).elim (M.B.z ∘ M.e') 1)) fun i k l I => (fa k l I).2 _
  obtain ⟨E, ⟨f', g'⟩, -⟩ := (rp.2 p X _ _ ρ f).2.2.2.2.1 fun i => (M.e.symm i).elim ((fun q => D q - (U 0 * r q - r q * U 0)) ∘ M.B.z ∘ M.e') fun c => U c.succ - U 0
  obtain rfl : ρ.comp M.f = r := (rp.1 p M.B _ _ (r ∘ M.B.z) fun i k l I => (fa k l I).2 _).unique
    ⟨fun k l I => ⟨(f k l I).1.comp M.con.2.1, fun _ => (f k l I).2 _⟩, funext fun i => by
      obtain ⟨c, rfl⟩ := M.e'.surjective i
      simpa [(M.gen.1 c).1] using congrFun g (M.e (.inl c))⟩ ⟨fa, rfl⟩
  have e := ((rp.2 p M.B _ _ _ fa).2.2.2.2.1 _).unique (y₁ := E ∘ M.f) ⟨⟨fun k l I => (f'.1 k l I).comp M.con.2.1, fun x y => by simp [f'.2]⟩, funext fun i => by
      obtain ⟨c, rfl⟩ := M.e'.surjective i
      simpa [(M.gen.1 c).1] using congrFun g' (M.e (.inl c))⟩ ⟨de', rfl⟩
  have z : ∀ c, E (M.x c) = 0 := by
    rintro (_ | c)
    · exact (congrArg E (DFunLike.congr_fun M.gen.2.2 _)).trans ((congrFun e _).trans (sub_eq_zero.2 (hU 0)))
    have a : ρ (X.z (M.e (.inr c))) = 1 := by simpa using congrFun g (M.e (.inr c))
    have b : E (X.z (M.e (.inr c))) = U c.succ - U 0 := by simpa using congrFun g' (M.e (.inr c))
    have u := (M.gen.1 c).2.2 (.ofAdd 1)
    rw [(M.gen.1 c).2.1] at u
    have v := congrArg ρ u
    have w := congrArg E u
    have t : E (M.f _) = D _ - _ := congrFun e (M.B.z (M.e' c))
    rw [show D (M.B.z (M.e' c)) = _ from hU c.succ] at t
    simp only [map_mul, f'.2, a, b, one_mul, mul_one] at v w
    rw [v, t] at w
    rw [eq_sub_of_add_eq' w]
    simp only [Fin.cons_succ, Function.comp, MonoidHom.comp_apply]
    noncomm_ring
  obtain ⟨ρ', tk⟩ := (gz p X _ _ ρ f).1
  obtain ⟨s, E', s0, a, b, zr⟩ := lg p X _ _ ρ f M ρ' E tk sc f' z
  obtain ⟨s', c, s1, cs, s'', Z, s2, u⟩ := (((gz p X _ _ ρ f).2 M ρ' i inferInstance tk).2.2 E' a b).2
  have v := congrArg trace (u y)
  rw [trace_smul, trace_sub, trace_sub, trace_smul, trace_mul_comm, sub_self, Finsupp.sum, trace_sum, Finset.sum_eq_zero fun w m => by
    rw [trace_smul, h _ _ ρ' w tk.1 (cs w m), smul_zero], sub_zero, smul_eq_mul, smul_eq_mul, mul_eq_zero_iff_left s2, mul_eq_zero_iff_left s1] at v
  have w : (s • E (M.f y)).trace = 0 := MvPowerSeries.ext fun I => (map_sum (MvPowerSeries.coeff I) (fun k => (s • E (M.f y)) k k) .univ).trans ((Finset.sum_congr rfl fun k _ => zr (M.f y) k k I).trans
    ((map_sum (MvPowerSeries.coeff _) _ _).symm.trans ((congrArg (MvPowerSeries.coeff (I.mapDomain .inl)) v).trans rfl)))
  rw [trace_smul, smul_eq_mul, mul_eq_zero_iff_left s0, show E (M.f y) = _ from congrFun e y, trace_sub, trace_sub, trace_mul_comm, sub_self, sub_zero] at w
  exact (tr w).elim
end ProPGrothendieck.SurfaceGroupOuterActions.K
