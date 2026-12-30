import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.Statements.Graphs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.PadicSeriesOnSheets.SheetValues.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.KummerClasses.Corner.Approximation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.KummerClasses.UnitRoots.Main

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter Topology ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.HyperbolicCurves AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Pointwise Classical
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {U : CurveWithCusps X} (p2 : p ≠ 2)
include p2
theorem eq_zero_of_infinite_sum_mul_values_eq_zero {t : X.Ω} (ht : Transcendental (Qb p) t) {n : ℕ} {G : Fin n → X.Ω} (li : LinearIndependent (Qb p) G) {a : Fin n → ℂ_[p]}
    (h : ∃ᶠ z in cofinite, ∃ W ∈ X.PP t {z}, (∀ i, G i ∈ W) ∧ ∑ i, a i * X.ev W (G i) = 0) : a = 0 := by
  funext i
  refine (Module.forall_dual_apply_eq_zero_iff (Qb p) _).1 fun l => Fintype.linearIndependent_iff.1 li (fun i => l (a i)) (by_contra fun z => ?_) i
  obtain ⟨y, ⟨W, v, m, e⟩, k⟩ := (h.and_eventually (((ev_holds₂ p X p2).2 t ht).2.2 _ z)).exists
  refine ((valuation_eq_one_iff_mem_and_ev_ne_zero v.1).1 (k W v)).2 ?_
  rw [(eval_sum_smul_of_mem v.1 _ m).2, ← map_zero l, ← e, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [coe_Qb_eq_algebraMap, mul_comm (a i), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
section
variable {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] {E : HyperbolicCurves.Cu X Q} (h : IsProPGroupOf U E)
include h
theorem unipotent_matrix_cocycle_of_class {l : Q → ℂ_[p]} {f : X.Au → ℤ_[p]} (z : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l) (q : l ∘ E.π = fun s => zC p (f s)) : IsUnramifiedContinuousRep X E.t E.B U.J fun s => !![1, zC p (f s); 0, 1] := by
  obtain ⟨J, a, c, -⟩ := (co_holds p X p2 E.t E.B E.J Q E.π E.mp ⊤).1
  obtain rfl : U.J = J := Subgroup.ext fun s => by rw [a, h.2.1]; exact ⟨fun o => ⟨o, trivial⟩, And.left⟩
  have := continuousOn_univ.1 z.2.1
  convert c 2 (fun u => !![1, l u; 0, 1]) (Continuous.continuousOn (continuous_matrix fun i j => by fin_cases i <;> fin_cases j <;> simp <;> fun_prop)) (by rw [twistedCocycle_one_eq_zero z, Matrix.one_fin_two])
    fun u _ w _ => by simp [(z.2.2.2 u trivial w trivial).2, add_comm] using 2
  exact congrArg (!![1, ·; 0, 1]) (congrFun q _).symm
omit p2 [T2Space Q] in
theorem Hz_comp_pi_of_continuous_additive {ν : Q → ℤ_[p]} (c : Continuous ν) (n : ∀ a b, ν (a * b) = ν a + ν b) : U.IsPadicClass p (ν ∘ E.π) := by
  have o : ν 1 = 0 := by simpa using n 1 1
  have ad : ∀ s ∈ U.J, ∀ s' ∈ U.J, (ν ∘ E.π) (s * s') = (ν ∘ E.π) s + (ν ∘ E.π) s' := fun s a s' b => (congrArg ν (E.mp.mul s (h.2.1.ge a) s' (h.2.1.ge b))).trans (n _ _)
  refine ⟨ad, fun s m => (congrArg ν (h.2.2.1 s m)).trans o, fun Z u => ?_⟩
  obtain ⟨K, i⟩ := NonarchimedeanAddGroup.is_nonarchimedean Z u
  obtain ⟨H, k⟩ := exists_subgroup_mem_iff_additive_mem ad K.toAddSubgroup
  obtain ⟨O, hO⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (K.isOpen.preimage c) (show ν 1 ∈ K from o ▸ zero_mem _)
  exact ⟨H, ⟨fun s m => ((k s).1 m).1, gm_imp (gm_and_homomorphismSpace (go_geo U).2 (E.mp.con O.toOpenSubgroup)) fun s m => (k s).2 ⟨m.1, hO m.2⟩, fun W w c s m r => (k s).2 ⟨m, by
    rw [Function.comp_apply, show E.π s = 1 from by_contra fun q => c (h.2.2.2.1 W ⟨w, s, h.2.1.ge m, r, q⟩), o]; exact zero_mem _⟩⟩, fun s m => i ((k s).1 m).2⟩
end
theorem cr_eq_zero_over_infinitely_many_points {t V ρ b B e} (sh : U.IsDiscSheet₂ t V ρ b) (ze : IsClassWithoutForm U e) (rc : IsUnramifiedContinuousRep X t B U.J fun s => !![1, zC p (e s); 0, 1]) :
    ∃ᶠ z in cofinite, ∃ W ∈ X.PP t {z}, W ∈ X.PP t Bᶜ ∧ cr X t 1 (fun s => zC p (e s)) W = 0 := by
  obtain ⟨c, φ, lo⟩ := (l1_holds p X p2 U t V ρ b sh).1.2 e ze.1
  obtain ⟨rfl, rfl⟩ := ze.2 _ _ _ _ _ _ lo
  generalize (p : Qb p) ^ 2 * ρ = r at lo
  have t0 : t - X.c 0 = t := by rw [map_zero, sub_zero]
  have br := kummerCorner_main l1_holds p X p2 U t 0 V r b e 0 0 B (by rwa [t0]) rc
  rw [t0] at br
  have s := lo.2.1.2.2.2.1
  have fr : ∃ᶠ z : Qb p in cofinite, ‖z‖ ≤ ‖r‖ := frequently_cofinite_iff_infinite.2 (Set.infinite_of_injective_forall_mem (f := fun n : ℕ => r * n)
    (fun a b e => Nat.cast_injective (mul_left_cancel₀ s.1 e)) fun n => (norm_mul _ _).trans_le (mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _)))
  refine (fr.and_eventually (rc.2.1.insert 0).eventually_cofinite_notMem).mono fun z ⟨n, o⟩ => ?_
  obtain ⟨W, m, rfl⟩ := (s.2.2.2.1 z (by rw [lo.2.1.2.2.1]; simpa using n)).2.1
  have k := (br W m fun q => o (.inr q)).1
  refine ⟨W, ⟨m.1.1, m.1.2.1, rfl⟩, ⟨m.1.1, m.1.2.1, fun q => o (.inr q)⟩, (mul_eq_zero.1 (k.trans (by simp [ser, CurvesOverTowers.th]))).resolve_left ?_⟩
  rw [sub_zero, coe_Qb_eq_algebraMap]
  exact (map_ne_zero _).2 fun q => o (.inl q)
theorem class_without_form_mem_span_weight_zero {t V ρ b} (sh : U.IsDiscSheet₂ t V ρ b) : ∃ (n : ℕ) (f : Fin n → X.Au → ℂ_[p]), (∀ i, (HyperbolicCurves.HoldsNearIdentity₃ X fun g => ∀ s ∈ U.J, f i (g * s * g⁻¹) = X.res g • f i s) ∧
    ∃ (k : ℕ) (ν : Fin k → baM U) (w : Fin k → ℂ_[p]), ∀ s, f i s = ∑ j, w j * zC p ((ν j).1 s)) ∧ ∀ e, IsClassWithoutForm U e → ∃ a : Fin n → ℂ_[p], ∀ s, zC p (e s) = ∑ i, a i * f i s := by
  obtain ⟨Q, _, _, _, _, _, _, h₀⟩ := exists_proPGroupOf p2 U sh.1 sh.2.1 Set.finite_empty
  obtain ⟨E, h, rfl⟩ : ∃ E : HyperbolicCurves.Cu X Q, IsProPGroupOf U E ∧ E.t = t := let ⟨_, _, _, _, h⟩ := h₀; ⟨_, h, rfl⟩
  obtain ⟨m₀, m, e₀, l, G, li, sG, w0, w1, un⟩ := weightsZeroAndOne_holds p X p2 Q E h.1 ⟨⊤, inferInstanceAs (⊤ : Subgroup Q).Normal⟩
  have lg := fun i => (sG _).2 (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨s, hs⟩ : ∃ s : Finset Q, (Subgroup.closure (s : Set Q)).topologicalClosure = ⊤ := let ⟨M, C, k, G, _⟩ := h.1; (curveProP_openSubgroups_holds p Q _ _ M C k G.1 ⟨G.2.1, G.2.2.1, G.2.2.2.ge, G.2.2.2 ▸ normal_map_Nu M C p⟩).2.1
  refine ⟨m₀, fun i => e₀ i ∘ E.π, fun i => ⟨nearOne_mono (nearOne_and (w0 i).1.2 ((galoisActionAndLayers_holds p X p2 Q E h.1).2.2.1 ⊤).1) fun g ⟨x, κ, y, _⟩ s j => ?_, ?_⟩, fun e ze => ?_⟩
  · show e₀ i (E.π _) = _ • e₀ i (E.π s)
    rw [(y.2 s (h.2.1.ge j)).2.2, x κ y _ trivial, pow_zero, one_mul]
  · have z := (w0 i).1.1
    obtain ⟨k, ν, w, n1, n2⟩ := exists_eq_sum_mul_continuous_additive_padicInt hs (continuousOn_univ.1 z.2.1) fun x y => by simpa using (z.2.2.2 x trivial y trivial).2
    exact ⟨k, fun j => ⟨_, Hz_comp_pi_of_continuous_additive h (n1 j).1 (n1 j).2⟩, w, fun s => n2 _⟩
  obtain ⟨L, z, q⟩ := formRoots_dn1 p2 h ze.1
  obtain ⟨M, hM, -⟩ := un _ z
  have M0 : M.2 = 0 := eq_zero_of_infinite_sum_mul_values_eq_zero p2 sh.1 li ((cr_eq_zero_over_infinitely_many_points p2 sh ze (unipotent_matrix_cocycle_of_class p2 h z q)).mono fun y ⟨W, a, w, k⟩ => ⟨W, a, fun i => (lg i).2.1 ⟨W, w⟩, by
    have := congrFun (auxiliary_property_of_function p2 (E := E) (c := Sum.elim e₀ l) Finset.univ (by rintro (i | i); exacts [(w0 i).1.1, (w1 i).1.1]) (Sum.elim M.1 M.2)).2 ⟨W, w⟩
    rw [show ∑ j, Sum.elim M.1 M.2 j • Sum.elim e₀ l j = L from funext fun u => by simp [hM u trivial]] at this
    rw [← k, ← q]
    exact (this.trans (by simp [(w0 _).2, (w1 _).2])).symm⟩)
  exact ⟨M.1, fun s => (congrFun q s).symm.trans (by simpa [M0] using hM (E.π s) trivial)⟩
end ProPGrothendieck.CurvesOverTowers
