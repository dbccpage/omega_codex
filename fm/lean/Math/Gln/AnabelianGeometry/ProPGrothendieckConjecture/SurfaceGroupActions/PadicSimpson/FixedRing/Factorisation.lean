import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.FixedRing.CircleFunctions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.FixedRing.BoundedUnramified

noncomputable section
namespace ProPGrothendieck.PadicSimpsonCocycles
open NormedSpace IntermediateField Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence Polynomial
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {c : AnnulusChart X} (M : CompletedChartRing c)
theorem mem_chart_Z_iff_norm_eq_one (g : c.g = Polynomial.X) {z : Qb p} : z ∈ c.Z ↔ ‖z‖ = 1 :=
  ⟨fun h => by simpa [g] using h.2.2, fun h => ⟨(bas_norm_ϖ c).trans h.ge, h.le, by simpa [g] using h⟩⟩
theorem fixedRing_division_and_factorisation (ev : PlaceValuesAndConjugacy) (hp : p ≠ 2) (hF : ∀ (a : M.A) (δ : ℝ), 0 < δ → ModelElementCondition c M a → ∃ f ∈ (Qb p)⟮c.τ 0⟯, f ∈ c.Rb ∧ ‖a - M.j f‖ ≤ δ) (g : c.g = Polynomial.X) (a : M.A) (ha : ModelElementCondition c M a) :
    (∀ z : ℂ_[p], ‖z‖ = 1 → ∃ w a', ModelElementCondition c M a' ∧ ‖a'‖ ≤ ‖a‖ ∧ a = M.k w + (M.j (c.τ 0) - M.k z) * a') ∧
    (a ≠ 0 → ∃ (l : List ℂ_[p]) (u : M.Aˣ), (∀ z ∈ l, ‖z‖ = 1) ∧ a = (l.map fun z => M.j (c.τ 0) - M.k z).prod * u ∧ ∀ W, ‖M.e W u‖ = ‖a‖) := by
  let B := galoisFixedSubring M
  let al : Algebra ℂ_[p] B := (M.k.codRestrict B (gf_k M)).toAlgebra
  let na : NormedAlgebra ℂ_[p] B := { al with norm_smul_le := fun z b => (norm_k_mul M z b.1).le }
  have : CompleteSpace B := (galoisFixedSubring_closed M).completeSpace_coe
  let e : c.Y → B →ₐ[ℂ_[p]] ℂ_[p] := fun V => { (M.e V).comp B.subtype with commutes' := M.ek V }
  have tm := mem_adjoin_simple_self (Qb p) (c.τ 0)
  let T : B := ⟨M.j (c.τ 0), gf_j_of_mem_adjoin M tau_zero_mem_Rb tm⟩
  have eT : ∀ V, e V T = algebraMap (Qb p) ℂ_[p] (X.ev V.1 (c.τ 0)) := M.ej _ tau_zero_mem_Rb
  have pt : ∀ z : Qb p, ‖z‖ = 1 → ∃ V : c.Y, X.ev V.1 (c.τ 0) = z := fun z hz => by
    obtain ⟨V, hV⟩ := placesOver_point_nonempty (c := c) ev hp z
    exact ⟨⟨V, PP_mono (Set.singleton_subset_iff.2 ((mem_chart_Z_iff_norm_eq_one g).2 hz)) hV⟩, hV.2.2⟩
  have h : IsCircleFunctionRing e T := by
    refine ⟨fun b => M.nm b.1, fun V => ?_, fun z hz ε hε => ?_, fun b ε hε => ?_, ?_⟩
    · rw [eT]; exact (PadicComplex.norm_extends p _).trans ((mem_chart_Z_iff_norm_eq_one g).1 V.2.2.2)
    · obtain ⟨y, hy⟩ := (UniformSpace.Completion.denseRange_coe (α := Qb p)).exists_dist_lt z (lt_min hε one_pos)
      rw [dist_comm, dist_eq_norm, lt_min_iff] at hy
      obtain ⟨V, hV⟩ := pt y (by
        rw [← PadicComplex.norm_extends p]
        by_contra n
        have := hy.2
        rw [norm_sub_eq_max_of_norm_ne_norm (hz ▸ n), hz] at this
        simp at this)
      exact ⟨V, by rw [eT, hV]; exact hy.1⟩
    · obtain ⟨f, f1, f2, l⟩ := hF b.1 ε hε b.2
      obtain ⟨P, Q, q, co, k⟩ := exists_monic_coprime_aeval_div c.tr f1
      have q0 : ∀ V : c.Y, Q.eval (X.ev V.1 (c.τ 0)) ≠ 0 := fun V => denom_eval_ne_zero_of_mem_place c.tr V.2.1 V.2.2.1 q.ne_zero co (k ▸ mem_valuationSubring_of_mem_Rb f2 V)
      refine ⟨⟨M.j f, gf_j_of_mem_adjoin M f2 f1⟩, P.map (algebraMap (Qb p) _), Q.map (algebraMap (Qb p) _), fun y hy n => ?_, Subtype.ext (M.inj fun V => ?_), l⟩
      · obtain ⟨y, rfl⟩ := (IsAlgClosed.splits Q).mem_range_of_isRoot q.ne_zero n
        obtain ⟨V, hV⟩ := pt y ((PadicComplex.norm_extends p y).symm.trans hy)
        rw [eval_map, eval₂_at_apply, map_eq_zero] at n
        exact q0 V (hV ▸ n)
      · show e V (_ * _) = e V _
        have : e V ⟨M.j f, gf_j_of_mem_adjoin M f2 f1⟩ = algebraMap (Qb p) ℂ_[p] (X.ev V.1 f) := M.ej _ f2 V
        rw [map_mul, this, algHom_aeval_eq_eval_apply, algHom_aeval_eq_eval_apply, eT, eval_map, eval_map, eval₂_at_apply, eval₂_at_apply, ← map_mul, k, (value_aeval_div V.2.1 V.2.2.1 P (q0 V)).2, mul_div_cancel₀ _ (q0 V)]
    · have i : (c.τ 0)⁻¹ ∈ c.Rb := ⟨mem_Om_of_mem_adjoin_tau (inv_mem tm), 1, fun V m => by
        have n := (mem_chart_Z_iff_norm_eq_one g).1 m.2.2
        have := inv_mem_and_ev_inv m.1 m.2.1 (norm_pos_iff.1 (one_pos.trans_eq n.symm))
        exact ⟨this.1, by rw [this.2, norm_inv, n, inv_one]⟩⟩
      exact .of_mul_eq_one ⟨_, gf_j_of_mem_adjoin M i (inv_mem tm)⟩ (Subtype.ext (boundedUnramifiedMap_inv M tau_zero_mem_Rb i (bas_τ_ne c 0)))
  refine ⟨fun z hz => ?_, fun n => ?_⟩
  · obtain ⟨w, a', l, k⟩ := h.div hz ⟨a, ha⟩
    exact ⟨w, a'.1, a'.2, l, congrArg Subtype.val k⟩
  · obtain ⟨l, u, h1, h2, h3⟩ := h.exists_weierstrass_factorisation_circle_function (a := ⟨a, ha⟩) fun k => n (congrArg Subtype.val k)
    refine ⟨l, Units.map B.subtype.toMonoidHom u, h1, ?_, h3⟩
    have := congrArg B.subtype h2
    rw [map_mul, map_list_prod, List.map_map] at this
    exact this
end ProPGrothendieck.PadicSimpsonCocycles
