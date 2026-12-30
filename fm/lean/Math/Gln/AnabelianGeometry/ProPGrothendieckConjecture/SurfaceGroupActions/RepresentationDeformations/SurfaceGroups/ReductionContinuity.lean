import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.CocycleClause.SimilitudeLifting
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.IntegralFamilies.SeriesLinearity
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.SeriesCocycles.AffineMaps

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.A
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions
section
variable {p : ℕ} [Fact p.Prime] {V : Type} [Group V] [TopologicalSpace V] [IsTopologicalGroup V] [CompactSpace V] [T2Space V]
  [TotallyDisconnectedSpace V] {g : ℕ} {a b : Fin g → V}
omit [T2Space V] [TotallyDisconnectedSpace V] in
theorem index_eq_prime_pow_of_proP (hP : ProP p V) (U : OpenSubgroup V) : ∃ e, U.toSubgroup.index = p ^ e := by
  have hU := U.isOpen
  have := Subgroup.quotient_finite_of_isOpen _ hU
  have : U.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨n, hn⟩ := hP _ (Subgroup.isOpen_of_isClosed_of_finiteIndex _
    (Subgroup.normalCore_isClosed _ (Subgroup.isClosed_of_isOpen _ hU))) (Subgroup.normalCore_normal _)
  obtain ⟨e, -, he⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).1 (hn ▸ Subgroup.index_dvd_of_le (Subgroup.normalCore_le U.toSubgroup))
  exact ⟨e, he⟩
omit [T2Space V] in
theorem exists_coordinate_hom_dual_to_generators (hP : ProP p V) (h : IsProPSurfaceGroup p a b) (j : Fin g ⊕ Fin g) : ∃ c : V → ℤ_[p], Continuous c ∧
    (∀ x y, c (x * y) = c x + c y) ∧ ∀ k, c (Sum.elim a b k) = if j = k then 1 else 0 := by
  obtain ⟨-, ψ, c, -, hc, -, hw, hb⟩ := ProPGrothendieck.PadicSimpsonCocycles.cocyclesWithGivenValues_holds p g V ℤ_[p] (Sum.elim a b) 0 (fun k => if j = k then 1 else 0) (index_eq_prime_pow_of_proP hP)
    (by rwa [Sum.elim_comp_inl, Sum.elim_comp_inr]) (by simp) (by rw [PadicInt.norm_p]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)) (by simp) (by simp [ProPGrothendieck.SeriesGrowthTranscendence.sy])
  have h1 : ∀ x, ψ x = 1 := fun x => by simpa [sub_eq_zero] using (hb x).1
  exact ⟨c, hc, fun x y => by rw [((hb x).2.2 y).2, h1, one_mul], fun k => congrFun hw k⟩
omit [T2Space V] in
theorem additive_ext_generators (hP : ProP p V) (h : IsProPSurfaceGroup p a b) {Y : Type} [AddGroup Y] [TopologicalSpace Y] [T2Space Y] {f f' : V → Y}
    (hf : Continuous f) (hf' : Continuous f') (ma : ∀ x y, f (x * y) = f x + f y) (ma' : ∀ x y, f' (x * y) = f' x + f' y)
    (e : ∀ i, f (Sum.elim a b i) = f' (Sum.elim a b i)) (q : V) : f q = f' q := by
  have o : ∀ {F : V → Y}, (∀ x y, F (x * y) = F x + F y) → F 1 = 0 := fun m => by simpa using m 1 1
  have iv : ∀ {F : V → Y}, (∀ x y, F (x * y) = F x + F y) → ∀ x, F x⁻¹ = -F x := fun m x => by
    have := m x⁻¹ x
    rw [inv_mul_cancel, o m] at this
    exact eq_neg_of_add_eq_zero_left this.symm
  exact M.mk_dense hP h ⟨⟨⟨{q | f q = f' q}, fun {x y} (u : f x = f' x) (v : f y = f' y) => show f (x * y) = f' (x * y) by
    rw [ma, ma', u, v]⟩, (o ma).trans (o ma').symm⟩, fun {x} (u : f x = f' x) => show f x⁻¹ = f' x⁻¹ by rw [iv ma, iv ma', u]⟩
    (isClosed_eq hf hf') e q
omit [T2Space V] in
theorem monoidHom_ext_surface_generators (hP : ProP p V) (h : IsProPSurfaceGroup p a b) {G : Type} [Group G] [TopologicalSpace G] [T2Space G] (f f' : V →* G)
    (hf : Continuous f) (hf' : Continuous f') (e : ∀ i, f (Sum.elim a b i) = f' (Sum.elim a b i)) : f = f' :=
  MonoidHom.ext fun y => M.mk_dense hP h (f.eqLocus f') (isClosed_eq hf hf') e y
theorem continuous_toZModPow_reduction (E : ℕ) : Continuous (PadicInt.toZModPow (p := p) E) := by
  rw [continuous_discrete_rng]
  intro c
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  refine ⟨Metric.closedBall x ((p : ℝ) ^ (-E : ℤ)), fun y hy => ?_, IsUltrametricDist.isOpen_closedBall _ (zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _).ne',
    Metric.mem_closedBall_self (by positivity)⟩
  have : y - x ∈ RingHom.ker (PadicInt.toZModPow (p := p) E) := by
    rw [PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow]
    simpa [dist_eq_norm] using hy
  rw [RingHom.mem_ker, map_sub, sub_eq_zero] at this
  show _ = c
  rw [this]
  exact hx
end
end ProPGrothendieck.SurfaceGroupOuterActions.A
