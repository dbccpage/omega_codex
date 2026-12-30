import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Kunneth.OrthonormalBasis
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces
open C.Rec
variable {p : ℕ} [Fact p.Prime] {R S : Type} [CommRing R] [Algebra ℂ_[p] R] [CommRing S] [Algebra ℂ_[p] S]
  {f : R →ₐ[ℂ_[p]] S} {Z : Set (Pt p R)} {Z' : Set (Pt p S)}
theorem IsIso.bij_small (h : IsIso f Z' Z) (hZ : IsSpace Z) {r : ℝ} (hr : 0 < r) (k : ℤ) :
    (small r).Bij (small r) (AlexanderSpanierDeRhamCochain.map f) Z k Z' k := PerfectoidKunneth.bij_iso h hZ hr k
variable {ι X : Type} [Fintype ι] (D : Disc p ι X) {r : ℝ} {ω : AlexanderSpanierDeRhamCochain p (Hol D)} {α : M p ι}
theorem vanishes_times (hZ : IsSpace Z) (hr : 0 < r) {k : ℤ} (h : (small r).Vanishes Z k) :
    (small r).Vanishes (times Z (spec D)) (k + Fintype.card ι) := (PerfectoidKunneth.poly_times D hZ).vanishes_small hr h
theorem vanishes_spec (hr : 0 < r) {k : ℤ} (h : k ≠ Fintype.card ι) : (small r).Vanishes (spec D) k := by
  simpa using (PerfectoidKunneth.poly_spec D).vanishes_small hr (PerfectoidKunneth.vanishes_point (sub_ne_zero.2 h))
theorem isBasis_pole : PerfectoidKunneth.IsBasis (spec D) (Fintype.card ι) (AlexanderSpanierDeRhamCochain.pole D) := by
  rw [← zero_add (Fintype.card ι : ℤ)]
  exact ((PerfectoidKunneth.poly_spec D).isBasis (PerfectoidKunneth.isBasis_point _)).equiv (Equiv.prodPUnit _).symm fun a => by
    simp only [map_one, mul_one, AlexanderSpanierDeRhamCochain.pole, Equiv.prodPUnit_symm_apply, PerfectoidKunneth.coord, AddChar.coe_mk]
theorem PerfectoidKunneth.exists_cut (α : M p ι) (hr : 0 < r) : ∃ s : Finset (Pole p ι), ∀ a ∉ s, ‖α a‖ < r := by
  have := (cocompact_eq_cofinite (Pole p ι) ▸ zero_at_infty α).norm.eventually_lt_const (u := r) (by simpa)
  exact ⟨(eventually_cofinite.1 this).toFinset, by simp⟩
variable {D} in
theorem PerfectoidKunneth.hasPolar_iff (hr : 0 < r) {c} (e : (small r).Exact (spec D) (Fintype.card ι) (ω - Finsupp.linearCombination ℂ_[p] (AlexanderSpanierDeRhamCochain.pole D) c)) :
    HasPolar D r ω α ↔ ∀ a, ‖c a - α a‖ < r := by
  classical
  have k (s : Finset (Pole p ι)) : (small r).Exact (spec D) (Fintype.card ι) (ω - ∑ a ∈ s, α a • AlexanderSpanierDeRhamCochain.pole D a) ↔ ∀ a, ‖c a - if a ∈ s then α a else 0‖ < r := by
    refine (PerfectoidKunneth.exact_congr ?_).trans (((isBasis_pole D).exact r hr (c - ∑ a ∈ s, .single a (α a))).trans ?_)
    · simpa using e
    · simp [Finsupp.single_apply]
  simp only [HasPolar, k]
  have l {s : Finset (Pole p ι)} (h : ∀ a ∉ s, ‖α a‖ < r) (a) : ‖c a - if a ∈ s then α a else 0‖ < r ↔ ‖c a - α a‖ < r :=
    PerfectoidKunneth.near_iff (by split_ifs with m <;> simp [hr, h, m])
  exact ⟨fun ⟨s, u, v⟩ a => (l u a).1 (v a), fun v => (PerfectoidKunneth.exists_cut α hr).imp fun s u => ⟨u, fun a => (l u a).2 (v a)⟩⟩
variable {D} in
theorem HasPolar.exists_comb : HasPolar D r ω α → ∃ c, (small r).Exact (spec D) (Fintype.card ι) (ω - Finsupp.linearCombination ℂ_[p] (AlexanderSpanierDeRhamCochain.pole D) c) :=
  fun ⟨s, _, e⟩ => ⟨∑ a ∈ s, .single a (α a), by simpa using e⟩
theorem PerfectoidKunneth.exists_M (g : Pole p ι → ℂ_[p]) (h : ∀ r > 0, ∃ c : Pole p ι →₀ ℂ_[p], ∀ a, ‖c a - g a‖ < r) : ∃ α : M p ι, ⇑α = g := by
  refine ⟨⟨⟨g, continuous_of_discreteTopology⟩, Metric.tendsto_nhds.2 fun r hr => ?_⟩, rfl⟩
  obtain ⟨c, h⟩ := h r hr
  filter_upwards [cocompact_le_cofinite c.support.eventually_cofinite_notMem] with a m
  simpa [Finsupp.notMem_support_iff.1 m] using h a
variable {D}
theorem exists_hasPolar (hr : 0 < r) (h : (small r).Closed (spec D) (Fintype.card ι) ω) : ∃ α, HasPolar D r ω α := by
  obtain ⟨c, e⟩ := (isBasis_pole D).span r hr ω h
  obtain ⟨α, k⟩ := PerfectoidKunneth.exists_M c fun r hr => ⟨c, by simp [hr]⟩
  exact ⟨α, (PerfectoidKunneth.hasPolar_iff hr e).2 (by simp [k, hr])⟩
theorem HasPolar.exact_iff (h : HasPolar D r ω α) (hr : 0 < r) : (small r).Exact (spec D) (Fintype.card ι) ω ↔ ‖α‖ < r := by
  obtain ⟨c, e⟩ := h.exists_comb
  rw [PerfectoidKunneth.exact_congr e, (isBasis_pole D).exact r hr, forall_congr' fun a => PerfectoidKunneth.near_iff ((PerfectoidKunneth.hasPolar_iff hr e).1 h a)]
  refine ⟨fun H => ?_, fun H a => (α.toBCF.norm_coe_le_norm a).trans_lt H⟩
  obtain ⟨s, k⟩ := PerfectoidKunneth.exists_cut α (half_pos hr)
  obtain ⟨b, l, u, v⟩ := ((eventually_ge_nhds (half_lt_self hr)).and (s.eventually_all.2 fun a _ => eventually_ge_nhds (H a))).exists_lt
  exact ((BoundedContinuousFunction.norm_le (f := α.toBCF) (by linarith)).2 fun a => (em _).elim (v a) fun n => (k a n).le.trans u).trans_lt l
theorem hasPolar_polar (h : ∀ r > 0, (small r).Closed (spec D) (Fintype.card ι) ω) (hr : 0 < r) : HasPolar D r ω (polar D ω) := by
  refine Classical.epsilon_spec (p := fun α => ∀ r > 0, HasPolar D r ω α) ?_ r hr
  choose! c e using fun r hr => (isBasis_pole D).span r hr ω (h r hr)
  have n (r : ℝ) (hr : 0 < r) (a) : ∀ᶠ s in 𝓝[>] 0, c s a ∈ Metric.ball (c r a) r := eventually_of_mem (Ioc_mem_nhdsGT hr) fun s m =>
    mem_ball_iff_norm.2 (((isBasis_pole D).exact r hr (c s - c r)).1 (by simpa using (e r hr).sub (PerfectoidKunneth.exact_mono (e s m.1) m.1.le m.2)) a)
  have T (a) : ∃ g, Tendsto (c · a) (𝓝[>] 0) (𝓝 g) := cauchy_map_iff_exists_tendsto.1 (Metric.cauchy_iff.2 ⟨inferInstance, fun r hr =>
    ⟨Metric.ball (c r a) r, n r hr a, fun x u y v => by rwa [IsUltrametricDist.ball_eq_of_mem v] at u⟩⟩)
  choose g T using T
  have H (r hr a) := mem_ball_iff_norm'.1 ((IsUltrametricDist.isClosed_ball _ _).mem_of_tendsto (T a) (n r hr a))
  obtain ⟨α, rfl⟩ := PerfectoidKunneth.exists_M g fun r hr => ⟨_, H r hr⟩
  exact ⟨α, fun r hr => (PerfectoidKunneth.hasPolar_iff hr (e r hr)).2 (H r hr)⟩
theorem polar_eq (h : ∀ r > 0, HasPolar D r ω α) : polar D ω = α := by
  refine DFunLike.ext _ _ fun a => eq_of_forall_dist_le fun r hr => ?_
  obtain ⟨c, e⟩ := (h r hr).exists_comb
  have k : HasPolar D r ω (polar D ω) := Classical.epsilon_spec (p := fun α => ∀ r > 0, HasPolar D r ω α) ⟨α, h⟩ r hr
  simpa [dist_eq_norm] using (PerfectoidKunneth.usub ((PerfectoidKunneth.hasPolar_iff hr e).1 (h r hr) a) ((PerfectoidKunneth.hasPolar_iff hr e).1 k a)).le
end ArtinSoluble.L.BerkovichSpaces
