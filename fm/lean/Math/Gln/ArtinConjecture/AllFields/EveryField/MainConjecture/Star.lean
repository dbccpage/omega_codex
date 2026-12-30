import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Ring
noncomputable section
namespace ArtinAllFields.EF.MC
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing Iwasawa PowerSeries Filter
variable {p : ℕ} [Fact p.Prime] {R R' R'' A G H : Type} [CommRing R] [IsCNL R] [CommRing R'] [IsCNL R'] [CommRing R''] [IsCNL R''] [CommRing A]
  [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [CommGroup H] [TopologicalSpace H] [IsFiniteZpModule p H] (f : R →+* R') [IsLocalHom f]
variable [PComplete p R] [PComplete p R'] {J : Ideal R} {U : OpenSubgroup G} {θ Ξ θ' Ξ' : 𝔸 R G} {N : Subgroup G}
include p

theorem sim_equivalence (N : Subgroup G) : Equivalence (Sim (R := R) N) := by
  refine ⟨fun _ => ⟨1, algebraMap (𝕆 R) _ 1, isUnit_one, isUnit_one.map _, BoundaryRing₂.supp_alg 1 N.one_mem, by simp⟩, ?_, ?_⟩
  · rintro _ y ⟨_, b, ⟨u, rfl⟩, hb, s, rfl⟩
    have := IsFiniteZpModule.subgroup _ N.isClosed_topologicalClosure
    let ι : N.topologicalClosure →ₜ* G := ⟨Subgroup.subtype _, continuous_subtype_val⟩
    obtain ⟨b, rfl⟩ := (BoundaryRing₂.suppRange ι).1 (BoundaryRing₂.supp_mono s fun g m => ⟨⟨g, subset_closure m⟩, rfl⟩)
    obtain ⟨b, rfl⟩ := isUnit_of_map_unit _ _ hb
    refine ⟨_, _, u⁻¹.isUnit, b⁻¹.isUnit.map (push _ ι), fun V q n => ?_, ?_⟩
    · obtain ⟨_, ⟨g, rfl⟩, rfl⟩ := (BoundaryRing₂.suppRange ι).2 ⟨_, rfl⟩ V q n
      exact closure_minimal (Set.subset_preimage_image (QuotientGroup.mk (s := V.toSubgroup)) N) ((isClosed_discrete _).preimage QuotientGroup.continuous_mk) g.2
    · linear_combination (-y) * congrArg₂ (· * ·) (map_mul_eq_one (inc R G) u.inv_mul) (map_mul_eq_one (push _ ι) b.inv_mul)
  · rintro _ _ z ⟨u, b, hu, hb, s, rfl⟩ ⟨v, c, hv, hc, t, rfl⟩
    exact ⟨u * v, b * c, hu.mul hv, hb.mul hc, BoundaryRing₂.supp_mul s t fun _ a _ b => N.mul_mem a b, by rw [map_mul]; ring⟩
theorem BoundaryRing₂.exists_measureNorm_eq_of_sim (h : Sim N θ Ξ) (l : N ≤ U) : ∃ c u, θ = c * Ξ ∧ nm U c = inc R G u * c ^ U.index := by
  obtain ⟨u, b, hu, -, s, e⟩ := h
  obtain ⟨v, q⟩ := (hu.pow U.index).dvd (a := nm U u)
  exact ⟨_, v, e, by rw [measureNorm_mul₂, nm_eq_pow_index_of_supp U b (BoundaryRing₂.supp_mono s l), inc, ← mapCoeff_measureNorm₂, q, map_mul, map_pow]; ring⟩
theorem Sim.star (h : Sim N θ Ξ) (l : N ≤ U) : Star J U θ Ξ := by
  obtain ⟨c, u, rfl, e⟩ := BoundaryRing₂.exists_measureNorm_eq_of_sim h l
  exact ⟨u, by convert Ideal.zero_mem _; rw [measureNorm_mul₂, e]; ring⟩
theorem Star.congr (h : Star J U θ Ξ) (l : N ≤ U) (a : Sim N θ' θ) (b : Sim N Ξ' Ξ) : Star J U θ' Ξ' := by
  obtain ⟨c, u, rfl, e⟩ := BoundaryRing₂.exists_measureNorm_eq_of_sim a l
  obtain ⟨v, d, hv, hd, s, rfl⟩ := (sim_equivalence N).symm b
  obtain ⟨t, q⟩ := (hv.pow U.index).dvd (a := nm U v)
  obtain ⟨w, m⟩ := h
  refine ⟨u * w * t, (Ideal.unit_mul_mem_iff_mem _ (((hv.map (inc R G)).mul hd).pow U.index)).1 ?_⟩
  convert Ideal.mul_mem_left _ (nm U c) m using 1
  simp only [measureNorm_mul₂, e, nm_eq_pow_index_of_supp U d (BoundaryRing₂.supp_mono s l), inc, ← mapCoeff_measureNorm₂, q, map_mul, map_pow]; ring
theorem Star.map (h : Star J U θ Ξ) : Star (J.map f) U (measureRingMap f θ) (measureRingMap f Ξ) := by
  obtain ⟨u, m⟩ := h
  refine ⟨mapCoeff G (PowerSeries.map f) u, ?_⟩
  simp only [← BoundaryRing₂.measureRingMap_inc_apply, ← BoundaryRing₂.amap_nm_eq_nm_amap, ← map_pow, ← map_mul, ← map_sub, BoundaryRing₂.mem_map_iff_forall_measureCoeff_mem (p := p), BoundaryRing₂.cf_amap_eq_map_cf]
  exact fun V q k => Ideal.mem_map_of_mem f (BoundaryRing₂.mem_map_iff_forall_measureCoeff_mem.1 m V q k)
theorem Star.descend [Algebra R R'] [IsLocalHom (algebraMap R R')] (s : R' →ₗ[R] R ⧸ J) (one : s 1 = 1)
    (h : Star ⊥ U (measureRingMap (algebraMap R R') θ) (measureRingMap (algebraMap R R') Ξ)) : Star J U θ Ξ := by
  simpa only [Star, mul_assoc] using BoundaryRing₂.descend s one ((BoundaryRing₂.star_iff _).1 h).choose_spec

theorem Star.cancel {φ : H →ₜ* G} {a b : 𝔸 R H} (h : Star J (U.comap φ.toMonoidHom φ.continuous) a b) (s : Function.Surjective φ) {e}
    (he : IsPrimitive e) (ha : push _ φ a = e * θ) (hb : push _ φ b = e * Ξ) : Star J U θ Ξ := by
  obtain ⟨u, m⟩ := h
  have : push _ φ _ ∈ J.map (algebraMap R _) :=
    (Ideal.smul_top_eq_map J).le (Submodule.smul_top_le_comap_smul_top J ((push (𝕆 R) φ).toLinearMap.restrictScalars R) ((Ideal.smul_top_eq_map J).ge m))
  refine ⟨push _ φ u, BoundaryRing₂.cancel (BoundaryRing₂.prim U he he) ?_⟩
  convert this using 1
  simp only [map_sub, map_mul, map_pow, push_measureNorm_comap U s, ha, hb, measureNorm_mul₂, inc, push_mapCoeff,
    show (U.comap φ.toMonoidHom φ.continuous).index = U.index from Subgroup.index_comap_of_surjective _ s]
  ring
theorem Sim.cancel {φ : H →ₜ* G} {a b : 𝔸 R H} {M} (h : Sim M a b) (l : ∀ g ∈ M, φ g ∈ N) {e}
    (he : IsPrimitive e) (ha : push _ φ a = e * θ) (hb : push _ φ b = e * Ξ) : Sim N θ Ξ := by
  obtain ⟨u, c, hu, hc, s, rfl⟩ := h
  refine ⟨_, _, hu.map (push _ φ), hc.map (push _ φ), BoundaryRing₂.supp_push s φ l, (mul_cancel_left_mem_nonZeroDivisors he.mem_nonZeroDivisors).1 ?_⟩
  rw [← ha, map_mul, map_mul, hb, inc, push_mapCoeff, inc]; ring

theorem star_of_points (hθ : IsPrimitive θ) (hΞ : IsPrimitive Ξ) (h : ∀ r ≠ (0 : R), ∃ (O : Type) (_ : CommRing O) (_ : IsCNL O) (z : R →+* O)
    (_ : IsLocalHom z), z r ≠ 0 ∧ Star ⊥ U (measureRingMap z θ) (measureRingMap z Ξ)) : Star ⊥ U θ Ξ := by
  obtain ⟨u, e⟩ := BoundaryRing₂.points (x := nm U θ * Ξ ^ U.index) (BoundaryRing₂.prim U hθ hΞ) (by simpa only [BoundaryRing₂.star_iff] using h)
  exact ⟨u, by simp [e, mul_assoc]⟩

theorem sim_of_star [IsDomain R] [CharZero R] (cl : IsClosed (N : Set G)) (sat : ∀ g, g ^ p ∈ N → g ∈ N) (γ : G →ₜ* Multiplicative ℤ_[p])
    (hγ : ∀ g ∈ N, γ g = 1) (hθ : IsPrimitive (push _ γ θ)) (hΞ : IsPrimitive (push _ γ Ξ))
    (h : ∀ U : OpenSubgroup G, N ≤ U → IsCyclic (G ⧸ U.toSubgroup) → Star ⊥ U θ Ξ) : Sim N θ Ξ := BoundaryRing₂.sim γ hγ hθ hΞ h

end ArtinAllFields.EF.MC
