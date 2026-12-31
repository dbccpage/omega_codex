import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.EigensectionFreeness.Basis

namespace AbsoluteGrothendieck.ConstantClassPlane.Free
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Filter Topology Matrix
noncomputable section

section
variable {K : Type} [NontriviallyNormedField K] [CharZero K] [IsUltrametricDist K] {r ρ : ℝ}

theorem fr_lift (hr : 0 < r) (hρ : 0 < ρ) {f : IteratedPowerSeries K} (hf : T2 r ρ f) :
    ∃ F : PowerSeries (TT K ρ), PowerSeries.map (TT K ρ).subtype F = f :=
  ⟨PowerSeries.mk fun i => ⟨PowerSeries.coeff i f, (fr_TT_iff hρ _).2 (((T2_slice hr hρ f).1 hf).1 i)⟩,
    by ext1 i; simp⟩

theorem fr_g1_pos (hr : 0 < r) (hρ : 0 < ρ) {π : TT K ρ} (h0 : π ≠ 0) : 0 < g1 ρ (π : PowerSeries K) := by
  have h1 := T2_C (K := K) hr hρ (π : PowerSeries K)
  rw [← h1.2]
  refine lt_of_le_of_ne (g2_nonneg hr hρ _) fun e => h0 ?_
  have := (g2_eq_zero hr hρ (h1.1.2 ((fr_TT_iff hρ _).1 π.2))).1 e.symm
  exact Subtype.ext ((map_eq_zero_iff _ PowerSeries.C_injective).1 this)

theorem fr_div_T2 (hr : 0 < r) (hρ : 0 < ρ) {π : TT K ρ} (hπ : Prime π) {q f g : IteratedPowerSeries K} (hq : T2 r ρ q)
    (hf : T2 r ρ f) (hg : T2 r ρ g) (hu : ∃ t ∈ TT K ρ, PowerSeries.coeff 1 q * t = 1)
    (e : q * f = PowerSeries.C (π : PowerSeries K) * g) :
    ∃ f', T2 r ρ f' ∧ f = PowerSeries.C (π : PowerSeries K) * f' := by
  obtain ⟨Q, rfl⟩ := fr_lift hr hρ hq
  obtain ⟨F, rfl⟩ := fr_lift hr hρ hf
  obtain ⟨G, rfl⟩ := fr_lift hr hρ hg
  have e1 : Q * F = PowerSeries.C π * G := by
    apply PowerSeries.map_injective (TT K ρ).subtype Subtype.val_injective
    rw [map_mul, map_mul, e, PowerSeries.map_C]; rfl
  have hP : (Ideal.span {π}).IsPrime := (Ideal.span_singleton_prime hπ.ne_zero).2 hπ
  have e2 := congrArg (PowerSeries.map (Ideal.Quotient.mk (Ideal.span {π}))) e1
  rw [map_mul, map_mul, PowerSeries.map_C, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self π),
    map_zero, zero_mul] at e2
  have e3 : PowerSeries.map (Ideal.Quotient.mk (Ideal.span {π})) Q ≠ 0 := by
    intro h0
    have h1 := congrArg (PowerSeries.coeff 1) h0
    rw [PowerSeries.coeff_map, map_zero, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h1
    obtain ⟨t, ht, h2⟩ := hu
    have h3 : PowerSeries.coeff 1 Q * ⟨t, ht⟩ = 1 := Subtype.ext (by simpa using h2)
    exact hπ.not_unit (isUnit_of_dvd_one (h3 ▸ h1.mul_right _))
  have e4 : ∀ i, π ∣ PowerSeries.coeff i F := fun i => by
    have h1 := congrArg (PowerSeries.coeff i) ((mul_eq_zero.1 e2).resolve_left e3)
    rwa [PowerSeries.coeff_map, map_zero, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h1
  choose t ht using e4
  refine ⟨PowerSeries.mk fun i => (t i : PowerSeries K), ?_, ?_⟩
  · rw [T2_slice hr hρ]
    simp only [PowerSeries.coeff_mk]
    refine ⟨fun i => (fr_TT_iff hρ _).1 (t i).2, ?_⟩
    have h1 := ((T2_slice hr hρ _).1 hf).2.div_const (g1 ρ (π : PowerSeries K))
    rw [zero_div] at h1
    refine h1.congr fun i => ?_
    have h2 := (fr_g1_pos hr hρ hπ.ne_zero).ne'
    rw [PowerSeries.coeff_map, ht i, map_mul, Subring.subtype_apply, Subring.subtype_apply,
      g1_mul hρ ((fr_TT_iff hρ _).1 π.2) ((fr_TT_iff hρ _).1 (t i).2)]
    field_simp
  · ext1 i
    rw [PowerSeries.coeff_map, ht i, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]; rfl
end

variable {p : ℕ} [Fact p.Prime] {h : ℕ} (D : PB p h)

theorem fr_div_A {n : ℕ} {π : TT D.K (D.ρ n)} (hπ : Prime π) {q f g : IteratedPowerSeries D.K} (hq : T2 (D.r n) (D.ρ n) q)
    (hu : ∃ t ∈ TT D.K (D.ρ n), PowerSeries.coeff 1 q * t = 1) (hf : f ∈ frA D n) (hg : g ∈ frA D n)
    (e : q * f = PowerSeries.C (π : PowerSeries D.K) * g) :
    ∃ f' ∈ frA D n, f = PowerSeries.C (π : PowerSeries D.K) * f' := by
  have hr := D.r_pos n
  have hρ := D.ρ_pos n
  obtain ⟨Ξ, hΞ⟩ := D.Xi_ex n
  obtain ⟨S, hS⟩ := T2_ring (K := D.K) hr hρ
  obtain ⟨u, hu1, hu2⟩ := D.A_rep le_top hΞ ((fr_mem _ _ _).1 hf)
  obtain ⟨v, hv1, hv2⟩ := D.A_rep le_top hΞ ((fr_mem _ _ _).1 hg)
  have h0 := D.rep_zero (D.Xi_sep hΞ) (g := fun a => q * u a - PowerSeries.C (π : PowerSeries D.K) * v a)
    ⟨by
      rw [eq_comm, ← sub_eq_zero.2 e, hu1, hv1, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ => by ring,
    fun a ha => ⟨(hS _).1 (sub_mem (mul_mem ((hS _).2 hq) ((hS _).2 (hu2 a ha).1))
      (mul_mem ((hS _).2 (fr_C_T2 D π.2)) ((hS _).2 (hv2 a ha).1))), fun _ _ => Subfield.mem_top _⟩⟩
  choose! w hw1 hw2 using fun a ha => fr_div_T2 hr hρ hπ hq (hu2 a ha).1 (hv2 a ha).1 hu (sub_eq_zero.1 (h0 a ha))
  refine ⟨∑ a ∈ Ξ, D.br a * w a, sum_mem fun a ha => mul_mem ((fr_mem _ _ _).2 (D.bracket_mem_levelRing n ⊤ a))
    (fr_T2_A D (hw1 a ha)), ?_⟩
  rw [hu1, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a ha => by rw [hw2 a ha, PB.br]; ring

end
end AbsoluteGrothendieck.ConstantClassPlane.Free
