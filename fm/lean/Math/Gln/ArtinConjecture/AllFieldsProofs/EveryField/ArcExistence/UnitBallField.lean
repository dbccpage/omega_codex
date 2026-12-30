import Gln.ArtinConjecture.AllFieldsProofs.EveryField.ArcExistence.CentreClosedPoint
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Density.Word
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.CriticalPoints.GeneralPoints.CornerEntry
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.ArcExistence
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Companions₂
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing Filter Topology

variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {C : CompleteFieldOverPadicComplex p} [Algebra O C]

theorem num_isDiscreteValuationRing (N : LocalAtP.Num O (C : Type)) : IsDiscreteValuationRing N.Λ := by
  have hp : (p : N.Λ) ≠ 0 := fun h => by
    have h'' := congrArg (Subtype.val : N.Λ → (C : Type)) h
    haveI : CharZero C := charZero_of_injective_algebraMap (algebraMap ℂ_[p] (C : Type)).injective
    exact Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero ((map_natCast N.Λ.val p).symm.trans h'')
  have hu : (p : N.Λ) ∈ maximalIdeal N.Λ := by
    rw [← map_natCast (algebraMap O N.Λ)]
    exact map_nonunit _ _ (IsScal.p_mem (p := p) (O := O))
  haveI : IsDiscreteValuationRing O := IsScal.isDVR (p := p)
  haveI : IsDomain O := IsScal.isDomain (p := p)
  haveI : Ring.DimensionLEOne N.Λ := Ring.DimensionLEOne.of_isIntegral O N.Λ
  haveI : IsDedekindRing N.Λ := by constructor
  haveI : IsDedekindDomain N.Λ := by constructor
  haveI : IsPrincipalIdealRing N.Λ := IsPrincipalIdealRing.of_finite_maximals (by
    refine (Set.finite_singleton (maximalIdeal N.Λ)).subset fun I hI => ?_
    exact eq_maximalIdeal hI)
  exact { not_a_field' := fun h => hp (Ideal.mem_bot.1 (h ▸ hu)) }

variable (h1 : ∀ a : O, ‖algebraMap O C a‖ ≤ 1) (h2 : ∀ a ∈ maximalIdeal O, ‖algebraMap O C a‖ < 1) (N : LocalAtP.Num O (C : Type))
include h1 h2

theorem norm_unit {x : N.Λ} (hx : IsUnit x) : ‖(x : C)‖ = 1 := by
  obtain ⟨u, rfl⟩ := hx
  refine le_antisymm ((num_norm h1 h2 N).1 _) ?_
  have e : ‖((u : N.Λ) : C)‖ * ‖((↑u⁻¹ : N.Λ) : C)‖ = 1 := by
    rw [← norm_mul, ← Subalgebra.coe_mul, Units.mul_inv]; simp
  nlinarith [(num_norm h1 h2 N).1 (↑u⁻¹ : N.Λ), norm_nonneg ((u : N.Λ) : C)]

theorem num_small {x : N.Λ} : ¬ IsUnit x ↔ ‖(x : C)‖ < 1 :=
  ⟨(num_norm h1 h2 N).2 x, fun h u => h.ne (norm_unit h1 h2 N u)⟩

theorem exists_unif : ∃ π : N.Λ, (π : C) ≠ 0 ∧ ‖(π : C)‖ < 1 ∧ maximalIdeal N.Λ = Ideal.span {π} ∧
    ∀ (e : ℕ) (x : N.Λ), x ∈ maximalIdeal N.Λ ^ e ↔ ‖(x : C)‖ ≤ ‖(π : C)‖ ^ e := by
  haveI := num_isDiscreteValuationRing N
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible N.Λ
  have hm := (IsDiscreteValuationRing.irreducible_iff_uniformizer π).1 hπ
  have lt : ‖(π : C)‖ < 1 := (num_small h1 h2 N).1 hπ.not_isUnit
  have ne : (π : C) ≠ 0 := fun h => hπ.ne_zero (Subtype.ext h)
  refine ⟨π, ne, lt, hm, fun e x => ?_⟩
  rw [hm, Ideal.span_singleton_pow]
  refine Ideal.mem_span_singleton.trans ?_
  constructor
  · rintro ⟨y, rfl⟩
    rw [Subalgebra.coe_mul, norm_mul, SubmonoidClass.coe_pow, norm_pow]
    exact mul_le_of_le_one_right (by positivity) ((num_norm h1 h2 N).1 y)
  · intro h
    rcases eq_or_ne x 0 with rfl | hx
    · exact dvd_zero _
    obtain ⟨n, hn⟩ := IsDiscreteValuationRing.associated_pow_irreducible hx hπ
    obtain ⟨u, hu⟩ := hn.symm
    have hxn : ‖(x : C)‖ = ‖(π : C)‖ ^ n := by
      rw [← hu, Subalgebra.coe_mul, norm_mul, SubmonoidClass.coe_pow, norm_pow, norm_unit h1 h2 N u.isUnit, mul_one]
    rw [hxn] at h
    exact (pow_dvd_pow π ((pow_le_pow_iff_right_of_lt_one₀ (norm_pos_iff.2 ne) lt).1 h)).trans hn.symm.dvd

theorem num_cont {T : Type} [TopologicalSpace T] {u : T → N.Λ} : IsCont N.Λ u ↔ Continuous fun t => (u t : C) := by
  obtain ⟨π, ne, lt, -, hπ⟩ := exists_unif h1 h2 N
  haveI : IsLocalHom (algebraMap N.Λ N.Λ) := ⟨fun _ => id⟩
  rw [isCont_self_iff, continuous_iff_continuousAt]
  constructor
  · intro h t
    refine Metric.tendsto_nhds.2 fun ε he => ?_
    obtain ⟨e, hlt⟩ := exists_pow_lt_of_lt_one he lt
    filter_upwards [h e t] with a ha
    rw [dist_eq_norm]
    exact ((hπ e _).1 ha).trans_lt hlt
  · intro h e t
    filter_upwards [Metric.tendsto_nhds.1 (h t) (‖(π : C)‖ ^ e) (pow_pos (norm_pos_iff.2 ne) e)] with a ha
    rw [dist_eq_norm] at ha
    exact (hπ e _).2 ha.le

theorem ball_exists_field : ∃ F : Subfield (C : Type), CompleteSpace F ∧ (∀ x : N.Λ, (x : C) ∈ F) ∧ ∀ x ∈ F, ‖x‖ ≤ 1 → x ∈ N.Λ := by
  obtain ⟨π, ne, lt, hm, hπ⟩ := exists_unif h1 h2 N
  haveI := num_isDiscreteValuationRing N
  have hπ0 : π ≠ 0 := fun h => ne (by simp [h])
  have frac : ∀ x ∈ Subfield.closure (N.Λ : Set (C : Type)), ∃ k : ℕ, x * (π : C) ^ k ∈ N.Λ := by
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Subfield.mem_closure_iff.1 hx
    rw [show Subring.closure (N.Λ : Set (C : Type)) = N.Λ.toSubring from Subring.closure_eq N.Λ.toSubring] at ha hb
    rcases eq_or_ne b 0 with rfl | b0
    · exact ⟨0, by simp⟩
    have hi : Irreducible π := (IsDiscreteValuationRing.irreducible_iff_uniformizer π).2 hm
    obtain ⟨n, hn⟩ := IsDiscreteValuationRing.associated_pow_irreducible (x := (⟨b, hb⟩ : N.Λ)) (fun h => b0 (congrArg Subtype.val h)) hi
    obtain ⟨u, hu⟩ := hn
    have e : b * ((u : N.Λ) : C) = (π : C) ^ n := by simpa using congrArg Subtype.val hu
    refine ⟨n, ?_⟩
    rw [← e, show a / b * (b * ((u : N.Λ) : C)) = a * ((u : N.Λ) : C) by field_simp]
    exact mul_mem ha (u : N.Λ).2
  have ball : ∀ x ∈ Subfield.closure (N.Λ : Set (C : Type)), ‖x‖ ≤ 1 → x ∈ N.Λ := by
    intro x hx h
    obtain ⟨k, hk⟩ := frac x hx
    have : (⟨_, hk⟩ : N.Λ) ∈ maximalIdeal N.Λ ^ k := (hπ k _).2 (by
      rw [norm_mul, norm_pow]; exact mul_le_of_le_one_left (by positivity) h)
    rw [hm, Ideal.span_singleton_pow] at this
    replace this := Ideal.mem_span_singleton.1 this
    obtain ⟨y, hy⟩ := this
    have e : x * (π : C) ^ k = (π : C) ^ k * (y : C) := by simpa using congrArg Subtype.val hy
    rw [mul_comm] at e
    rw [mul_left_cancel₀ (pow_ne_zero _ ne) e]
    exact y.2
  refine ⟨_, ?_, fun x => Subfield.subset_closure x.2, ball⟩
  refine IsClosed.completeSpace_coe (s := (Subfield.closure (N.Λ : Set (C : Type)) : Set (C : Type))) (hs := ?_)
  refine isClosed_of_closure_subset fun x hx => ?_
  obtain ⟨m, hm1⟩ : ∃ m : ℕ, ‖x * (π : C) ^ m‖ ≤ 1 := by
    obtain ⟨m, hlt⟩ := exists_pow_lt_of_lt_one (show (0:ℝ) < 1 / (‖x‖ + 1) by positivity) lt
    refine ⟨m, ?_⟩
    rw [norm_mul, norm_pow]
    have := mul_le_mul_of_nonneg_left hlt.le (norm_nonneg x)
    exact this.trans (by rw [mul_one_div, div_le_one (by positivity)]; linarith)
  have ap : ∀ e : ℕ, ∃ a : N.Λ, ‖x * (π : C) ^ m - a‖ ≤ ‖(π : C)‖ ^ e := by
    intro e
    obtain ⟨y, hy, hd⟩ := Metric.mem_closure_iff.1 hx (‖(π : C)‖ ^ e) (pow_pos (norm_pos_iff.2 ne) e)
    rw [dist_eq_norm] at hd
    have d : ‖x * (π : C) ^ m - y * (π : C) ^ m‖ ≤ ‖(π : C)‖ ^ e := by
      rw [← sub_mul, norm_mul, norm_pow]
      exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) lt.le)).trans hd.le
    have h : ‖y * (π : C) ^ m‖ ≤ 1 := by
      rw [show y * (π : C) ^ m = x * (π : C) ^ m + -(x * (π : C) ^ m - y * (π : C) ^ m) by ring]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hm1 ?_)
      rw [norm_neg]; exact d.trans (pow_le_one₀ (norm_nonneg _) lt.le)
    exact ⟨⟨_, ball _ (mul_mem hy (pow_mem (Subfield.subset_closure π.2) m)) h⟩, d⟩
  choose a ha using ap
  obtain ⟨L, hL⟩ := IsPrecomplete.prec' (I := maximalIdeal N.Λ) (M := N.Λ) a fun {i j} l => by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
    refine (hπ i _).2 ?_
    rw [Subalgebra.coe_sub, show ((a i : N.Λ) : C) - a j = (x * (π : C) ^ m - a j) + -(x * (π : C) ^ m - a i) by ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((ha j).trans (pow_le_pow_of_le_one (norm_nonneg _) lt.le l)) ?_)
    rw [norm_neg]; exact ha i
  have e : x * (π : C) ^ m = (L : C) := by
    refine sub_eq_zero.1 (norm_le_zero_iff.1 (le_of_tendsto_of_tendsto' tendsto_const_nhds (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) lt) fun e => ?_))
    have k := hL e
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, hπ, Subalgebra.coe_sub] at k
    rw [show x * (π : C) ^ m - (L : C) = (x * (π : C) ^ m - a e) + ((a e : C) - L) by ring]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (ha e) k)
  rw [show x = (L : C) / (π : C) ^ m by rw [← e]; field_simp]
  exact div_mem (Subfield.subset_closure L.2) (pow_mem (Subfield.subset_closure π.2) m)

end ArtinAllFieldsProofs.ArcExistence
