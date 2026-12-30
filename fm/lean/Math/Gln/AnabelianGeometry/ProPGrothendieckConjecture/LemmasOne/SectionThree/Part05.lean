import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasOne.SectionThree.Part07
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasOne.SectionThree.Part04

noncomputable section
namespace ProPGrothendieck.ProPGrothendieckLemmas
open Module Function PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels ProPGrothendieck.AbsoluteGenusZero.N
open scoped Classical

section
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f : ℕ} {R Ω κ : Type} [NormedCommRing R] [Field Ω] [Field κ] {P : PadicSections.G.LocalCurveModels.HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ} (E : El P b a ε)

theorem curve_parameter_admissible : IsLegendreParameter E.la.1 := by
  obtain ⟨hla, hla1⟩ := norm_lift_parameter_eq_one E
  exact ⟨two_ne_zero, fun h => by rw [h, norm_zero] at hla; exact zero_ne_one hla,
    fun h => by rw [h, sub_self, norm_zero] at hla1; exact zero_ne_one hla1⟩

theorem gamma_zero_eq_zero : E.γ 0 = 0 := by
  have := E.ok.2.2.2.2.2.2.2.1 0 (zero_mem _) 0 (zero_mem _)
  rw [add_zero] at this
  simpa using this

theorem gamma_nsmul (g : E.C.toCe.Q) (hg : g ∈ E.C.toCe.G 1) (n : ℕ) : E.γ (n • g) = n • E.γ g := by
  induction n with
  | zero => rw [zero_smul, zero_smul, gamma_zero_eq_zero]
  | succ n ih => rw [succ_nsmul, succ_nsmul, E.ok.2.2.2.2.2.2.2.1 _ (nsmul_mem hg n) _ hg, ih]

theorem finite_torsion_card_le_prime_pow_sq (m : ℕ) : Finite {g : E.C.toCe.Q // g ∈ E.C.toCe.G 1 ∧ l ^ m • g = 0} ∧
    Nat.card {g : E.C.toCe.Q // g ∈ E.C.toCe.G 1 ∧ l ^ m • g = 0} ≤ (l ^ m) ^ 2 := by
  obtain ⟨hf, hc⟩ := finite_and_card_torsion_le_sq E.la.1 (curve_parameter_admissible E) (l ^ m) (Nat.one_le_pow _ _ (Fact.out : l.Prime).pos)
  have hinj : Function.Injective (fun g : {g : E.C.toCe.Q // g ∈ E.C.toCe.G 1 ∧ l ^ m • g = 0} =>
      (⟨E.γ g.1, by rw [← gamma_nsmul E g.1 g.2.1, g.2.2, gamma_zero_eq_zero]⟩ : {P : Pt E.la.1 // l ^ m • P = 0})) :=
    fun g g' h => Subtype.ext (E.ok.2.2.2.2.2.2.1 g.2.1 g'.2.1 (congrArg Subtype.val h))
  exact ⟨Finite.of_injective _ hinj, (Nat.card_le_card_of_injective _ hinj).trans hc⟩

theorem level_eq_zero_of_mem_filtration_zero (x : E.toSv.Z) (n : ℕ) (h : E.toSv.at x n ∈ E.C.toCe.G 0) : E.toSv.at x n = 0 := by
  have h1 := norm_le_zero_iff.1 ((at_mem_iff_norm_levelParameter_le E x n le_rfl).1 h)
  rw [level_eq_class_levelParameter E x n, h1, cl_pt_zero_eq_zero]

theorem at_smul_eq_of_norm_sub_le (e : E.toSv.Z) (h0 : E.toSv.at e 0 = 0) (n : ℕ) (d d' : ℚ_[l]) (h : ‖d - d'‖ ≤ (l : ℝ) ^ (-(n : ℤ))) :
    E.toSv.at (d • e) n = E.toSv.at (d' • e) n := by
  rw [level_eq_class_levelParameter E (d • e) n, level_eq_class_levelParameter E (d' • e) n, levelParameter_smul_eq_of_norm_sub_le E e h0 n d d' h]

theorem at_smul_eq_zero_of_norm_le_pow (x : E.toSv.Z) (q : ℚ_[l]) (r M : ℕ) (hq : ‖q‖ ≤ (l : ℝ) ^ r) (hx : E.toSv.at x (M + r) = 0) : E.toSv.at (q • x) M = 0 := by
  have hl0 : ((l : ℚ_[l]) ^ r) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)
  have hlp : (0 : ℝ) < (l : ℝ) ^ r := pow_pos (Nat.cast_pos.2 (Fact.out : l.Prime).pos) r
  obtain ⟨z, hz⟩ : ∃ z : E.toSv.Z, z = ((l : ℚ_[l]) ^ r)⁻¹ • x := ⟨_, rfl⟩
  have e1 : x = (l ^ r : ℕ) • z := by
    rw [hz, ← Nat.cast_smul_eq_nsmul ℚ_[l], smul_smul, Nat.cast_pow, mul_inv_cancel₀ hl0, one_smul]
  have e2 : E.toSv.at z M = 0 := by
    have h1 := splitting_at_eq_pow_nsmul_at_add E.C.toCe z r M
    have h2 := ce_at_nsmul E.C.toCe (l ^ r) z (M + r)
    rw [← e1] at h2
    exact h1.trans (h2.symm.trans hx)
  have e3 : q • x = (q * (l : ℚ_[l]) ^ r) • z := by
    rw [hz, smul_smul, mul_assoc, mul_inv_cancel₀ hl0, mul_one]
  rw [e3]
  refine level_eq_zero_of_mem_filtration_zero E _ M (E.V.md.2.1 _ z M 0 ?_ (by
    have e4 : E.C.toCe.at z M = 0 := e2
    rw [e4]
    exact zero_mem _))
  rw [norm_mul, norm_pow, Padic.norm_p, inv_pow, ← div_eq_mul_inv, div_le_one hlp]
  exact hq

theorem exists_unimodular_combination_at_eq_zero (e : Fin 3 → E.toSv.Z) (h0 : ∀ i, E.toSv.at (e i) 0 = 0) (M : ℕ) :
    ∃ d : Fin 3 → ℤ_[l], (∃ i, d i = 1) ∧ E.toSv.at (∑ i, (d i : ℚ_[l]) • e i) M = 0 := by
  have hp : l.Prime := Fact.out
  obtain ⟨r, hr⟩ : ∃ r, r = 2 * M + 1 := ⟨_, rfl⟩
  obtain ⟨hfin, hcard⟩ := finite_torsion_card_le_prime_pow_sq E (M + r)
  haveI := Fintype.ofFinite {g : E.C.toCe.Q // g ∈ E.C.toCe.G 1 ∧ l ^ (M + r) • g = 0}
  have hlev : ∀ i, l ^ (M + r) • E.toSv.at (e i) (M + r) = 0 := fun i => by
    have := splitting_at_eq_pow_nsmul_at_add E.C.toCe (e i) (M + r) 0
    rw [zero_add] at this
    exact this.symm.trans (h0 i)
  let F : (Fin 3 → Fin (l ^ r)) → {g : E.C.toCe.Q // g ∈ E.C.toCe.G 1 ∧ l ^ (M + r) • g = 0} := fun c =>
    ⟨∑ i, (c i : ℕ) • E.toSv.at (e i) (M + r), sum_mem (fun i _ => nsmul_mem ((e i).1 (M + r)).2 _), by
      rw [Finset.smul_sum]
      exact Finset.sum_eq_zero fun i _ => by rw [smul_comm, hlev, smul_zero]⟩
  have hlt : Fintype.card {g : E.C.toCe.Q // g ∈ E.C.toCe.G 1 ∧ l ^ (M + r) • g = 0} < Fintype.card (Fin 3 → Fin (l ^ r)) := by
    rw [← Nat.card_eq_fintype_card]
    refine lt_of_le_of_lt hcard ?_
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul, ← pow_mul]
    exact Nat.pow_lt_pow_right hp.one_lt (by omega)
  obtain ⟨c, c', hne, hF⟩ := Fintype.exists_ne_map_eq_of_card_lt F hlt
  have hF' : ∑ i, (c i : ℕ) • E.toSv.at (e i) (M + r) = ∑ i, (c' i : ℕ) • E.toSv.at (e i) (M + r) := congrArg Subtype.val hF
  obtain ⟨D, hD⟩ : ∃ D : Fin 3 → ℤ, ∀ i, D i = ((c i : ℕ) : ℤ) - ((c' i : ℕ) : ℤ) := ⟨_, fun _ => rfl⟩
  have hD0 : ∃ i, D i ≠ 0 := by
    by_contra hall
    push_neg at hall
    refine hne (funext fun i => Fin.ext ?_)
    have := hall i
    rw [hD] at this
    omega
  have hlp : (0 : ℝ) < (l : ℝ) ^ r := pow_pos (Nat.cast_pos.2 hp.pos) r
  have hDb : ∀ i, |D i| < (l : ℤ) ^ r := fun i => by
    have h1 : ((c i : ℕ) : ℤ) < (l : ℤ) ^ r := by exact_mod_cast (c i).2
    have h2 : ((c' i : ℕ) : ℤ) < (l : ℤ) ^ r := by exact_mod_cast (c' i).2
    have h3 : (0 : ℤ) ≤ ((c i : ℕ) : ℤ) := Int.natCast_nonneg _
    have h4 : (0 : ℤ) ≤ ((c' i : ℕ) : ℤ) := Int.natCast_nonneg _
    rw [hD, abs_lt]
    constructor <;> linarith
  have hx : E.toSv.at (∑ i, ((D i : ℤ) : ℚ_[l]) • e i) (M + r) = 0 := by
    have h5 : ∀ i, levelAddHom E (M + r) (((D i : ℤ) : ℚ_[l]) • e i) = (c i : ℕ) • E.toSv.at (e i) (M + r) - (c' i : ℕ) • E.toSv.at (e i) (M + r) := fun i => by
      rw [Int.cast_smul_eq_zsmul, map_zsmul, hD, sub_smul, natCast_zsmul, natCast_zsmul]
      rfl
    show levelAddHom E (M + r) (∑ i, ((D i : ℤ) : ℚ_[l]) • e i) = 0
    rw [map_sum, Finset.sum_congr rfl (fun i _ => h5 i), Finset.sum_sub_distrib, hF', sub_self]
  obtain ⟨i₀, hi₀⟩ := Finite.exists_max (fun i => ‖((D i : ℤ) : ℚ_[l])‖)
  have hi₁ : ∀ i, ‖((D i : ℤ) : ℚ_[l])‖ ≤ ‖((D i₀ : ℤ) : ℚ_[l])‖ := hi₀
  have hq0 : ((D i₀ : ℤ) : ℚ_[l]) ≠ 0 := by
    obtain ⟨i, hi⟩ := hD0
    intro h
    have h1 := hi₁ i
    rw [h, norm_zero] at h1
    exact hi (Int.cast_eq_zero.1 (norm_le_zero_iff.1 h1))
  have hqn : ‖(((D i₀ : ℤ) : ℚ_[l]))⁻¹‖ ≤ (l : ℝ) ^ r := by
    have hnd : ¬ ((l : ℤ) ^ r ∣ D i₀) := fun hd => (Int.cast_ne_zero.1 hq0) (Int.eq_zero_of_abs_lt_dvd hd (hDb i₀))
    have h1 : ¬ ‖((D i₀ : ℤ) : ℚ_[l])‖ ≤ (l : ℝ) ^ (-(r : ℤ)) := fun h => hnd ((Padic.norm_int_le_pow_iff_dvd _ _).1 h)
    push_neg at h1
    rw [zpow_neg, zpow_natCast] at h1
    rw [norm_inv]
    exact (inv_lt_of_inv_lt₀ hlp h1).le
  refine ⟨fun i => ⟨((D i : ℤ) : ℚ_[l]) / ((D i₀ : ℤ) : ℚ_[l]), by
    rw [norm_div]; exact div_le_one_of_le₀ (hi₁ i) (norm_nonneg _)⟩, ⟨i₀, Subtype.ext (div_self hq0)⟩, ?_⟩
  have hy : ∑ i, (((D i : ℤ) : ℚ_[l]) / ((D i₀ : ℤ) : ℚ_[l])) • e i = (((D i₀ : ℤ) : ℚ_[l]))⁻¹ • ∑ i, ((D i : ℤ) : ℚ_[l]) • e i := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_smul, div_eq_inv_mul]
  show E.toSv.at (∑ i, (((D i : ℤ) : ℚ_[l]) / ((D i₀ : ℤ) : ℚ_[l])) • e i) M = 0
  rw [hy]
  exact at_smul_eq_zero_of_norm_le_pow E _ _ r M hqn hx

theorem isLocallyConstant_at_sum_smul (e : Fin 3 → E.toSv.Z) (h0 : ∀ i, E.toSv.at (e i) 0 = 0) (M : ℕ) :
    IsLocallyConstant (fun d : Fin 3 → ℤ_[l] => E.toSv.at (∑ i, (d i : ℚ_[l]) • e i) M) := by
  have hpos : (0 : ℝ) < (l : ℝ) ^ (-(M : ℤ)) := zpow_pos (Nat.cast_pos.2 (Fact.out : l.Prime).pos) _
  rw [IsLocallyConstant.iff_eventually_eq]
  intro d
  rw [Metric.eventually_nhds_iff]
  refine ⟨(l : ℝ) ^ (-(M : ℤ)), hpos, fun d' hd' => ?_⟩
  show levelAddHom E M (∑ i, (d' i : ℚ_[l]) • e i) = levelAddHom E M (∑ i, (d i : ℚ_[l]) • e i)
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => at_smul_eq_of_norm_sub_le E (e i) (h0 i) M _ _ ?_
  have h1 := (dist_pi_lt_iff hpos).1 hd' i
  rw [dist_eq_norm] at h1
  exact h1.le

theorem exists_padicInt_relation_of_level_zero (e : Fin 3 → E.toSv.Z) (h0 : ∀ i, E.toSv.at (e i) 0 = 0) :
    ∃ d : Fin 3 → ℤ_[l], (∃ i, d i = 1) ∧ ∑ i, (d i : ℚ_[l]) • e i = 0 := by
  have hcl : ∀ M, IsClosed {d : Fin 3 → ℤ_[l] | (∃ i, d i = 1) ∧ E.toSv.at (∑ i, (d i : ℚ_[l]) • e i) M = 0} := fun M => by
    have h1 : IsClosed {d : Fin 3 → ℤ_[l] | ∃ i, d i = 1} := by
      rw [Set.setOf_exists]
      exact isClosed_iUnion_of_finite fun i => isClosed_eq (continuous_apply i) continuous_const
    exact h1.inter ((isLocallyConstant_at_sum_smul E e h0 M).isClosed_fiber 0)
  obtain ⟨d, hd⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun M => {d : Fin 3 → ℤ_[l] | (∃ i, d i = 1) ∧ E.toSv.at (∑ i, (d i : ℚ_[l]) • e i) M = 0})
    (fun M d hd => ⟨hd.1, by
      have h2 := prime_nsmul_component_succ E.C.toCe (∑ i, (d i : ℚ_[l]) • e i) M
      have h3 : E.C.toCe.at (∑ i, (d i : ℚ_[l]) • e i) (M + 1) = 0 := hd.2
      rw [h3, smul_zero] at h2
      exact h2.symm⟩)
    (fun M => exists_unimodular_combination_at_eq_zero E e h0 M) (hcl 0).isCompact hcl
  rw [Set.mem_iInter] at hd
  exact ⟨d, (hd 0).1, Subtype.ext (funext fun n => Subtype.ext (hd n).2)⟩

theorem not_linearIndependent_three_of_log_eq_zero (e : Fin 3 → E.toSv.Z) (h : ∀ i, lg0 E.toSv (e i) = 0) : ¬ LinearIndependent ℚ_[l] e := by
  choose c hc using fun i => exists_at_pow_smul_eq_zero_of_lg0_eq_zero E (e i) (h i)
  obtain ⟨d, ⟨i₀, hi₀⟩, hd⟩ := exists_padicInt_relation_of_level_zero E (fun i => ((l : ℚ_[l]) ^ c i) • e i) hc
  rw [Fintype.not_linearIndependent_iff]
  refine ⟨fun i => (d i : ℚ_[l]) * (l : ℚ_[l]) ^ c i, ?_, i₀, ?_⟩
  · rw [← hd]
    exact Finset.sum_congr rfl fun i _ => (smul_smul _ _ _).symm
  · show ((d i₀ : ℤ_[l]) : ℚ_[l]) * (l : ℚ_[l]) ^ c i₀ ≠ 0
    rw [hi₀, PadicInt.coe_one]
    exact mul_ne_zero one_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero))
end
end ProPGrothendieck.ProPGrothendieckLemmas
