import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Polydiscs.Coefficients
noncomputable section
open Filter Topology
namespace ArtinSoluble.C.Rec
variable {p : ℕ} [Fact p.Prime] {ι κ κ' X Y Z : Type} [Fintype ι] [Fintype κ] [Fintype κ']
  {R R' : Subring ℂ_[p]}

namespace Disc
variable {D : Disc p ι X} {E : Disc p κ Y} {F : Disc p κ' Z} {f g : X → ℂ_[p]} {c : (ι → PInvertedNaturals p) → ℂ_[p]}
  {φ : X → Y} {ρ ε : ℝ}
open Ser

theorem IsMor.mono (h : D.IsMor E R φ) (hR : R ≤ R') : D.IsMor E R' φ := fun i a => holIn_mono hR (h i a)
theorem IsMor.int (h : D.IsMor E R φ) : D.IsMor E (padicComplexIntegers₄ p) φ := fun i a =>
  mem_int.2 ⟨mem_hol (h i a), fun x => by
    rw [norm_addChar]; exact Real.rpow_le_one (norm_nonneg _) (E.lt _ _).le (exponent_nonneg₂ _)⟩
theorem IsMor.rad_le (h : D.IsMor E R φ) (hρ : ρ < 1) : ∃ ρ' < 1, ∀ x, D.rad x ≤ ρ → E.rad (φ x) ≤ ρ' := by
  have : ∀ i, ∀ᶠ B in 𝓝 (1 : ℝ), ∀ x, D.rad x ≤ ρ → ‖E.T (φ x) i 1‖ ≤ B := fun i => by
    obtain ⟨B, hB, k⟩ := exists_bound_lt (h.int i 1) (x₀ := D.nonempty.some) (E.lt _ _) hρ
    filter_upwards [eventually_ge_nhds hB] with C hC x hx using (k x hx).trans hC
  obtain ⟨B, hB, k, B0⟩ := ((eventually_all.2 this).and (eventually_ge_nhds one_pos)).exists_lt
  exact ⟨B, hB, fun x hx => (pi_norm_le_iff_of_nonneg B0).2 fun i => k i x hx⟩
theorem IsMor.comp_mem (h : D.IsMor E R φ) {f : Y → ℂ_[p]} (hf : f ∈ E.holIn R) : f ∘ φ ∈ D.holIn R := by
  refine Approx.mem fun ρ hρ ε hε => ?_
  obtain ⟨r, hr, l⟩ := h.rad_le hρ
  obtain ⟨g, hg, k⟩ := mem_holIn.1 hf r hr ε hε
  refine ⟨g ∘ φ, poly_ind (P := fun g => g ∘ φ ∈ D.holIn R) (fun r hr a => ?_) (fun _ _ => add_mem) hg,
    fun x hx => k _ (l x hx)⟩
  rw [show (r • E.mon a) ∘ φ = (fun _ => r) * ∏ i, fun x => E.T (φ x) i (a i) by ext; simp [mon]]
  exact mul_mem (const_mem hr) (prod_mem fun i _ => h i _)
theorem isMor_id : D.IsMor D R id := T_mem
theorem IsMor.comp {ψ : Y → Z} (h' : E.IsMor F R ψ) (h : D.IsMor E R φ) : D.IsMor F R (ψ ∘ φ) :=
  fun i a => h.comp_mem (h' i a)
theorem isMor_fst : (D.prod E).IsMor D R Prod.fst := fun i a => T_mem (D := D.prod E) (.inl i) a
theorem isMor_snd : (D.prod E).IsMor E R Prod.snd := fun i a => T_mem (D := D.prod E) (.inr i) a
theorem IsMor.prod {ψ : X → Z} (h : D.IsMor E R φ) (h' : D.IsMor F R ψ) : D.IsMor (E.prod F) R fun x => (φ x, ψ x) :=
  Sum.rec h h'

def IsMor.hom (h : D.IsMor E R φ) : E.holIn R →+* D.holIn R where
  toFun f := ⟨f.1 ∘ φ, h.comp_mem f.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

variable (D R) in
def var (i : ι) (a : PInvertedNaturals p) : D.holIn R := ⟨_, T_mem i a⟩

variable (D R) in
def defIdeal : Ideal (D.holIn R) := .span (insert (p : D.holIn R) (Set.range (D.var R · 1)))

variable [IsRingOfIntegersOfClosed R]

theorem _root_.ArtinSoluble.C.Rec.Ser.coe_int (f : D.holIn R) : f.1 ∈ D.int := holIn_mono IsRingOfIntegersOfClosed.le f.2

theorem _root_.ArtinSoluble.C.Rec.Ser.const_dvd {r : ℂ_[p]} (hr : r ∈ R) (f : D.holIn R) (h : ∀ b, ‖D.coeff f b‖ ≤ ‖r‖) : ⟨_, const_mem hr⟩ ∣ f := by
  refine ⟨⟨_, (series_smul r⁻¹ (isSeries_coeff (mem_hol f.2))).mem fun b => ?_⟩, ?_⟩
  · simpa [div_eq_inv_mul] using IsRingOfIntegersOfClosed.div _ (coeff_mem IsRingOfIntegersOfClosed.closed f.2 b) r hr (h b)
  ext x
  by_cases r0 : r = 0
  · simpa [r0] using (norm_le_iff (mem_hol f.2)).2 h x
  · simp [r0]

open Classical in
theorem _root_.ArtinSoluble.C.Rec.Ser.exists_split (f : D.holIn R) (e : ι → PInvertedNaturals p) : ∃ g h : D.holIn R, f = g * ⟨_, mon_mem e⟩ + h ∧
    ∀ b, D.coeff h b = if e ≤ b then 0 else D.coeff f b := by
  have hf := isSeries_coeff (mem_hol f.2)
  obtain ⟨g, hg⟩ := D.exists_isSeries (c := fun b => D.coeff f (e + b)) fun ρ h0 h1 => by
    have := ((hf.conv ρ h0 h1).comp (add_right_injective e).tendsto_cofinite).div_const (ρ ^ deg e)
    rw [zero_div] at this
    refine this.congr fun b => ?_
    simp only [Function.comp, deg_add, Real.rpow_add h0]; field_simp
  have k : D.IsSeries (fun b => if e ≤ b then D.coeff f b else 0) (g * D.mon e) := by
    refine ⟨fun ρ h0 h1 => squeeze_zero (fun _ => by positivity) (fun b => ?_) (hf.conv ρ h0 h1), fun x => ?_⟩
    · gcongr; split_ifs <;> simp
    refine ((add_right_injective e).hasSum_iff fun b hb => ?_).1 (((hg.sum x).mul_right _).congr_fun fun b => ?_)
    · rw [if_neg, zero_mul]
      intro l
      choose d hd using fun i => exponent_exists_add_of_le (l i)
      exact hb ⟨d, (funext hd).symm⟩
    · rw [Function.comp_apply, if_pos (show e ≤ e + b from fun i => le_add_of_nonneg_right (PInvertedNaturals.nonneg _)),
        mon_add, Pi.mul_apply]; ring
  refine ⟨⟨g, hg.mem fun _ => coeff_mem IsRingOfIntegersOfClosed.closed f.2 _⟩, _, (add_sub_cancel _ _).symm, fun b => ?_⟩
  refine (congrFun (series_sub hf k).coeff_eq b).trans ?_
  by_cases l : e ≤ b <;> simp [l]

theorem mem_span_iff {r : ℂ_[p]} (hr : r ∈ R) (s : Set ι) (a : ι → PInvertedNaturals p) (f : D.holIn R) :
    f ∈ Ideal.span (insert ⟨_, const_mem hr⟩ ((fun i => D.var R i (a i)) '' s)) ↔
      ∀ b : ι → PInvertedNaturals p, (∀ i ∈ s, b i < a i) → ‖D.coeff f b‖ ≤ ‖r‖ := by
  classical
  constructor
  · intro h
    induction h using Submodule.span_induction with
    | mem f hf =>
      intro b hb
      rcases hf with rfl | ⟨i, hi, rfl⟩
      · exact (norm_le_iff (mem_hol (const_mem hr))).1 (fun _ => le_rfl) b
      · change ‖D.coeff (fun x => D.T x i (a i)) b‖ ≤ _
        rw [← mon_single, coeff_mon, if_neg (by rintro rfl; simpa using hb i hi)]; simp
    | zero => exact fun b _ => (norm_le_iff (zero_mem _)).1 (by simp) b
    | add f g _ _ h k =>
      rw [Subring.coe_add, coeff_add (mem_hol f.2) (mem_hol g.2)]
      exact fun b hb => add_le' (h b hb) (k b hb)
    | smul f g _ k =>
      refine fun b hb => hasSum_norm_le (coeff_mul (mem_hol f.2) (mem_hol g.2) b) (norm_nonneg _) fun u => ?_
      split_ifs with e
      · subst e
        exact (norm_mul_le_of_le (coeff_mem IsRingOfIntegersOfClosed.closed (coe_int f) u.1)
          (k u.2 fun i hi => (le_add_of_nonneg_left (PInvertedNaturals.nonneg _)).trans_lt (hb i hi))).trans_eq (one_mul _)
      · simp
  · induction s, s.toFinite using Set.Finite.induction_on generalizing f with
    | empty => exact fun h => Ideal.mem_of_dvd _ (const_dvd hr f fun b => h b (by simp)) (Ideal.subset_span (.inl rfl))
    | @insert i s _ _ ih =>
      intro H
      obtain ⟨g, h, e, hh⟩ := exists_split f (Pi.single i (a i))
      rw [e]
      refine add_mem (Ideal.mul_mem_left _ _ (Ideal.subset_span (.inr ⟨i, .inl rfl, Subtype.ext (mon_single _ _).symm⟩)))
        (Ideal.span_mono (Set.insert_subset_insert (Set.image_mono (Set.subset_insert _ _))) (ih h fun b hb => ?_))
      rw [hh]
      split_ifs with k
      · simp
      refine H b (Set.forall_mem_insert.2 ⟨lt_of_not_ge fun l => k fun j => ?_, hb⟩)
      by_cases hj : j = i <;> simp [hj, l, PInvertedNaturals.nonneg]

theorem _root_.ArtinSoluble.C.Rec.Ser.norm_le_of_mem_pow {f : D.holIn R} {n : ℕ} (h : f ∈ D.defIdeal R ^ n) {x : X} (hx : D.rad x ≤ ρ)
    (hp : ‖(p : ℂ_[p])‖ ≤ ρ) : ‖f.1 x‖ ≤ ρ ^ n := by
  induction n generalizing f with
  | zero => exact (mem_int.1 (coe_int f)).2 x
  | succ n ih =>
    rw [pow_succ] at h ⊢
    refine Submodule.mul_induction_on h (fun u hu v hv => norm_mul_le_of_le (ih hu) ?_) fun _ _ => add_le'
    induction hv using Submodule.span_induction with
    | mem f hf =>
      rcases hf with rfl | ⟨i, rfl⟩
      exacts [hp, (norm_T_le x i).trans hx]
    | zero => simpa using (norm_nonneg _).trans hp
    | add _ _ _ _ h k => exact add_le' h k
    | smul f g _ k => exact (norm_mul_le_of_le ((mem_int.1 (coe_int f)).2 x) k).trans_eq (one_mul _)

variable (D R) in
theorem _root_.ArtinSoluble.C.Rec.Ser.eventually_small (hρ : ρ < 1) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ f ∈ D.defIdeal R ^ n, ∀ x, D.rad x ≤ ρ → ‖f.1 x‖ < ε := by
  filter_upwards [(tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
    (max_lt hρ (norm_p_lt (p := p)))).eventually_lt_const hε] with n hn f hf x hx
  exact (norm_le_of_mem_pow hf (le_max_of_le_left hx) (le_max_right _ _)).trans_lt hn

variable (D R) in
theorem _root_.ArtinSoluble.C.Rec.Ser.exists_mem_pow (h0 : 0 < ρ) (h1 : ρ < 1) (n : ℕ) :
    ∃ ε > 0, ∀ f : D.holIn R, (∀ x, D.rad x ≤ ρ → ‖f.1 x‖ ≤ ε) → f ∈ D.defIdeal R ^ n := by
  have := norm_p_pos (p := p)
  refine ⟨‖(p : ℂ_[p])‖ ^ n * ρ ^ deg fun _ : ι => n • (1 : PInvertedNaturals p), by positivity, fun f hf => ?_⟩
  refine Ideal.span_le.2 ?_ ((mem_span_iff (pow_mem (natCast_mem R p) n) .univ (fun _ => n • 1) f).2 fun b hb => ?_)
  · rintro _ (rfl | ⟨i, -, rfl⟩)
    · exact Ideal.pow_mem_pow (x := (p : D.holIn R)) (Ideal.subset_span (.inl rfl)) n
    · change D.var R i (n • 1) ∈ _
      rw [show D.var R i (n • 1) = D.var R i 1 ^ n from Subtype.ext (funext fun x => AddChar.map_nsmul_eq_pow _ _ _)]
      exact Ideal.pow_mem_pow (Ideal.subset_span (.inr ⟨i, rfl⟩)) n
  · refine le_of_mul_le_mul_right (((norm_le_iff_on (mem_hol f.2) h0 h1).1 hf b).trans ?_) (by positivity)
    rw [norm_pow]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge h0 h1.le
      (Finset.sum_le_sum fun i _ => Rat.cast_le.2 (hb i trivial).le)) (by positivity)

theorem exists_poly (f : D.holIn R) (n : ℕ) : ∃ g : D.holIn R, g.1 ∈ D.poly R ∧ f - g ∈ D.defIdeal R ^ n := by
  obtain ⟨ρ, h0, h1, -⟩ := exists_rho one_pos
  obtain ⟨ε, hε, H⟩ := exists_mem_pow R D h0 h1 n
  obtain ⟨g, hg, k⟩ := mem_holIn.1 f.2 ρ h1 ε hε
  exact ⟨⟨g, poly_le hg⟩, hg, H _ k⟩
theorem mem_radical_iff (f : D.holIn R) (x : X) : f ∈ (D.defIdeal R).radical ↔ ‖f.1 x‖ < 1 := by
  refine ⟨fun ⟨n, hn⟩ => lt_of_pow_lt_pow_left₀ n zero_le_one ?_, fun h => ?_⟩
  · rw [← pow_one (D.defIdeal R)] at hn
    simpa using (norm_le_of_mem_pow hn (le_max_left _ _) (le_max_right _ _)).trans_lt
      ((pow_one _).trans_lt (max_lt (D.rad_lt x) norm_p_lt))
  obtain ⟨ρ, h0, h1, -⟩ := exists_rho one_pos
  obtain ⟨ε, hε, H⟩ := exists_mem_pow R D h0 h1 1
  obtain ⟨B, hB, k⟩ := exists_bound_lt (coe_int f) h h1
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hB
  rw [pow_one] at H
  exact ⟨n, H _ fun y hy => by simpa using (pow_le_pow_left₀ (norm_nonneg _) (k y hy) n).trans hn.le⟩

instance : IsAdicComplete (D.defIdeal R) (D.holIn R) where
  haus' f h := Subtype.ext <| funext fun x => eq_of_forall_dist_le fun ε hε => by
    obtain ⟨n, hn⟩ := (eventually_small R D (D.rad_lt x) hε).exists
    simpa using (hn f (by simpa [SModEq.zero] using h n) x le_rfl).le
  prec' u h := by
    simp only [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at h ⊢
    have : ∀ x, ∃ c, Tendsto (fun n => (u n).1 x) atTop (𝓝 c) := fun x => by
      refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε hε => ?_)
      obtain ⟨n, hn⟩ := (eventually_small R D (D.rad_lt x) hε).exists
      exact ⟨n, fun m hm => by rw [dist_eq_norm']; exact hn _ (h hm) x le_rfl⟩
    choose f hf using this
    have K : ∀ ρ < 1, ∀ ε > 0, ∀ᶠ n in atTop, ∀ x, D.rad x ≤ ρ → ‖(u n).1 x - f x‖ ≤ ε := fun ρ hρ ε hε => by
      filter_upwards [eventually_small R D hρ hε] with n hn x hx
      exact le_of_tendsto ((hf x).const_sub _).norm (eventually_atTop.2 ⟨n, fun m hm => (hn _ (h hm) x hx).le⟩)
    refine ⟨⟨f, Approx.mem fun ρ hρ ε hε => ?_⟩, fun n => ?_⟩
    · obtain ⟨n, hn⟩ := (K ρ hρ ε hε).exists
      exact ⟨u n, (u n).2, by simpa only [norm_sub_rev] using hn⟩
    obtain ⟨ρ, h0, h1, -⟩ := exists_rho one_pos
    obtain ⟨ε, hε, H⟩ := exists_mem_pow R D h0 h1 n
    obtain ⟨m, k, hm⟩ := ((K ρ h1 ε hε).and (eventually_ge_atTop n)).exists
    rw [← sub_add_sub_cancel _ (u m)]
    exact add_mem (h hm) (H _ k)

theorem isUnit_iff (f : D.holIn R) (x : X) : IsUnit f ↔ ‖f.1 x‖ = 1 := by
  have le : ∀ g : D.holIn R, ‖g.1 x‖ ≤ 1 := fun g => (mem_int.1 (coe_int g)).2 x
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨g, hg⟩ := h.exists_right_inv
    have : ‖f.1 x‖ * ‖g.1 x‖ = 1 := by simpa using congrArg (‖·.1 x‖) hg
    nlinarith [le f, le g, norm_nonneg (f.1 x)]
  have k := sub_const_lt (coe_int f) x
  have c1 : ‖D.coeff f 0‖ = 1 := le_antisymm (coeff_mem IsRingOfIntegersOfClosed.closed (coe_int f) 0)
    (le_of_not_gt fun l => by simpa [h] using add_lt' k l)
  have c0 : D.coeff f 0 ≠ 0 := fun e => by simp [e] at c1
  have hc := IsRingOfIntegersOfClosed.div 1 (one_mem R) _ (coeff_mem IsRingOfIntegersOfClosed.closed f.2 0) (by simp [c1])
  refine isUnit_of_mul_isUnit_left (y := ⟨_, const_mem hc⟩) (Ideal.isUnit_of_sub_one_mem_jacobson_bot _ ?_)
  refine (Ideal.isRadical_jacobson _).radical_le_iff.2 (IsAdicComplete.le_jacobson_bot (D.defIdeal R))
    ((mem_radical_iff _ x).2 ?_)
  change ‖f.1 x * (1 / D.coeff f 0) - 1‖ < 1
  rwa [mul_one_div, div_sub_one c0, norm_div, c1, div_one]
instance : IsLocalRing (D.holIn R) := by
  obtain ⟨x⟩ := D.nonempty
  have : ∀ f : D.holIn R, f ∈ nonunits _ ↔ ‖f.1 x‖ < 1 := fun f => by
    rw [mem_nonunits_iff, isUnit_iff f x, ((mem_int.1 (coe_int f)).2 x).lt_iff_ne]
  exact .of_nonunits_add fun f g h k => (this _).2 (add_lt' ((this _).1 h) ((this _).1 k))

end Disc
end ArtinSoluble.C.Rec
