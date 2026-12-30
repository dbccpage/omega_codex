import Mathlib
import Gln.ArtinConjecture.GaloisFields.MeasureTheory.WeilIntegration.BumpFunction
open MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace ArtinSoluble.X.A12.Loc.AdelicBoxes
variable {G A V : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [LocallyCompactSpace A] [SigmaCompactSpace A] [T2Space A]
  {H U : Subgroup G} {μ : Measure G} [IsFiniteMeasureOnCompacts μ] {π : G →* A} {β : V → G → ℝ} {E : Finset V}

variable (H U π β E) in
def Means : Prop := ∀ v ∈ E, ∃ ν : Measure G, SFinite ν ∧ (∀ᵐ t ∂ν, t ∈ H ∧ t ∈ U ∧ π t = 1 ∧ ∀ u ∈ E, u ≠ v → ∀ y, β u (t * y) = β u y) ∧
  ∀ y, ∫⁻ t, .ofReal (β v (t * y)) ∂ν = 1 ∧ ∫⁻ t, .ofReal (β v (t⁻¹ * y)) ∂ν = 1

theorem Means.of_insert {v} (h : Means H U π β (insert v E)) : Means H U π β E := fun u hu =>
  (h u (by simp [hu])).imp fun _ h => ⟨h.1, h.2.1.mono fun _ ⟨a, b, c, d⟩ => ⟨a, b, c, fun w hw => d w (by simp [hw])⟩, h.2.2⟩

theorem Means.exists_ne (h : Means H U π β E) {y} (hy : y ∈ U) : ∃ z ∈ U, π z = π y ∧ ∀ v ∈ E, β v z ≠ 0 := by
  induction E using Finset.induction with
  | empty => exact ⟨y, hy, rfl, by simp⟩
  | insert v E hv ih =>
  obtain ⟨z, hz, e, n⟩ := ih h.of_insert
  obtain ⟨ν, -, ae, one⟩ := h v (by simp)
  have : ∃ᵐ t ∂ν, β v (t * z) ≠ 0 := fun k => one_ne_zero ((one z).1.symm.trans (lintegral_eq_zero_of_ae_eq_zero
    (k.mono fun t ht => by simp [not_not.1 ht])))
  obtain ⟨t, ht, -, b, c, d⟩ := (this.and_eventually ae).exists
  exact ⟨t * z, mul_mem b hz, by simp [c, e], (Finset.forall_mem_insert ..).2
    ⟨ht, fun u hu => (d u (by simp [hu]) (ne_of_mem_of_not_mem hu hv) z).trans_ne (n u hu)⟩⟩

variable (inv : ∀ h ∈ H, μ.map (fun x => h * x) = μ ∧ μ.map (fun x => x * h) = μ)
include inv

theorem swap {ν : Measure G} [SFinite ν] {F a b : G → ℝ≥0∞} (hF : Measurable F) (ha : Measurable a) (hb : Measurable b)
    (ae : ∀ᵐ t ∂ν, t ∈ H ∧ ∀ h, F (t * h) = F h) (a1 : ∀ h, ∫⁻ t, a (t⁻¹ * h) ∂ν = 1) (b1 : ∀ h, ∫⁻ t, b (t * h) ∂ν = 1) :
    ∫⁻ h, F h * a h ∂μ = ∫⁻ h, F h * b h ∂μ := calc
  _ = ∫⁻ h, ∫⁻ t, F h * a h * b (t * h) ∂ν ∂μ := lintegral_congr fun h => by rw [lintegral_const_mul _ (by fun_prop), b1, mul_one]
  _ = ∫⁻ t, ∫⁻ h, F h * a h * b (t * h) ∂μ ∂ν := lintegral_lintegral_swap (Measurable.aemeasurable (by fun_prop))
  _ = ∫⁻ t, ∫⁻ h, F h * b h * a (t⁻¹ * h) ∂μ ∂ν := lintegral_congr_ae <| ae.mono fun t ht => by
    beta_reduce
    conv_rhs => rw [← (inv t ht.1).1]
    rw [lintegral_map (by fun_prop) (by fun_prop)]
    exact lintegral_congr fun h => by rw [ht.2, inv_mul_cancel_left, mul_right_comm]
  _ = ∫⁻ h, ∫⁻ t, F h * b h * a (t⁻¹ * h) ∂ν ∂μ := lintegral_lintegral_swap (Measurable.aemeasurable (by fun_prop))
  _ = _ := lintegral_congr fun h => by rw [lintegral_const_mul _ (by fun_prop), a1, mul_one]

theorem swap_all (h : Means H U π β E) (c : ∀ v ∈ E, Continuous (β v)) (y z : G) {F : G → ℝ≥0∞} (hF : Measurable F)
    (fix : ∀ t ∈ U, π t = 1 → ∀ h, F (t * h) = F h) :
    ∫⁻ h, F h * ∏ v ∈ E, .ofReal (β v (h * y)) ∂μ = ∫⁻ h, F h * ∏ v ∈ E, .ofReal (β v (h * z)) ∂μ := by
  suffices ∀ T ⊆ E, ∫⁻ h, F h * ∏ v ∈ E, .ofReal (β v (h * if v ∈ T then y else z)) ∂μ = ∫⁻ h, F h * ∏ v ∈ E, .ofReal (β v (h * z)) ∂μ by
    simpa +contextual only [if_true] using this E subset_rfl
  have m (v) (hv : v ∈ E) (y) : Measurable fun h => ENNReal.ofReal (β v (h * y)) := ((c v hv).measurable.comp (measurable_mul_const y)).ennreal_ofReal
  intro T hT
  induction T using Finset.induction with
  | empty => simp
  | insert v T nv ih =>
  obtain ⟨hv, hT⟩ := Finset.insert_subset_iff.1 hT
  obtain ⟨ν, _, ae, one⟩ := h v hv
  have := swap inv (ν := ν) (F := fun h => F h * ∏ u ∈ E.erase v, .ofReal (β u (h * if u ∈ T then y else z)))
    (hF.mul (Finset.measurable_prod _ fun u hu => m u (Finset.mem_of_mem_erase hu) _)) (m v hv y) (m v hv z)
    (ae.mono fun t ⟨a, b, c, d⟩ => ⟨a, fun h => congrArg₂ (· * ·) (fix t b c h) (Finset.prod_congr rfl fun u hu => by
      rw [mul_assoc, d u (Finset.mem_of_mem_erase hu) (Finset.ne_of_mem_erase hu)])⟩)
    (fun h => by simp only [mul_assoc, one]) fun h => by simp only [mul_assoc, one]
  refine .trans (lintegral_congr fun h => ?_) (this.trans (.trans (lintegral_congr fun h => ?_) (ih hT)))
  · rw [mul_assoc, ← E.prod_erase_mul _ hv, if_pos (T.mem_insert_self v)]
    congr 2
    exact Finset.prod_congr rfl fun u hu => by simp only [Finset.mem_insert, Finset.ne_of_mem_erase hu, false_or]
  · rw [mul_assoc, ← E.prod_erase_mul _ hv, if_neg nv]

variable (h0 : μ ≠ 0) (ae : ∀ᵐ h ∂μ, h ∈ H)
include h0 ae

theorem open_pos {O : Set G} (o : IsOpen O) (m : 1 ∈ O) : 0 < μ O := by
  have := ae_neBot.2 h0
  obtain ⟨x, hx, h⟩ := exists_mem_forall_mem_nhdsWithin_pos_measure (frequently_ae_iff.1 ae.frequently)
  rw [← (inv x⁻¹ (H.inv_mem hx)).1, Measure.map_apply (by fun_prop) o.measurableSet]
  exact h _ (nhdsWithin_le_nhds ((o.preimage (by fun_prop)).mem_nhds (by simpa using m)))

theorem exists_cut (o : IsOpen (U : Set G)) (hπ : Continuous π) (E : Finset V) (β : V → G → ℝ) (c : ∀ v ∈ E, Continuous (β v))
    (nn : ∀ v ∈ E, ∀ y, 0 ≤ β v y) (mean : Means H U π β E) (lift : H.map π ≤ (H ⊓ U).map π)
    (proper : ∀ C C₁, IsCompact C → IsCompact C₁ → ∃ C', IsCompact C' ∧
      ∀ h ∈ H, ∀ x ∈ C, h * x ∈ U → π (h * x) ∈ C₁ → (∀ v ∈ E, β v (h * x) ≠ 0) → h * x ∈ C') :
    ∃ b : A → ℝ, ∀ B : G → ℝ, (∀ y, B y = b (π y) * (∏ v ∈ E, β v y) * if y ∈ U then 1 else 0) → (∀ y, 0 ≤ B y) ∧ Measurable B ∧
      (∀ C, IsCompact C → IsCompact (closure {y | B y ≠ 0 ∧ ∃ h ∈ H, ∃ x ∈ C, y = h * x})) ∧
      ∀ y, ∀ h ∈ H, h * y ∈ U → ∫ h, B (h * y) ∂μ = 1 := by
  obtain ⟨b, bc, b0, bpos, bp⟩ := ArtinGaloisProofs.a12_weil.bump_exists _ (H.map π).isClosed_topologicalClosure
  let a (y) := if y ∈ U then b (π y) else 0
  have ac : Continuous a := .if (fun x hx => ((IsClopen.frontier_eq ⟨U.isClosed_of_isOpen o, o⟩).le hx).elim) (bc.comp hπ) continuous_const
  have a0 (y) : 0 ≤ a y := ite_nonneg (b0 _) le_rfl
  let f (y) := a y * ∏ v ∈ E, β v y
  have fc : Continuous f := ac.mul (continuous_finset_prod _ c)
  have f0 (y) : 0 ≤ f y := mul_nonneg (a0 y) (Finset.prod_nonneg fun v hv => nn v hv y)
  have fne (y) : f y ≠ 0 ↔ (y ∈ U ∧ b (π y) ≠ 0) ∧ ∀ v ∈ E, β v y ≠ 0 := mul_ne_zero_iff.trans (ite_ne_right_iff.and Finset.prod_ne_zero_iff)
  have fp (C) (hC : IsCompact C) : ∃ C', IsCompact C' ∧ ∀ h ∈ H, ∀ x ∈ C, f (h * x) ≠ 0 → h * x ∈ C' := by
    obtain ⟨C₁, c₁, h₁⟩ := bp _ (hC.image hπ)
    refine (proper C C₁ hC c₁).imp fun _ k => ⟨k.1, fun h hh x hx n => ?_⟩
    rw [fne, map_mul] at n
    exact k.2 h hh x hx n.1.1 (π.map_mul h x ▸ h₁ ⟨π h, subset_closure ⟨h, hh, rfl⟩⟩ _ ⟨x, hx, rfl⟩ n.1.2) n.2
  have fy (y) : Continuous fun h => f (h * y) := fc.comp (by fun_prop)
  have fi (y) : Integrable (fun h => f (h * y)) μ := by
    obtain ⟨C, hC, k⟩ := fp {y} isCompact_singleton
    exact ((fy y).continuousOn.integrableOn_compact ((Homeomorph.mulRight y).isCompact_preimage.2 hC)).integrable_of_ae_notMem_eq_zero
      (ae.mono fun h hh => not_imp_comm.1 (k h hh y rfl))
  let I (y) := ∫ h, f (h * y) ∂μ
  have IH (h) (hh : h ∈ H) (y) : I (h * y) = I y := by
    have := integral_map (μ := μ) (measurable_mul_const h).aemeasurable (fy y).aestronglyMeasurable
    simpa only [(inv h hh).2, mul_assoc] using this.symm
  have IU (y) (hy : y ∈ U) (z) (hz : z ∈ U) (e : π y = π z) : I y = I z := by
    have k (y) : I y = (∫⁻ h, .ofReal (a (h * y)) * ∏ v ∈ E, .ofReal (β v (h * y)) ∂μ).toReal :=
      (integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => f0 _) (fi y).1).trans <| congrArg _ <| lintegral_congr fun h =>
        (ENNReal.ofReal_mul (a0 _)).trans (congrArg _ (ENNReal.ofReal_prod_of_nonneg fun v hv => nn v hv _))
    rw [k, k, swap_all inv mean c y z (F := fun h => .ofReal (a (h * y))) (ac.measurable.comp (measurable_mul_const y)).ennreal_ofReal
      fun t u e h => by simp only [a, mul_assoc, U.mul_mem_cancel_left u, map_mul, e, one_mul]]
    simp only [a, U.mul_mem_cancel_right hy, U.mul_mem_cancel_right hz, map_mul, e]
  have Ipos (y) (hy : y ∈ U) : 0 < I y := by
    obtain ⟨x, hx⟩ := bpos (π y)
    obtain ⟨_, p, m⟩ := mem_closure_iff.1 x.2 {x | 0 < b (x * π y)} (isOpen_lt continuous_const (by fun_prop)) hx
    obtain ⟨h, hh, rfl⟩ := lift m
    obtain ⟨z, hz, e, n⟩ := mean.exists_ne (U.mul_mem hh.2 hy)
    rw [← IH h hh.1, ← IU z hz _ (U.mul_mem hh.2 hy) e]
    refine (integral_pos_iff_support_of_nonneg (fun _ => f0 _) (fi z)).2 (open_pos inv h0 ae (fy z).isOpen_support ?_)
    rw [Function.mem_support, one_mul, fne, e, map_mul]
    exact ⟨⟨hz, ne_of_gt p⟩, n⟩
  refine ⟨fun x => b x / I (Function.invFunOn π U x), fun B hB => ?_⟩
  obtain rfl : B = fun y => f y / I y := funext fun y => by
    by_cases hy : y ∈ U
    · simp only [hB, f, a, if_pos hy, IU _ (Function.invFunOn_apply_mem (f := π) hy) y hy (Function.invFunOn_apply_eq hy)]; ring
    · simp [hB, f, a, hy]
  refine ⟨fun y => div_nonneg (f0 y) (integral_nonneg fun _ => f0 _),
    fc.measurable.div ((fc.comp continuous_mul).stronglyMeasurable.integral_prod_left' (μ := μ)).measurable, fun C hC => ?_, fun y h hh u => ?_⟩
  · obtain ⟨C', c, k⟩ := fp C hC
    refine c.closure_of_subset ?_
    rintro _ ⟨n, h, hh, x, hx, rfl⟩
    exact k h hh x hx (div_ne_zero_iff.1 n).1
  refine (integral_congr_ae (ae.mono fun h hh => congrArg (f (h * y) / ·) (IH h hh y))).trans ?_
  exact (integral_div _ _).trans (div_self (IH h hh y ▸ Ipos _ u).ne')

end ArtinSoluble.X.A12.Loc.AdelicBoxes
