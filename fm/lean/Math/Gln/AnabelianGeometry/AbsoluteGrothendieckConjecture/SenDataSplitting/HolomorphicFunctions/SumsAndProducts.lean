import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.HolomorphicFunctions.BoundedRepresentations

namespace AbsoluteGrothendieck.W71.Fn
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Filter Topology
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CharZero CC]
  {io : ℂ_[p] →+* CC} {h : ℕ} {β : (Fin h → ℤ_[p]) → CC} {r c c' : ℝ} {Ξ : Finset (Fin h → ℤ_[p])}
  {F H : PowerSeries CC}

theorem boundedRepresentation_sum_es_mul (S : fn_Set io β r Ξ) {κ : Type*} (K : Finset κ) (a : κ → Fin h → ℤ_[p])
    (g : κ → PowerSeries CC) (hc : 0 ≤ c) (hg : ∀ k ∈ K, Conv r (g k) ∧ fn_Bd r c (g k)) :
    hasBoundedRep β r Ξ (∑ k ∈ K, es (β (a k)) * g k) c := by
  classical
  have hl := AbsoluteGrothendieck.W71.Ch.pointMap_padicInt_linear S.hβ
  let φ : (Fin h → ℤ_[p]) → (Fin h → ℤ_[p]) := fun a => Classical.choose (S.hΞ a).exists
  have hφ : ∀ a, φ a ∈ Ξ ∧ r * ‖β (a - φ a)‖ < expConvergenceRadius p := fun a => Classical.choose_spec (S.hΞ a).exists
  let G : (Fin h → ℤ_[p]) → PowerSeries CC := fun ξ =>
    ∑ k ∈ K.filter (fun k => φ (a k) = ξ), es (β (a k - ξ)) * g k
  have hes : ∀ b ξ : Fin h → ℤ_[p], es (β ξ) * es (β (b - ξ)) = es (β b) := by
    intro b ξ
    rw [← expSeries_add₅, ← hl.2.1, add_sub_cancel]
  refine ⟨G, ⟨?_, fun ξ _ => ?_⟩, fun ξ _ => ?_⟩
  · simp only [G, Finset.mul_sum]
    rw [← Finset.sum_fiberwise_of_maps_to (fun k _ => (hφ (a k)).1)]
    refine Finset.sum_congr rfl fun ξ _ => Finset.sum_congr rfl fun k _ => ?_
    rw [← mul_assoc, hes]
  · refine fn_conv_sum S.hr.le _ _ fun k hk => ?_
    have hk' := Finset.mem_filter.mp hk
    have hs := (hφ (a k)).2
    rw [hk'.2] at hs
    exact fn_conv_mul S.hr.le (conv_es_of_extendsPadicNorm S.hL S.hr.le hs) (hg k hk'.1).1
  · refine fn_Bd_sum S.hr.le hc _ _ fun k hk => ?_
    have hk' := Finset.mem_filter.mp hk
    have hs := (hφ (a k)).2
    rw [hk'.2] at hs
    simpa using fn_Bd_mul S.hr.le zero_le_one (es_coeff_bound_one S.hL S.hr.le hs) (hg k hk'.1).2

theorem coeff_bound_of_hasBoundedRep (S : fn_Set io β r Ξ) (hF : hasBoundedRep β r Ξ F c) {G : (Fin h → ℤ_[p]) → PowerSeries CC}
    (hG : Rep β r F Ξ G) : ∀ ξ ∈ Ξ, fn_Bd r c (G ξ) := by
  obtain ⟨G0, hG0, hb⟩ := hF
  have h0 : Rep β r 0 Ξ (fun ξ => G ξ - G0 ξ) := by
    refine ⟨?_, fun ξ hξ => fn_conv_sub S.hr.le (hG.2 ξ hξ) (hG0.2 ξ hξ)⟩
    simp only [mul_sub, Finset.sum_sub_distrib, ← hG.1, ← hG0.1, sub_self]
  intro ξ hξ
  have := fn_uniq S.hL S.hβ S.hr S.hrω S.hΞ _ h0 ξ hξ
  rw [sub_eq_zero.mp this]; exact hb ξ hξ

theorem hasBoundedRep_mono (h1 : hasBoundedRep β r Ξ F c) (hc : c ≤ c') : hasBoundedRep β r Ξ F c' := by
  obtain ⟨G, hG, hb⟩ := h1
  exact ⟨G, hG, fun ξ hξ => fn_Bd_mono (hb ξ hξ) hc⟩

theorem hasBoundedRep_add (S : fn_Set io β r Ξ) (h1 : hasBoundedRep β r Ξ F c) (h2 : hasBoundedRep β r Ξ H c) :
    hasBoundedRep β r Ξ (F + H) c := by
  obtain ⟨G, hG, hb⟩ := h1
  obtain ⟨G', hG', hb'⟩ := h2
  refine ⟨fun ξ => G ξ + G' ξ, ⟨?_, fun ξ hξ => fn_conv_add S.hr.le (hG.2 ξ hξ) (hG'.2 ξ hξ)⟩,
    fun ξ hξ => fn_Bd_add S.hr.le (hb ξ hξ) (hb' ξ hξ)⟩
  rw [hG.1, hG'.1, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun ξ _ => by ring

theorem boundedRepresentation_C_mul (S : fn_Set io β r Ξ) (a : CC) (h1 : hasBoundedRep β r Ξ F c) :
    hasBoundedRep β r Ξ (PowerSeries.C a * F) (‖a‖ * c) := by
  obtain ⟨G, hG, hb⟩ := h1
  refine ⟨fun ξ => PowerSeries.C a * G ξ, ⟨?_, fun ξ hξ => fn_conv_mul S.hr.le (fn_conv_C a) (hG.2 ξ hξ)⟩,
    fun ξ hξ => weightBound_C_mul a (hb ξ hξ)⟩
  rw [hG.1, Finset.mul_sum]
  exact Finset.sum_congr rfl fun ξ _ => by ring

theorem hasBoundedRep_mul (S : fn_Set io β r Ξ) (hc : 0 ≤ c) (hc' : 0 ≤ c') (h1 : hasBoundedRep β r Ξ F c)
    (h2 : hasBoundedRep β r Ξ H c') : hasBoundedRep β r Ξ (F * H) (c * c') := by
  classical
  have hl := AbsoluteGrothendieck.W71.Ch.pointMap_padicInt_linear S.hβ
  obtain ⟨G, hG, hb⟩ := h1
  obtain ⟨G', hG', hb'⟩ := h2
  have e : F * H = ∑ k ∈ Ξ ×ˢ Ξ, es (β (k.1 + k.2)) * (G k.1 * G' k.2) := by
    rw [hG.1, hG'.1, Finset.sum_mul_sum, Finset.sum_product]
    refine Finset.sum_congr rfl fun ξ _ => Finset.sum_congr rfl fun η _ => ?_
    rw [hl.2.1, expSeries_add₅]; ring
  rw [e]
  refine boundedRepresentation_sum_es_mul S _ _ _ (mul_nonneg hc hc') fun k hk => ?_
  have hk' := Finset.mem_product.mp hk
  exact ⟨fn_conv_mul S.hr.le (hG.2 _ hk'.1) (hG'.2 _ hk'.2), fn_Bd_mul S.hr.le hc (hb _ hk'.1) (hb' _ hk'.2)⟩

theorem fn_Bd_one : fn_Bd r 1 (1 : PowerSeries CC) := fun n => by
  rw [PowerSeries.coeff_one]; split_ifs with hn
  · simp [hn]
  · simp

theorem hasBoundedRep_es (S : fn_Set io β r Ξ) (a : Fin h → ℤ_[p]) : hasBoundedRep β r Ξ (es (β a)) 1 := by
  have := boundedRepresentation_sum_es_mul S {a} id (fun _ => (1 : PowerSeries CC)) zero_le_one fun _ _ =>
    ⟨by simpa using fn_conv_C (r := r) (1 : CC), fn_Bd_one⟩
  simpa using this

theorem hasBoundedRep_es_sub_one (S : fn_Set io β r Ξ) (t : Fin h → ℤ_[p]) (ht : r * ‖β t‖ < expConvergenceRadius p) :
    hasBoundedRep β r Ξ (es (β t) - 1) (r * ‖β t‖ / expConvergenceRadius p) := by
  have hl := AbsoluteGrothendieck.W71.Ch.pointMap_padicInt_linear S.hβ
  have hom : 0 < expConvergenceRadius p := padicExpRadius_pos
  have := boundedRepresentation_sum_es_mul S {(0 : Fin h → ℤ_[p])} id (fun _ => es (β t) - 1)
    (c := r * ‖β t‖ / expConvergenceRadius p) (by have := S.hr; positivity) fun _ _ =>
    ⟨fn_conv_sub S.hr.le (conv_es_of_extendsPadicNorm S.hL S.hr.le ht) (by simpa using fn_conv_C (r := r) (1 : CC)),
      es_sub_one_coeff_bound S.hL S.hr.le ht⟩
  simpa [hl.1, expSeries_zero₅] using this

theorem hasBoundedRep_pow (S : fn_Set io β r Ξ) (hc : 0 ≤ c) (h1 : hasBoundedRep β r Ξ F c) (n : ℕ) :
    hasBoundedRep β r Ξ (F ^ n) (c ^ n) := by
  induction n with
  | zero =>
    have := hasBoundedRep_es S 0
    rw [(AbsoluteGrothendieck.W71.Ch.pointMap_padicInt_linear S.hβ).1, expSeries_zero₅] at this
    simpa using this
  | succ n ih => rw [pow_succ, pow_succ]; exact hasBoundedRep_mul S (pow_nonneg hc n) hc ih h1

theorem hasBoundedRep_sum (S : fn_Set io β r Ξ) {ι : Type*} (s : Finset ι) (u : ι → PowerSeries CC) (hc : 0 ≤ c)
    (h1 : ∀ i ∈ s, hasBoundedRep β r Ξ (u i) c) : hasBoundedRep β r Ξ (∑ i ∈ s, u i) c := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 0, ⟨by simp, fun _ _ => fn_conv_zero⟩, fun _ _ => fn_Bd_zero hc⟩
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact hasBoundedRep_add S (h1 i (Finset.mem_insert_self i s))
      (ih fun j hj => h1 j (Finset.mem_insert_of_mem hj))
end
end AbsoluteGrothendieck.W71.Fn
