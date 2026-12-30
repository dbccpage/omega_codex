import Gln.AbcConjecture.NumberFields.Torelli.Curve.Corollaries

noncomputable section

namespace AbcNumberFields.Torelli.EnoughMeromorphicFunctions
open AbcNumberFields.Torelli

private lemma infinite_points (S : Surf) [Nonempty S.C] : Infinite S.C := by
  obtain ⟨Q⟩ := ‹Nonempty S.C›
  have hmem : (chartAt ℂ Q).target ∈ nhds (chartAt ℂ Q Q) :=
    (chartAt ℂ Q).open_target.mem_nhds (mem_chart_target ℂ Q)
  have hinf := (infinite_of_mem_nhds _ hmem).image (chartAt ℂ Q).symm.injOn
  exact Set.infinite_univ_iff.mp (hinf.mono (Set.subset_univ _))

private lemma chartCoeff_const_mul (S : Surf) (p : ℤ) (c : ℂ) (a : S.C → ℂ) (P : S.C) :
    S.rd p 0 (fun Q => c * a Q) P = c • S.rd p 0 a P := by
  funext z
  simp only [Surf.rd, Surf.pull, Pi.smul_apply, smul_eq_mul]
  ring

private lemma holAt_const_mul {S : Surf} {a : S.C → ℂ} {P : S.C} (c : ℂ) (ha : S.HolAt 0 a P) :
    S.HolAt 0 (fun Q => c * a Q) P := by
  rw [Surf.HolAt, chartCoeff_const_mul]
  exact ha.const_smul

private lemma nice_const_mul {S : Surf} {a : S.C → ℂ} {c : ℂ} (hc : c ≠ 0) (ha : S.Nice 0 a) :
    S.Nice 0 (fun Q => c * a Q) := by
  refine ⟨fun P => ?_, fun P hP => holAt_const_mul c (ha.2 P ?_)⟩
  · rw [Surf.IsMeromorphicTensorAt, chartCoeff_const_mul]
    exact (ha.1 P).const_smul c
  · rwa [Surf.ord, chartCoeff_const_mul, meromorphicOrderAt_const_smul_eq_meromorphicOrderAt hc] at hP

variable [UptoFunctionFieldValue]

private lemma exists_simple_zero {S : Surf} {g : ℕ} (Φ : S.MeromorphicFunctionField₃) {K : S.C →₀ ℤ}
    (hK : Φ.V.PlacesRiemannRoch g K) (Q : S.C) :
    ∃ (x : S.C → ℂ) (D : S.C →₀ ℤ), S.Nice 0 x ∧ S.IsDiv 0 x D ∧ D Q = 1 ∧ ∀ P, D P ≤ 1 := by
  have : Nonempty S.C := ⟨Q⟩
  have := infinite_points S
  obtain ⟨s, hs, hcard⟩ := (Set.finite_singleton Q).infinite_compl.exists_subset_card_eq (2 * g)
  have hQ : Q ∉ s := fun h => hs h rfl
  have hnd : (Q ::ₘ s.val).Nodup := Multiset.nodup_cons.2 ⟨hQ, s.nodup⟩
  have hE : divisorOfMultiset (Q ::ₘ s.val) - Finsupp.single Q 1 = divisorOfMultiset s.val := by
    simp [divisorOfMultiset]
  have h1 := Places.PlacesRiemannRoch.large Φ.V (D := divisorOfMultiset (Q ::ₘ s.val)) hK (by
    rw [multisetDivisor_degree, Multiset.card_cons, Finset.card_val, hcard]; push_cast; omega)
  have h2 := Places.PlacesRiemannRoch.large Φ.V (D := divisorOfMultiset s.val) hK (by
    rw [multisetDivisor_degree, Finset.card_val, hcard]; push_cast; omega)
  rw [multisetDivisor_degree, Multiset.card_cons, Finset.card_val, hcard] at h1
  rw [multisetDivisor_degree, Finset.card_val, hcard] at h2
  have hlt : Φ.V.l (divisorOfMultiset (Q ::ₘ s.val) - Finsupp.single Q 1) < Φ.V.l (divisorOfMultiset (Q ::ₘ s.val)) := by
    rw [hE]; push_cast at h1 h2; omega
  obtain ⟨f, hf, hpos, hfQ⟩ := (Φ.V.l_lt_iff Q).1 hlt
  have hEQ : divisorOfMultiset (Q ::ₘ s.val) Q = 1 := by
    classical
    rw [multisetDivisor_apply]
    simp [Multiset.count_eq_one_of_mem hnd (Multiset.mem_cons_self Q s.val)]
  have hEP : ∀ P, divisorOfMultiset (Q ::ₘ s.val) P ≤ 1 := by
    classical
    intro P
    rw [multisetDivisor_apply]
    exact_mod_cast Multiset.nodup_iff_count_le_one.1 hnd P
  refine ⟨Φ.r f⁻¹, Φ.V.dv f⁻¹, Φ.nice _, Φ.div _ (inv_ne_zero hf), ?_, fun P => ?_⟩
  · rw [Places.places_divisor_inv, Finsupp.neg_apply]
    omega
  · have := Finsupp.le_def.1 hpos P
    simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_add, Pi.add_apply] at this
    rw [Places.places_divisor_inv, Finsupp.neg_apply]
    linarith [hEP P]

private lemma exists_bump {S : Surf} {g : ℕ} (Φ : S.MeromorphicFunctionField₃) {K : S.C →₀ ℤ} (hK : Φ.V.PlacesRiemannRoch g K)
    (Q : S.C) (T : Finset S.C) (hQ : Q ∉ T) :
    ∃ y, S.Nice 0 y ∧ S.HolAt 0 y Q ∧ y Q = 1 ∧ ∀ P ∈ T, S.HolAt 0 y P ∧ y P = 0 := by
  classical
  have : Nonempty S.C := ⟨Q⟩
  have := infinite_points S
  obtain ⟨R, hR⟩ := Infinite.exists_notMem_finset (insert Q T)
  obtain ⟨f, hf, hT, -⟩ := Places.PlacesRiemannRoch.approx Φ.V hK (divisorOfMultiset T.val) (insert Q T) R hR
  have hfQ : Φ.V.dv f Q = 0 := by
    rw [hT Q (Finset.mem_insert_self _ _), multisetDivisor_apply]
    simp [Multiset.count_eq_zero.2 (show Q ∉ T.val from hQ)]
  have hfP : ∀ P ∈ T, Φ.V.dv f P = 1 := by
    intro P hP
    rw [hT P (Finset.mem_insert_of_mem hP), multisetDivisor_apply]
    simp [Multiset.count_eq_one_of_mem T.nodup (show P ∈ T.val from hP)]
  have hQ0 : Φ.r f Q ≠ 0 := fun h => by
    have := (Φ.divisor_pos_iff hf (P := Q) hfQ.ge).2 h
    omega
  refine ⟨fun P => (Φ.r f Q)⁻¹ * Φ.r f P, nice_const_mul (inv_ne_zero hQ0) (Φ.nice f),
    holAt_const_mul _ ((Φ.holAt_iff f Q).2 hfQ.ge), inv_mul_cancel₀ hQ0, fun P hP => ⟨?_, ?_⟩⟩
  · exact holAt_const_mul _ ((Φ.holAt_iff f P).2 (by rw [hfP P hP]; norm_num))
  · have := (Φ.divisor_pos_iff hf (P := P) (by rw [hfP P hP]; norm_num)).1 (by rw [hfP P hP]; norm_num)
    simp [this]

end AbcNumberFields.Torelli.EnoughMeromorphicFunctions

namespace AbcNumberFields.Torelli

theorem enoughFunctionsLemmas_holds : EnoughFunctionsLemmasOf₂ := by
  intro _
  refine ⟨fun {S} {g} {a} h {K} ha Q => ?_⟩
  obtain ⟨Φ⟩ := S.exists_functionField₂
  have hK := h Φ a K ha
  exact ⟨EnoughMeromorphicFunctions.exists_simple_zero Φ hK Q, fun T hQ => EnoughMeromorphicFunctions.exists_bump Φ hK Q T hQ⟩

end AbcNumberFields.Torelli
