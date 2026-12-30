import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.EigensectionDeterminant.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.HolomorphicValues.FrobeniusDifference

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.Dx
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PointsSpecialisationsForms.EigensectionDeterminant AbsoluteGrothendieck.PointsSpecialisationsForms.Hv Filter Topology PowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {h : ℕ}

theorem tau_fam {ι : Type} (β : (Fin h → ℤ_[p]) → CC) {r : ℝ} (hr : 0 < r) (ψ : AddChar (Fin h → ℤ_[p]) CC)
    (s : Finset ι) (a : ι → Fin h → ℤ_[p]) (g : ι → PowerSeries CC) (hg : ∀ i ∈ s, Conv r (g i)) :
    isCharacterTwist β r ψ (∑ i ∈ s, es (β (a i)) * g i) (∑ i ∈ s, C (ψ (a i)) * (es (β (a i)) * g i)) := by
  classical
  refine ⟨s.image a, fun b => ∑ i ∈ s.filter (fun i => a i = b), g i, ⟨?_, fun b _ => ?_⟩, ?_⟩
  · rw [← Finset.sum_fiberwise_of_maps_to (g := a) (t := s.image a) (fun i hi => Finset.mem_image_of_mem a hi)]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2]
  · exact conv_finset_sum _ hr _ fun i hi => hg i (Finset.mem_filter.1 hi).1
  · rw [← Finset.sum_fiberwise_of_maps_to (g := a) (t := s.image a) (fun i hi => Finset.mem_image_of_mem a hi)]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2]

variable [IsUltrametricDist CC] [CompleteSpace CC] [IsAlgClosed CC]

theorem conv_der (hF : FunAuxiliaryStatement p) (io : ℂ_[p] →+* CC) (hio : ∀ a, ‖io a‖ = ‖a‖) {r : ℝ} (hr : 0 < r)
    {f : PowerSeries CC} (hf : Conv r f) : Conv r (derivative (R := CC) f) := by
  obtain ⟨T, u, h1, h2⟩ := ((hF CC io 0 (fun _ => 0) hio (fun a => by simp)).1 r hr f f
    (holR_conv rfl hf) (holR_conv rfl hf)).2.2.1
  rw [h1]
  simp only [expSeries_zero₅, one_mul]
  exact conv_finset_sum _ hr _ h2

omit [CharZero CC] [IsUltrametricDist CC] [CompleteSpace CC] [IsAlgClosed CC] in
theorem conv_add_of_pos {r : ℝ} (hr : 0 < r) {f g : PowerSeries CC} (hf : Conv r f) (hg : Conv r g) :
    Conv r (f + g) := by
  have := conv_finset_sum (Finset.univ : Finset (Fin 2)) hr ![f, g] fun i _ => by fin_cases i <;> simpa
  simpa using this

theorem characterTwistRingHom_of_discFunctionProperties (hF : FunAuxiliaryStatement p) : characterTwistRingHom p := by
  classical
  intro CC _ _ _ _ _ io h β hio hβ ψ hψ
  obtain ⟨r0, h0⟩ := ((hF CC io h β hio hβ).2.1 ψ hψ).1
  refine ⟨r0, fun r hr0 hr => ?_⟩
  have hz : ∀ (T : Finset (Fin h → ℤ_[p])) (n : ℕ) (g : (Fin h → ℤ_[p]) → PowerSeries CC), Rep β r 0 T g →
      coeff n (∑ a ∈ T, C (ψ a) * (es (β a) * g a)) = 0 := by
    intro T n
    induction n with
    | zero =>
      intro g hg
      rw [← h0 r hr0 T g hg, coeff_zero_eq_constantCoeff_apply, map_sum]
      exact Finset.sum_congr rfl fun a _ => by
        have : constantCoeff (es (β a)) = 1 := by
          rw [es, ← coeff_zero_eq_constantCoeff_apply, coeff_rescale]; simp
        rw [map_mul, map_mul, this, one_mul, constantCoeff_C]
    | succ n ih =>
      intro g hg
      have hd : ∀ a, derivative (R := CC) (es (β a) * g a) = es (β a) * (derivative (R := CC) (g a) + C (β a) * g a) := fun a => by
        rw [Derivation.leibniz, derivative_es]; simp only [smul_eq_mul]; ring
      have h1 := ih (fun a => derivative (R := CC) (g a) + C (β a) * g a) ⟨by
        have := congrArg (derivative (R := CC)) hg.1
        rw [map_zero, map_sum] at this
        simpa only [hd] using this, fun a ha => conv_add_of_pos hr (conv_der hF io hio hr (hg.2 a ha))
          (conv_mul_of_discFunctionProperties hF io hio hr (conv_powerSeries_C r _) (hg.2 a ha))⟩
      have h2 : derivative (R := CC) (∑ a ∈ T, C (ψ a) * (es (β a) * g a)) =
          ∑ a ∈ T, C (ψ a) * (es (β a) * (derivative (R := CC) (g a) + C (β a) * g a)) := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun a _ => by rw [Derivation.leibniz, derivative_C, hd]; simp
      rw [← h2, coeff_derivative] at h1
      exact (mul_eq_zero.1 h1).resolve_right (by exact_mod_cast n.succ_ne_zero)
  have hadd : ∀ f f' g g', isCharacterTwist β r ψ f f' → isCharacterTwist β r ψ g g' → isCharacterTwist β r ψ (f + g) (f' + g') := by
    rintro f _ g _ ⟨T, u, hu, rfl⟩ ⟨T', u', hu', rfl⟩
    have := tau_fam β hr ψ (T.disjSum T') (Sum.elim id id) (Sum.elim u u') (by
      rintro (a | a) ha
      · exact hu.2 a (by simpa using ha)
      · exact hu'.2 a (by simpa using ha))
    rw [Finset.sum_disjSum, Finset.sum_disjSum] at this
    rw [hu.1, hu'.1]
    exact this
  have hmul : ∀ f f' g g', isCharacterTwist β r ψ f f' → isCharacterTwist β r ψ g g' → isCharacterTwist β r ψ (f * g) (f' * g') := by
    rintro f _ g _ ⟨T, u, hu, rfl⟩ ⟨T', u', hu', rfl⟩
    have := tau_fam β hr ψ (T ×ˢ T') (fun q => q.1 + q.2) (fun q => u q.1 * u' q.2) fun q hq =>
      conv_mul_of_discFunctionProperties hF io hio hr (hu.2 _ (Finset.mem_product.1 hq).1) (hu'.2 _ (Finset.mem_product.1 hq).2)
    rw [hu.1, hu'.1, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_product', ← Finset.sum_product']
    convert this using 2 with q _ q _
    · rw [linear_beta_map_add hβ, expSeries_add₅]; ring
    · rw [linear_beta_map_add hβ, expSeries_add₅, AddChar.map_add_eq_mul, map_mul]; ring
  refine ⟨fun f f1 f2 h1 h2 => ?_, fun f f' g g' h1 h2 => ⟨hadd _ _ _ _ h1 h2, hmul _ _ _ _ h1 h2⟩⟩
  have hb0 : β 0 = 0 := by rw [hβ]; simp
  have hm : isCharacterTwist β r ψ (C (-1)) (C (-1)) :=
    ⟨{0}, fun _ => C (-1), ⟨by simp [hb0, expSeries_zero₅], fun _ _ => conv_powerSeries_C r _⟩, by simp [hb0, expSeries_zero₅]⟩
  obtain ⟨T, u, hu, e⟩ := hadd _ _ _ _ h1 (hmul _ _ _ _ hm h2)
  rw [show f + C (-1) * f = 0 by simp] at hu
  have : f1 + C (-1) * f2 = 0 := e ▸ PowerSeries.ext fun n => by rw [hz T n u hu, map_zero]
  simpa [← sub_eq_add_neg, sub_eq_zero] using this
end
end AbsoluteGrothendieck.PointsSpecialisationsForms.Dx
