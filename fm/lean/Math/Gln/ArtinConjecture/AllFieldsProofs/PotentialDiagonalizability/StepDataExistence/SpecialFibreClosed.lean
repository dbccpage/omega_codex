import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.StepDataExistence.SpecialFibreDVR
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.SpecialFibreStepConstruction
open PadicHodge BreuilKisin BreuilKisin.PowerSeriesFiltrations
variable {p : ℕ} [Fact p.Prime] {K : PadicCoeffField p} {W : Subring (Ainf p)} {u : Fl p} (hW : IsWittRingOfResidueField K W) (hv : IsTopologicallyNilpotentNeZero u)
include hW hv

theorem specialFibre_closure_decomp {z : Fl p} (h : ∀ D : ℕ, ∃ s ∈ BreuilKisinImageInTilt W u, u ^ D ∣ z - s) :
    ∃ w ∈ W, ∃ z' : Fl p, (∀ D : ℕ, ∃ s ∈ BreuilKisinImageInTilt W u, u ^ D ∣ z' - s) ∧ z = c0 w + u * z' := by
  obtain ⟨s1, hs1, d1⟩ := h 1
  obtain ⟨Y1, hY1, rfl⟩ := mem_breuilKisinImageInTilt_iff.1 hs1
  obtain ⟨w, hw, Y2, -, rfl⟩ := exists_eq_add_tm_mul_of_mem_SS hW hv hY1
  rw [pow_one] at d1
  obtain ⟨z', hz'⟩ : u ∣ z - c0 w := by
    have : z - c0 w = (z - c0 (w + tm u * Y2)) + u * c0 Y2 := by rw [map_add, map_mul, coeffZero_teichmuller]; ring
    rw [this]; exact dvd_add d1 (dvd_mul_right _ _)
  refine ⟨w, hw, z', fun D => ?_, by linear_combination hz'⟩
  obtain ⟨s, hs, ds⟩ := h (D + 1)
  obtain ⟨Y, hY, rfl⟩ := mem_breuilKisinImageInTilt_iff.1 hs
  obtain ⟨w2, hw2, t, ht, rfl⟩ := exists_eq_add_tm_mul_of_mem_SS hW hv hY
  have ew : c0 w = c0 w2 := by
    have hd : u ∣ c0 (w - w2) := by
      have e1 : c0 (w - w2) = (z - c0 (w2 + tm u * t)) - (z - c0 w) + u * c0 t := by
        rw [map_sub, map_add, map_mul, coeffZero_teichmuller]; ring
      rw [e1]
      exact dvd_add (dvd_sub (dvd_trans (dvd_pow_self u (Nat.succ_ne_zero D)) ds) ⟨z', hz'⟩)
        (dvd_mul_right _ _)
    have hs : nF (c0 (w - w2)) < 1 := lt_of_le_of_lt ((tilt_dvd_iff_nF_le _ _).1 hd) hv.lt
    have := eq_zero_of_pow_fixed_of_tiltNorm_lt_one (exists_pow_fixed_zerothCoeff hW (sub_mem hw hw2)) hs
    rw [map_sub, sub_eq_zero] at this; exact this
  refine ⟨c0 t, mem_breuilKisinImageInTilt_iff.2 ⟨t, ht, rfl⟩, ?_⟩
  have e2 : u * (z' - c0 t) = z - c0 (w2 + tm u * t) := by
    rw [map_add, map_mul, coeffZero_teichmuller, ← ew]; linear_combination -hz'
  rw [pow_succ', ← e2] at ds
  exact (mul_dvd_mul_iff_left hv.ne).1 ds

theorem mem_specialFibre_of_adic_approx {z : Fl p} (h : ∀ D : ℕ, ∃ s ∈ BreuilKisinImageInTilt W u, u ^ D ∣ z - s) : z ∈ BreuilKisinImageInTilt W u := by
  let T := {z : Fl p // ∀ D : ℕ, ∃ s ∈ BreuilKisinImageInTilt W u, u ^ D ∣ z - s}
  have st : ∀ x : T, ∃ w : Ainf p, ∃ x' : T, w ∈ W ∧ x.1 = c0 w + u * x'.1 := fun x => by
    obtain ⟨w, hw, z', hz', e⟩ := specialFibre_closure_decomp hW hv x.2
    exact ⟨w, ⟨z', hz'⟩, hw, e⟩
  choose wf nf hwf hef using st
  let sq : ℕ → T := fun k => nf^[k] ⟨z, h⟩
  have hsq : ∀ n, z - ∑ i ∈ Finset.range n, c0 (wf (sq i)) * u ^ i = u ^ n * (sq n).1 := by
    intro n
    induction n with
    | zero => simp [sq]
    | succ n ih =>
      have e1 : sq (n + 1) = nf (sq n) := Function.iterate_succ_apply' _ _ _
      rw [Finset.sum_range_succ, e1]
      have := hef (sq n)
      linear_combination ih + u ^ n * this
  have hEx : FreenessAndGeneration.Ex K u z := ⟨fun i => c0 (wf (sq i)), fun i => ⟨exists_pow_fixed_zerothCoeff hW (hwf _), fun g hg =>
    ((hW.eq _).1 (hwf (sq i)) 0).2 g hg⟩, fun n => ⟨(sq n).1, hsq n⟩⟩
  obtain ⟨Y, hY, e⟩ := (FreenessAndGeneration.ex_iff hv.lt).2 hEx
  exact mem_breuilKisinImageInTilt_iff.2 ⟨Y, (mem_SS_iff_mem_Sfr hW hv).2 hY, e⟩

end ArtinAllFieldsProofs.SpecialFibreStepConstruction
