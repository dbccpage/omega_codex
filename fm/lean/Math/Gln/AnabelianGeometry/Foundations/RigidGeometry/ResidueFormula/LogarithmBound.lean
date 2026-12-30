import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.OrthogonalDecomposition
import Gln.AnabelianGeometry.Foundations.EllipticCurves.FrobeniusCommutation.SinglePoint
import Gln.AnabelianGeometry.Foundations.EllipticCurves.FrobeniusCommutation.AgreementModuloFiltration
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
section D
variable {l : ℕ} {K : Type} [NormedCommRing K] (C : Ce K)
include C

theorem exists_principalUnit_eq_unitClass (hN1 : N1) (g : C.Q) (hg : g ∈ C.G 1) : ∃ u, U1 u ∧ g = C.cl u := by
  obtain ⟨w, -, hw1, -, rfl⟩ := (((hN1 K C).2.2 1 zero_le_one).1 g).mp hg
  exact ⟨1 + w, by simpa [U1] using hw1, rfl⟩

theorem isUnit_of_principalUnit (hN1 : N1) (u : K) (hu : U1 u) : IsUnit u := by
  obtain ⟨v, _, hv, _⟩ := (hN1 K C).1 u hu
  exact ⟨⟨u, v, hv, by rw [mul_comm]; exact hv⟩, rfl⟩

theorem principalUnit_mul₃ (u v : K) (hu : U1 u) (hv : U1 v) : U1 (u * v) := by
  have := C.um.1
  unfold U1 at *
  have h : u * v - 1 = ((u - 1) * (v - 1) + (u - 1)) + (v - 1) := by ring
  rw [h]
  refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ hv)
  refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ hu)
  refine lt_of_le_of_lt (norm_mul_le _ _) ?_
  calc ‖u - 1‖ * ‖v - 1‖ ≤ ‖u - 1‖ * 1 := by gcongr
    _ < 1 := by simpa using hu

theorem classLog_add (hN1 : N1) (hN3 : N3) (hQl : C.IsScaledPrimeInvertible l) (L : C.Q → K) (hL : C.Lo l L) (g g' : C.Q)
    (hg : g ∈ C.G 1) (hg' : g' ∈ C.G 1) : L (g + g') = L g + L g' := by
  obtain ⟨u, hu, rfl⟩ := exists_principalUnit_eq_unitClass C hN1 g hg
  obtain ⟨u', hu', rfl⟩ := exists_principalUnit_eq_unitClass C hN1 g' hg'
  rw [← ((hN1 K C).2.1 u u' (isUnit_of_principalUnit C hN1 u hu) (isUnit_of_principalUnit C hN1 u' hu')).1,
    hL _ (principalUnit_mul₃ C u u' hu hu'), hL u hu, hL u' hu', ((hN3 l K C hQl).1 u hu).2.2.2.2 u' hu', map_add]

theorem classLog_zero (hN1 : N1) (hN3 : N3) (hQl : C.IsScaledPrimeInvertible l) (L : C.Q → K) (hL : C.Lo l L) : L 0 = 0 := by
  have h := classLog_add C hN1 hN3 hQl L hL 0 0 (zero_mem _) (zero_mem _)
  rw [add_zero] at h
  exact left_eq_add.mp h

theorem classLog_neg (hN1 : N1) (hN3 : N3) (hQl : C.IsScaledPrimeInvertible l) (L : C.Q → K) (hL : C.Lo l L) (g : C.Q)
    (hg : g ∈ C.G 1) : L (-g) = -L g := by
  have h := classLog_add C hN1 hN3 hQl L hL g (-g) hg (neg_mem hg)
  rw [add_neg_cancel, classLog_zero C hN1 hN3 hQl L hL] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

theorem classLog_nsmul (hN1 : N1) (hN3 : N3) (hQl : C.IsScaledPrimeInvertible l) (L : C.Q → K) (hL : C.Lo l L) (g : C.Q)
    (hg : g ∈ C.G 1) (m : ℕ) : L (m • g) = m • L g := by
  induction m with
  | zero => simp [classLog_zero C hN1 hN3 hQl L hL]
  | succ m ih => rw [succ_nsmul, classLog_add C hN1 hN3 hQl L hL _ _ (nsmul_mem hg m) hg, ih, succ_nsmul]

theorem classLog_sum (hN1 : N1) (hN3 : N3) (hQl : C.IsScaledPrimeInvertible l) (L : C.Q → K) (hL : C.Lo l L) {ι : Type}
    (s : Finset ι) (g : ι → C.Q) (hg : ∀ i ∈ s, g i ∈ C.G 1) : L (∑ i ∈ s, g i) = ∑ i ∈ s, L (g i) :=
  map_sum_of_additive_on_addSubgroup (C.G 1) L (fun a ha b hb => classLog_add C hN1 hN3 hQl L hL a b ha hb) s g hg

theorem exists_norm_classLog_le (hN1 : N1) (hN3 : N3) (hQl : C.IsScaledPrimeInvertible l) (L : C.Q → K) (hL : C.Lo l L) (δ : ℝ) (hδ : δ < 1) :
    ∃ M : ℝ, ∀ g ∈ C.G δ, ‖L g‖ ≤ M := by
  obtain ⟨L₀, hL₀, hb⟩ := (hN3 l K C hQl).2.2
  obtain ⟨c, M, hM⟩ := hb (max δ 0) (max_lt hδ zero_lt_one)
  refine ⟨M, fun g hg => ?_⟩
  have hg1 : g ∈ C.G 1 := ringClassFiltration_mono C hδ.le hg
  have hgm : g ∈ C.G (max δ 0) := ringClassFiltration_mono C (le_max_left _ _) hg
  obtain ⟨u, hu, rfl⟩ := exists_principalUnit_eq_unitClass C hN1 g hg1
  rw [hL u hu, ← hL₀ u hu]
  exact (hM _ hgm).1

end D
end PadicSections.G.LocalCurveModels
