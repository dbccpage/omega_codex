import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.TiltChordComparison.LargeCoordinate
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
open WeierstrassCurve.Affine

theorem sub_mem_nearOriginSubgroup_iff_norm_sub_le (hG0 : G0) (hL0 : L0) (hL2 : L2) (hG1 : G1) {S₀ : Type} [NormedField S₀] [IsUltrametricDist S₀]
    [CompleteSpace S₀] [IsAlgClosed S₀] {la : S₀} (h2 : ‖(2 : S₀)‖ = 1) (hla1 : ‖la‖ = 1) (hla2 : ‖la - 1‖ = 1) :
    ∀ δ < (1 : ℝ), ∀ (p p' : Pt la) x y x' y', HasAffineCoordinates₂ p x y → HasAffineCoordinates₂ p' x' y' → ‖x‖ ≤ 1 → 0 ≤ δ →
      (p - p' ∈ NearOriginSubgroup la δ ↔ ‖x - x'‖ ≤ δ ∧ ‖y - y'‖ ≤ δ) := by
  obtain ⟨D, hW⟩ := hG0 S₀ la inferInstance (by simp) hla1.le
  obtain ⟨K, _, ⟨L⟩⟩ := hL0 0 S₀ ⟨inferInstance, inferInstance, by simp⟩
  obtain ⟨C, -, hCι⟩ := hL2 0 S₀ S₀ K D L (RingHom.id S₀) (fun c => le_rfl)
  have e : C.ι la = la := by rw [hCι]; rfl
  obtain ⟨-, hD⟩ := hG1 S₀ S₀ K D C la hW inferInstance h2 (by rw [e]; exact hla1) (by rw [e]; exact hla2)
  rw [e] at hD
  exact hD

theorem exists_eq_class_single_point (hG1 : G1) (hN1 : N1) {l f : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {R Ω κ : Type} [NormedCommRing R]
    [Field Ω] [Field κ] {P : HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ} (E : El P b a ε) {g : E.C.toCe.Q}
    (hg : g ∈ E.C.toCe.G 1) : ∃ w : ℂ_[l], ‖w‖ < 1 ∧ g = E.C.toCe.cl (E.C.pt 0 w) := by
  obtain ⟨hla1, hla2, h2n, hD⟩ := constant_norms_and_sub_mem_nearOrigin_iff hG1 E
  obtain ⟨-, -, -, -, -, -, hGa⟩ := E.ok
  obtain ⟨z, -, hz1, -, hgz⟩ := (((hN1 _ E.C.toCe).2.2 1 zero_le_one).1 g).1 hg
  have hgz' : g ∈ E.C.toCe.G ‖z‖ := by
    rw [hgz]
    exact AddSubgroup.subset_closure ⟨1 + z, ⟨show ‖1 + z - 1‖ < 1 by rwa [add_sub_cancel_left], by rw [add_sub_cancel_left]⟩, rfl⟩
  have hEbd : ∀ δ ≥ (0 : ℝ), ∀ g ∈ E.C.toCe.G δ, E.γ g ∈ NearOriginSubgroup E.la.1 δ := fun δ hδ g hg => by
    have h5 := hGa.2.2.1 δ hδ
    have h6 : E.γ g ∈ E.γ '' (E.C.toCe.G δ : Set _) := ⟨g, hg, rfl⟩
    rw [h5] at h6
    exact h6
  have hγ0 : E.γ 0 = 0 := by
    have h := hGa.2.1 0 (zero_mem _) 0 (zero_mem _)
    rw [add_zero] at h
    have h2 : E.γ 0 + 0 = E.γ 0 + E.γ 0 := by rw [add_zero]; exact h
    exact (add_left_cancel h2).symm
  have hγE : E.γ g ∈ NearOriginSubgroup E.la.1 ‖z‖ := hEbd _ (norm_nonneg _) _ hgz'
  by_cases h0 : E.γ g = 0
  · refine ⟨0, by simp, ?_⟩
    rw [laurent_discPoint_zero, class_one_eq_zero]
    exact hGa.1 hg (zero_mem _) (by rw [h0, hγ0])
  cases hp : E.γ g with
  | zero => exact absurd hp h0
  | some X Y hn =>
    have hC : HasAffineCoordinates₂ (E.γ g) X Y := ⟨hn, hp⟩
    have hX1 := one_lt_norm_x_of_mem_nearOriginSubgroup₃ hD h2n hla1 hla2 hz1 hγE hC
    have eqn := legendre_equation_of_coords₂ hC
    have hXm1 : ‖X - 1‖ = ‖X‖ := by
      rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_neg, norm_one]; exact hX1.ne'),
        norm_neg, norm_one]
      exact max_eq_left hX1.le
    have hXml : ‖X - (E.la : ℂ_[l])‖ = ‖X‖ := by
      rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_neg, hla1]; exact hX1.ne'),
        norm_neg, hla1]
      exact max_eq_left hX1.le
    have hY2 : ‖Y‖ ^ 2 = ‖X‖ ^ 3 := by
      rw [← norm_pow, eqn, norm_mul, norm_mul, hXm1, hXml]; ring
    have hX0 : X ≠ 0 := fun h => by rw [h, norm_zero] at hX1; linarith
    have hY0 : Y ≠ 0 := fun h => by
      rw [h, norm_zero] at hY2
      have : ‖X‖ ^ 3 = 0 := by rw [← hY2]; ring
      exact hX0 (norm_eq_zero.1 ((pow_eq_zero_iff (by norm_num)).1 this))
    have ht2 : ‖-X / Y‖ ^ 2 = 1 / ‖X‖ := by
      rw [norm_div, norm_neg, div_pow, hY2]
      field_simp
      try ring
    have ht1 : ‖-X / Y‖ < 1 := by
      have h3 : ‖-X / Y‖ ^ 2 < 1 := by rw [ht2]; exact (div_lt_one (by linarith)).2 hX1
      nlinarith [norm_nonneg (-X / Y)]
    have ht0 : -X / Y ≠ 0 := div_ne_zero (neg_ne_zero.2 hX0) hY0
    obtain ⟨xQ, yQ, hCQ, hxQ⟩ := hGa.2.2.2 (-X / Y) ht0 ht1
    have hptU : U1 (E.C.pt 0 (-X / Y)) := lt_of_le_of_lt (norm_pt_sub_one_le E.C.toLr 0 _) ht1
    have hclG : E.C.toCe.cl (E.C.pt 0 (-X / Y)) ∈ E.C.toCe.G ‖-X / Y‖ :=
      AddSubgroup.subset_closure ⟨_, ⟨hptU, norm_pt_sub_one_le E.C.toLr 0 _⟩, rfl⟩
    have hxQ1 := one_lt_norm_x_of_mem_nearOriginSubgroup₃ hD h2n hla1 hla2 ht1 (hEbd _ (norm_nonneg _) _ hclG) hCQ
    have hXt : X = -(-X / Y) * Y := by field_simp
    have heq := point_eq_of_parameter_eq_of_one_lt_norm hla1 hCQ hC ht0 hxQ hXt hxQ1 hX1
    exact ⟨-X / Y, ht1, (hGa.1 (ringClassFiltration_mono _ ht1.le hclG) hg heq).symm⟩

end PadicSections.G.LocalCurveModels
