import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ChordFunctionClass.Part01
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ChordFunctionClass.Monomial
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory WeierstrassCurve.Affine
section D
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f : ℕ} {R : Type} [NormedCommRing R] {P : HeightTwoPeriodRing k ρ f R}
  {Ω κ : Type} [Field Ω] [Field κ] {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ}

theorem norm_la_and_sub_one_and_two_eq_one (E : El P b a ε) :
    ‖(E.la : ℂ_[l])‖ = 1 ∧ ‖(E.la : ℂ_[l]) - 1‖ = 1 ∧ ‖(2 : ℂ_[l])‖ = 1 := by
  obtain ⟨-, hSs, -, -, ⟨c, hcj, hcr⟩, -, -⟩ := E.ok
  have hOk := hSs.1
  have hloc : IsLocalHom b.r := b.ok.1.2.2
  have hmem := b.ok.2.2.1
  have hunit : ∀ d : b.O, b.r d ≠ 0 → ‖b.j (d : Ω)‖ = 1 := by
    intro d hd
    obtain ⟨u, hu⟩ := isUnit_of_map_unit b.r d (Ne.isUnit hd)
    have e1 : ‖b.j ((u : b.O) : Ω)‖ ≤ 1 := (hmem _).1 (u : b.O).2
    have e2 : ‖b.j (((u⁻¹ : b.Oˣ) : b.O) : Ω)‖ ≤ 1 := (hmem _).1 (u⁻¹ : b.Oˣ).1.2
    have e3 : ‖b.j ((u : b.O) : Ω)‖ * ‖b.j (((u⁻¹ : b.Oˣ) : b.O) : Ω)‖ = 1 := by
      rw [← norm_mul, ← map_mul, ← MulMemClass.coe_mul, Units.mul_inv, OneMemClass.coe_one, map_one, norm_one]
    rw [← hu]
    nlinarith [norm_nonneg (b.j ((u : b.O) : Ω)), norm_nonneg (b.j (((u⁻¹ : b.Oˣ) : b.O) : Ω)),
      mul_nonneg (norm_nonneg (b.j ((u : b.O) : Ω))) (sub_nonneg.2 e2)]
  refine ⟨?_, ?_, norm_two_eq_one_of_residue_ne_zero b hOk.1⟩
  · rw [← hcj]; exact hunit c (by rw [hcr]; exact hOk.2.1)
  · have := hunit (c - 1) (by rw [map_sub, map_one, hcr]; exact sub_ne_zero.2 hOk.2.2)
    have e : b.j ((c - 1 : b.O) : Ω) = b.j c - 1 := by simp
    rwa [e, hcj] at this

theorem origin_not_mem_Eb_la_of_lt_one (hG : G1) (E : El P b a ε) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < 1) (T : Pt E.la.1)
    (hT : HasAffineCoordinates₂ T 0 0) : T ∉ NearOriginSubgroup E.la.1 δ := by
  obtain ⟨hla1, hla2, h2n⟩ := norm_la_and_sub_one_and_two_eq_one E
  have h2ne : (2 : ℂ_[l]) ≠ 0 := fun h => by rw [h, norm_zero] at h2n; exact zero_ne_one h2n
  have hlz : (E.la : ℂ_[l]) ≠ 0 := fun h => by rw [h, norm_zero] at hla1; exact zero_ne_one hla1
  have hlo : (E.la : ℂ_[l]) ≠ 1 := fun h => by rw [h, sub_self, norm_zero] at hla2; exact zero_ne_one hla2
  obtain ⟨-, -, -, -, -, hW, -⟩ := E.ok
  have hι : E.C.ι = (IntegerSubring₃ k).subtype := E.V.md.1
  have hιla : E.C.ι E.la = E.la.1 := by rw [hι]; rfl
  obtain ⟨-, hD⟩ := hG (IntegerSubring₃ k) ℂ_[l] E.K E.D E.C E.la hW inferInstance h2n (by rw [hιla]; exact hla1)
    (by rw [hιla]; exact hla2)
  rw [hιla] at hD
  intro hTm
  have hnP : (LegendreAffineCurve E.la.1).Nonsingular E.la.1 0 := legendre_nonsingular_of_equation₂ h2ne hlz hlo (by ring)
  have hnP' : (LegendreAffineCurve E.la.1).Nonsingular 1 0 := legendre_nonsingular_of_equation₂ h2ne hlz hlo (by ring)
  have hsub := coords_sub_two_torsion hlo (⟨hnP, rfl⟩ : HasAffineCoordinates₂ (Point.some _ _ hnP) E.la.1 0)
    (⟨hnP', rfl⟩ : HasAffineCoordinates₂ (Point.some _ _ hnP') 1 0)
  have hPT := point_eq_of_coords_eq₂ hsub hT
  rw [← hPT] at hTm
  have := ((hD δ hδ _ _ E.la.1 0 1 0 ⟨hnP, rfl⟩ ⟨hnP', rfl⟩ hla1.le hδ0).1 hTm).1
  rw [hla2] at this
  linarith

end D
end PadicSections.G.LocalCurveModels

namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory WeierstrassCurve.Affine
section D
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f : ℕ} {R : Type} [NormedCommRing R] {P : HeightTwoPeriodRing k ρ f R}
  {Ω κ : Type} [Field Ω] [Field κ] {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ}

theorem exists_eq_cl_pt_of_mem_G_one (hN1 : N1) (E : El P b a ε) {g : E.C.toCe.Q} (hg : g ∈ E.C.toCe.G 1) :
    ∃ w : ℂ_[l], ‖w‖ < 1 ∧ g = E.C.toCe.cl (E.C.pt 0 w) := by
  obtain ⟨z, hz, hz1, -, rfl⟩ := (((hN1 E.K E.C.toCe).2.2 1 zero_le_one).1 g).mp hg
  obtain ⟨hpos, polarization_condition⟩ := ((E.C.ft z).2.2.2).mp hz
  have hW := E.ok.2.2.2.2.2.1
  refine ⟨-(E.C.co z 0 (-1)), ?_, ?_⟩
  · rw [norm_neg]; exact lt_of_le_of_lt (singleDisc_norm_coeff_le E.C.toLr z 0 (-1)) hz1
  · congr 1
    rw [pt_eq_one_sub_const_mul_monomial E.C.toLr]
    apply singleDisc_ext E.C.toLr
    intro i
    simp only [map_add, map_sub, Pi.add_apply, Pi.sub_apply, singleDisc_coeff_one, coeff_const_mul_single_disc, coeff_discMonomial₂]
    rcases lt_trichotomy i (-1) with h | rfl | h
    · have hm : (((-i - 1).toNat : ℕ) : ℤ) = -i - 1 := Int.toNat_of_nonneg (by omega)
      have hp := polarization_condition (0, (-i - 1).toNat) (by
        rw [hW.1, Finset.mem_singleton, Prod.mk.injEq, not_and]
        intro _ h0; rw [h0] at hm; simp at hm; omega)
      simp only [po] at hp
      have hi : (-(((-i - 1).toNat : ℤ) + 1)) = i := by omega
      rw [hi] at hp
      simp [hp, show i ≠ 0 by omega, show i ≠ -1 by omega]
    · simp
    · have := hpos 0 i (by omega)
      simp [this, show i ≠ -1 by omega]

theorem tc_gamma_cl_pt (hG : G1) (E : El P b a ε) {w : ℂ_[l]} (hw : ‖w‖ < 1) :
    tc (E.γ (E.C.toCe.cl (E.C.pt 0 w))) = w := by
  have hGa := E.ok.2.2.2.2.2.2
  have γ0 : E.γ 0 = 0 := by
    have := hGa.2.1 0 (zero_mem _) 0 (zero_mem _)
    rw [add_zero] at this
    simpa using this
  rcases eq_or_ne w 0 with rfl | hw0
  · rw [pt_eq_one_sub_const_mul_monomial E.C.toLr, map_zero, zero_mul, sub_zero, class_one_eq_zero, γ0]
    unfold tc; rw [dif_neg]
    rintro ⟨q, h, e⟩
    cases e
  · obtain ⟨x, y, hT, hxy⟩ := hGa.2.2.2 w hw0 hw
    have hy : y ≠ 0 := by
      intro hy0
      have hx0 : x = 0 := by rw [hxy, hy0, mul_zero]
      rw [hx0, hy0] at hT
      apply origin_not_mem_Eb_la_of_lt_one hG E (norm_nonneg w) hw _ hT
      have hpt := norm_pt_sub_one_le₂ E.C.toLr 0 w
      have hclG : E.C.toCe.cl (E.C.pt 0 w) ∈ E.C.toCe.G ‖w‖ :=
        AddSubgroup.subset_closure ⟨_, ⟨lt_of_le_of_lt hpt hw, hpt⟩, rfl⟩
      have hm : E.γ (E.C.toCe.cl (E.C.pt 0 w)) ∈ E.γ '' (E.C.toCe.G ‖w‖ : Set _) := ⟨_, hclG, rfl⟩
      rwa [hGa.2.2.1 _ (norm_nonneg _)] at hm
    have hex : ∃ q : ℂ_[l] × ℂ_[l], HasAffineCoordinates₂ (E.γ (E.C.toCe.cl (E.C.pt 0 w))) q.1 q.2 := ⟨(x, y), hT⟩
    unfold tc; rw [dif_pos hex]
    obtain ⟨h1, e1⟩ := hex.choose_spec
    obtain ⟨h2, e2⟩ := hT
    have e := e2.symm.trans e1
    simp only [Point.some.injEq] at e
    rw [← e.1, ← e.2, hxy]
    field_simp

theorem eq_of_tc_gamma_at_eq (hG : G1) (hN1 : N1) (E : El P b a ε) {z z' : E.toSv.Z}
    (h : ∀ n, tc (E.γ (E.toSv.at z n)) = tc (E.γ (E.toSv.at z' n))) : z = z' := by
  have key : ∀ n, (z.1 n).1 = (z'.1 n).1 := by
    intro n
    obtain ⟨w, hw, hz⟩ := exists_eq_cl_pt_of_mem_G_one hN1 E (z.1 n).2
    obtain ⟨w', hw', hz'⟩ := exists_eq_cl_pt_of_mem_G_one hN1 E (z'.1 n).2
    have hn := h n
    change tc (E.γ (z.1 n).1) = tc (E.γ (z'.1 n).1) at hn
    rw [hz, hz', tc_gamma_cl_pt hG E hw, tc_gamma_cl_pt hG E hw'] at hn
    rw [hz, hz', hn]
  apply Subtype.ext; funext n; exact Subtype.ext (key n)

end D
end PadicSections.G.LocalCurveModels
