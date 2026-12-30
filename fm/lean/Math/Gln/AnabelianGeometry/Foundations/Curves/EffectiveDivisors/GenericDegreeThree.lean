import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.EffectiveDivisors.DegreeTwo
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.SumOfTwoCurves.GenericPointsIndependent
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaPullback.GaloisActionValuation
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.CubicThetaCoordinates.PointFieldFinitelyGenerated

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem GenericDegreeThreeDivisor.gs3 {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)
    (σ : Ω ≃ₐ[K] Ω) (x y z : C.CurvePlace₂) :
    C.gs σ (C.pnt x + C.pnt y + C.pnt z) = C.pnt (C.gp σ x) + C.pnt (C.gp σ y) + C.pnt (C.gp σ z) := by
  rw [← DegreeTwoEffectiveDivisor.gs_pnt_eq_pnt_gp, ← DegreeTwoEffectiveDivisor.gs_pnt_eq_pnt_gp, ← DegreeTwoEffectiveDivisor.gs_pnt_eq_pnt_gp]
  show B.HDiv.push (C.lift σ) _ = B.HDiv.push (C.lift σ) _ + B.HDiv.push (C.lift σ) _ +
    B.HDiv.push (C.lift σ) _
  rw [map_add, map_add]

theorem GenericDegreeThreeDivisor.wd2 (hWd : SpecialDivisorStatements.NoUniversallySpecialPlace) {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω]
    [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime)
    (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel) (hg : 3 ≤ C.g) {L : IntermediateField K Ω}
    (hL : IsAlgClosedFiniteTrdeg L) (hk : k0 K k Ω ≤ L) {P V b : C.CurvePlace₂} (hP : C.IsGenericPointOver (k0 K k Ω) P) (hPL : C.IsRationalPointOver L P)
    (hb : C.IsRationalPointOver (k0 K k Ω) b) (hV : C.IsGenericPointOver L V) (h2 : 2 ≤ C.ℓ (C.pnt V + C.pnt P + C.pnt b)) :
    False := by
  have hk0 : IsAlgClosedFiniteTrdeg (k0 K k Ω) := (c0_of p K k Ω hp hU).1
  have hPv := placeDivisorSecondStatement_holds p K k Ω hp hU C hC
  have hbL : C.IsRationalPointOver L b := RationalSupport.pt_mono _ _ hk hPv _ hb
  have hsupp : ∀ W ∈ (C.pnt P + C.pnt b).support, C.IsRationalPointOver L W := by
    intro W hW
    rcases Finset.mem_union.1 (Finsupp.support_add hW) with h | h
    · unfold Cv.pnt at h; rw [Finset.mem_singleton.1 (Finsupp.support_single_subset h)]; exact hPL
    · unfold Cv.pnt at h; rw [Finset.mem_singleton.1 (Finsupp.support_single_subset h)]; exact hbL
  have hall : ∀ y : C.CurvePlace₂, 2 ≤ C.ℓ (C.pnt y + C.pnt P + C.pnt b) := by
    intro y
    have := RationalPointSpecialization.spec hp hU hC hL hk hV hsupp y
    rw [← add_assoc, ← add_assoc] at this
    omega
  refine hWd p K k Ω hp hU C hC 2 (by omega) b ?_
  intro E hE0 hE2
  obtain ⟨y, z, rfl⟩ := DegreeTwoEffectiveDivisor.deg2 hp hU hC hE0 hE2
  obtain ⟨Ly, hLy, hyLy, -⟩ := GenericPointsIndependent.exists_closure_point_field hp hU hC y
  have hkLy : k0 K k Ω ≤ Ly := ((c0_of p K k Ω hp hU).2.1 Ly hLy).1
  obtain ⟨Qs, hQs⟩ := ((JacobianConstruction.j6 jR_holds) p K k Ω hp hU C hC Ly hLy).1
  have hg0 : 0 < C.g := by omega
  let Q : C.CurvePlace₂ := Qs ⟨0, hg0⟩
  have hQ : C.IsGenericPointOver Ly Q := generic_place_anti C le_sup_left Q (hQs _)
  have hQk : C.IsGenericPointOver (k0 K k Ω) Q := generic_place_anti C hkLy Q hQ
  have hmap : (k0 K k Ω).map ((1 : Ω ≃ₐ[K] Ω) : Ω →ₐ[K] Ω) = k0 K k Ω := by
    ext x; simp [IntermediateField.mem_map]
  obtain ⟨σ, hσk, hσP⟩ := ((placeDivisorEleventhStatement_of jR_holds) p K k Ω hp hU C hC (k0 K k Ω) P le_rfl hP).2 1 Q
    hk0.2 (by rw [show ((1 : Ω ≃ₐ[K] Ω).toAlgHom) = ((1 : Ω ≃ₐ[K] Ω) : Ω →ₐ[K] Ω) from rfl, hmap]; exact hQk)
  have hσk' : ∀ c ∈ k0 K k Ω, σ c = c := fun c hc => by rw [hσk c hc]; rfl
  have hac := JacobianConstruction.ac p K k Ω hp hU C hC
  have hbf : C.gp σ b = b := (hac.2.2 σ).2.2 (k0 K k Ω) b hb hσk'
  have hyy : C.gp σ (C.gp σ⁻¹ y) = y := GaloisActionOnPlaces₃.galoisPlace_apply_inv C hC σ y
  have h3 : 2 ≤ C.ℓ (C.pnt y + C.pnt Q + C.pnt b) := by
    have e := GenericDegreeThreeDivisor.gs3 C σ (C.gp σ⁻¹ y) P b
    rw [hyy, hσP, hbf] at e
    rw [← e, ((hac.2.2 σ).1 _).2.1]
    exact hall _
  have hyL : C.IsRationalPointOver Ly y := DegreeTwoEffectiveDivisor.rationalPoint_of_pointField_le hp hU hC hyLy
  have hbLy : C.IsRationalPointOver Ly b := RationalSupport.pt_mono _ _ hkLy hPv _ hb
  have hsupp2 : ∀ W ∈ (C.pnt y + C.pnt b).support, C.IsRationalPointOver Ly W := by
    intro W hW
    rcases Finset.mem_union.1 (Finsupp.support_add hW) with h | h
    · unfold Cv.pnt at h; rw [Finset.mem_singleton.1 (Finsupp.support_single_subset h)]; exact hyL
    · unfold Cv.pnt at h; rw [Finset.mem_singleton.1 (Finsupp.support_single_subset h)]; exact hbLy
  have h4 := RationalPointSpecialization.spec hp hU hC hLy hkLy hQ hsupp2 z
  have e1 : C.pnt y + C.pnt Q + C.pnt b = C.pnt Q + (C.pnt y + C.pnt b) := by abel
  have e2 : C.pnt y + C.pnt z + C.pnt b = C.pnt z + (C.pnt y + C.pnt b) := by abel
  rw [e1] at h3
  rw [e2]
  omega

end PadicSections.G.Mv
