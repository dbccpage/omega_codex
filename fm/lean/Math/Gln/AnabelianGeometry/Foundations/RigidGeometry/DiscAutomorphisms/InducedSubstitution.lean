import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscAutomorphisms.ExpansionCompatibility
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscAutomorphisms.RegularQuotients
noncomputable section
open Classical Filter Topology
set_option linter.unusedSectionVars false
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

theorem coeff_disc_inv_congr {r : ℕ} {S K : Type} [NormedField S] [NormedCommRing K] (L : Lr r S K) (j : Fin (r + 1))
    {x x' y y' : K} (hx : x * x' = 1) (hy : y * y' = 1) (h : L.co x j = L.co y j) : L.co x' j = L.co y' j := by
  have e1 : L.co (x' * y) j = L.co (x' * x) j := coeff_disc_mul_congr L j rfl h.symm
  calc L.co x' j = L.co (x' * (y * y')) j := by rw [hy, mul_one]
    _ = L.co ((x' * y) * y') j := by rw [mul_assoc]
    _ = L.co ((x' * x) * y') j := coeff_disc_mul_congr L j e1 rfl
    _ = L.co y' j := by rw [mul_comm x' x, hx, one_mul]

section O6G
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F}
  {k : FinitePadicSubfield l} {r : ℕ} {D : PolarGapData r (IntegerSubring₃ k)} {K : Type} [NormedCommRing K] {τ : Au l → ConstantPreservingAut₃ Ω F} {C : PolarGapLaurentChart D ℂ_[l] K}
  (X : ModelInDiscsAtInfinity M τ C)

def ImageParameterCoeffFamily {e : F ≃+* F} (s : ConstantPreservingAut₃ Ω F) (he' : PreservesIntegralConstants b M.t e) : LaurentCoefficientFamily r ℂ_[l] :=
  fun j i => C.co (X.ex (s.σ (X.ta (ImageDisc X he' j)))) j i

theorem exists_lt_one_norm_constCoeff_le (t : LaurentCoefficientFamily r ℂ_[l]) (h0 : ∀ j, ‖t j 0‖ < 1) : ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ j, ‖t j 0‖ ≤ c := by
  set q := Finset.univ.sup' Finset.univ_nonempty (fun j => ‖t j 0‖)
  have hq1 : q < 1 := (Finset.sup'_lt_iff _).2 (fun j _ => h0 j)
  have hqj : ∀ j, ‖t j 0‖ ≤ q := fun j => Finset.le_sup' (fun j => ‖t j 0‖) (Finset.mem_univ j)
  exact ⟨max q (1 / 2), lt_of_lt_of_le (by norm_num) (le_max_right _ _), max_lt hq1 (by norm_num),
    fun j => (hqj j).trans (le_max_left _ _)⟩

def DiscPermutation (s : ConstantPreservingAut₃ Ω F) (he : PreservesIntegralConstants b M.t s.σ) (he' : PreservesIntegralConstants b M.t s.inv.σ) :
    Equiv.Perm (Fin (r + 1)) where
  toFun := ImageDisc X he'
  invFun := ImageDisc X he
  left_inv j := imageDisc_imageDisc_inv X s he he' j
  right_inv j := imageDisc_inv_imageDisc X s he he' j

theorem exists_discSubstitution_expansion_eq (hK : IsCompleteUltrametricRing K) (s : ConstantPreservingAut₃ Ω F) (hs : OnK s 1) (he : PreservesIntegralConstants b M.t s.σ)
    (he' : PreservesIntegralConstants b M.t s.inv.σ) :
    ∃ (U : Kˣ) (c : ℝ) (hy : UnitZpowCoeffBounds C.toLr c U),
      (∀ j i, i < 0 → C.co U j i = 0) ∧ (∀ j, ‖C.co U j 0‖ < 1 ∧ ‖C.co U j 1‖ = 1) ∧ (∀ j i, ‖C.co U j i‖ ≤ 1) ∧
      (∀ j, C.co (U : K) j = C.co (X.ex (s.σ (X.ta (DiscPermutation X s he he' j)))) j) ∧
      ∀ a, DiscSubstitutionRingHom C.toLr (DiscPermutation X s he he') (RingHom.id _) U hy (fun z => rfl) (X.ex a) = X.ex (s.σ a) := by
  have ht : ∀ j, (∀ n < (0 : ℤ), ImageParameterCoeffFamily X s he' j n = 0) ∧ (∀ n, ‖ImageParameterCoeffFamily X s he' j n‖ ≤ 1) ∧
      ‖ImageParameterCoeffFamily X s he' j 0‖ < 1 ∧ ‖ImageParameterCoeffFamily X s he' j 1‖ = 1 := norm_coeff_image_discParameter X s hs he he'
  obtain ⟨U, hco, hU, hU', hW⟩ := exists_unit_hasGeometricCoeffBound C.toLr hK (ImageParameterCoeffFamily X s he') (fun j i hi => (ht j).1 i hi)
    (fun j => (ht j).2.2.1) (fun j => (ht j).2.2.2) (fun j i => (ht j).2.1 i)
  obtain ⟨c, hc0, hc1, htc⟩ := exists_lt_one_norm_constCoeff_le (ImageParameterCoeffFamily X s he') (fun j => (ht j).2.2.1)
  have hWc := hW c hc0 hc1.le htc
  have hy := unitZpowCoeffBounds_of_geometricCoeffBound C.toLr hK.2.2 hc0 hc1 U hU hU' hWc.1 hWc.2
  have hUt : ∀ j, C.co (U : K) j = ImageParameterCoeffFamily X s he' j := fun j => congrFun hco j
  refine ⟨U, c, hy, fun j i hi => by rw [hUt]; exact (ht j).1 i hi, fun j => by rw [hUt]; exact (ht j).2.2,
    fun j i => by rw [hUt]; exact (ht j).2.1 i, fun j => hUt j, fun a => ?_⟩
  set π := DiscPermutation X s he he'
  apply laurentCoeff_injective₂ C.toLr
  funext j
  have hπj : π j = ImageDisc X he' j := rfl
  have hreg : ∀ x, (∀ P, M.PlaceReducesTo₂ P (X.w (π j)) → x ∈ P.1) → ∀ P, M.PlaceReducesTo₂ P (X.w j) → s.σ x ∈ P.1 :=
    fun x hx P hP => map_mem_of_mem_push_inv s P x (hx _ (push_place_over_imageDisc X s.inv he' j P hP))
  have hV : ∀ x, x ∈ M.V (X.w (π j)).1 → s.σ x ∈ M.V (X.w j).1 := fun x hx => by
    have := map_mem_valuationRing_imageDisc X he (π j) x hx
    rwa [hπj, imageDisc_imageDisc_inv X s he he' j] at this
  have hone : ∀ x, (∀ P, M.PlaceReducesTo₂ P (X.w (π j)) → x ∈ P.1) →
      C.co (DiscSubstitutionRingHom C.toLr π (RingHom.id _) U hy (fun z => rfl) (X.ex x)) j = C.co (X.ex (s.σ x)) j := by
    intro x hx
    have hUj : C.co (U : K) j = C.co (X.ex (s.σ (X.ta (π j)))) j := by rw [hUt j]; rfl
    refine coeff_substitution_eq_coeff_expansion_map X s hs (π j) j hreg hV U hy hUj _ x (((X.xp.2.2 x).2.2.2 (π j)).2.1.1 hx) (fun m => ?_)
    rw [discSubstitutionRingHom_co]
    have h5 := hasSum_substitutedCoeffFamily (π := π) (φ := RingHom.id ℂ_[l]) hy (fun z => rfl) (X.ex x) j m
    simp only [RingHom.id_apply] at h5
    exact h5
  obtain ⟨a1, a2, h0, rfl, h1, h2⟩ := exists_div_regular_on_disc X (π j) a
  have e1 := hone a1 h1
  have e2 := hone a2 h2
  have e3 := coeff_disc_inv_congr C.toLr j (x := DiscSubstitutionRingHom C.toLr π (RingHom.id _) U hy (fun z => rfl) (X.ex a2))
    (x' := DiscSubstitutionRingHom C.toLr π (RingHom.id _) U hy (fun z => rfl) (X.ex a2⁻¹)) (y := X.ex (s.σ a2)) (y' := X.ex (s.σ a2⁻¹))
    (by rw [← map_mul, ← map_mul, mul_inv_cancel₀ h0, map_one, map_one])
    (by rw [← map_mul, ← map_mul, mul_inv_cancel₀ h0, map_one, map_one]) e2
  calc C.co (DiscSubstitutionRingHom C.toLr π (RingHom.id _) U hy (fun z => rfl) (X.ex (a1 * a2⁻¹))) j
      = C.co (DiscSubstitutionRingHom C.toLr π (RingHom.id _) U hy (fun z => rfl) (X.ex a1) *
          DiscSubstitutionRingHom C.toLr π (RingHom.id _) U hy (fun z => rfl) (X.ex a2⁻¹)) j := by
        rw [map_mul X.ex, map_mul (DiscSubstitutionRingHom C.toLr π (RingHom.id _) U hy (fun z => rfl))]
    _ = C.co (X.ex (s.σ a1) * X.ex (s.σ a2⁻¹)) j := coeff_disc_mul_congr C.toLr j e1 e3
    _ = C.co (X.ex (s.σ (a1 * a2⁻¹))) j := by rw [map_mul s.σ, map_mul X.ex]

end O6G
end PadicSections.G.LocalCurveModels
