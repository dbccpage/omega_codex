import Gln.ArtinConjecture.GaloisFields.Families.ChangeOfDatum.EigenvalueRationality

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter Polynomial
open scoped Classical
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat)
noncomputable section
namespace ArtinGaloisProofs.F9_two
open ArtinGalois.Fam
variable [CanP] {B : Base} {D : Datum B}

theorem not_in_level_zero {D : Datum B} {n : ℕ} (w : PlaceOutsideLevel D n) : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ 0) w.1 := fun ⟨v, hv, h⟩ =>
  w.2 ⟨v, Or.inl (by simpa [Datum.AuxiliaryPlaceSet₂] using hv), h⟩

theorem heckeEigenvalue_mem_coefField (hI : AutomorphicInputs) (hS : WeightRingProperties) {c : Coef B} {χ : Arith D} {φ : RamanujanSelberg.G D.K D.N → ℂ} (hO : ContainsEigenvalues c χ φ)
    (hF : IsForm 0 χ φ) {w : RamanujanSelberg.Pl D.K} {a : Multiset ℂ} (ha : SatAt w φ a) {i : ℕ} (h0 : 0 < i) (hi : i ≤ D.N) :
    hx w a i ∈ c.Ep := by
  have hcu := cuspidal_of_isForm hF
  refine rat hI hcu hF.2.2.1 c.Ep.toSubfield ?_ ha h0 hi
  obtain ⟨f, hf⟩ := ArtinGaloisProofs.f2_21pt.exists_evF hI.smo hS (c := c) hF hcu.2
  refine Filter.eventually_cofinite.2 ((ArtinGaloisProofs.LevelSubgroupCompactOpen.In_finite (D := D) D.S0.finite_toSet).subset fun u hu => ?_)
  by_contra hn
  refine hu fun b hb j hj0 hjN => ?_
  let u0 : PlaceOutsideLevel D 0 := ⟨u, fun ⟨v, hv, h⟩ => hn ⟨v, by simpa [Datum.AuxiliaryPlaceSet₂] using hv, h⟩⟩
  have e := hO.1 0 f hf (T D c 0 u0 j)
  rw [hf.2 u0 j b hj0 hjN hb] at e
  exact e.1

theorem eigenvalues_integral_changed_datum (hUp : Up) (hI : AutomorphicInputs) (hS : WeightRingProperties) {c : Coef B} {χ : Arith D} {φ : RamanujanSelberg.G D.K D.N → ℂ}
    (hμ : IsOfFinOrder χ.μ) (hδ : χ.δ = 1) (hO : ContainsEigenvalues c χ φ) (hF : IsForm 0 χ φ) (A : Alt D)
    (hA : A.dat.SatisfiesStandingConditions) (hFa : IsForm 0 (car A χ) φ) : ContainsEigenvalues (D := A.dat) c (car A χ) φ := by
  have hcu := cuspidal_of_isForm hF
  refine ⟨fun n f hf => ?_, hO.2⟩
  obtain ⟨f0, hf0⟩ := ArtinGaloisProofs.f2_21pt.exists_evF hI.smo hS (c := c) hFa hcu.2
  obtain ⟨𝔊, hcan⟩ := hUp.ex B A.dat c hA
  obtain ⟨H, C, rfl, hH, -⟩ := hUp.spec B A.dat c 𝔊 hA hcan
  have hocc := ((hUp.f71 B A.dat c H C hH).1 0 (car A χ) φ f0 hμ hFa hcu.2 hf0).1.2.1
  have hle : ∀ t, ‖f0 t‖ ≤ 1 := ArtinGaloisProofs.F8E_7a.norm_le_one_of_occurs_finiteOrder C (χ := car A χ) hμ hf0.1 hocc
  have inO : ∀ z : Ql B.p, z ∈ c.Ep → ‖z‖ ≤ 1 → z ∈ Oof B c.Ep := fun z h1 h2 =>
    ⟨h1, (Valuation.mem_valuationSubring_iff _ _).2 h2⟩
  intro t
  induction t using ArtinGaloisProofs.AnchorFamilyExistence.mk_ind with
  | hs s => exact evalWeight_mem_integers (D := A.dat) (χ := car A χ) hμ hδ hO.2 hf.1 s
  | ha a b ha hb => rw [map_add]; exact add_mem ha hb
  | hm a x ha =>
    rw [map_mul]
    refine mul_mem ha ?_
    have key : ∀ (w : PlaceOutsideLevel A.dat n) (j : Fin A.dat.N), f (AbstractLevelHeckeAlgebra.mk A.dat c (MvPolynomial.X (Sum.inl (w, j)))) =
        f0 (AbstractLevelHeckeAlgebra.mk A.dat c (MvPolynomial.X (Sum.inl (⟨w.1, not_in_level_zero w⟩, j)))) ∧
        f (AbstractLevelHeckeAlgebra.mk A.dat c (MvPolynomial.X (Sum.inl (w, j)))) ∈ c.Ep := fun w j => by
      obtain ⟨a0, ha0⟩ := ArtinGaloisProofs.f6_kt3.exists_satake_of_isForm hFa ⟨w.1, not_in_level_zero w⟩
      rw [← ArtinGaloisProofs.AnchorFamilyExistence.inl_T, ← ArtinGaloisProofs.AnchorFamilyExistence.inl_T, hf.2 w _ a0 (Nat.succ_pos _) j.2 ha0,
        hf0.2 ⟨w.1, not_in_level_zero w⟩ _ a0 (Nat.succ_pos _) j.2 ha0]
      exact ⟨rfl, heckeEigenvalue_mem_coefField hI hS hO hF (w := w.1) ha0 (Nat.succ_pos _) j.2⟩
    rcases x with ⟨w, j⟩ | w
    · exact inO _ (key w j).2 ((key w j).1 ▸ hle _)
    · have e1 := congrArg f (ArtinGaloisProofs.AnchorFamilyExistence.inl_inr (c := c) w)
      have e2 := congrArg f0 (ArtinGaloisProofs.AnchorFamilyExistence.inl_inr (c := c) (⟨w.1, not_in_level_zero w⟩ : PlaceOutsideLevel A.dat 0))
      rw [map_mul, map_one] at e1 e2
      rw [← (key w _).1] at e2
      refine inO _ ?_ ?_
      · rw [eq_inv_of_mul_eq_one_right e1]
        exact inv_mem (key w _).2
      · rw [eq_inv_of_mul_eq_one_right e1, ← eq_inv_of_mul_eq_one_right e2]
        exact hle _

end ArtinGaloisProofs.F9_two
