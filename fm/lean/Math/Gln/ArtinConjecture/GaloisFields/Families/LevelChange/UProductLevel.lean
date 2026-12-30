import Gln.ArtinConjecture.GaloisFields.Families.LevelChange.CommutingProducts
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain CategoryTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LevelInclusion
open ArtinGalois.Fam ArtinGaloisProofs.PositiveMonoidSymmetry ArtinGaloisProofs.OperatorSupportExpansion

variable {B : Base} {D : Datum B} {c : Coef B} {W0 : BasicWeightData D} {n : ℕ} {𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)} {cc : ℕ}

def Gd (cc : ℕ) (F : FiniteAdelicGL₁₁ D → LatticeCoefficientModule D c W0 n 𝔞) (u : FiniteAdelicGL₁₁ D) : Prop :=
  ∃ hu : u ∈ LevelSubgroup D n cc, ∀ g, F (g * u) = coefficientModuleRep D c W0 n 𝔞 cc (⟨u, hu⟩⁻¹) (F g)

lemma isEquivariantAtLevel_mul {F : FiniteAdelicGL₁₁ D → LatticeCoefficientModule D c W0 n 𝔞} {a b : FiniteAdelicGL₁₁ D} (ha : Gd cc F a) (hb : Gd cc F b) : Gd cc F (a * b) := by
  obtain ⟨ha, hfa⟩ := ha
  obtain ⟨hb, hfb⟩ := hb
  refine ⟨(LevelSubgroup D n cc).mul_mem ha hb, fun g => ?_⟩
  rw [← mul_assoc, hfb, hfa, ArtinGaloisProofs.UOperatorCommutation.rho_mul]
  congr 1

theorem inv_all (hop : OpHyp D c W0 n 𝔞 cc) (hop' : OpHyp D c W0 n 𝔞 (cc + 1))
    (πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K) (hπU : ∀ w, IsUnif (D := D) (πU w))
    (ψU' : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} → (CoefficientModuleCochains W0 n 𝔞 (cc + 1) ⟶ CoefficientModuleCochains W0 n 𝔞 (cc + 1)))
    (hψ : ∀ w, IsUpOperator D (LevelSubgroup D n (cc + 1)) (coefficientModuleRep D c W0 n 𝔞 (cc + 1)) w.1 (πU w) (normalizedActionOnCoefficients D c W0 n 𝔞 w.1 (πU w)) (ψU' w))
    (Fd : CoefficientModuleCochains W0 n 𝔞 (cc + 1) ⟶ CoefficientModuleCochains W0 n 𝔞 (cc + 1)) (hlast : ∀ a, ∃ G0, Fd = G0 ≫ ψU' a)
    (l : List {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}) (hl : ∀ a, a ∈ l)
    (f : Fu D (LevelSubgroup D n (cc + 1)) (coefficientModuleRep D c W0 n 𝔞 (cc + 1))) (u : FiniteAdelicGL₁₁ D) (hu : u ∈ LevelSubgroup D n cc) (g : FiniteAdelicGL₁₁ D) :
    (Fd.hom.toLinearMap f).1 (g * u) = coefficientModuleRep D c W0 n 𝔞 cc (⟨u, hu⟩⁻¹) ((Fd.hom.toLinearMap f).1 g) := by
  have hcc : 1 ≤ cc := hop.2.1
  have loc : ∀ a : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, ∀ v ∈ LevelSubgroup D n cc, IsSupportedOnPlaces (· = a.1) v →
      Gd cc (Fd.hom.toLinearMap f).1 v := by
    intro a v hv hvs
    obtain ⟨G0, hG0⟩ := hlast a
    have ht := isLocAt_diagonal_loc a.1 (ArtinGaloisProofs.UOperatorCommutation.zd a.1 (πU a)) (ArtinGaloisProofs.UOperatorCommutation.zd_ne (ArtinGaloisProofs.DoubleCosetSumOperator.unif_ne (hπU a)))
    refine ⟨hv, fun g => ?_⟩
    rw [hG0]
    exact K_inv hop hop' a.2 (hπU a) ht ((hψ a).2 _ ht) (G0.hom.toLinearMap f) hv hvs g
  have base : ∀ u ∈ LevelSubgroup D n (cc + 1), Gd cc (Fd.hom.toLinearMap f).1 u := by
    intro u hu
    refine ⟨levelSubgroup_le₂ n cc hu, fun g => ?_⟩
    have := (Fd.hom.toLinearMap f).2 ⟨u, hu⟩ g
    rw [rho_eq hop hop'] at this
    exact this
  have step : ∀ L : List {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, ∀ u ∈ LevelSubgroup D n cc,
      (∀ a : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, a ∉ L → atW D a.1 u ∈ BlockCongruenceSubgroup D a.1 (D.N - 1) (cc + 1)) →
      Gd cc (Fd.hom.toLinearMap f).1 u := by
    intro L
    induction L with
    | nil =>
      intro u hu h
      exact base u (lev_up hu fun w hw => h ⟨w, hw⟩ List.not_mem_nil)
    | cons a L ih =>
      intro u hu h
      have hm : ArtinGaloisProofs.LocalLevelHeckeOperator.adelicRestrictToPlaces D (· = a.1) u ∈ LevelSubgroup D n cc := levelSubgroup_mask hcc _ u hu
      have hr : (ArtinGaloisProofs.LocalLevelHeckeOperator.adelicRestrictToPlaces D (· = a.1) u)⁻¹ * u ∈ LevelSubgroup D n cc :=
        (LevelSubgroup D n cc).mul_mem ((LevelSubgroup D n cc).inv_mem hm) hu
      have e : u = ArtinGaloisProofs.LocalLevelHeckeOperator.adelicRestrictToPlaces D (· = a.1) u * ((ArtinGaloisProofs.LocalLevelHeckeOperator.adelicRestrictToPlaces D (· = a.1) u)⁻¹ * u) := by group
      rw [e]
      refine isEquivariantAtLevel_mul (loc a _ hm (isSupportedOnPlaces_adelicRestrictToPlaces _ u)) (ih _ hr fun b hb => ?_)
      have hrs := isSupportedOnPlaces_compl_restrict_inv_mul (D := D) (· = a.1) u
      by_cases hba : b = a
      · subst hba
        rw [hrs b.1 (not_not.2 rfl)]
        exact ArtinGaloisProofs.LocalLevelHeckeOperator.one_mem_parahoric₂ _ _
      · have hne : ¬ b.1 = a.1 := fun h' => hba (Subtype.ext h')
        have h1 := h b (fun hh => (List.mem_cons.1 hh).elim hba hb)
        rw [map_mul, map_inv, ArtinGaloisProofs.LocalLevelHeckeOperator.localComponent_adelicRestrictToPlaces, if_neg hne, inv_one, one_mul]
        exact h1
  obtain ⟨hu', hg⟩ := step l u hu (fun a ha => absurd (hl a) ha)
  exact hg g

end ArtinGaloisProofs.LevelInclusion
