import Gln.ArtinConjecture.GaloisFields.Statements.FamilyHypotheses.HeckeOperatorsLocalGlobal
import Gln.ArtinConjecture.GaloisFields.Families.CohomologyComparison.SelectedVectorRoots
import Gln.ArtinConjecture.GaloisFields.PadicGroups.PrincipalSeriesSupport.Main
import Gln.ArtinConjecture.GaloisFields.PadicGroups.PrincipalSeries.SupportLocalLanglands
import Gln.ArtinConjecture.GaloisFields.PadicGroups.JacquetEigenspace.DimensionIrreducible
import Gln.ArtinConjecture.GaloisFields.PadicGroups.JacquetLifting.Main
import Gln.ArtinConjecture.GaloisFields.PadicGroups.JacquetModules.Admissibility
import Gln.ArtinConjecture.GaloisFields.PadicGroups.SmoothRepresentations.Admissibility
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical Matrix
open DworkFamily.St (Ql)
noncomputable section
namespace ArtinGaloisProofs.SelectedVectorEigenspace
open ArtinGalois.CyclicBaseChangeInputs ArtinGalois.ParahoricJacquetModule ArtinGaloisProofs.f43
variable {x : LocalCorrespondence.LF} {n : ℕ} {p : ℕ} [Fact p.Prime]

theorem supp_of {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) {σ : LocalCorrespondence.Irr x n} (hg : σ.Generic)
    {i c : ℕ} (hi : i ≤ n) (hc : 1 ≤ c) {ϖ : x.Kˣ} {χ : x.K →*₀ ℂ} (hχ : IsChi c ϖ χ)
    {A : Fin i → x.K →*₀ ℂ} {B : Fin (n - i) → x.K →*₀ ℂ} (hP : IsPair χ i A B) (hne : JacquetGenEigenspace σ ϖ χ i A B ≠ ⊥) :
    SuppAB a r σ i A B := by
  obtain ⟨C, hC, hCon⟩ := ArtinGalois.PrincipalSeriesJacquet.suppIn_holds x n i c σ hg hi hc ϖ χ hχ A B hP hne
  exact ArtinGaloisProofs.CuspidalSupportOrdering.supp hC (ArtinGalois.PrincipalSeriesJacquet.localLanglandsPrincipalSeriesFactor_holds a ε r hL x n σ C hCon)

theorem roots_of {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) {σ : LocalCorrespondence.Irr x n} (hg : σ.Generic)
    {ι : Ql p ≃+* ℂ} {i : ℕ} (hi : i = n - i + 1) (hin : i ≤ n) {ϖ : x.Kˣ} {χ : x.K →*₀ ℂ} (hχ : IsChi 1 ϖ χ)
    {Φ : x.W} (hΦ : (a x Φ : x.K) = ϖ) {v : σ.V} (hE : v ∈ InvertiblePartEigenspace σ i 1 ϖ χ) (hv0 : v ≠ 0) {cp cm : ℕ → ℂ}
    {cz : ℂ} (hz : cz ≠ 0) (hG : GEv (centralBlockOperator σ i ϖ) cz v) {α : Fin i → ℂ} {β : Fin (n - i) → ℂ}
    (hα : ∀ k, ‖ι.symm (α k) - 1‖ < 1) (hβ : ∀ k, ‖ι.symm (β k) + 1‖ < 1)
    (hα' : ∀ j ≤ i, (-1 : ℂ) ^ j * (((x.q : ℝ) ^ eP (n - i) j : ℝ) : ℂ) * cp j =
      (-1 : ℂ) ^ j * (Finset.univ.val.map α).esymm j)
    (hβ' : ∀ j ≤ n - i, (-1 : ℂ) ^ j * (((x.q : ℝ) ^ eM j : ℝ) : ℂ) * cm j =
      (-1 : ℂ) ^ j * (Finset.univ.val.map β).esymm j)
    (hp : ∀ j, 1 ≤ j → j ≤ i → GEv (hkJ σ i χ (ArtinGalois.CyclicBaseChangeInputs.lp j ϖ)) (cp j) v)
    (hm : ∀ j, 1 ≤ j → j ≤ n - i → GEv (hkJ σ i χ (ArtinGalois.CyclicBaseChangeInputs.lp i ϖ * ArtinGalois.CyclicBaseChangeInputs.lm i j ϖ)) (cz * cm j) v) :
    ((r x n σ).ρ Φ).charpoly.roots = Finset.univ.val.map α + Finset.univ.val.map β := by
  obtain ⟨F1, F2, F3⟩ :=
    ArtinGalois.ParahoricJacquetModule.invertiblePartIsoJacquetOfAdmissible_holds ArtinGalois.ParahoricJacquetModule.jacAdm_holds ArtinGalois.ParahoricJacquetModule.parahoricEigenspaceFinite_holds x n i 1 σ hg hin le_rfl ϖ χ hχ
  let A : Fin i → x.K →*₀ ℂ := fun k => unr (Units.mk0 (α k) (cong_ne_zero ι (hα k)))
  let B : Fin (n - i) → x.K →*₀ ℂ := fun k => ram χ (Units.mk0 (β k) (cong_ne_zero' ι (hβ k)))
  have vA : uniformizerValueMultiset ϖ A = Finset.univ.val.map α := Multiset.map_congr rfl fun k _ => unr_unif _ hχ.1
  have vB : uniformizerValueMultiset ϖ B = Finset.univ.val.map β := Multiset.map_congr rfl fun k _ => ram_unif _ hχ.1 hχ.2.1
  have hP : IsPair χ i A B := ⟨fun k u hu => unr_unit _ hu, fun k u hu => ram_unit χ _ hu⟩
  have hy : (Submodule.Quotient.mk v : Jac σ i) ∈ JacquetGenEigenspace σ ϖ χ i A B := by
    refine Submodule.subset_span ⟨?_, ?_, ?_⟩
    · rw [← SetLike.mem_coe, ← F2]; exact ⟨v, hE, rfl⟩
    · intro j hj1 hj
      have hM : IsBlockPositivePredicate (n := n) i (pz j) := fun a b ha hb hp' => by simp only [pz] at hp' ⊢; omega
      have := hp j hj1 hj
      rw [(eq_esymm_uniformizerValues_iff hi hj ϖ A (cp j)).1 (by rw [vA]; exact hα' j hj), lp_eq, ← Nat.cast_pow, ← idx_lp hj hin hχ.1,
        J1 hχ le_rfl F1 F3 hE hM] at this
      rw [lp_eq, show hkQ σ i χ (dg ϖ (pz j)) = ⇑(LeviHeckeOnJacquet σ i χ hχ.1 (pz j)) from funext (heckeOnJacquet_eq_leviHeckeOnJacquet hχ.1 _)]
      exact this
    · intro j hj1 hj
      rw [← (cm_iff hi hj ϖ B (cm j)).1 (by rw [vB]; exact hβ' j hj)]
      exact (J3 hχ le_rfl F1 F2 F3 hE (by omega) hz hG (cm j)).1 (hm j hj1 hj)
  have hne : JacquetGenEigenspace σ ϖ χ i A B ≠ ⊥ := by
    intro h
    rw [h, Submodule.mem_bot] at hy
    exact hv0 (F1 hE (InvertibleEigenSubmodule σ i 1 ϖ χ hχ.1).zero_mem (by simpa using hy))
  rw [supp_roots hΦ (supp_of hL hg hin le_rfl hχ hP hne), vA, vB]

theorem mz0 {i : ℕ} (m : ℕ) : IsBlockPositivePredicate i (pz (n := n) m) := fun a b ha hb h => by
  simp only [pz] at h ⊢; omega

theorem ev_data {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) {ι : Ql p ≃+* ℂ} {b : ℕ}
    {σ : LocalCorrespondence.Irr x (2 * b + 1)} (hg : σ.Generic) {ϖ : x.Kˣ} {χ : x.K →*₀ ℂ} (hχ : IsChi 1 ϖ χ)
    {Φ : x.W} (hΦ : (a x Φ : x.K) = ϖ) {v : σ.V} (hv : v ∈ ArtinGalois.Fam.SelectedEigenvectors ι b σ ϖ χ) (hv0 : v ≠ 0)
    {cp cm : ℕ → ℂ} (he : ArtinGalois.Fam.EvAt b σ ϖ χ v cp cm) :
    ∃ (α β : Multiset ℂ), (∀ z ∈ α, ‖ι.symm z - 1‖ < 1) ∧ (∀ z ∈ β, ‖ι.symm z + 1‖ < 1) ∧
      ((r x (2 * b + 1) σ).ρ Φ).charpoly.roots = α + β ∧
      (∀ j ≤ b + 1, (((x.q : ℝ) ^ eP b j : ℝ) : ℂ) * cp j = α.esymm j) ∧
      ∀ j ≤ b, (((x.q : ℝ) ^ eM j : ℝ) : ℂ) * (cp (b + 1) * cm j) = cp (b + 1) * β.esymm j := by
  obtain ⟨hE, cp₀, cm₀, ⟨α, hα, hα'⟩, ⟨β, hβ, hβ'⟩, hp, ⟨cz, hz, hG, hm⟩, h0, h0'⟩ := hv
  obtain ⟨e0, e0', hp', hG', hm'⟩ := he
  have hα0 : ∀ k, ‖ι.symm (α k) - 1‖ < 1 := fun k => by simpa using hα k
  have hβ0 : ∀ k, ‖ι.symm (β k) + 1‖ < 1 := fun k => by simpa using hβ k
  have hb : b = 2 * b + 1 - (b + 1) := by omega
  have hr : ((r x (2 * b + 1) σ).ρ Φ).charpoly.roots = Finset.univ.val.map α + Finset.univ.val.map β := by
    have key : ∀ (m : ℕ), m = 2 * b + 1 - (b + 1) → ∀ β : Fin m → ℂ, (∀ k, ‖ι.symm (β k) + 1‖ < 1) →
        (∀ j ≤ m, (-1 : ℂ) ^ j * (((x.q : ℝ) ^ eM j : ℝ) : ℂ) * cm₀ j =
          (-1 : ℂ) ^ j * (Finset.univ.val.map β).esymm j) →
        ((r x (2 * b + 1) σ).ρ Φ).charpoly.roots = Finset.univ.val.map α + Finset.univ.val.map β := by
      rintro m rfl β hb1 hb2
      exact roots_of hL hg (by omega) (by omega) hχ hΦ hE hv0 hz hG hα0 hb1
        (by rw [← hb]; exact hα') hb2 hp (fun j h1 h2 => hm j h1 (by omega))
    exact key b hb β hβ0 hβ'
  have hcp : ∀ j ≤ b + 1, cp j = cp₀ j := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hj1
    · rw [e0, h0]
    · have e : hkJ σ (b + 1) χ (ArtinGalois.CyclicBaseChangeInputs.lp j ϖ) = ⇑(LeviHeckeOnRepresentation σ (b + 1) χ hχ.1 (pz j)) :=
        funext fun v => by rw [lp_eq, heckeOperator_eq_leviHeckeOnRepresentation hχ.1 (mz0 j)]
      exact ArtinGaloisProofs.SelectedLineOperators.genEigenvalue_unique _ hv0 (e ▸ hp' j hj1 hj) (e ▸ hp j hj1 hj)
  have hcz : cp (b + 1) = cz := by
    rw [zOp_eq hχ.1] at hG hG'
    exact ArtinGaloisProofs.SelectedLineOperators.genEigenvalue_unique _ hv0 hG' hG
  have hcm : ∀ j ≤ b, cp (b + 1) * cm j = cp (b + 1) * cm₀ j := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hj1
    · rw [e0', h0']
    · have e : hkJ σ (b + 1) χ (ArtinGalois.CyclicBaseChangeInputs.lp (b + 1) ϖ * ArtinGalois.CyclicBaseChangeInputs.lm (b + 1) j ϖ) =
          ⇑(LeviHeckeOnRepresentation σ (b + 1) χ hχ.1 (pz (b + 1 + j))) :=
        funext fun v => by rw [lp_eq, lm_eq, ← dg_central_mul_dg_eq, heckeOperator_eq_leviHeckeOnRepresentation hχ.1 (mz0 _)]
      have := ArtinGaloisProofs.SelectedLineOperators.genEigenvalue_unique _ hv0 (e ▸ hm' j hj1 hj) (e ▸ hm j hj1 hj)
      rw [this, hcz]
  refine ⟨_, _, ?_, ?_, hr, fun j hj => ?_, fun j hj => ?_⟩
  · intro z hz'
    obtain ⟨k, -, rfl⟩ := Multiset.mem_map.1 hz'
    exact hα0 k
  · intro z hz'
    obtain ⟨k, -, rfl⟩ := Multiset.mem_map.1 hz'
    exact hβ0 k
  · rw [hcp j hj]; exact split_iff.1 (hα' j hj)
  · rw [hcm j hj, ← split_iff.1 (hβ' j hj)]
    show _ * _ = _ * ((((x.q : ℝ) ^ eM j : ℝ) : ℂ) * _)
    ring

theorem selectedVector_eigenvalues_eq {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (hp : p ≠ 2) {ι : Ql p ≃+* ℂ} {b : ℕ}
    {σ : LocalCorrespondence.Irr x (2 * b + 1)} (hg : σ.Generic) {ϖ : x.Kˣ} {Φ : x.W} (hΦ : (a x Φ : x.K) = ϖ)
    {χ χ' : x.K →*₀ ℂ} (hχ : IsChi 1 ϖ χ) (hχ' : IsChi 1 ϖ χ') {v v' : σ.V} {cp cm cp' cm' : ℕ → ℂ}
    (hv : v ∈ ArtinGalois.Fam.SelectedEigenvectors ι b σ ϖ χ) (hv' : v' ∈ ArtinGalois.Fam.SelectedEigenvectors ι b σ ϖ χ') (h0 : v ≠ 0) (h0' : v' ≠ 0)
    (he : ArtinGalois.Fam.EvAt b σ ϖ χ v cp cm) (he' : ArtinGalois.Fam.EvAt b σ ϖ χ' v' cp' cm') :
    (∀ j, j ≤ b + 1 → cp j = cp' j) ∧ ∀ j, j ≤ b → cp (b + 1) * cm j = cp' (b + 1) * cm' j := by
  obtain ⟨α, β, hα, hβ, hr, hP, hM⟩ := ev_data hL hg hχ hΦ hv h0 he
  obtain ⟨α', β', hα', hβ', hr', hP', hM'⟩ := ev_data hL hg hχ' hΦ hv' h0' he'
  have e : α + β = α' + β' := hr.symm.trans hr'
  obtain ⟨f1, f2⟩ := ArtinGaloisProofs.SelectedLineOperators.filter_near_one_add_near_neg_one hp hα hβ
  obtain ⟨g1, g2⟩ := ArtinGaloisProofs.SelectedLineOperators.filter_near_one_add_near_neg_one hp hα' hβ'
  have eA : α = α' := by rw [← f1, e, g1]
  have eB : β = β' := by rw [← f2, e, g2]
  have hq : ∀ t : ℝ, (((x.q : ℝ) ^ t : ℝ) : ℂ) ≠ 0 := fun t => by
    have : (0 : ℝ) < x.q := by exact_mod_cast lt_trans Nat.zero_lt_one (one_lt_q x)
    exact_mod_cast (Real.rpow_pos_of_pos this t).ne'
  have hcp : ∀ j, j ≤ b + 1 → cp j = cp' j := fun j hj =>
    mul_left_cancel₀ (hq _) ((hP j hj).trans (by rw [eA, hP' j hj]))
  refine ⟨hcp, fun j hj => mul_left_cancel₀ (hq (eM j)) ?_⟩
  rw [hM j hj, hM' j hj, eB, hcp (b + 1) le_rfl]

end ArtinGaloisProofs.SelectedVectorEigenspace

theorem ArtinGalois.Fam.selectedIndependentOfLLC_holds : ArtinGalois.Fam.SelectedIndependentOfLLC := by
  unfold ArtinGalois.Fam.SelectedIndependentOfLLC
  intro _ _
  unfold ArtinGalois.Fam.SelectedEigenvaluesIndependent
  intro p _ hp ι a ε r hL x b σ hg _ ϖ Φ hΦ χ χ' hχ hχ' v v' cp cm cp' cm' hv hv' h0 h0' he he'
  exact ArtinGaloisProofs.SelectedVectorEigenspace.selectedVector_eigenvalues_eq hL hp hg hΦ hχ hχ' hv hv' h0 h0' he he'
