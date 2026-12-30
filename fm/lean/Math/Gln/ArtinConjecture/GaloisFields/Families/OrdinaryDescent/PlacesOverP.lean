import Gln.ArtinConjecture.GaloisFields.Families.OrdinaryDescent.SplitPlaces
import Gln.ArtinConjecture.GaloisFields.Families.SplitWeightSpace.PlaceTorsor
import Gln.ArtinConjecture.GaloisFields.Families.FormBaseChange.Ordinarity
import Gln.ArtinConjecture.GaloisFields.Families.SplitWeightSpace.GlobalUnitsDense
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.SplitPlaceOrdinarity
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb AbsGaloisRat Gal DecompositionGroupAt)
open LocalCorrespondence (lf)

section
variable [CanP] {B : Base} {D D' : Datum B} {A : F0 D} {A' : F0 D'} {f : ℕ}

theorem over_of_lies_of_lies {X Z : Fld} {w : RamanujanSelberg.Pl Z} {v : RamanujanSelberg.Pl X} {P : Ideal Zb} (hP : Lies P w) (hv : Lies P v) : PlaceLiesAbove w v :=
  ⟨P, hP.1, hP.2, hv.2⟩

theorem p_in {v : RamanujanSelberg.Pl D.F} (hv : v ∈ D.P) {P : Ideal Zb} (hP : P.IsMaximal)
    (hPv : P.under (𝓞 D.F) = v.asIdeal) : ArtinGalois.Data.Over B.p P := by
  refine ⟨hP, ?_⟩
  have h1 : (B.p : 𝓞 D.F) ∈ P.under (𝓞 D.F) := hPv ▸ ArtinGaloisProofs.F8R_S.p_mem D hv
  have h2 := Ideal.mem_comap.1 h1
  rwa [map_natCast] at h2

theorem decomposition_inf_gal_le_of_split (Y : Cyc A A' f) (hspl : Y.Spl) {v : RamanujanSelberg.Pl D.F} (hv : v ∈ D.P) :
    ∀ P : Ideal Zb, P.IsMaximal → P.under (𝓞 D.F) = v.asIdeal → DecompositionGroupAt P ⊓ Gal D.F ≤ Gal D'.F :=
  fun P hP hPv => hspl P (p_in hv hP hPv)

theorem gal_K' (Y : Cyc A A' f) : Gal D'.K = Gal D.K ⊓ Gal D'.F := by
  rw [Y.hK, DworkFamily.St.Gal, IntermediateField.fixingSubgroup_sup]
  rfl

theorem decomposition_inf_gal_le_of_over_split (Y : Cyc A A' f) (hspl : Y.Spl) {v : RamanujanSelberg.Pl D.F} (hv : v ∈ D.P) {w : RamanujanSelberg.Pl D.K} (hw : PlaceLiesAbove w v) :
    ∀ P : Ideal Zb, P.IsMaximal → P.under (𝓞 D.K) = w.asIdeal → DecompositionGroupAt P ⊓ Gal D.K ≤ Gal D'.K := by
  intro P hP hPw g hg
  have hPv : P.under (𝓞 D.F) = v.asIdeal := ArtinGaloisProofs.F13_zero.under_eq_of_over D.hFK hw P hP hPw
  have h1 : g ∈ Gal D'.F := decomposition_inf_gal_le_of_split Y hspl hv P hP hPv ⟨hg.1, ArtinGaloisProofs.SplitPlaceTorsor.gal_le D.hFK hg.2⟩
  rw [gal_K' Y]
  exact ⟨hg.2, h1⟩

theorem f_ne (Y : Cyc A A' f) : NeZero f := by
  obtain ⟨-, -, hd, -⟩ := Y.cF
  refine ⟨fun h0 => ?_⟩
  rw [h0, zero_mul] at hd
  exact (Module.finrank_pos (R := ℚ) (M := D'.F)).ne' hd

theorem conj_mem (Y : Cyc A A' f) {g σ : AbsGaloisRat} (hg : g ∈ Gal D.F) (hσ : σ ∈ Gal D'.F) : g * σ * g⁻¹ ∈ Gal D'.F := by
  obtain ⟨-, -, -, hn, -⟩ := Y.cF
  refine CharactersWithLocalConditions.mem_Gal.2 fun x hx => ?_
  have h1 : g⁻¹ x ∈ D'.F := hn _ (inv_mem hg) x hx
  show g (σ (g⁻¹ x)) = x
  rw [CharactersWithLocalConditions.mem_Gal.1 hσ _ h1]
  show (g * g⁻¹) x = x
  rw [mul_inv_cancel]
  rfl

theorem mv_lies (Y : Cyc A A' f) {g : AbsGaloisRat} (hg : g ∈ Gal D.F) {P Q : Ideal Zb} (hP : P.IsMaximal) (hQ : Q.IsMaximal)
    (hPQ : P.under (𝓞 D'.F) = Q.under (𝓞 D'.F)) : (g • P).under (𝓞 D'.F) = (g • Q).under (𝓞 D'.F) := by
  obtain ⟨σ, hσ, rfl⟩ := CharactersWithLocalConditions.trans_primes D'.F P Q hPQ
  have e : g • σ • P = (g * σ * g⁻¹) • g • P := by
    rw [← mul_smul, ← mul_smul, inv_mul_cancel_right]
  rw [e, ArtinGaloisProofs.SplitPlaceTorsor.under_fix (conj_mem Y hg hσ)]

theorem exists_top (Y : Cyc A A' f) (hspl : Y.Spl) {v : RamanujanSelberg.Pl D.F} (hv : v ∈ D.P) {v' : RamanujanSelberg.Pl D'.F}
    (hv' : PlaceLiesAbove v' v) {w : RamanujanSelberg.Pl D.K} (hw : PlaceLiesAbove w v) : ∃ w' : RamanujanSelberg.Pl D'.K, PlaceLiesAbove w' w ∧ PlaceLiesAbove w' v' := by
  haveI := f_ne Y
  obtain ⟨P, hP⟩ := ArtinGaloisProofs.F8T_form.ex_lies w
  have hPv : P.under (𝓞 D.F) = v.asIdeal := ArtinGaloisProofs.F13_zero.under_eq_of_over D.hFK hw P hP.1 hP.2
  obtain ⟨v0, hv0⟩ := ArtinGaloisProofs.F13_zero.exists_place_under_of_le Y.L.hF v P hP.1 hPv
  have hov0 : PlaceLiesAbove v0 v := ⟨P, hP.1, hv0, hPv⟩
  obtain ⟨t, ht0, -, hiff, hmv⟩ := ArtinGalois.Fam.WeightGaloisAction.pTorsor_holds B D D' A A' f Y v
    (fun P' hP' => decomposition_inf_gal_le_of_split Y hspl hv P' hP'.1 hP'.2) v0 hov0
  have hγF : Y.γ ∈ Gal D.F := ArtinGaloisProofs.SplitPlaceTorsor.gal_le D.hFK Y.hγ.1
  have chain : ∀ k : ℕ, (Y.γ ^ k • P).IsMaximal ∧ (Y.γ ^ k • P).under (𝓞 D'.F) = (t (k : ZMod f)).asIdeal := by
    intro k
    induction k with
    | zero => simpa [ht0] using ⟨hP.1, hv0⟩
    | succ k ih =>
      obtain ⟨Q, hQ1, hQ2⟩ := hmv (k : ZMod f)
      have hm : (Y.γ ^ (k + 1) • P).IsMaximal := ArtinGaloisProofs.rk_cyc.smul_max _ P hP.1
      refine ⟨hm, ?_⟩
      rw [pow_succ', mul_smul, mv_lies Y hγF ih.1 hQ1.1 (ih.2.trans hQ1.2.symm), hQ2.2]
      push_cast
      rfl
  obtain ⟨g, rfl⟩ := (hiff v').1 hv'
  obtain ⟨hQm, hQt⟩ := chain g.val
  rw [ZMod.natCast_zmod_val] at hQt
  have hQK : (Y.γ ^ g.val • P).under (𝓞 D.K) = w.asIdeal := by
    rw [ArtinGaloisProofs.SplitPlaceTorsor.under_fix (pow_mem Y.hγ.1 _)]
    exact hP.2
  obtain ⟨w', hw'⟩ := ArtinGaloisProofs.F13_zero.exists_place_under_of_le Y.cK.1 w _ hQm hQK
  exact ⟨w', ⟨_, hQm, hw', hQK⟩, ⟨_, hQm, hw', hQt⟩⟩

end
end ArtinGaloisProofs.SplitPlaceOrdinarity
