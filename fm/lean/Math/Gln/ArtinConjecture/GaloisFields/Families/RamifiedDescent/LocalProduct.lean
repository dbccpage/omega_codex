import Gln.ArtinConjecture.GaloisFields.Families.RamifiedDescent.CharacterMatching
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.OperationsExistence.TensorDualSum
import Gln.ArtinConjecture.GaloisFields.Families.TwistedEulerProduct.Statement
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 400000
set_option linter.all false
open NumberField IsDedekindDomain Polynomial
open scoped Classical
noncomputable section
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb AbsGaloisRat Gal Ine)
open LocalCorrespondence (lf WD)
open LocalCorrespondence.LF (deg)
open ArtinGaloisProofs.F8T_tower
open ArtinGaloisProofs.TotallyRamifiedTowerDescent (img img_spec weilToGaloisHom gal_iff)

open ArtinGaloisProofs.LocalEulerProductInertia in
theorem ArtinGalois.Fam.TwistedEulerPolynomials₂.qLoc_holds : ArtinGalois.Fam.TwistedEulerPolynomials₂.LocalEulerProductAtRamifiedPlace := by
  unfold ArtinGalois.Fam.TwistedEulerPolynomials₂.LocalEulerProductAtRamifiedPlace
  intro B K K' _ _ _ f hc hI hT w w' hpw hov hin n hn φ φ' hb a' ha' P hP
  obtain rfl : w = pu hc.1 w' := eq_placeUnder_of_liesOver hc.1 hov
  have hf : 0 < f := by
    obtain ⟨-, -, hdeg, -⟩ := hc
    rcases Nat.eq_zero_or_pos f with h0 | h0
    · rw [h0, zero_mul] at hdeg
      exact absurd hdeg (Module.finrank_pos : 0 < Module.finrank ℚ K').ne'
    · exact h0
  obtain ⟨hφ, hφ'⟩ := cu_and_cu_of_baseChange hb
  have hs := hI.smo
  have h1 : ∀ g : Gal K, g.1 ∈ Gal K' → (1 : Gal K →* ℂˣ) g = 1 := fun _ _ => rfl
  have hTor : Toral (pu hc.1 w') φ := fun ar ε r hL V hV => (hP ⟨1, h1⟩ ar ε r hL V hV).imp fun U h => h.1
  have hreach : Reach K K' := Relation.ReflTransGen.single ⟨f, hc⟩
  obtain ⟨-, -, h3, -⟩ := hT B K K' n hn hreach φ φ' hb
  have hT3 : T3 hc.1 φ φ' := t3_of hs hn hc.1 hφ' (h3 hc.1)
  obtain ⟨ar, ε, r, hL⟩ := hI.llc.2.2.1
  obtain ⟨⟨V, hV⟩, -, -⟩ := (hs K n φ hn hφ).1 ar ε r hL (pu hc.1 w')
  obtain ⟨U0, hU0, hθ⟩ := ArtinGaloisProofs.TotallyRamifiedTowerDescent.struct hI hn hf hc hin hφ' ⟨a', ha'⟩ le_rfl hc.1 ⟨hTor, hT3⟩ hL V hV
  choose θ hθ1 hθ2 using hθ
  obtain ⟨e, he⟩ := exists_over_ext hc.1 w'
  obtain ⟨j, hj⟩ := ArtinGaloisProofs.e_loc3.over_ex w'
  have hi0 := ArtinGaloisProofs.TotallyRamifiedTowerDescent.pull_over hc.1 e he hj
  obtain ⟨Φ0, hΦ0⟩ := (hI.llc.2.1.1 (lf (pu hc.1 w'))).2.2
  obtain ⟨u1, hu1, hu1s⟩ := sur hc hin hi0 (img hi0 Φ0).1 (img hi0 Φ0).2
  obtain ⟨Φ, hΦdeg, hgΦ⟩ : ∃ Φ, deg Φ = -1 ∧ (img hi0 Φ).1 ∈ Gal K' := by
    refine ⟨u1⁻¹ * Φ0, ?_, ?_⟩
    · have ha := hu1
      have hb' := hΦ0
      simp only [LocalCorrespondence.LF.deg, Subgroup.coe_mul, Subgroup.coe_inv, Prod.snd_mul, Prod.snd_inv, toAdd_mul,
        toAdd_inv] at ha hb' ⊢
      omega
    · show (weilToGaloisHom hi0 (u1⁻¹ * Φ0)).1 ∈ Gal K'
      rw [map_mul, map_inv]
      exact hu1s
  obtain ⟨Φ', hΦ'⟩ := fix_top e hj (img_spec hi0 Φ) hgΦ
  have hΦ'deg : deg Φ' = -1 := by
    obtain ⟨k, -, hk⟩ := ArtinGaloisProofs.LocalParameterResInd.im_ex e
    obtain ⟨w2, hw2, hdeg⟩ := hk Φ'
    have hw : w2 = Φ := (hI.llc.2.1.2.1 _ _ e Φ').unique hw2 hΦ'
    rw [hw, hΦdeg] at hdeg
    rcases Int.eq_one_or_neg_one_of_mul_eq_neg_one (show deg Φ' * (k : ℤ) = -1 by rw [mul_comm]; exact hdeg.symm)
      with h | h
    · rw [h, mul_one] at hdeg
      omega
    · exact h
  obtain ⟨⟨V2, hV2⟩, -, hsat⟩ := (hs K' n φ' hn hφ').1 ar ε r hL w'
  have hres : LocalCorrespondence.WD.IsRes e V V2 := (hT3 _ w' rfl hTor).2 ar ε r hL e he V V2 hV hV2
  have ha'r : a' = Finset.univ.val.map fun k => (U0 k).ρ Φ 0 0 := by
    rw [← ((hsat V2 a' hV2).1 ha').2 Φ' hΦ'deg, charpoly_res hres hΦ', roots_sum hU0]
  obtain ⟨ηk, hA⟩ := matchη hi0 (fun k u => (U0 k).ρ u 0 0) θ hθ1 (fun k u s hu hs => hθ2 k _ u s hi0 hu hs)
    (fun s hs => sur hc hin hi0 s hs)
  have hPη : ∀ η, P η = ∏ k ∈ Finset.univ.filter (fun k => ηk k = η), (1 - C (B.iC.symm ((U0 k).ρ Φ 0 0)) * X) :=
    fun η => eul_eq η (hP η) hL hV hU0 hi0 hΦdeg (g := img hi0 Φ) (img_spec hi0 Φ) hgΦ ηk (fun k => hA η k)
  rw [fin_prod P ηk (fun k => 1 - C (B.iC.symm ((U0 k).ρ Φ 0 0)) * X) hPη, ArtinGalois.Fam.hp, ha'r, Multiset.map_map]
  rfl
