import Gln.ArtinConjecture.GaloisFields.PadicGroups.SupercuspidalFiniteness.CentralCharacterLevel
set_option autoImplicit false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SupercuspidalFinitenessMain

variable {x : LocalCorrespondence.LF}

def Good (e n : ℕ) (σ : LocalCorrespondence.Irr x n) : Prop := σ.SC ∧ (∃ ω, σ.IsCentralCharacter ω) ∧ WeilDeligneDictionary.fixed σ e ≠ ⊥

theorem normalise {ϖ : x.Kˣ} (hϖ : RamanujanSelberg.Unif x.v ϖ) {n : ℕ} (hn : 0 < n) (ω : x.Kˣ →* ℂˣ) :
    ∃ χ : x.Kˣ →* ℂˣ, ArtinGalois.AutomorphicHeckeAnalysis.IsUnramifiedCharacter₂ χ ∧ (ω * χ ^ n) ϖ = 1 := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (((ω ϖ)⁻¹ : ℂˣ) : ℂ) hn
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega)] at hz
    exact (Units.ne_zero _) hz.symm
  have hr : (Units.mk0 z hz0) ^ n = (ω ϖ)⁻¹ := Units.ext (by simpa using hz)
  refine ⟨ArtinGaloisProofs.FamilyCount.unrChar (Units.mk0 z hz0)⁻¹, ArtinGaloisProofs.FamilyCount.unrChar_unr _, ?_⟩
  show ω ϖ * (ArtinGaloisProofs.FamilyCount.unrChar (x := x) (Units.mk0 z hz0)⁻¹ ϖ) ^ n = 1
  rw [ArtinGaloisProofs.FamilyCount.unrChar_unif _ hϖ, inv_inv, hr, mul_inv_cancel]

theorem restr_eq {ω ω' : x.Kˣ →* ℂˣ}
    (h : (fun k : RamanujanSelberg.KO x.v 1 => ω (Matrix.GeneralLinearGroup.det (k : x.G 1))) =
      fun k : RamanujanSelberg.KO x.v 1 => ω' (Matrix.GeneralLinearGroup.det (k : x.G 1)))
    (z : x.Kˣ) (hz : Valued.v (z : x.K) = 1) : ω z = ω' z := by
  have h1 := congrFun h ⟨RamanujanSelberg.blockScalarDiagonal 1 z, ArtinGaloisProofs.RankOneCharacterFiniteness.scalar_mem_maximalCompact_of_norm_eq_one z (ArtinGaloisProofs.f43.norm_one_iff.2 hz)⟩
  simpa [ArtinGaloisProofs.FamilyCount.det_scalar_matrix] using h1

theorem bound (hfin : ArtinGalois.BaseChangeLemmaOfInputs.SupercuspidalFinitenessUniform) (x : LocalCorrespondence.LF) (n e : ℕ) (hn : 0 < n) :
    ∃ B : ℕ, ∀ (m : ℕ) (σ : Fin m → LocalCorrespondence.Irr x n), (∀ i, Good e n (σ i)) →
      (∀ i j, ArtinGalois.AutomorphicHeckeAnalysis.UnrTw (σ i) (σ j) → i = j) → m ≤ B := by
  obtain ⟨M0, hM0⟩ := hfin x n e
  obtain ⟨ϖ, hϖ⟩ := ArtinGaloisProofs.e_tw.exists_unif x.v
  let ι := {ω : x.Kˣ →* ℂˣ // ∀ z : x.Kˣ, ‖(z : x.K)‖ = 1 → ‖(z : x.K) - 1‖ < (x.q : ℝ) ^ (-(e : ℤ)) → ω z = 1}
  have hF := ArtinGaloisProofs.RankOneCharacterFiniteness.finite_restr x e (fun i : ι => i.1) (fun i => i.2)
  obtain ⟨k, g, hg⟩ := ArtinGaloisProofs.RankOneCharacterFiniteness.pick _ hF
  refine ⟨M0 * k, fun m σ hσ hsep => ?_⟩
  have hcc : ∀ i, ∃ ω : ι, (σ i).IsCentralCharacter ω.1 := fun i => by
    obtain ⟨-, ⟨ω, hω⟩, hf⟩ := hσ i
    exact ⟨⟨ω, fun z h1 h2 => cc_small hω hf z h1 h2⟩, hω⟩
  choose ω hω using hcc
  choose cls hcls using fun i => hg (ω i)
  choose χ hχu hχ1 using fun i => normalise hϖ hn (ω i).1
  choose χg hχgu hχg1 using fun j => normalise hϖ hn (g j).1
  have hnorm : ∀ i, (ω i).1 * χ i ^ n = (g (cls i)).1 * χg (cls i) ^ n := fun i => by
    refine char_eq hϖ (by rw [hχ1, hχg1]) fun z hz => ?_
    have e1 := restr_eq (hcls i) z hz
    simp only [MonoidHom.mul_apply, MonoidHom.pow_apply, hχu i z hz, hχgu _ z hz, e1]
  have exists_place_above₆ : ∀ j ∈ Finset.univ.image cls, (Finset.univ.filter (fun i => cls i = j)).card ≤ M0 := by
    intro j _
    set T := Finset.univ.filter (fun i => cls i = j) with hT
    let q := T.equivFin
    let τ : Fin T.card → LocalCorrespondence.Irr x n := fun a => ArtinGaloisProofs.FamilyCount.twist (σ (q.symm a)) (χ (q.symm a)) (hχu _)
    refine hM0 ((g j).1 * χg j ^ n) T.card τ (fun a => ⟨?_, ?_, ?_⟩) (fun a b hab => ?_)
    · exact ArtinGaloisProofs.SplitPlacesMass.sc_twist _ _ _ (hσ _).1
    · have hj : cls (q.symm a) = j := (Finset.mem_filter.1 (q.symm a).2).2
      have := ArtinGaloisProofs.FamilyCount.twist_cc _ _ (hχu (q.symm a)) (hω (q.symm a))
      rwa [hnorm, hj] at this
    · rw [ArtinGaloisProofs.SplitPlacesMass.fixed_twist]; exact (hσ _).2.2
    · have h := hsep _ _ (ArtinGaloisProofs.FamilyCount.unrTw_trans ⟨χ _, hχu _, ArtinGaloisProofs.FamilyCount.twist_isTw _ _ _⟩
        (ArtinGaloisProofs.FamilyCount.unrTw_trans (ArtinGaloisProofs.FamilyCount.unrTw_of_iso hab)
          (ArtinGaloisProofs.FamilyCount.unrTw_symm ⟨χ _, hχu _, ArtinGaloisProofs.FamilyCount.twist_isTw _ _ _⟩)))
      exact q.symm.injective (Subtype.ext h)
  have h1 := Finset.card_le_mul_card_image Finset.univ M0 exists_place_above₆
  have h2 : (Finset.univ.image cls).card ≤ k := (Finset.card_le_univ _).trans (by simp)
  simp only [Finset.card_univ, Fintype.card_fin] at h1
  exact h1.trans (Nat.mul_le_mul_left _ h2)

end ArtinGaloisProofs.SupercuspidalFinitenessMain
