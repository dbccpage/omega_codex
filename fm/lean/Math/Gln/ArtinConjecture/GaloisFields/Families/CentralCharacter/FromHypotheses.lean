import Gln.ArtinConjecture.GaloisFields.Families.CentralCharacter.ClassicalPoints
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix IsLocalRing
open scoped Classical Pointwise TensorProduct
noncomputable section
namespace ArtinGaloisProofs.F8_cen
open ArtinGalois.Fam ArtinGalois.Fam.F8_cen
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal DecompositionGroupAt Ine IsFrob Rep cyc)
open LocalCorrespondence (lf)

theorem ram_mem {B : Base} {D : Datum B} (g h : FamilyThroughAnchor.GaloisSubgroupOfK D)
    (hr : g.1⁻¹ * h.1 ∈ ArtinSoluble.ramKer (FamilyThroughAnchor.GaloisSubgroupOfK D) (FamilyThroughAnchor.SR D)) :
    (g⁻¹ * h).1 ∈ ArtinSoluble.ramKer (FamilyThroughAnchor.GaloisSubgroupOfK D) (FamilyThroughAnchor.SR D) := by
  rw [Subgroup.coe_mul, Subgroup.coe_inv]; exact hr

theorem main [CanP] (fr : Frob) (li : Lim) (ch : Cheb) (un : Units) (hUp : Up) (hO : CoefficientRingProperties) (hF : FamilyThroughAnchorTheorems) :
    CentralCharacterStatement := by
  unfold CentralCharacterStatement AllF
  intro B D c 𝔊 φ0 𝓕
  obtain ⟨H, C, rfl, h0, -⟩ := hUp.spec B D c 𝔊 𝓕.ok.1 𝓕.can
  obtain ⟨-, hfam⟩ := hF B D c H C 𝓕.can h0
  obtain ⟨-, -, -, -, -, hfin, -, hloc, -, hsep, -, -, -, -⟩ := hfam φ0 𝓕
  have := hfin
  have := hloc
  have fr𝓕 := fr B D c C.loci φ0 𝓕
  have li𝓕 := li B D c C.loci φ0 𝓕
  have un𝓕 := un B D c C.loci φ0 𝓕
  have S := sep 𝓕 (fun χ x Fs h => (fr𝓕 χ x Fs h).1) hsep
  choose w P f g' hoff hfr hg' hram using fun g => ch B D 𝓕.ok.1 𝓕.ok.2 g
  let Z : FamilyThroughAnchor.GaloisSubgroupOfK D → 𝓕.TT := fun g => (-1) ^ D.N * (𝓕.FamilyHeckePolynomial (w g)).coeff D.N
  have hval : ∀ χ x Fs (ρ : ℕ → Rep B.p 1), 𝓕.Appr χ x Fs → (∀ᶠ n in NatHyperfilter₂, IsCentralCharacterAvatar B (Fs n) (ρ n)) →
      ∀ l : FamilyThroughAnchor.GaloisSubgroupOfK D →* (Ql B.p)ˣ, (∀ g : FamilyThroughAnchor.GaloisSubgroupOfK D, g.1 ∈ ArtinSoluble.ramKer (FamilyThroughAnchor.GaloisSubgroupOfK D) (FamilyThroughAnchor.SR D) → l g = 1) →
      (∀ (s : ℕ → AbsGaloisRat) (g : FamilyThroughAnchor.GaloisSubgroupOfK D), (∀ n, s n ∈ Gal D.K) → g.1 = ArtinSoluble.ofSeq B.p s →
        Tendsto (fun n => (ρ n (s n)).val 0 0) NatHyperfilter₂ (𝓝 (l g : Ql B.p))) → ∀ g, x (Z g) = l g := by
    intro χ x Fs ρ hA hρ l hl2 hl3 g
    have t1 := (fr𝓕 χ x Fs hA).2 ρ hρ (w g) (P g) (f g) (hoff g) (hfr g)
    have t2 := hl3 (fun n => (f g n)⁻¹) (g' g) (fun n => inv_mem (hfr g n).2.1) (hg' g)
    have e1 : x (Z g) = l (g' g) := tendsto_nhds_unique t1 t2
    have e2 : l (g⁻¹ * g' g) = 1 := hl2 _ (ram_mem g (g' g) (hram g))
    rw [map_mul, map_inv, inv_mul_eq_one] at e2
    rw [e1, ← e2]
  have hpts : ∀ x, IsApproximatedClassicalPoint 𝓕 x → ∃ l : FamilyThroughAnchor.GaloisSubgroupOfK D →* (Ql B.p)ˣ,
      (∃ U : OpenSubgroup (FamilyThroughAnchor.GaloisSubgroupOfK D), ∀ g ∈ U, l g = 1) ∧ ∀ g, x (Z g) = l g := by
    rintro x ⟨χ, Fs, ρ, hA, hρ⟩
    obtain ⟨l, hU, hl2, hl3⟩ := li𝓕 χ x Fs ρ hA hρ
    exact ⟨l, hU, hval χ x Fs ρ hA hρ l hl2 hl3⟩
  have hmul : ∀ g h, Z (g * h) = Z g * Z h := fun g h => S _ _ fun x hx => by
    obtain ⟨l, -, hl⟩ := hpts x hx
    rw [hl (g * h), map_mul, map_mul (x : 𝓕.TT →+* Ql B.p), hl g, hl h, Units.val_mul]
  have hone : Z 1 = 1 := S _ _ fun x hx => by
    obtain ⟨l, -, hl⟩ := hpts x hx
    rw [hl 1, map_one, map_one, Units.val_one]
  let Zh : FamilyThroughAnchor.GaloisSubgroupOfK D →* 𝓕.TT := { toFun := Z, map_one' := hone, map_mul' := hmul }
  let ζ : FamilyThroughAnchor.GaloisSubgroupOfK D →* 𝓕.TTˣ := Zh.toHomUnits
  have hζ : ∀ g, (ζ g : 𝓕.TT) = Z g := fun g => rfl
  have descentField1 : 𝓕.IsCen ζ := by
    refine ⟨fun k => ?_, fun g hg => ?_, ?_⟩
    · exact cont_of_pts hO 𝓕 (fun t ht => S t 0 fun x hx => by rw [map_zero]; exact ht x hx) ζ
        (fun x hx => by
          obtain ⟨l, ⟨U, hU⟩, hl⟩ := hpts x hx
          exact ⟨U, fun g hg => by rw [hζ, hl, hU g hg, Units.val_one]⟩) k
    · apply Units.ext
      apply S
      rintro x ⟨χ, Fs, ρ, hA, hρ⟩
      obtain ⟨l, -, hl2, hl3⟩ := li𝓕 χ x Fs ρ hA hρ
      rw [hζ, hval χ x Fs ρ hA hρ l hl2 hl3, hl2 g hg, Units.val_one, Units.val_one, map_one]
    · intro χ x Fs ρ hA hρ s g hs hg
      obtain ⟨l, -, hl2, hl3⟩ := li𝓕 χ x Fs ρ hA hρ
      rw [hζ, hval χ x Fs ρ hA hρ l hl2 hl3]
      exact hl3 s g hs hg
  refine ⟨⟨ζ, descentField1, fun ζ' h' => ?_⟩, fun ζ₁ h₁ => ⟨?_, ?_⟩⟩
  · ext g
    apply S
    rintro x ⟨χ, Fs, ρ, hA, hρ⟩
    obtain ⟨l, -, hl2, hl3⟩ := li𝓕 χ x Fs ρ hA hρ
    rw [hζ, hval χ x Fs ρ hA hρ l hl2 hl3]
    have e2 : ζ' (g⁻¹ * g' g) = 1 := h'.2.1 _ (ram_mem g (g' g) (hram g))
    rw [map_mul, map_inv, inv_mul_eq_one] at e2
    have t1 := h'.2.2 χ x Fs ρ hA hρ (fun n => (f g n)⁻¹) (g' g) (fun n => inv_mem (hfr g n).2.1) (hg' g)
    have t2 := hl3 (fun n => (f g n)⁻¹) (g' g) (fun n => inv_mem (hfr g n).2.1) (hg' g)
    rw [e2, tendsto_nhds_unique t1 t2]
    have e4 : l (g⁻¹ * g' g) = 1 := hl2 _ (ram_mem g (g' g) (hram g))
    rw [map_mul, map_inv, inv_mul_eq_one] at e4
    rw [← e4]
  · intro w' P' f' g hoff' hfr' hg
    apply S
    rintro x ⟨χ, Fs, ρ, hA, hρ⟩
    have t1 := h₁.2.2 χ x Fs ρ hA hρ (fun n => (f' n)⁻¹) g (fun n => inv_mem (hfr' n).2.1) hg
    have t2 := (fr𝓕 χ x Fs hA).2 ρ hρ w' P' f' hoff' hfr'
    exact tendsto_nhds_unique t1 t2
  · intro hunr ar ε r hL w' i u s g hp hOv hdeg hImg hg
    have hg' : g.1 = ArtinSoluble.ofSeq B.p (fun _ => s) := hg
    refine ⟨fun hnP => ?_, fun v e y hOver hnm => ?_⟩
    · apply Units.ext
      apply S
      rintro x ⟨χ, Fs, ρ, hA, hρ⟩
      obtain ⟨hs, h1, -⟩ := un𝓕 hunr χ x Fs ρ hA hρ ar ε r hL w' i u s hp hOv hdeg hImg
      have t1 := h₁.2.2 χ x Fs ρ hA hρ (fun _ => s) g (fun _ => hs) hg'
      rw [tendsto_nhds_unique t1 (h1 hnP), Units.val_one, map_one]
    · apply S
      rintro x ⟨χ, Fs, ρ, hA, hρ⟩
      obtain ⟨hs, -, h2⟩ := un𝓕 hunr χ x Fs ρ hA hρ ar ε r hL w' i u s hp hOv hdeg hImg
      have t1 := h₁.2.2 χ x Fs ρ hA hρ (fun _ => s) g (fun _ => hs) hg'
      exact tendsto_nhds_unique t1 (h2 v e y hOver hnm)

end ArtinGaloisProofs.F8_cen
