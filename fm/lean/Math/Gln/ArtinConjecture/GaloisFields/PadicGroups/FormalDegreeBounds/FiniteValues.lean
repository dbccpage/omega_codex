import Gln.ArtinConjecture.GaloisFields.PadicGroups.FormalDegreeBounds.CentralCharacterLevel
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SplitPlacesMass
open ArtinGalois.EllipticWhittakerLocal

section sf
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QS G) (m e₀ : ℕ)

def Adm (σ₁ σ₂ : LocalCorrespondence.Irr Q.x (m + 1)) : Prop := σ₁.SC ∧ (∃ ω : Q.x.Kˣ →* ℂˣ, σ₁.IsCentralCharacter ω ∧ ∀ a, ‖(ω a : ℂ)‖ = 1) ∧
  WeilDeligneDictionary.fixed σ₁ e₀ ≠ ⊥ ∧ σ₁.IsDual σ₂

def BvN (σ₁ σ₂ : LocalCorrespondence.Irr Q.x (m + 1)) (b : ℝ) : Prop := ∃ W₁ ∈ σ₁.Wh Q.D.ψ, ∃ W₂ ∈ σ₂.Wh Q.D.ψ⁻¹, W₁ 1 = 1 ∧ W₂ 1 = 1 ∧
  Q.Bv (Q.SplitTestFunctionOfWhittaker W₁ W₂) σ₁ σ₂ b

def Vals : Set ℝ := {b | ∃ σ₁ σ₂ : LocalCorrespondence.Irr Q.x (m + 1), Adm Q m e₀ σ₁ σ₂ ∧ BvN Q m σ₁ σ₂ b}

def Oms : Set (Q.x.Kˣ →* ℂˣ) := {ω | ω Q.D.ϖ = 1 ∧
  ∀ z : Q.x.Kˣ, Valued.v ((z : Q.x.K) - 1) ≤ Valued.v ((Q.D.ϖ : Q.x.K) ^ (e₀ + 1)) → ω z = 1}

def IsAttainedDegreeValue (b : ℝ) : Prop := ∃ (ω : Q.x.Kˣ →* ℂˣ) (σ₁ σ₂ : LocalCorrespondence.Irr Q.x (m + 1)), ω ∈ Oms Q e₀ ∧ σ₁.IsCentralCharacter ω ∧
  Adm Q m e₀ σ₁ σ₂ ∧ BvN Q m σ₁ σ₂ b

theorem isAttainedDegreeValue_of_mem {b : ℝ} (hb : b ∈ Vals Q m e₀) : IsAttainedDegreeValue Q m e₀ b := by
  obtain ⟨σ₁, σ₂, ⟨hSC, ⟨ω, hω, hωu⟩, hfx, hdu⟩, W₁, hW₁, W₂, hW₂, h1, h2, hB⟩ := hb
  obtain ⟨c₀, hc₀, hc₀n⟩ := exists_root (ω Q.D.ϖ) (hωu _) (m + 1) (Nat.succ_pos m)
  set χ := ArtinGaloisProofs.FamilyCount.unrChar (x := Q.x) c₀
  have hχ : ArtinGalois.AutomorphicHeckeAnalysis.IsUnramifiedCharacter₂ χ := ArtinGaloisProofs.FamilyCount.unrChar_unr c₀
  have hχu : ∀ z, ‖(χ z : ℂ)‖ = 1 := unrChar_norm c₀ hc₀n
  have hχ' := unr_inv hχ
  have hω' := ArtinGaloisProofs.FamilyCount.twist_cc σ₁ χ hχ hω
  have hfx' : WeilDeligneDictionary.fixed (ArtinGaloisProofs.FamilyCount.twist σ₁ χ hχ) e₀ ≠ ⊥ := by rw [fixed_twist]; exact hfx
  refine ⟨ω * χ ^ (m + 1), ArtinGaloisProofs.FamilyCount.twist σ₁ χ hχ, ArtinGaloisProofs.FamilyCount.twist σ₂ χ⁻¹ hχ', ⟨?_, ?_⟩, hω',
    ⟨sc_twist σ₁ χ hχ hSC, ⟨_, hω', fun a => ?_⟩, hfx', dual_twist χ hχ hχ' hdu⟩,
    twF χ W₁, twist_mem_whittaker (ArtinGaloisProofs.FamilyCount.twist_isTw σ₁ χ hχ) hW₁, twF χ⁻¹ W₂,
    twist_mem_whittaker (ArtinGaloisProofs.FamilyCount.twist_isTw σ₂ χ⁻¹ hχ') hW₂, by rw [twist_apply_one]; exact h1, by rw [twist_apply_one]; exact h2,
    inverseFormalDegree_unitaryTwist Q hχu (ArtinGaloisProofs.FamilyCount.twist_isTw σ₁ χ hχ) (ArtinGaloisProofs.FamilyCount.twist_isTw σ₂ χ⁻¹ hχ') W₁ W₂ b hB⟩
  · rw [MonoidHom.mul_apply, MonoidHom.pow_apply, ArtinGaloisProofs.FamilyCount.unrChar_unif c₀ Q.D.unif, inv_pow, hc₀,
      mul_inv_cancel]
  · exact fun z hz => cc_near_one Q.D _ e₀ hfx' hω' z hz
  · rw [MonoidHom.mul_apply, Units.val_mul, norm_mul, MonoidHom.pow_apply, Units.val_pow_eq_pow_val, norm_pow, hωu,
      hχu, one_pow, one_mul]

theorem dual_of_iso {n : ℕ} {σ₁ τ₁ σ₂ : LocalCorrespondence.Irr Q.x n} (hi : σ₁.Iso τ₁) (hd : σ₁.IsDual σ₂) : τ₁.IsDual σ₂ := by
  obtain ⟨e, he⟩ := hi
  obtain ⟨B, hB0, hBi⟩ := hd
  refine ⟨B ∘ₗ e.symm.toLinearMap, fun h0 => hB0 ?_, fun g a b => ?_⟩
  · ext a b
    have := LinearMap.congr_fun (LinearMap.congr_fun h0 (e a)) b
    simpa using this
  · have e1 : e.symm (τ₁.π g a) = σ₁.π g (e.symm a) := by
      have := he g (e.symm a)
      simp only [MonoidHom.one_apply, Units.val_one, one_smul, LinearEquiv.apply_symm_apply] at this
      rw [this, LinearEquiv.symm_apply_apply]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, e1]
    exact hBi g _ b

theorem iso_isTw_inv {n : ℕ} {σ τ : LocalCorrespondence.Irr Q.x n} (h : σ.Iso τ) : σ.IsDetCharacterTwist (1 : Q.x.Kˣ →* ℂˣ)⁻¹ τ := by
  have e : (1 : Q.x.Kˣ →* ℂˣ)⁻¹ = 1 := by ext; simp
  rw [e]; exact h

theorem b_eq_of_iso (hSch : ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces.SchurS) (hD1 : IsCompactMeasureNormalized Q.D) (hD2 : IsCompactMeasureNormalized Q.Dy)
    {σ₁ σ₂ τ₁ τ₂ : LocalCorrespondence.Irr Q.x (m + 1)} {b b' : ℝ} (hA : Adm Q m e₀ σ₁ σ₂) (hA' : Adm Q m e₀ τ₁ τ₂)
    (hB : BvN Q m σ₁ σ₂ b) (hB' : BvN Q m τ₁ τ₂ b') (hi : σ₁.Iso τ₁) : b = b' := by
  obtain ⟨W₁, hW₁, W₂, hW₂, h1, h2, hb⟩ := hB
  obtain ⟨V₁, hV₁, V₂, hV₂, k1, k2, hb'⟩ := hB'
  have hd2 : τ₁.IsDual σ₂ := dual_of_iso Q hi hA.2.2.2
  have hi2 : σ₂.Iso τ₂ := dual_iso hd2 hA'.2.2.2
  have hu : ∀ z, ‖((1 : Q.x.Kˣ →* ℂˣ) z : ℂ)‖ = 1 := fun z => by simp
  have ht := inverseFormalDegree_unitaryTwist Q hu hi (iso_isTw_inv Q hi2) W₁ W₂ b hb
  exact schur_inverseFormalDegree_unique hSch G Q m hD1 hD2 τ₁ τ₂ hA'.1 hA'.2.2.2 hA'.2.1 _ V₁ (twist_mem_whittaker hi hW₁) hV₁ _ V₂
    (twist_mem_whittaker (iso_isTw_inv Q hi2) hW₂) hV₂ (by rw [twist_apply_one]; exact h1) (by rw [twist_apply_one]; exact h2) k1 k2 b b' ht hb'

theorem vals_finite (hSch : ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces.SchurS) (hSCF : ArtinGalois.BaseChangeLemmaOfInputs.SupercuspidalFinitenessUniform) (hD1 : IsCompactMeasureNormalized Q.D) (hD2 : IsCompactMeasureNormalized Q.Dy) :
    (Vals Q m e₀).Finite := by
  obtain ⟨M, hM⟩ := hSCF Q.x (m + 1) e₀
  have hΩ : (Oms Q e₀).Finite := chars_finite Q.D (e₀ + 1)
  by_contra hinf
  obtain ⟨S, hSsub, hScard⟩ := Set.Infinite.exists_subset_card_eq hinf (hΩ.toFinset.card * M + 1)
  have hw : ∀ s : S, IsAttainedDegreeValue Q m e₀ s.1 := fun s => isAttainedDegreeValue_of_mem Q m e₀ (hSsub s.2)
  choose ωf σf τf hΩf hccf hAf hBf using hw
  have exists_place_above₆ : ∀ ω₀ ∈ hΩ.toFinset, ((Finset.univ : Finset S).filter (fun s => ωf s = ω₀)).card ≤ M := by
    intro ω₀ _
    set fib := (Finset.univ : Finset S).filter (fun s => ωf s = ω₀)
    let en := fib.equivFin
    refine hM ω₀ fib.card (fun i => σf (en.symm i).1) (fun i => ?_) (fun i j hij => ?_)
    · have hmem := (en.symm i).2
      rw [Finset.mem_filter] at hmem
      have hA := hAf (en.symm i).1
      refine ⟨hA.1, ?_, hA.2.2.1⟩
      rw [← hmem.2]; exact hccf _
    · have := b_eq_of_iso Q m e₀ hSch hD1 hD2 (hAf _) (hAf _) (hBf _) (hBf _) hij
      exact en.symm.injective (Subtype.ext (Subtype.ext this))
  have hsum := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset S)) (f := ωf) (t := hΩ.toFinset)
    (fun s _ => (Set.Finite.mem_toFinset hΩ).2 (hΩf s))
  have hcardS : (Finset.univ : Finset S).card = S.card := by rw [Finset.card_univ, Fintype.card_coe]
  have hle : S.card ≤ hΩ.toFinset.card * M := by
    rw [← hcardS, hsum]
    calc _ ≤ ∑ _ω₀ ∈ hΩ.toFinset, M := Finset.sum_le_sum exists_place_above₆
      _ = _ := by rw [Finset.sum_const, smul_eq_mul]
  omega

theorem supercuspidalSchurConstantBound_holds : SupercuspidalSchurConstantBound := by
  intro hSch hSCF F k _ _ _ _ _ G Q m e₀ hD1 hD2
  have hfin := vals_finite Q m e₀ hSch hSCF hD1 hD2
  have hpos : ∀ b ∈ Vals Q m e₀, 0 < b := by
    rintro b ⟨σ₁, σ₂, hA, W₁, hW₁, W₂, hW₂, h1, h2, hb⟩
    exact inverseFormalDegree_pos hSch G Q m hD1 hD2 σ₁ σ₂ hA.1 hA.2.2.2 hA.2.1 W₁ hW₁ W₂ hW₂ h1 h2 b hb
  have hin : ∀ σ₁ σ₂ : LocalCorrespondence.Irr Q.x (m + 1), σ₁.SC → (∃ ω : Q.x.Kˣ →* ℂˣ, σ₁.IsCentralCharacter ω ∧ ∀ a, ‖(ω a : ℂ)‖ = 1) →
      WeilDeligneDictionary.fixed σ₁ e₀ ≠ ⊥ → σ₁.IsDual σ₂ → ∀ W₁ ∈ σ₁.Wh Q.D.ψ, ∀ W₂ ∈ σ₂.Wh Q.D.ψ⁻¹, W₁ 1 = 1 → W₂ 1 = 1 →
      ∀ b : ℝ, Q.Bv (Q.SplitTestFunctionOfWhittaker W₁ W₂) σ₁ σ₂ b → b ∈ hfin.toFinset := by
    intro σ₁ σ₂ hSC hω hfx hdu W₁ hW₁ W₂ hW₂ h1 h2 b hb
    exact (Set.Finite.mem_toFinset hfin).2 ⟨σ₁, σ₂, ⟨hSC, hω, hfx, hdu⟩, W₁, hW₁, W₂, hW₂, h1, h2, hb⟩
  by_cases hne : hfin.toFinset.Nonempty
  · refine ⟨hfin.toFinset.min' hne, hfin.toFinset.max' hne,
      hpos _ ((Set.Finite.mem_toFinset hfin).1 (Finset.min'_mem _ hne)),
      fun σ₁ σ₂ hSC hω hfx hdu W₁ hW₁ W₂ hW₂ h1 h2 b hb => ?_⟩
    have hm := hin σ₁ σ₂ hSC hω hfx hdu W₁ hW₁ W₂ hW₂ h1 h2 b hb
    exact ⟨Finset.min'_le _ _ hm, Finset.le_max' _ _ hm⟩
  · refine ⟨1, 1, one_pos, fun σ₁ σ₂ hSC hω hfx hdu W₁ hW₁ W₂ hW₂ h1 h2 b hb => ?_⟩
    exact absurd ⟨b, hin σ₁ σ₂ hSC hω hfx hdu W₁ hW₁ W₂ hW₂ h1 h2 b hb⟩ hne

end sf
end ArtinGaloisProofs.SplitPlacesMass
