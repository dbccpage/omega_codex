import Gln.ArtinConjecture.GaloisFields.Families.FamilyCount.SameCentralCharacter
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FamilyCount
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.Fam.F8B_hk2

variable {k : Fld} [NumberField k] [IsCMField k]

theorem tw_count_w (pr : ArtinGalois.AutomorphicHeckeAnalysis.FamilyCountHypotheses) (hk : BaseField k) {Tw : Tower2 k} {H : Finset (RamanujanSelberg.Pl k)}
    (hHS : H ⊆ Tw.Sd) (hcov : ∀ w ∈ Tw.Sd, w ∈ H ∨ ∃ w₀ ∈ H, UnitaryTraceFormula.IsConjugatePlace w₀ w) {e : ℕ} (v : Finset Tw.Dat)
    (hv : (↑v : Set Tw.Dat) ⊆ Tw.Floor e) (hTw : ∀ a ∈ v, ∀ b ∈ v, ArtinGalois.AutomorphicHeckeAnalysis.TwAt Tw H e a b)
    (hcc : ∀ a ∈ v, ∀ b ∈ v, ArtinGalois.AutomorphicHeckeAnalysis.SameCC Tw e a b) (w : RamanujanSelberg.Pl k) (hw : w ∈ H)
    (hp : ∀ a ∈ v, ∀ b ∈ v, IsoAt Tw e w a b → a = b) : (v.card : ℝ) ≤ Tw.N := by
  have tr := pr.tree
  rcases v.eq_empty_or_nonempty with rfl | ⟨b0, hb0⟩
  · simp
  obtain ⟨f0, hm0⟩ := hv hb0
  obtain ⟨σ0, l0⟩ := comp_ex tr f0 (member_sph hm0) w
  have hf0 := member_n hm0
  obtain ⟨ϖ, hϖ⟩ := ArtinGaloisProofs.e_tw.exists_unif w
  have hN : 0 < Tw.N := Tw.prime.pos
  let P : Tw.Dat → ((LocalCorrespondence.lf w).Kˣ →* ℂˣ) → Prop := fun t χ => ArtinGalois.AutomorphicHeckeAnalysis.IsUnramifiedCharacter₂ χ ∧
    ∃ (f : RamanujanSelberg.Form k) (hf : f.n = Tw.N) (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) f.n), Tw.Member e t f ∧ ArtinGalois.Aut.Loc w f.φ σ ∧
      (hf ▸ σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) Tw.N).IsDetCharacterTwist χ (hf0 ▸ σ0 : LocalCorrespondence.Irr (LocalCorrespondence.lf w) Tw.N)
  have hex : ∀ t ∈ v, ∃ χ, P t χ := by
    intro t ht
    obtain ⟨f, hm⟩ := hv ht
    obtain ⟨σ, l⟩ := comp_ex tr f (member_sph hm) w
    obtain ⟨χ, hχ, htw⟩ := twAt_all pr hcov (hTw t ht b0 hb0) (member_n hm) hf0 hm hm0 w (hHS hw) σ σ0 l l0
    exact ⟨χ, hχ, f, member_n hm, σ, hm, l, htw⟩
  let χt : Tw.Dat → ((LocalCorrespondence.lf w).Kˣ →* ℂˣ) := fun t => if h : ∃ χ, P t χ then h.choose else 1
  have hχt : ∀ t ∈ v, P t (χt t) := fun t ht => by
    have h := hex t ht
    simp only [χt, dif_pos h]
    exact h.choose_spec
  let val : Tw.Dat → ℂ := fun t => ((χt t ϖ : ℂˣ) : ℂ)
  have hroot : ∀ t ∈ v, val t ∈ (Polynomial.nthRoots Tw.N (1 : ℂ)).toFinset := by
    intro t ht
    obtain ⟨hχ, f, hf, σ, hm, l, htw⟩ := hχt t ht
    have h1 := isCentralCharacter_cast hf σ (isCentralCharacter_local_component f w σ l)
    have h2 := isCentralCharacter_cast hf0 σ0 (isCentralCharacter_local_component f0 w σ0 l0)
    have hcc' := centralCharacter_eq_of_sameCentralCharacter pr hk (hcc t ht b0 hb0) hm hm0
    rw [hcc'] at h1
    have := isTw_cc htw h1 h2 ϖ
    have h3 : (χt t ϖ) ^ Tw.N = 1 := by
      have h4 := congrArg (fun z => ((ccU f0.cusp).comp (ArtinGaloisProofs.F8B_cen.loc w) ϖ)⁻¹ * z) this
      simp only [inv_mul_cancel, ← mul_assoc, one_mul] at h4
      exact h4.symm
    rw [Multiset.mem_toFinset, Polynomial.mem_nthRoots hN]
    show ((χt t ϖ : ℂˣ) : ℂ) ^ Tw.N = 1
    rw [← Units.val_pow_eq_pow_val, h3, Units.val_one]
  have hinj : Set.InjOn val v := by
    intro t ht t' ht' heq
    obtain ⟨hχ, f, hf, σ, hm, l, htw⟩ := hχt t ht
    obtain ⟨hχ', f', hf', σ', hm', l', htw'⟩ := hχt t' ht'
    have he : χt t = χt t' := unr_eq hϖ hχ hχ' (Units.ext heq)
    rw [he] at htw
    have hi : LocalCorrespondence.Irr.Iso (hf ▸ σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) Tw.N) (hf' ▸ σ' : LocalCorrespondence.Irr (LocalCorrespondence.lf w) Tw.N) :=
      isTw_iso (isTw_symm htw) (isTw_symm htw')
    apply hp t ht t' ht'
    intro g g' hg hg' hmg hmg' ρ ρ' lρ lρ'
    exact iso_trans (key_iso tr hmg hm hg hf w ρ σ lρ l) (iso_trans hi (key_iso tr hm' hmg' hf' hg' w σ' ρ' l' lρ'))
  have hc := Finset.card_le_card_of_injOn val (fun t ht => hroot t ht) hinj
  have hc2 : (Polynomial.nthRoots Tw.N (1 : ℂ)).toFinset.card ≤ Tw.N :=
    (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)
  exact_mod_cast hc.trans hc2

end ArtinGaloisProofs.FamilyCount
