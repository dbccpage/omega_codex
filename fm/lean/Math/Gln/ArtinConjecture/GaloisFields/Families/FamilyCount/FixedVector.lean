import Gln.ArtinConjecture.GaloisFields.Families.FamilyCount.MatrixNearOne
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FamilyCount
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicAnalyticInputs

theorem val_le_of_norm {F : Type} [Field F] [NumberField F] {v : RamanujanSelberg.Pl F} {ϖ : (v.adicCompletion F)ˣ}
    (hϖ : RamanujanSelberg.Unif v ϖ) (l : ℕ) {y : v.adicCompletion F} (h : ‖y‖ ≤ ((LocalCorrespondence.lf v).q : ℝ) ^ (-(l : ℤ))) :
    Valued.v y ≤ Valued.v ((ϖ : v.adicCompletion F) ^ l) := by
  have hn : ‖(ϖ : v.adicCompletion F) ^ l‖ = ((LocalCorrespondence.lf v).q : ℝ) ^ (-(l : ℤ)) := by
    rw [norm_pow, ArtinGaloisProofs.l4.norm_unif (x := LocalCorrespondence.lf v) ϖ hϖ, ← zpow_natCast, ← zpow_mul]
    congr 1; ring
  have hp0 : ((ϖ : v.adicCompletion F) ^ l) ≠ 0 := pow_ne_zero _ (Units.ne_zero ϖ)
  have h1 : ‖y * ((ϖ : v.adicCompletion F) ^ l)⁻¹‖ ≤ 1 := by
    rw [norm_mul, norm_inv, hn]
    have hq : (0 : ℝ) < ((LocalCorrespondence.lf v).q : ℝ) ^ (-(l : ℤ)) := by
      apply zpow_pos
      have : Ideal.absNorm v.asIdeal ≠ 0 := Ideal.absNorm_eq_zero_iff.not.2 v.ne_bot
      exact_mod_cast Nat.pos_of_ne_zero this
    rw [mul_inv_le_iff₀ hq, one_mul]; exact h
  have h2 := (Valued.toNormedField.norm_le_one_iff).1 h1
  rw [map_mul, map_inv₀] at h2
  have hv0 : Valued.v ((ϖ : v.adicCompletion F) ^ l) ≠ 0 := by simpa using hp0
  rwa [mul_inv_le_iff₀ (zero_lt_iff.2 hv0), one_mul] at h2

theorem fixed_cast {x : LocalCorrespondence.LF} {n m : ℕ} (h : n = m) (σ : LocalCorrespondence.Irr x n) (l : ℕ) (h' : WeilDeligneDictionary.fixed σ l ≠ ⊥) :
    WeilDeligneDictionary.fixed (h ▸ σ : LocalCorrespondence.Irr x m) l ≠ ⊥ := by
  subst h; exact h'

theorem sc_cast {x : LocalCorrespondence.LF} {n m : ℕ} (h : n = m) (σ : LocalCorrespondence.Irr x n) (h' : σ.SC) : (h ▸ σ : LocalCorrespondence.Irr x m).SC := by
  subst h; exact h'

variable {k : Fld} [NumberField k] [IsCMField k]

theorem fixed_ne (pr : ArtinGalois.AutomorphicHeckeAnalysis.FamilyCountHypotheses) {Tw : Tower2 k} {e : ℕ} {t : Tw.Dat} {f : RamanujanSelberg.Form k} (hm : Tw.Member e t f)
    (w : RamanujanSelberg.Pl k) (hw : w ∈ Tw.Sf) (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) f.n) (hl : ArtinGalois.Aut.Loc w f.φ σ) :
    WeilDeligneDictionary.fixed σ Tw.e₀ ≠ ⊥ := by
  obtain ⟨ϖ, φ', hϖ, ⟨s, c, hs⟩, hne, hfix⟩ := (hm.2.2.2.2 w hw).1
  have hsp := mem_space_of_sum_right_translates pr.sphericalCuspFormTranslate_holds (member_sph hm) f.cusp s c hs
  have hcond : ∀ g : GL (Fin f.n) (w.adicCompletion k), g ∈ RamanujanSelberg.KO w f.n →
      (∀ i j : Fin f.n, i.val + 1 = f.n → Valued.v (g.val i j - (1 : Matrix (Fin f.n) (Fin f.n) _) i j) ≤
        Valued.v (ϖ.val ^ Tw.e₀)) → g ∈ fixSub w φ' := by
    intro g hg hc h
    refine hfix g hg (fun i j hi => ?_) h
    have := hc i j hi
    rw [Matrix.one_apply] at this
    by_cases hij : i = j
    · subst hij; simpa using this
    · rw [if_neg hij] at this; rw [if_neg (fun h => hij h.symm)]; exact this
  have hopen : IsOpen {g | ∀ h, φ' (h * RamanujanSelberg.finitePlaceEmbedding w g) = φ' h} := by
    have : ((fixSub w φ' : Subgroup _) : Set _) = {g | ∀ h, φ' (h * RamanujanSelberg.finitePlaceEmbedding w g) = φ' h} := rfl
    rw [← this]
    refine Subgroup.isOpen_of_mem_nhds _ (g := 1) (Filter.mem_of_superset (cong_nhds (ϖ ^ (Tw.e₀ + 1))) ?_)
    intro g hg
    have hv1 : Valued.v (((ϖ ^ (Tw.e₀ + 1) : (w.adicCompletion k)ˣ)) : w.adicCompletion k) < 1 := by
      rw [Units.val_pow_eq_pow_val, v_unif_pow hϖ, ← WithZero.exp_zero]; exact WithZero.exp_lt_exp.2 (by omega)
    have hv2 : Valued.v (((ϖ ^ (Tw.e₀ + 1) : (w.adicCompletion k)ˣ)) : w.adicCompletion k) ≤
        Valued.v (ϖ.val ^ Tw.e₀) := by
      rw [Units.val_pow_eq_pow_val, v_unif_pow hϖ, v_unif_pow hϖ]
      exact WithZero.exp_le_exp.2 (by omega)
    exact hcond g (mem_maximalCompact_of_close_to_one g fun i j => (hg i j).trans_lt hv1) (fun i j _ => (hg i j).trans hv2)
  obtain ⟨a, ha, hact⟩ := pr.spanLoc k f w σ (fixSub w φ') (fun _ => 1) φ' hl hsp hne hopen
    (fun g hg h => by rw [one_mul]; exact hg h)
  intro hbot
  apply ha
  have ha' : a ∈ WeilDeligneDictionary.fixed σ Tw.e₀ := by
    unfold WeilDeligneDictionary.fixed
    simp only [Submodule.mem_iInf]
    intro kk hk
    rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero]
    have := hact kk (hcond kk hk.1 (fun i j hi => val_le_of_norm hϖ Tw.e₀ (hk.2 i j hi)))
    rw [one_smul] at this
    exact this
  rw [hbot] at ha'
  exact (Submodule.mem_bot ℂ).1 ha'

end ArtinGaloisProofs.FamilyCount
