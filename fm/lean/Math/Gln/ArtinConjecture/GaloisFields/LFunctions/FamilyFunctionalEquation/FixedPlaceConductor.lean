import Gln.ArtinConjecture.GaloisFields.LFunctions.FamilyFunctionalEquation.LocalComponentVectors
import Gln.ArtinConjecture.GaloisFields.LFunctions.FamilyFunctionalEquation.EpsilonShape
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField IsDedekindDomain
noncomputable section
open scoped Classical
namespace ArtinGaloisProofs.TensorFunctionalEquation

section fix2
variable {k : DworkFamily.St.Fld} [NumberField k]

theorem norm_unif (w : RamanujanSelberg.Pl k) (ϖ : (w.adicCompletion k)ˣ) (hϖ : RamanujanSelberg.Unif w ϖ) :
    ‖(ϖ : w.adicCompletion k)‖ = ((Ideal.absNorm w.asIdeal : ℕ) : ℝ)⁻¹ := by
  rw [FinitePlace.norm_def, hϖ, WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero]
  have e1 : Multiplicative.toAdd (WithZero.unzero (WithZero.exp_ne_zero (a := (-1 : ℤ)))) = -1 := rfl
  rw [e1]
  simp

theorem norm_int_le (w : RamanujanSelberg.Pl k) (y : w.adicCompletion k) (hy : y ∈ w.adicCompletionIntegers k) : ‖y‖ ≤ 1 := by
  have : Valued.v y ≤ Valued.v (1 : w.adicCompletion k) := by rw [map_one]; exact hy
  rw [← norm_le_iff_v] at this
  simpa using this

theorem norm_one_entry {n : ℕ} (i j : Fin n) : ‖(1 : Matrix (Fin n) (Fin n) ℂ) i j‖ ≤ 1 := by
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

theorem fixLoc : ArtinGaloisProofs.TensorFunctionalEquation.FixLoc := by
  intro hP k _ _ Tw e t f hm v hv a ε r φ hL hφ
  have hf : ArtinGalois.Aut.Sph f.φ := hm.1.2.2.1
  have hcF := hP.1.compF a ε r hL k f hf
  obtain ⟨σ, hσ, hgen⟩ := (hcF.1 v).1
  have hSL : ArtinGalois.BaseChangeLemmaOfInputs.SpanLoc := hP.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hST : ArtinGalois.BaseChangeLemmaOfInputs.SphericalCuspFormTranslate := hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hAw : ArtinGalois.BaseChangeLemmaOfInputs.IsArtinConductorExponent := hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hNV := ((hP.2.2.2.2.2.2.2.2.1).2.2 a ε r hL).2
  obtain ⟨hcl, -⟩ := hm.2.2.2.2 v hv
  obtain ⟨ϖ, φ', hϖ, hspan, hφ'0, hfix⟩ := hcl
  have hSp := mem_formSpace_of_inSpan hST f hf hspan
  have hϖ0 : (ϖ : v.adicCompletion k) ≠ 0 := ϖ.ne_zero
  set r0 := ‖(ϖ : v.adicCompletion k) ^ Tw.e₀‖ with hyp473
  have hr0 : 0 < r0 := norm_pos_iff.2 (pow_ne_zero _ hϖ0)
  have hr1 : r0 ≤ 1 := by
    rw [hyp473, norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (norm_int_le v _ (unif_int v ϖ hϖ))
  have hcond : ∀ g : GL (Fin f.n) (v.adicCompletion k), (∀ i j, ‖(g : Matrix (Fin f.n) (Fin f.n) _) i j -
      (1 : Matrix (Fin f.n) (Fin f.n) (v.adicCompletion k)) i j‖ ≤ r0) →
      ∀ i j : Fin f.n, i.val + 1 = f.n →
        Valued.v ((g : Matrix (Fin f.n) (Fin f.n) (v.adicCompletion k)) i j -
          if j = i then (1 : v.adicCompletion k) else 0) ≤ Valued.v (ϖ.val ^ Tw.e₀) := by
    intro g hg i j _
    have := hg i j
    rw [Matrix.one_apply, hyp473, norm_le_iff_v] at this
    simpa [eq_comm] using this
  have hcond1 : ∀ (y : v.adicCompletion k) (i j : Fin f.n),
      ‖y - (1 : Matrix (Fin f.n) (Fin f.n) (v.adicCompletion k)) i j‖ ≤ r0 →
      Valued.v (y - if j = i then (1 : v.adicCompletion k) else 0) ≤ Valued.v (ϖ.val ^ Tw.e₀) := by
    intro y i j hy
    rw [Matrix.one_apply, hyp473, norm_le_iff_v] at hy
    simpa [eq_comm] using hy
  have hent : ∀ (M : Matrix (Fin f.n) (Fin f.n) (v.adicCompletion k)) (i j : Fin f.n),
      ‖M i j - (1 : Matrix (Fin f.n) (Fin f.n) (v.adicCompletion k)) i j‖ < r0 → M i j ∈ v.adicCompletionIntegers k := by
    intro M i j hM
    apply int_of_norm
    have h1 : ‖M i j - (1 : Matrix (Fin f.n) (Fin f.n) (v.adicCompletion k)) i j‖ ≤ 1 := hM.le.trans hr1
    have h2 : ‖(1 : Matrix (Fin f.n) (Fin f.n) (v.adicCompletion k)) i j‖ ≤ 1 := by
      by_cases h : i = j <;> simp [Matrix.one_apply, h]
    calc ‖M i j‖ = ‖(M i j - (1 : Matrix (Fin f.n) (Fin f.n) (v.adicCompletion k)) i j) +
          (1 : Matrix (Fin f.n) (Fin f.n) (v.adicCompletion k)) i j‖ := by rw [sub_add_cancel]
      _ ≤ max _ _ := IsUltrametricDist.norm_add_le_max _ _
      _ ≤ 1 := max_le h1 h2
  have hopen : IsOpen {g : GL (Fin f.n) (v.adicCompletion k) | ∀ h, φ' (h * RamanujanSelberg.finitePlaceEmbedding v g) = φ' h} := by
    show IsOpen ((stab v φ' : Subgroup _) : Set (GL (Fin f.n) (v.adicCompletion k)))
    apply Subgroup.isOpen_of_mem_nhds (g := 1)
    filter_upwards [nhds_small (n := f.n) v hr0, nhds_small_inv (n := f.n) v hr0] with g hg hg'
    have hKO := mem_integralGL_of_integral_inv v g (fun i j => hent _ i j (hg i j)) (fun i j => hent _ i j (hg' i j))
    exact hfix g hKO (fun i j _ => hcond1 _ i j (hg i j).le)
  obtain ⟨a0, ha0, ha⟩ := hSL k f v σ (stab v φ') (fun _ => (1 : ℂ)) φ' hσ hSp hφ'0 hopen
    (fun g hg h => by rw [one_mul]; exact hg h)
  have hq : ((LocalCorrespondence.lf v).q : ℝ) ^ (-(Tw.e₀ : ℤ)) = r0 := by
    rw [hyp473, norm_pow, norm_unif v ϖ hϖ, zpow_neg, zpow_natCast, inv_pow]
    rfl
  have hmem : a0 ∈ WeilDeligneDictionary.fixed σ Tw.e₀ := by
    simp only [WeilDeligneDictionary.fixed, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply,
      sub_eq_zero]
    intro kk hk
    have hks : kk ∈ stab v φ' := hfix kk hk.1 (fun i j hij => hcond1 _ i j (by
      have := hk.2 i j hij
      rw [hq] at this
      exact this))
    have := ha kk hks
    rwa [one_smul] at this
  have hIC := (hAw a ε r hL (LocalCorrespondence.lf v) f.n (r (LocalCorrespondence.lf v) f.n σ)).1
  have hnv := hNV (LocalCorrespondence.lf v) f.n σ _ f.pos hgen hIC
  obtain ⟨h, hpar⟩ := hcF.2.2 φ hφ
  have hi := (hpar v _).1 ⟨σ, hσ, iso_refl' _⟩
  rw [← conductorExponent_iso hi, conductorExponent_cast]
  by_contra hlt
  push Not at hlt
  have := hnv.2 Tw.e₀ hlt
  rw [this, Submodule.mem_bot] at hmem
  exact ha0 hmem
end fix2
theorem epsSz_done : ArtinGaloisProofs.TensorFunctionalEquation.EpsSz :=
  epsSz_of famNe (epsPair_of (epsIndep_of standardAdditiveCharacter_unique) epsShape) (condCmp_of (condLoc_of deepLoc fixLoc))
end ArtinGaloisProofs.TensorFunctionalEquation
