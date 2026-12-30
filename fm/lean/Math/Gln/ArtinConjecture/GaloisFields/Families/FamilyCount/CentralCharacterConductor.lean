import Gln.ArtinConjecture.GaloisFields.Families.FamilyCount.CentralCharacterUnique
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FamilyCount

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

def intUnit {v : RamanujanSelberg.Pl F} (u : (v.adicCompletion F)ˣ) (hu : Valued.v (u : v.adicCompletion F) = 1) :
    (v.adicCompletionIntegers F)ˣ where
  val := ⟨u, le_of_eq hu⟩
  inv := ⟨(u⁻¹ : (v.adicCompletion F)ˣ), by
    show Valued.v ((u⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) ≤ 1
    rw [Units.val_inv_eq_inv_val, map_inv₀, hu, inv_one]⟩
  val_inv := Subtype.ext (by simp)
  inv_val := Subtype.ext (by simp)

theorem scalar_mem_maximalCompact {v : RamanujanSelberg.Pl F} (u : (v.adicCompletion F)ˣ) (hu : Valued.v (u : v.adicCompletion F) = 1) :
    (RamanujanSelberg.blockScalarDiagonal n u : GL (Fin n) (v.adicCompletion F)) ∈ RamanujanSelberg.KO v n := by
  refine ⟨RamanujanSelberg.blockScalarDiagonal n (intUnit u hu), ?_⟩
  apply Units.ext
  change (RingHom.mapMatrix (v.adicCompletionIntegers F).subtype) (RamanujanSelberg.blockScalarDiagonal n (intUnit u hu)).val = _
  rw [ArtinGaloisProofs.F8B_cen.val_scalarGL, ArtinGaloisProofs.F8B_cen.val_scalarGL, RingHom.mapMatrix_apply, Matrix.diagonal_map (map_zero _)]
  rfl

theorem centralCharacter_unit_eq_one_of_unramified {φ : RamanujanSelberg.G F n → ℂ} (h : RamanujanSelberg.IsCuspForm φ) {v : RamanujanSelberg.Pl F} {a : Multiset ℂ} (hs : RamanujanSelberg.Sat v φ a)
    (u : (v.adicCompletion F)ˣ) (hu : Valued.v (u : v.adicCompletion F) = 1) :
    ccU h (ArtinGaloisProofs.F8B_cen.loc v u) = 1 := by
  have h1 := hs.2.1 _ (scalar_mem_maximalCompact u hu) (pt h)
  rw [ArtinGaloisProofs.F8B_cen.localEmbedding_scalarGL, ArtinGaloisProofs.F8B_cen.mul_scalarMatrix_comm, cuspForm_scalar_mul_eq_centralCharacter_mul h (ArtinGaloisProofs.F8B_cen.loc v u) (pt h)] at h1
  apply Units.ext
  rw [Units.val_one]
  exact mul_right_cancel₀ (pt_ne h) (h1.trans (one_mul _).symm)

theorem span_cc {φ φ' : RamanujanSelberg.G F n → ℂ} (h : RamanujanSelberg.IsCuspForm φ) (s : Finset (RamanujanSelberg.G F n)) (c : RamanujanSelberg.G F n → ℂ)
    (hφ' : φ' = fun g => ∑ x ∈ s, c x * φ (g * x)) (Z : (RamanujanSelberg.Ad F)ˣ) (g : RamanujanSelberg.G F n) :
    φ' (RamanujanSelberg.blockScalarDiagonal n Z * g) = (ccU h Z : ℂ) * φ' g := by
  subst hφ'
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [mul_assoc, cuspForm_scalar_mul_eq_centralCharacter_mul h]
  ring

theorem centralCharacter_eq_one_of_conductor_le {k : DworkFamily.St.Fld} [NumberField k] (f : RamanujanSelberg.Form k) {e₀ : ℕ} {w : RamanujanSelberg.Pl k}
    (hc : ArtinGalois.FieldTowers.CondLe e₀ w f) (z : (w.adicCompletion k)ˣ) (hu : Valued.v (z : w.adicCompletion k) = 1)
    (hz : Valued.v ((z : w.adicCompletion k) - 1) ≤ WithZero.exp (-(e₀ : ℤ))) :
    ccU f.cusp (ArtinGaloisProofs.F8B_cen.loc w z) = 1 := by
  obtain ⟨ϖ, φ', hϖ, ⟨s, c, hs⟩, hne, hfix⟩ := hc
  have hv : Valued.v (ϖ.val ^ e₀) = WithZero.exp (-(e₀ : ℤ)) := by
    rw [map_pow, show Valued.v ϖ.val = WithZero.exp (-1 : ℤ) from hϖ, ← WithZero.exp_nsmul]
    congr 1
    simp
  have hg := hfix _ (scalar_mem_maximalCompact z hu) (fun i j hi => by
    rw [ArtinGaloisProofs.F8B_cen.val_scalarGL, hv]
    by_cases hij : j = i
    · subst hij
      simp only [Matrix.diagonal_apply_eq, if_true]
      exact hz
    · rw [Matrix.diagonal_apply_ne _ (Ne.symm hij), if_neg hij, sub_zero, map_zero]
      exact zero_le')
  obtain ⟨h0, hh0⟩ := Function.ne_iff.1 hne
  have e1 := hg h0
  rw [ArtinGaloisProofs.F8B_cen.localEmbedding_scalarGL, ArtinGaloisProofs.F8B_cen.mul_scalarMatrix_comm, span_cc f.cusp s c hs] at e1
  apply Units.ext
  rw [Units.val_one]
  exact mul_right_cancel₀ hh0 (e1.trans (one_mul _).symm)

end ArtinGaloisProofs.FamilyCount
