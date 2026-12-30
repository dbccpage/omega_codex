import Gln.ArtinConjecture.GaloisFields.Statements.RamifiedPlaces.ConductorBound
import Gln.ArtinConjecture.GaloisFields.LFunctions.FamilyFunctionalEquation.LocalComponentVectors
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LocalParameters.IrreducibleTensor
import Gln.ArtinConjecture.GaloisFields.LocalFields.UnramifiedExtensions.UnramifiedAdditiveCharacter
import Gln.ArtinConjecture.GaloisFields.LocalFields.BoundedParameters.FrobeniusExists
import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalConverse.Main
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.WeilDeligneTwists
set_option autoImplicit false

open NumberField IsDedekindDomain
noncomputable section
open scoped Classical
namespace ArtinGaloisProofs.condS

theorem gen_iso {x : LocalCorrespondence.LF} {n : ℕ} {σ τ : LocalCorrespondence.Irr x n} (h : σ.Iso τ) (hg : σ.Generic) : τ.Generic := by
  obtain ⟨e, he⟩ := h
  have he' : ∀ g b, τ.π g b = e (σ.π g (e.symm b)) := fun g b => by
    have := he g (e.symm b)
    rw [LinearEquiv.apply_symm_apply] at this
    rw [this, MonoidHom.one_apply, Units.val_one, one_smul]
  intro ψ hc hne
  obtain ⟨W, ⟨Λ, a, hΛ, rfl⟩, hW⟩ := hg ψ hc hne
  refine ⟨fun g => (Λ ∘ₗ e.symm.toLinearMap) (τ.π g (e a)), ⟨Λ ∘ₗ e.symm.toLinearMap, e a, ?_, rfl⟩, ?_⟩
  · intro u hu1 hu2 b
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [he', LinearEquiv.symm_apply_apply, hΛ u hu1 hu2]
  · intro h0
    apply hW
    funext g
    have := congrFun h0 g
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, he', LinearEquiv.symm_apply_apply] at this
    simpa using this

variable {k : DworkFamily.St.Fld} [NumberField k]

theorem mem_max_of_lt (w : RamanujanSelberg.Pl k) (y : w.adicCompletionIntegers k)
    (h : Valued.v (y : w.adicCompletion k) < 1) : y ∈ IsLocalRing.maximalIdeal (w.adicCompletionIntegers k) := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  rintro ⟨u, rfl⟩
  have h1 : ((u⁻¹ : (w.adicCompletionIntegers k)ˣ) : w.adicCompletionIntegers k) * (u : w.adicCompletionIntegers k) = 1 :=
    Units.inv_mul u
  have h2 := congrArg (fun z : w.adicCompletionIntegers k => Valued.v (z : w.adicCompletion k)) h1
  simp only [MulMemClass.coe_mul, map_mul, OneMemClass.coe_one, map_one] at h2
  have h3 : Valued.v (((u⁻¹ : (w.adicCompletionIntegers k)ˣ) : w.adicCompletionIntegers k) : w.adicCompletion k) ≤ 1 :=
    ((u⁻¹ : (w.adicCompletionIntegers k)ˣ) : w.adicCompletionIntegers k).2
  have h4 : Valued.v (((u⁻¹ : (w.adicCompletionIntegers k)ˣ) : w.adicCompletionIntegers k) : w.adicCompletion k) *
      Valued.v ((u : w.adicCompletionIntegers k) : w.adicCompletion k) < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_left' h3) h
  rw [h2] at h4
  exact lt_irrefl _ h4

theorem mem_integralGL_of_congr_one (w : RamanujanSelberg.Pl k) {n : ℕ} (g : GL (Fin n) (w.adicCompletion k))
    (h : ∀ i j, Valued.v (((g : Matrix (Fin n) (Fin n) (w.adicCompletion k)) - 1) i j) < 1) : g ∈ RamanujanSelberg.KO w n := by
  have hint : ∀ i j, (g : Matrix (Fin n) (Fin n) (w.adicCompletion k)) i j ∈ w.adicCompletionIntegers k := by
    intro i j
    have e1 : (g : Matrix (Fin n) (Fin n) (w.adicCompletion k)) i j =
        ((g : Matrix (Fin n) (Fin n) (w.adicCompletion k)) - 1) i j + (1 : Matrix (Fin n) (Fin n) (w.adicCompletion k)) i j := by
      rw [Matrix.sub_apply]; ring
    rw [e1]
    refine add_mem (le_of_lt (h i j)) ?_
    rw [Matrix.one_apply]
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  let A : Matrix (Fin n) (Fin n) (w.adicCompletionIntegers k) := fun i j => ⟨_, hint i j⟩
  have hA : A.map (w.adicCompletionIntegers k).subtype = (g : Matrix (Fin n) (Fin n) (w.adicCompletion k)) := rfl
  have hres : A.map (IsLocalRing.residue (w.adicCompletionIntegers k)) = 1 := by
    ext i j
    rw [Matrix.map_apply]
    have hm : A i j - (1 : Matrix (Fin n) (Fin n) (w.adicCompletionIntegers k)) i j ∈
        IsLocalRing.maximalIdeal (w.adicCompletionIntegers k) := by
      apply mem_max_of_lt
      have : ((A i j - (1 : Matrix (Fin n) (Fin n) (w.adicCompletionIntegers k)) i j : w.adicCompletionIntegers k) :
          w.adicCompletion k) = ((g : Matrix (Fin n) (Fin n) (w.adicCompletion k)) - 1) i j := by
        rw [Matrix.sub_apply, AddSubgroupClass.coe_sub, Matrix.one_apply, Matrix.one_apply]
        split_ifs <;> simp [A]
      rw [this]; exact h i j
    have := (IsLocalRing.residue_eq_zero_iff _).2 hm
    rw [map_sub, sub_eq_zero] at this
    rw [this, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  have hdet : IsUnit A.det := by
    by_contra hc
    have hmem : A.det ∈ IsLocalRing.maximalIdeal (w.adicCompletionIntegers k) := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]; exact hc
    have h0 := (IsLocalRing.residue_eq_zero_iff _).2 hmem
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hres, Matrix.det_one] at h0
    exact one_ne_zero h0
  let U : GL (Fin n) (w.adicCompletionIntegers k) := ((Matrix.isUnit_iff_isUnit_det A).2 hdet).unit
  refine ⟨U, Units.ext ?_⟩
  show U.val.map (w.adicCompletionIntegers k).subtype = _
  exact hA

theorem v_pow (w : RamanujanSelberg.Pl k) (ϖ : (w.adicCompletion k)ˣ) (hϖ : RamanujanSelberg.Unif w ϖ) (m : ℕ) :
    Valued.v ((ϖ : w.adicCompletion k) ^ m) = WithZero.exp (-(m : ℤ)) := by
  rw [map_pow, hϖ, ← WithZero.exp_nsmul]
  congr 1
  simp

end ArtinGaloisProofs.condS
