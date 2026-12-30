import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.AuxiliaryCharacters.ComponentRamification
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.MackeyFormula.CompositumDenominator
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.e_chars
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.BaseChangeIntermediate ArtinGalois.ConverseMainTheoremsReduction ArtinGalois.EL ArtinGalois.InducedDatumApproximation
open ArtinGaloisProofs.AutomorphicInductionCharacters (ae_refl ae_symm ae_trans ae_mul ae_star)
open ArtinGaloisProofs.BaseChangeFibres (HasPowerSaving pair_symm pair_left pair_right pair_sum hasPowerSaving_formDatum hasPowerSaving_res hasPowerSaving_ind hasPowerSaving_sum conv_form conv_sum)

section gen
variable {B : Type} [Field B] [NumberField B]

theorem pair_sum_sum {ι κ : Type} [Fintype ι] [Fintype κ] {x : ι → Dat B} {y : κ → Dat B} {k : ι → κ → ℕ}
    (hx : ∀ a, Conv (x a)) (hy : ∀ b, Conv (y b)) (h : ∀ a b, Pair (x a) (y b) (k a b)) :
    Pair (fun v m => ∑ a, x a v m) (fun v m => ∑ b, y b v m) ((∑ a, ∑ b, k a b : ℕ) : ℂ) := by
  have h1 : ∀ a, Pair (x a) (fun v m => ∑ b, y b v m) ((∑ b, k a b : ℕ) : ℂ) := by
    intro a
    have := pair_symm (pair_sum hy (hx a) fun b => pair_symm (h a b))
    convert this using 1
    simp [star_sum]
  convert pair_sum hx (conv_sum hy) h1 using 1
  push_cast
  rfl

theorem star_quad (η : RamanujanSelberg.Form B) (h : EqAtAlmostAllPlaces (cuspFormDatum η ^ 2) 1) : EqAtAlmostAllPlaces (star (cuspFormDatum η)) (cuspFormDatum η) := by
  filter_upwards [h] with v hv m hm
  have h2 := hv m hm
  simp only [Pi.pow_apply, Pi.one_apply, pow_two] at h2
  simp only [Pi.star_apply]
  rcases mul_self_eq_one_iff.1 h2 with h3 | h3 <;> rw [h3] <;> simp

theorem gb_of_bounded {a : Dat B} {C : ℝ} (h : ∀ v m, ‖a v m‖ ≤ C) : HasPowerSaving a :=
  ⟨1 / 2, by norm_num, ArtinGaloisProofs.AutomorphicInductionCharacters.bd_of_le fun v m _ => h v m⟩
end gen

section dec
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

theorem r_ae (hB : Base) (D : Dec F K K) (c₀ : Fin D.r) (hA : A1 D c₀ = A2 D c₀) (hb : Function.Bijective (A1 D c₀))
    (χ χ' χ'' η g B : RamanujanSelberg.Form K) (h'' : EqAtAlmostAllPlaces (cuspFormDatum χ'') (star (cuspFormDatum χ'))) (hη : EqAtAlmostAllPlaces (cuspFormDatum η ^ 2) 1)
    (hg : EqAtAlmostAllPlaces (cuspFormDatum g) (cuspFormDatum χ * cuspFormDatum η)) (hBB : EqAtAlmostAllPlaces (cuspFormDatum B) (cuspFormDatum χ'' * cuspFormDatum η))
    (G : ∀ c, RamanujanSelberg.Form (D.M c)) (hG : ∀ c, EqAtAlmostAllPlaces (cuspFormDatum (G c)) (R1 D c (cuspFormDatum B) * R2 D c (cuspFormDatum g))) :
    EqAtAlmostAllPlaces (ind F (cuspFormDatum χ * cuspFormDatum η) * star (ind F (cuspFormDatum χ' * cuspFormDatum η)) - ind F (cuspFormDatum χ * star (cuspFormDatum χ')))
      (fun v m => ∑ c : {c // c ≠ c₀}, InducedComponentDatum D c (cuspFormDatum (G c)) v m) := by
  have e1 := dec_prod hB D (cuspFormDatum g) (cuspFormDatum B)
  have e2 : EqAtAlmostAllPlaces (ind F (cuspFormDatum χ * cuspFormDatum η)) (ind F (cuspFormDatum g)) := ArtinGaloisProofs.AutomorphicInductionCharacters.ind_ae (ae_symm hg)
  have e3 : EqAtAlmostAllPlaces (star (ind F (cuspFormDatum χ' * cuspFormDatum η))) (ind F (cuspFormDatum B)) := by
    rw [ind_star]
    refine ArtinGaloisProofs.AutomorphicInductionCharacters.ind_ae ?_
    filter_upwards [h'', star_quad η hη, hBB] with v h1 h2 h3 m hm
    simp only [Pi.star_apply, Pi.mul_apply, star_mul'] at h1 h2 h3 ⊢
    rw [h3 m hm, ← h1 m hm, h2 m hm]
  have e5 : EqAtAlmostAllPlaces (ind F (cuspFormDatum B * cuspFormDatum g)) (ind F (cuspFormDatum χ * star (cuspFormDatum χ'))) := by
    refine ArtinGaloisProofs.AutomorphicInductionCharacters.ind_ae ?_
    filter_upwards [h'', hη, hBB, hg] with v h1 h2 h3 h4 m hm
    have q := h2 m hm
    simp only [Pi.pow_apply, Pi.one_apply, Pi.mul_apply, Pi.star_apply] at h1 h3 h4 q ⊢
    rw [h3 m hm, h4 m hm, h1 m hm]
    linear_combination (cuspFormDatum χ v m * star (cuspFormDatum χ' v m)) * q
  have e4 : ∀ c, EqAtAlmostAllPlaces (InducedComponentDatum D c (R1 D c (cuspFormDatum B) * R2 D c (cuspFormDatum g))) (InducedComponentDatum D c (cuspFormDatum (G c))) := fun c => by
    letI := algF D c
    exact ArtinGaloisProofs.AutomorphicInductionCharacters.ind_ae (ae_symm (hG c))
  have e4' := Filter.eventually_all.2 e4
  filter_upwards [e1, e2, e3, e5, e4'] with v h1 h2 h3 h5 h4 m hm
  simp only [Pi.sub_apply, Pi.mul_apply] at h1 h2 h3 ⊢
  rw [h2 m hm, h3 m hm, ← h5 m hm, ← diag_term D c₀ hA hb (cuspFormDatum g) (cuspFormDatum B) v m hm, h1 m hm,
    ← Finset.sum_erase_add _ _ (Finset.mem_univ c₀), add_sub_cancel_right,
    Finset.sum_subtype (Finset.univ.erase c₀) (p := fun c => c ≠ c₀) (fun x => by simp)]
  exact Finset.sum_congr rfl fun c _ => h4 c m hm
end dec

end ArtinGaloisProofs.e_chars
