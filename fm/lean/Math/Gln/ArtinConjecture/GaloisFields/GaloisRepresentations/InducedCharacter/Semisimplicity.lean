import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.InducedCharacter.KernelProjection

set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.DescentLocalParameters
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob Rep)
open ArtinGalois.Fam ArtinGalois.Fam.DescentLocalParameters
variable {B : Base} {D : Datum B} (A : F0 D) (η : A.Wax →* (Ql B.p)ˣ)

def CosetPermutationSet : Finset (Fin B.p → Fin B.p) := Finset.univ.filter fun f => ∃ g ∈ Gal D.K, prm A g = f

def rep (f : Fin B.p → Fin B.p) : AbsGaloisRat := if h : ∃ g ∈ Gal D.K, prm A g = f then h.choose else 1

theorem rep_mem (f : Fin B.p → Fin B.p) : rep A f ∈ Gal D.K := by
  unfold rep; split
  · exact (‹∃ g ∈ Gal D.K, prm A g = f›).choose_spec.1
  · exact one_mem _

theorem prm_rep_eq_of_mem_Sp {f : Fin B.p → Fin B.p} (hf : f ∈ CosetPermutationSet A) : prm A (rep A f) = f := by
  have h : ∃ g ∈ Gal D.K, prm A g = f := (Finset.mem_filter.mp hf).2
  unfold rep; rw [dif_pos h]; exact h.choose_spec.2

theorem cosetPermutation_mem {g : AbsGaloisRat} (hg : g ∈ Gal D.K) : prm A g ∈ CosetPermutationSet A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, g, hg, rfl⟩

theorem cosetPermutation_inv_comp {g : AbsGaloisRat} (hg : g ∈ Gal D.K) : prm A g⁻¹ ∘ prm A g = id := by
  rw [← cosetPermutation_mul A (inv_mem hg) hg, inv_mul_cancel, cosetPermutation_one]

theorem mat_inv_mul {g : AbsGaloisRat} (hg : g ∈ Gal D.K) (x : Fin B.p → Ql B.p) : mat A η g *ᵥ (mat A η g⁻¹ *ᵥ x) = x := by
  rw [Matrix.mulVec_mulVec, ← mat_mul A η g (inv_mem hg), mul_inv_cancel, mat_one, Matrix.one_mulVec]

def avg (π : (Fin B.p → Ql B.p) →ₗ[Ql B.p] (Fin B.p → Ql B.p)) : (Fin B.p → Ql B.p) →ₗ[Ql B.p] (Fin B.p → Ql B.p) :=
  ∑ f ∈ CosetPermutationSet A, Matrix.toLin' (mat A η (rep A f)) ∘ₗ π ∘ₗ Matrix.toLin' (mat A η (rep A f)⁻¹)

theorem avg_apply (π : (Fin B.p → Ql B.p) →ₗ[Ql B.p] (Fin B.p → Ql B.p)) (x : Fin B.p → Ql B.p) :
    avg A η π x = ∑ f ∈ CosetPermutationSet A, mat A η (rep A f) *ᵥ π (mat A η (rep A f)⁻¹ *ᵥ x) := by
  simp [avg, LinearMap.sum_apply, Matrix.toLin'_apply]

theorem avg_comm (π : (Fin B.p → Ql B.p) →ₗ[Ql B.p] (Fin B.p → Ql B.p))
    (hπ : ∀ (n : NN A) x, π (mat A η n.1 *ᵥ x) = mat A η n.1 *ᵥ π x) {g : AbsGaloisRat} (hg : g ∈ Gal D.K)
    (x : Fin B.p → Ql B.p) : avg A η π (mat A η g *ᵥ x) = mat A η g *ᵥ avg A η π x := by
  rw [avg_apply, avg_apply, Matrix.mulVec_sum]
  symm
  refine Finset.sum_nbij' (fun f => prm A g ∘ f) (fun f => prm A g⁻¹ ∘ f) ?_ ?_ ?_ ?_ ?_
  · intro f hf
    have := cosetPermutation_mem A (mul_mem hg (rep_mem A f))
    rwa [cosetPermutation_mul A hg (rep_mem A f), prm_rep_eq_of_mem_Sp A hf] at this
  · intro f hf
    have := cosetPermutation_mem A (mul_mem (inv_mem hg) (rep_mem A f))
    rwa [cosetPermutation_mul A (inv_mem hg) (rep_mem A f), prm_rep_eq_of_mem_Sp A hf] at this
  · intro f _
    change (prm A g⁻¹ ∘ prm A g) ∘ f = f
    rw [cosetPermutation_inv_comp A hg]; rfl
  · intro f _
    have h := cosetPermutation_inv_comp A (inv_mem hg)
    rw [inv_inv] at h
    change (prm A g ∘ prm A g⁻¹) ∘ f = f
    rw [h]; rfl
  · intro f hf
    set f' := prm A g ∘ f with hf'
    have hf'S : f' ∈ CosetPermutationSet A := by
      have := cosetPermutation_mem A (mul_mem hg (rep_mem A f))
      rwa [cosetPermutation_mul A hg (rep_mem A f), prm_rep_eq_of_mem_Sp A hf] at this
    have r1 := rep_mem A f
    have r2 := rep_mem A f'
    have hnK : (rep A f')⁻¹ * g * rep A f ∈ Gal D.K := mul_mem (mul_mem (inv_mem r2) hg) r1
    have hn : (rep A f')⁻¹ * g * rep A f ∈ NN A := by
      refine ⟨hnK, ?_⟩
      rw [cosetPermutation_mul A (mul_mem (inv_mem r2) hg) r1, cosetPermutation_mul A (inv_mem r2) hg, prm_rep_eq_of_mem_Sp A hf]
      have h := cosetPermutation_inv_comp A r2
      rw [prm_rep_eq_of_mem_Sp A hf'S] at h
      change (prm A (rep A f')⁻¹ ∘ f') = id
      exact h
    let n : NN A := ⟨_, hn⟩
    have e1 : (rep A f')⁻¹ * g = n.1 * (rep A f)⁻¹ := by simp only [n]; group
    have e2 : g * rep A f = rep A f' * n.1 := by simp only [n]; group
    rw [Matrix.mulVec_mulVec, ← mat_mul A η g r1, e2, mat_mul A η _ n.2.1, ← Matrix.mulVec_mulVec, ← hπ n,
      Matrix.mulVec_mulVec, ← mat_mul A η _ (inv_mem r1), ← e1, mat_mul A η _ hg, ← Matrix.mulVec_mulVec]

theorem avg_mem (V : Submodule (Ql B.p) (Fin B.p → Ql B.p)) (hV : ∀ g ∈ Gal D.K, ∀ v ∈ V, mat A η g *ᵥ v ∈ V)
    (π : (Fin B.p → Ql B.p) →ₗ[Ql B.p] (Fin B.p → Ql B.p)) (hπ : ∀ x, π x ∈ V) (x : Fin B.p → Ql B.p) :
    avg A η π x ∈ V := by
  rw [avg_apply]
  exact Submodule.sum_mem _ fun f _ => hV _ (rep_mem A f) _ (hπ _)

theorem avg_fix (V : Submodule (Ql B.p) (Fin B.p → Ql B.p)) (hV : ∀ g ∈ Gal D.K, ∀ v ∈ V, mat A η g *ᵥ v ∈ V)
    (π : (Fin B.p → Ql B.p) →ₗ[Ql B.p] (Fin B.p → Ql B.p)) (hπ : ∀ v ∈ V, π v = v) {v : Fin B.p → Ql B.p}
    (hv : v ∈ V) : avg A η π v = ((CosetPermutationSet A).card : Ql B.p) • v := by
  rw [avg_apply, Finset.cast_card, Finset.sum_smul]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [hπ _ (hV _ (inv_mem (rep_mem A f)) v hv), mat_inv_mul A η (rep_mem A f), one_smul]

theorem cast_card_Sp_ne_zero : ((CosetPermutationSet A).card : Ql B.p) ≠ 0 := by
  have h : (CosetPermutationSet A).Nonempty := ⟨_, cosetPermutation_mem A (one_mem (Gal D.K))⟩
  exact_mod_cast h.card_pos.ne'

theorem inducedCharacterRep_semisimple : RegularReciprocity.St.IsSemisimpleOver D.K (inducedCharacterRep A η) := by
  intro V hV
  have hV' : ∀ g ∈ Gal D.K, ∀ v ∈ V, mat A η g *ᵥ v ∈ V := fun g hg v hv => by
    rw [← rho_val A η hg]; exact hV g hg v hv
  obtain ⟨π, hmem, hfix, hcomm⟩ := exists_pi0 A η V hV'
  let P := ((CosetPermutationSet A).card : Ql B.p)⁻¹ • avg A η π
  have hPm : ∀ x, P x ∈ V := fun x => V.smul_mem _ (avg_mem A η V hV' π hmem x)
  have hPf : ∀ v ∈ V, P v = v := fun v hv => by
    simp only [P, LinearMap.smul_apply]
    rw [avg_fix A η V hV' π hfix hv, smul_smul, inv_mul_cancel₀ (cast_card_Sp_ne_zero A), one_smul]
  have hPc : ∀ g ∈ Gal D.K, ∀ x, P (mat A η g *ᵥ x) = mat A η g *ᵥ P x := fun g hg x => by
    simp only [P, LinearMap.smul_apply]
    rw [avg_comm A η π hcomm hg, Matrix.mulVec_smul]
  let f : (Fin B.p → Ql B.p) →ₗ[Ql B.p] V := LinearMap.codRestrict V P hPm
  refine ⟨LinearMap.ker f, fun g hg w hw => ?_, LinearMap.isCompl_of_proj (f := f) fun x => Subtype.ext (hPf x x.2)⟩
  rw [LinearMap.mem_ker] at hw ⊢
  apply Subtype.ext
  have hw' : P w = 0 := congrArg Subtype.val hw
  change P ((inducedCharacterRep A η g).val *ᵥ w) = 0
  rw [rho_val A η hg, hPc g hg, hw', Matrix.mulVec_zero]

end ArtinGaloisProofs.DescentLocalParameters
