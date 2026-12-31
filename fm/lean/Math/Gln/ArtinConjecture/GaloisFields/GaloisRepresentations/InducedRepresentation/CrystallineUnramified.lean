import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.InducedRepresentation.LocalIrreducibility
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Classical Pointwise
open DworkFamily.St ArtinGalois.Data RegularReciprocity.PadicHodgeComparison
noncomputable section
namespace ArtinGaloisProofs.B3tau
open ArtinGaloisProofs.InducedHodgeTateWeightStep (gal_iff gal_le trans_F same_smul val_indRep_diag one_ext)
variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1}

theorem anchor (d3 : I3 p d1 d2) {v : Ideal Zb} (hv : Over p v) (he : LieOverSamePlace d2.E v d3.P) :
    ∃ g₀ : AbsGaloisRat, g₀⁻¹ • d3.P = v := by
  haveI := hv.1
  haveI := (ind_max (ctx p) d3.hP).1
  obtain ⟨g, -, e⟩ := trans_F d2.E d3.P v he.symm
  exact ⟨g⁻¹, by rw [inv_inv, e]⟩

namespace InducingCharacterPair
variable {S : InductionData p d2} {d3 : I3 p d1 d2} {w : (Qb →+* Ql p) → ℤ} (X : InducingCharacterPair S d3 w)

theorem crys_k : ∀ P, Over p P → ∀ j : Qb →+* Ql p, Ind j P →
    IsCrystallineRep (localGaloisSubgroup j d2.k P) (pullbackToLocalGalois j (IndRep S.s S.InducingField X.ψ₀)) := by
  intro P hP j hj
  have C := ctx p
  have fk : FiniteDimensional ℚ d2.k := inferInstance
  have oH := open_loc C d2.k hj fk
  have conj : ∀ g, g ∈ DecompositionGroupAt P → g ∈ Gal d2.k → ∀ a, (S.s a)⁻¹ * g * S.s a ∈ Gal S.InducingField := fun g hd hk a =>
    (S.conj_mem_gal_inducingField_iff_of_mem_dec d3 hP hd hk a a).2 rfl
  have le : ∀ a, localGaloisSubgroup j d2.k P ≤ localGaloisSubgroup (j.comp (S.s a : Qb →+* Qb)) S.InducingField ((S.s a)⁻¹ • P) := fun a g hg => by
    refine mem_locR.2 ?_
    rw [res_comp']
    exact ⟨dec_conj _ (mem_locR.1 hg).1, conj _ (mem_locR.1 hg).1 (mem_locR.1 hg).2 a⟩
  let χs : Fin p → Γ p → (PadicAlgClosure p)ˣ := fun a g => Units.map
    (Matrix.detMonoidHom : Matrix (Fin 1) (Fin 1) (Ql p) →* Ql p) (pullbackToLocalGalois (j.comp (S.s a : Qb →+* Qb)) X.ψ₀ g)
  have hχ : ∀ a g, ((χs a g : (PadicAlgClosure p)ˣ) : PadicAlgClosure p) = (pullbackToLocalGalois (j.comp (S.s a : Qb →+* Qb)) X.ψ₀ g).val 0 0 :=
    fun a g => by simp [χs]
  have each : ∀ a, IsCrystallineRep (localGaloisSubgroup j d2.k P) (PadicHodge.dgL fun _ : Fin 1 => χs a) := fun a => by
    have hq := ind_comp hj (S.s a)
    have cr := X.crystalline_inducingCharacter _ _ (ind_max C hq) hq
    refine (loc_move C 1 oH (le a) fun g _ => ?_).1 cr
    simp only [Units.val_one, one_mul, inv_one, mul_one]
    exact Units.ext (one_ext (by simpa [PadicHodge.dgL] using hχ a g))
  have cd : IsCrystallineRep (localGaloisSubgroup j d2.k P) (PadicHodge.dgL χs) := ((C.law.diag p _ χs oH).1).2 each
  refine (loc_move C 1 oH le_rfl fun g hg => ?_).1 cd
  simp only [Units.val_one, one_mul, inv_one, mul_one]
  refine Units.ext ?_
  change (IndRep S.s S.InducingField X.ψ₀ (res j g)).val = _
  rw [val_indRep_diag X.isRep_inducingCharacter S.cos' (mem_locR.1 hg).2 (conj _ (mem_locR.1 hg).1 (mem_locR.1 hg).2)]
  simp [PadicHodge.dgL, hχ, pullbackToLocalGalois, res_comp']

theorem unr_k (cl : d2.Claims) : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → (∀ P₀ ∈ S.B, ¬ LieOverSamePlace d2.kp P P₀) →
    RegularReciprocity.St.UnrAt d2.k P (IndRep S.s S.InducingField X.ψ₀) := by
  intro P hP hp hB g hg
  have h1 : ∀ a, (S.s a)⁻¹ * g * S.s a ∈ Gal S.InducingField := fun a => (S.inertia_conj_mem_Gal_Mf_iff cl hP hB hg.1 hg.2 a a).2 rfl
  refine ArtinGaloisProofs.InducedUnramifiedAwayFromP.ind_eq_one S.s d2.k S.InducingField X.ψ₀ g S.cos' h1 fun a => ?_
  have hpa : (p : Zb) ∉ (S.s a)⁻¹ • P := fun h' => hp (by
    have := RegularReciprocity.CyclotomicCharIntegral.mem_smul_nat (S.s a) h'; rwa [smul_inv_smul] at this)
  have hB' : ∀ P₀ ∈ S.B, ¬ LieOverSamePlace d2.kp ((S.s a)⁻¹ • P) P₀ := fun P₀ h e =>
    hB P₀ h ((same_smul ((Gal d2.kp).inv_mem (S.cosetRepresentative_mem_gal_kp a)) P).symm.trans e)
  exact X.unr0 (max_smul hP _) hpa hB' _ ⟨conj_mem_inertia_smul₇ (S.s a) hg.1, h1 a⟩

end InducingCharacterPair
end ArtinGaloisProofs.B3tau
