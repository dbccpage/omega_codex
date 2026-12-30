import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.DihedralInduction.HodgeTateWeights

set_option autoImplicit false
open IsDedekindDomain
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal DecompositionGroupAt Rep)
noncomputable section
namespace ArtinGaloisProofs.F8E_8a
variable {p : ℕ} [Fact p.Prime]

theorem res_spec (j : Qb →+* Ql p) (γ : DworkFamily.St.Γ p) (x : Qb) : j (DworkFamily.St.res j γ x) = γ (j x) :=
  letI := j.toAlgebra
  AlgEquiv.restrictNormal_commutes (γ.restrictScalars ℚ) Qb x

theorem res_comp (j : Qb →+* Ql p) (s : AbsGaloisRat) (γ : DworkFamily.St.Γ p) :
    DworkFamily.St.res (j.comp (s : Qb →+* Qb)) γ = s⁻¹ * DworkFamily.St.res j γ * s := by
  have e : ∀ y, s (DworkFamily.St.res (j.comp (s : Qb →+* Qb)) γ y) = DworkFamily.St.res j γ (s y) := fun y => j.injective (by
    have := res_spec (j.comp (s : Qb →+* Qb)) γ y
    simp only [RingHom.comp_apply, RingHom.coe_coe] at this
    rw [this, res_spec])
  ext y
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, ← e y]
  exact (s.symm_apply_apply _).symm

theorem res_open (j : Qb →+* Ql p) (L : Fld) [FiniteDimensional ℚ L] :
    IsOpen (((Gal L).comap (DworkFamily.St.res j) : Subgroup (DworkFamily.St.Γ p)) : Set (DworkFamily.St.Γ p)) := by
  let b := Module.finBasis ℚ L
  have le : (⨅ i, MulAction.stabilizer (DworkFamily.St.Γ p) (j (b i : Qb))) ≤ (Gal L).comap (DworkFamily.St.res j) := by
    intro γ hγ
    rw [Subgroup.mem_iInf] at hγ
    refine Subgroup.mem_comap.2 ((IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => ?_)
    have : (DworkFamily.St.res j γ).toLinearMap.comp L.val.toLinearMap = L.val.toLinearMap :=
      b.ext fun i => j.injective (by simpa [res_spec] using MulAction.mem_stabilizer_iff.1 (hγ i))
    exact LinearMap.congr_fun this ⟨x, hx⟩
  refine Subgroup.isOpen_mono le ?_
  rw [Subgroup.coe_iInf]
  exact isOpen_iInter_of_finite fun i => WeilDeligneTheory.S.open_stab _

theorem wt_conj {k : Fld} {ψ : Rep p 1} (j : Qb →+* Ql p) (s : AbsGaloisRat) {i : ℤ}
    (h : ∀ P, ArtinGalois.Data.Over p P → DworkFamily.St.Ind (j.comp (s : Qb →+* Qb)) P →
      DworkFamily.St.IsContinuousRepOnOpenSubgroup (DworkFamily.St.localGaloisSubgroup (j.comp (s : Qb →+* Qb)) k P) (DworkFamily.St.pullbackToLocalGalois (j.comp (s : Qb →+* Qb)) ψ) ∧
      DworkFamily.St.HasHodgeTateWeightMultiset (DworkFamily.St.localGaloisSubgroup (j.comp (s : Qb →+* Qb)) k P) (DworkFamily.St.pullbackToLocalGalois (j.comp (s : Qb →+* Qb)) ψ) 1 {i}) :
    HasHodgeTateWeight₂ (fun γ => (ψ (s⁻¹ * DworkFamily.St.res j γ * s)).val 0 0) i := by
  obtain ⟨P, hP, hl, hi⟩ := (PadicHodge.trans p).ind (j.comp (s : Qb →+* Qb))
  obtain ⟨h1, h2⟩ := h P ⟨hP, hl⟩ hi
  have := wt_of_ht h1.1 h2
  simpa only [DworkFamily.St.pullbackToLocalGalois, res_comp] using this

end ArtinGaloisProofs.F8E_8a
