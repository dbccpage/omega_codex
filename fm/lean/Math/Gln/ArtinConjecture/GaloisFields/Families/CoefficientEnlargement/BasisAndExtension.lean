import Gln.ArtinConjecture.GaloisFields.Statements.GaloisFamilies.FamilySystem
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.ThorneLifting
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.rk_coord
open ArtinGalois.Fam
open DworkFamily.St (Ql Qb Fld)

variable {B : Base}

theorem exists_bas (hS : WeightRingProperties) (D : Datum B) : ∃ m, Nonempty (ArtinGalois.ReciprocityTheoremAssembly.Bas D m) := by
  obtain ⟨⟨m, ⟨e⟩⟩, -⟩ := hS B D ⟨⊥, inferInstance⟩
  let L : ArtinGalois.ReciprocityTheoremAssembly.PadicIntPower B.p (m + D.r) ≃ₜ* WeightGroup D × Dg D :=
    { toFun := fun y => (e.symm (.ofAdd fun i => y.toAdd (Fin.castAdd D.r i)), .ofAdd fun i => y.toAdd (Fin.natAdd m i))
      invFun := fun w => .ofAdd (Fin.append (e w.1).toAdd w.2.toAdd)
      left_inv := fun y => by
        apply Multiplicative.toAdd.injective
        simp [Fin.append_castAdd_natAdd]
      right_inv := fun w => by simp
      map_mul' := fun x y => Prod.ext
        (show e.symm _ = _ * _ from (map_mul e.symm _ _)) rfl
      continuous_toFun := by
        refine Continuous.prodMk (e.symm.continuous.comp ?_) ?_
        · exact continuous_ofAdd.comp (continuous_pi fun i => (continuous_apply _).comp continuous_toAdd)
        · exact continuous_ofAdd.comp (continuous_pi fun i => (continuous_apply _).comp continuous_toAdd)
      continuous_invFun := by
        refine continuous_ofAdd.comp (continuous_pi fun i => ?_)
        refine Fin.addCases (fun a => ?_) (fun a => ?_) i
        · simp only [Fin.append_left]
          exact (continuous_apply _).comp (continuous_toAdd.comp (e.continuous.comp continuous_fst))
        · simp only [Fin.append_right]
          exact (continuous_apply _).comp (continuous_toAdd.comp continuous_snd) }
  refine ⟨m + D.r, ⟨⟨L, Set.range (Fin.natAdd m), fun y => ?_⟩⟩⟩
  show e.symm _ = 1 ↔ _
  rw [map_eq_one_iff e.symm e.symm.injective]
  constructor
  · intro h i hi
    induction i using Fin.addCases with
    | left a => exact congrFun (congrArg Multiplicative.toAdd h) a
    | right a => exact absurd (Set.mem_range_self a) hi
  · intro h
    apply Multiplicative.toAdd.injective
    funext a
    refine h _ ?_
    rintro ⟨b, hb⟩
    have := congrArg Fin.val hb
    simp at this
    omega

theorem gal_anti {k l : Fld} (h : k ≤ l) : DworkFamily.St.Gal l ≤ DworkFamily.St.Gal k := IntermediateField.fixingSubgroup_le h

theorem fin_values {p : ℕ} [Fact p.Prime] {k : Fld} {ρ : DworkFamily.St.Rep p 1} (h : DworkFamily.St.IsRep k ρ) :
    ∃ E : IntermediateField ℚ_[p] (Ql p), FiniteDimensional ℚ_[p] E ∧ ∀ g ∈ DworkFamily.St.Gal k, (ρ g).val 0 0 ∈ E := by
  obtain ⟨E, fd, hE⟩ := AutomorphicRepresentationsGL.LB.def_fld h
  exact ⟨E, fd, fun g hg => hE g hg 0 0⟩

theorem Oof_mem {Ep : IntermediateField ℚ_[B.p] (Ql B.p)} {x : Ql B.p} (h : x ∈ Ep) (hx : ‖x‖ ≤ 1) : x ∈ Oof B Ep := by
  refine ⟨h, ?_⟩
  show Valued.v x ≤ 1
  rw [← NNReal.coe_le_coe, PadicAlgCl.valuation_coe, NNReal.coe_one]
  exact hx

theorem exists_big (Δ : ArtinGalois.ReciprocityTheoremAssembly.FamilySystemData B) (c : Coef B) (T : Finset (PadicAlgCl B.p)) :
    ∃ c', ArtinGalois.ReciprocityTheoremAssembly.Big Δ c' ∧ c.Ep ≤ c'.Ep ∧ ∀ x ∈ T, x ∈ c'.Ep := by
  classical
  obtain ⟨E, fd, hE⟩ := fin_values Δ.d8.hψ.1
  have := c.fin
  let A : IntermediateField ℚ_[B.p] (Ql B.p) := IntermediateField.adjoin ℚ_[B.p] (T : Set (Ql B.p))
  have : FiniteDimensional ℚ_[B.p] A :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  refine ⟨⟨c.Ep ⊔ E ⊔ A, inferInstance⟩, ?_, le_sup_left.trans le_sup_left,
    fun x hx => le_sup_right (a := c.Ep ⊔ E) (IntermediateField.subset_adjoin _ _ hx)⟩
  rintro D F ⟨hD, hF, -⟩ g hg
  obtain ⟨hψ, -, -, hM, -⟩ := hF
  have hkk : D.kk = Δ.d7.kk := hD.2.2.1
  have hg' : g ∈ DworkFamily.St.Gal Δ.d7.frakKCompositumM := by
    refine gal_anti ?_ hg
    show Δ.d7.kk ⊔ Δ.d6.M ≤ _
    rw [hM, ← hkk]
    exact sup_le (D.hkk.trans le_sup_left) (le_sup_right.trans le_sup_right)
  rw [hψ]
  refine Oof_mem (le_sup_left (b := A) (le_sup_right (a := c.Ep) (hE g hg'))) ?_
  have h1 : ‖(Δ.d8.ψ g).val 0 0 - 1‖ < 1 := Δ.d8.hψ.2.1 g hg'
  calc ‖(Δ.d8.ψ g).val 0 0‖ = ‖((Δ.d8.ψ g).val 0 0 - 1) + 1‖ := by rw [sub_add_cancel]
    _ ≤ max ‖(Δ.d8.ψ g).val 0 0 - 1‖ ‖(1 : Ql B.p)‖ := IsUltrametricDist.norm_add_le_max _ _
    _ ≤ 1 := max_le h1.le norm_one.le

end ArtinGaloisProofs.rk_coord
