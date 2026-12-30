import Gln.ArtinConjecture.GaloisFields.TraceFormula.KernelUnfolding.CocycleInjective
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory
open scoped Classical ComplexConjugate Pointwise
noncomputable section
namespace ArtinGaloisProofs.MeanTestUnfolding
open ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.SliceCentralCharacter DworkFamily.St ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding Matrix

section orbA
variable {k : Fld} [NumberField k] [IsCMField k] {N : ℕ}

def ιG (k : Fld) [NumberField k] [IsCMField k] (N : ℕ) : GL (Fin N) k →* RamanujanSelberg.G k N :=
  GeneralLinearGroup.map (algebraMap k (RamanujanSelberg.Ad k))

theorem ιG_inj : Function.Injective (ιG k N) := by
  intro a b h
  refine Units.ext (Matrix.ext fun i j => ?_)
  have := congrArg (fun x : RamanujanSelberg.G k N => x.val i j) h
  exact AdeleRing.algebraMap_injective (𝓞 k) k (by simpa [ιG] using this)

theorem mem_rationalPoints_iff {x : RamanujanSelberg.G k N} : x ∈ RationalGeneralLinear k N ↔ ∃ γ, ιG k N γ = x := Iff.rfl

theorem bar_ι (g : GlobalChoices k) (γ : GL (Fin N) k) : g.bar (ιG k N γ) = ιG k N (sgG k N γ) := by
  ext i j
  simp only [GlobalChoices.bar, ιG, GeneralLinearGroup.map_apply, val_conjGL, Matrix.map_apply, RingEquiv.toRingHom_eq_coe,
    RingHom.coe_coe, complexConjHom_apply]
  exact g.hc.2 _

theorem rationalEmbedding_scalarGL (w : kˣ) : ιG k N (dk k N w) = RamanujanSelberg.blockScalarDiagonal N (Units.map (algebraMap k (RamanujanSelberg.Ad k)).toMonoidHom w) := by
  ext i j
  simp only [ιG, GeneralLinearGroup.map_apply, val_scalarGL_apply]
  simp [RamanujanSelberg.blockScalarDiagonal, Matrix.diagonal_apply, Fin.is_lt]
  split_ifs <;> simp_all

theorem act_ι (g : GlobalChoices k) (γ : GL (Fin N) k) : g.act 1 (ιG k N γ) = ιG k N (InvMulTwistCocycle γ) := by
  simp only [GlobalChoices.act, bar_ι, InvMulTwistCocycle, map_mul, map_inv, mul_one]

theorem inS_rationalEmbedding_iff_mul_conjGL_eq_one (g : GlobalChoices k) (t : GL (Fin N) k) : g.InAdelicSymmetricSpace (ιG k N t) ↔ t * sgG k N t = 1 := by
  simp only [GlobalChoices.InAdelicSymmetricSpace, bar_ι, ← map_mul]
  constructor
  · intro h; exact ιG_inj (by rw [h, map_one])
  · intro h; rw [h, map_one]

theorem rationalEmbedding_mul_scalarGL_mem_sup_centre (g : GlobalChoices k) (a : GL (Fin N) k) (ha : sgG k N a = a) (w : kˣ) :
    ιG k N (a * dk k N w) ∈ (RationalGeneralLinear k N ⊓ ConjugationFixedSubgroup g N) ⊔ RationalScalarSubgroup N := by
  rw [map_mul]
  refine Subgroup.mul_mem _ (Subgroup.mem_sup_left ⟨⟨a, rfl⟩, ?_⟩) (Subgroup.mem_sup_right (Subgroup.subset_closure ⟨w, rationalEmbedding_scalarGL w⟩))
  show g.bar (ιG k N a) = ιG k N a
  rw [bar_ι, ha]

theorem exists_fixed_mul_scalarGL_of_mem_sup_centre (g : GlobalChoices k) (h : RamanujanSelberg.G k N) (hh : h ∈ (RationalGeneralLinear k N ⊓ ConjugationFixedSubgroup g N) ⊔ RationalScalarSubgroup N) :
    ∃ (a : GL (Fin N) k) (w : kˣ), sgG k N a = a ∧ h = ιG k N (a * dk k N w) := by
  let Zr : Subgroup (RamanujanSelberg.G k N) := ((ιG k N).comp (dk k N)).range
  have hZn : Zr.Normal := ⟨fun n hn x => by
    obtain ⟨w, rfl⟩ := hn
    refine ⟨w, ?_⟩
    simp only [MonoidHom.comp_apply, rationalEmbedding_scalarGL]
    rw [← adelicScalar_comm_centre, mul_assoc, mul_inv_cancel, mul_one]⟩
  have hle : RationalScalarSubgroup (k := k) N ≤ Zr := by
    rw [RationalScalarSubgroup, Subgroup.closure_le]
    rintro x ⟨z, rfl⟩
    exact ⟨z, by simp only [MonoidHom.comp_apply, rationalEmbedding_scalarGL]⟩
  have hh' : h ∈ (RationalGeneralLinear k N ⊓ ConjugationFixedSubgroup g N) ⊔ Zr := sup_le_sup_left hle _ hh
  obtain ⟨y, ⟨⟨a, rfl⟩, hyF⟩, z, ⟨w, rfl⟩, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 hh'
  refine ⟨a, w, ?_, by simp only [MonoidHom.comp_apply, map_mul]; rfl⟩
  have : g.bar (ιG k N a) = ιG k N a := hyF
  rw [bar_ι] at this
  exact ιG_inj this
end orbA
end ArtinGaloisProofs.MeanTestUnfolding
