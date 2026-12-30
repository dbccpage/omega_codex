import Gln.ArtinConjecture.GaloisFields.Statements.LocalLemmas.JacquetModules
import Gln.ArtinConjecture.GaloisFields.PadicGroups.JacquetModules.BlockWeight
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.LocalHeckeOperators
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical Pointwise Matrix
noncomputable section
namespace ArtinGaloisProofs.JacquetAdmissibility
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB LocalHarmonicAnalysis.Jac

variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem stab_open (σ : LocalCorrespondence.Irr x n) (a : σ.V) :
    IsOpen ((stab σ a ⊓ RamanujanSelberg.KO x.v n : Subgroup _) : Set (GL (Fin n) (Fv x.F x.v))) := by
  refine (σ.smooth a).inter ?_
  rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]
  exact SymplecticTransfer.integralGLSubgroup_open

theorem jacAdm (σ : LocalCorrespondence.Irr x n) (i : ℕ) (χ : x.K →*₀ ℂ) :
    FiniteDimensional ℂ (ArtinGalois.CyclicBaseChangeInputs.JacquetModuleEigenspace σ i χ) := by
  let μ := wt n i
  let Dm := D x n
  let π : Representation ℂ (GL (Fin n) (Fv x.F x.v)) σ.V := σ.π
  let E : ArtinGalois.CyclicBaseChangeInputs.Jac σ i ≃ₗ[ℂ] σ.V ⧸ cv π (Dm.U μ) :=
    Submodule.quotEquivOfEq _ _ (blockWeight_value_eq σ i).symm
  have hE : ∀ a : σ.V, E (Submodule.Quotient.mk a) = Submodule.Quotient.mk a :=
    fun a => Submodule.quotEquivOfEq_mk _ _ (blockWeight_value_eq σ i).symm a
  by_cases h0 : ∃ a : σ.V, (Submodule.Quotient.mk a : ArtinGalois.CyclicBaseChangeInputs.Jac σ i) ≠ 0 ∧
      ∀ l ∈ ArtinGalois.CyclicBaseChangeInputs.IntegralLeviSubgroup (x := x) (n := n) i,
        (Submodule.Quotient.mk (σ.π l a) : ArtinGalois.CyclicBaseChangeInputs.Jac σ i) =
          χ (ArtinGalois.CyclicBaseChangeInputs.secondBlockDet i l) • Submodule.Quotient.mk a
  · obtain ⟨a₀, ha₀, hl₀⟩ := h0
    let J : Subgroup (Dm.L μ) := (stab σ a₀ ⊓ RamanujanSelberg.KO x.v n).comap (Dm.L μ).subtype
    have hJ : IsOpen (J : Set (Dm.L μ)) := (stab_open σ a₀).preimage continuous_subtype_val
    have hadm : SymplecticTransfer.Admis (Dm.jac π μ) := Dm.jac_adm (admis' σ) (by trivial)
    have hfd := SymplecticTransfer.LB.fd_adm hadm hJ
    have hle : (ArtinGalois.CyclicBaseChangeInputs.JacquetModuleEigenspace σ i χ).map (E : ArtinGalois.CyclicBaseChangeInputs.Jac σ i →ₗ[ℂ] σ.V ⧸ cv π (Dm.U μ)) ≤
        fx (Dm.jac π μ) J := by
      rw [Submodule.map_le_iff_le_comap, ArtinGalois.CyclicBaseChangeInputs.JacquetModuleEigenspace, Submodule.span_le]
      rintro _ ⟨a, rfl, ha⟩ l hl
      have hlo : (l : GL (Fin n) (Fv x.F x.v)) ∈ ArtinGalois.CyclicBaseChangeInputs.IntegralLeviSubgroup (x := x) (n := n) i :=
        Subgroup.subset_closure ⟨mem_L l.2, hl.2⟩
      have hχ : χ (ArtinGalois.CyclicBaseChangeInputs.secondBlockDet i (l : GL (Fin n) (Fv x.F x.v))) = 1 := by
        have := hl₀ _ hlo
        rw [show σ.π l.1 a₀ = a₀ from hl.1] at this
        exact smul_left_injective ℂ ha₀ (this.symm.trans (one_smul ℂ _).symm)
      have h2 := ha _ hlo
      rw [hχ, one_smul] at h2
      have h3 := congrArg E h2
      simp only [hE] at h3
      show Dm.jac π μ l (E (Submodule.Quotient.mk a)) = E (Submodule.Quotient.mk a)
      rw [hE]
      exact h3
    have : FiniteDimensional ℂ ((ArtinGalois.CyclicBaseChangeInputs.JacquetModuleEigenspace σ i χ).map
        (E : ArtinGalois.CyclicBaseChangeInputs.Jac σ i →ₗ[ℂ] σ.V ⧸ cv π (Dm.U μ))) :=
      Submodule.finiteDimensional_of_le hle
    exact (E.submoduleMap (ArtinGalois.CyclicBaseChangeInputs.JacquetModuleEigenspace σ i χ)).symm.finiteDimensional
  · push Not at h0
    have : ArtinGalois.CyclicBaseChangeInputs.JacquetModuleEigenspace σ i χ = ⊥ := by
      rw [ArtinGalois.CyclicBaseChangeInputs.JacquetModuleEigenspace, Submodule.span_eq_bot]
      rintro _ ⟨a, rfl, ha⟩
      by_contra hne
      obtain ⟨l, hl, hne'⟩ := h0 a hne
      exact hne' (ha l hl)
    rw [this]
    infer_instance

end ArtinGaloisProofs.JacquetAdmissibility

theorem ArtinGalois.ParahoricJacquetModule.jacAdm_holds : ArtinGalois.ParahoricJacquetModule.JacAdm :=
  fun _ _ i σ χ => ArtinGaloisProofs.JacquetAdmissibility.jacAdm σ i χ
