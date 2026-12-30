import Gln.ArtinConjecture.GaloisFields.Statements.PrincipalSeries.GeneralisedEigenspace
import Gln.ArtinConjecture.GaloisFields.PadicGroups.JacquetModules.BlockWeight
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.IwasawaDecomposition
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.LocalHeckeOperators
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical Pointwise Matrix
noncomputable section
namespace ArtinGaloisProofs.JacquetEigenFiniteDim
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB LocalHarmonicAnalysis.Jac ArtinGalois.PrincipalSeriesJacquet

variable {x : LocalCorrespondence.LF} {n : ℕ}

def vectorStabilizer₈ {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] (π : Representation ℂ G V) (a : V) : Subgroup G where
  carrier := {g | π g a = a}
  one_mem' := by simp
  mul_mem' := fun {g h} hg hh => by
    show π (g * h) a = a
    rw [map_mul, Module.End.mul_apply, hh, hg]
  inv_mem' := fun {g} hg => by
    show π g⁻¹ a = a
    conv_lhs => rw [← (show π g a = a from hg)]
    simp

variable (C : Fin n → (x.Kˣ →* ℂˣ))

theorem isOpen_stabilizer_rr_of_mem_principalSeries {f : GL (Fin n) x.K → ℂ} (hf : f ∈ PS C) :
    IsOpen (vectorStabilizer₈ (rr (x := x) (n := n)) f : Set (GL (Fin n) x.K)) := by
  unfold PS at hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
    convert hf.1 using 1
    ext k
    exact funext_iff
  | zero =>
    convert isOpen_univ using 1
    ext k
    simp [vectorStabilizer₈]
  | add a b _ _ ha hb =>
    refine Subgroup.isOpen_mono (H₁ := vectorStabilizer₈ rr a ⊓ vectorStabilizer₈ rr b) (fun k hk => ?_) (ha.inter hb)
    show rr k (a + b) = a + b
    rw [map_add, hk.1, hk.2]
  | smul c a _ ha =>
    refine Subgroup.isOpen_mono (H₁ := vectorStabilizer₈ rr a) (fun k hk => ?_) ha
    show rr k (c • a) = c • a
    rw [map_smul, hk]

theorem law {f : GL (Fin n) x.K → ℂ} (hf : f ∈ PS C) (b g : GL (Fin n) x.K) (hb : b.val.BlockTriangular id) :
    f (b * g) = (∏ k : Fin n, cK (C k) (b.val k k) *
      (‖b.val k k‖ : ℂ) ^ (((n : ℂ) - 1 - 2 * (k.val : ℂ)) / 2)) * f g := by
  unfold PS at hf
  induction hf using Submodule.span_induction with
  | mem f hf => exact hf.2 b g hb
  | zero => simp
  | add a c _ _ ha hc => simp only [Pi.add_apply, ha, hc]; ring
  | smul c a _ ha => simp only [Pi.smul_apply, smul_eq_mul, ha]; ring

theorem iwasawa (g : GL (Fin n) (Fv x.F x.v)) : ∃ b : GL (Fin n) (Fv x.F x.v),
    b.val.BlockTriangular id ∧ b⁻¹ * g ∈ IntegralGLSubgroup x.v (Fin n) := by
  obtain ⟨k, hk, H⟩ := exists_upper g n
  refine ⟨g * k, fun i j hij => H i j hij (by omega), ?_⟩
  simpa using inv_mem hk

theorem admis (h : Stab (PS C)) : SymplecticTransfer.Admis (H := GL (Fin n) (Fv x.F x.v)) (restrictedRightTranslation (PS C) h) := by
  refine ⟨fun f => ?_, fun J hJ => ?_⟩
  · convert isOpen_stabilizer_rr_of_mem_principalSeries C f.2 using 1
    ext k
    exact Subtype.ext_iff
  · obtain ⟨T, -, hT⟩ := cover_cosets hJ (integralGLSubgroup_compact (v := x.v) (ι := Fin n))
    refine ⟨fx (restrictedRightTranslation (PS C) h) J, ?_, fun f hf => hf⟩
    let L : fx (restrictedRightTranslation (PS C) h) J →ₗ[ℂ] (T → ℂ) :=
      { toFun := fun f t => (f.1.1 : GL (Fin n) x.K → ℂ) t.1
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    refine FiniteDimensional.of_injective L fun f f' hf => ?_
    refine Subtype.ext (Subtype.ext (funext fun g => ?_))
    obtain ⟨b, hb, hk⟩ := iwasawa g
    obtain ⟨t, ht, hj⟩ := hT _ hk
    have h1 : f.1.1 (b * t * (t⁻¹ * (b⁻¹ * g))) = f.1.1 (b * t) :=
      congrFun (congrArg Subtype.val (f.2 _ hj)) (b * t)
    have h2 : b * t * (t⁻¹ * (b⁻¹ * g)) = g := by group
    rw [h2] at h1
    have h4 : f'.1.1 (b * t * (t⁻¹ * (b⁻¹ * g))) = f'.1.1 (b * t) :=
      congrFun (congrArg Subtype.val (f'.2 _ hj)) (b * t)
    rw [h2] at h4
    have h3 : f.1.1 t = f'.1.1 t := congrFun hf ⟨t, ht⟩
    rw [h1, h4, law C f.1.2 b t hb, law C f'.1.2 b t hb, h3]

theorem finiteDimensional_jacquetEigenspaceRep {V : Type} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin n) (Fv x.F x.v)) V)
    (ha : SymplecticTransfer.Admis π) (i : ℕ) (χ : x.K →*₀ ℂ) : FiniteDimensional ℂ (JacquetEigenspaceOfRep (x := x) (n := n) π i χ) := by
  let μ := ArtinGaloisProofs.JacquetAdmissibility.wt n i
  let Dm := ArtinGaloisProofs.JacquetAdmissibility.D x n
  have hcv : cv π (Dm.U μ) = UnipotentCoinvariantKernel (x := x) (n := n) π i := by
    refine le_antisymm (coinvariantsKer_le₂ fun a ha ξ => ?_) (Submodule.span_le.2 ?_)
    · obtain ⟨u, rfl⟩ := ArtinGaloisProofs.JacquetAdmissibility.mem_U.1 ha
      exact Submodule.subset_span ⟨u, ξ, rfl⟩
    · rintro _ ⟨u, a, rfl⟩
      exact action_sub_mem_coinvariantsKer (ArtinGaloisProofs.JacquetAdmissibility.mem_U.2 ⟨u, rfl⟩) a
  let E : JacquetModuleOfRep (x := x) (n := n) π i ≃ₗ[ℂ] V ⧸ cv π (Dm.U μ) := Submodule.quotEquivOfEq _ _ hcv.symm
  have hE : ∀ a : V, E (Submodule.Quotient.mk a) = Submodule.Quotient.mk a :=
    fun a => Submodule.quotEquivOfEq_mk _ _ hcv.symm a
  by_cases h0 : ∃ a : V, (Submodule.Quotient.mk a : JacquetModuleOfRep (x := x) (n := n) π i) ≠ 0 ∧
      ∀ l ∈ ArtinGalois.CyclicBaseChangeInputs.IntegralLeviSubgroup (x := x) (n := n) i,
        (Submodule.Quotient.mk (π l a) : JacquetModuleOfRep (x := x) (n := n) π i) =
          χ (ArtinGalois.CyclicBaseChangeInputs.secondBlockDet i l) • Submodule.Quotient.mk a
  · obtain ⟨a₀, ha₀, hl₀⟩ := h0
    let J : Subgroup (Dm.L μ) := (vectorStabilizer₈ π a₀ ⊓ RamanujanSelberg.KO x.v n).comap (Dm.L μ).subtype
    have hKO : IsOpen (RamanujanSelberg.KO x.v n : Set (GL (Fin n) (Fv x.F x.v))) := by
      rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]
      exact SymplecticTransfer.integralGLSubgroup_open
    have hJ : IsOpen (J : Set (Dm.L μ)) := ((ha.1 a₀).inter hKO).preimage continuous_subtype_val
    have hadm : SymplecticTransfer.Admis (Dm.jac π μ) := Dm.jac_adm ha (by trivial)
    have hfd := SymplecticTransfer.LB.fd_adm hadm hJ
    have hle : (JacquetEigenspaceOfRep (x := x) (n := n) π i χ).map
        (E : JacquetModuleOfRep (x := x) (n := n) π i →ₗ[ℂ] V ⧸ cv π (Dm.U μ)) ≤ fx (Dm.jac π μ) J := by
      rw [Submodule.map_le_iff_le_comap, JacquetEigenspaceOfRep, Submodule.span_le]
      rintro _ ⟨a, rfl, ha'⟩ l hl
      have hlo : (l : GL (Fin n) (Fv x.F x.v)) ∈ ArtinGalois.CyclicBaseChangeInputs.IntegralLeviSubgroup (x := x) (n := n) i :=
        Subgroup.subset_closure ⟨ArtinGaloisProofs.JacquetAdmissibility.mem_L l.2, hl.2⟩
      have hχ : χ (ArtinGalois.CyclicBaseChangeInputs.secondBlockDet i (l : GL (Fin n) (Fv x.F x.v))) = 1 := by
        have := hl₀ _ hlo
        rw [show π l.1 a₀ = a₀ from hl.1] at this
        exact smul_left_injective ℂ ha₀ (this.symm.trans (one_smul ℂ _).symm)
      have h2 := ha' _ hlo
      rw [hχ, one_smul] at h2
      have h3 := congrArg E h2
      simp only [hE] at h3
      show Dm.jac π μ l (E (Submodule.Quotient.mk a)) = E (Submodule.Quotient.mk a)
      rw [hE]
      exact h3
    have : FiniteDimensional ℂ ((JacquetEigenspaceOfRep (x := x) (n := n) π i χ).map
        (E : JacquetModuleOfRep (x := x) (n := n) π i →ₗ[ℂ] V ⧸ cv π (Dm.U μ))) :=
      Submodule.finiteDimensional_of_le hle
    exact (E.submoduleMap (JacquetEigenspaceOfRep (x := x) (n := n) π i χ)).symm.finiteDimensional
  · push Not at h0
    have : JacquetEigenspaceOfRep (x := x) (n := n) π i χ = ⊥ := by
      rw [JacquetEigenspaceOfRep, Submodule.span_eq_bot]
      rintro _ ⟨a, rfl, ha'⟩
      by_contra hne
      obtain ⟨l, hl, hne'⟩ := h0 a hne
      exact hne' (ha' l hl)
    rw [this]
    infer_instance

end ArtinGaloisProofs.JacquetEigenFiniteDim

theorem ArtinGalois.PrincipalSeriesJacquet.principalSeriesEigenspaceFinite_holds : ArtinGalois.PrincipalSeriesJacquet.PrincipalSeriesEigenspaceFinite := by
  unfold ArtinGalois.PrincipalSeriesJacquet.PrincipalSeriesEigenspaceFinite
  intro x n C h i c ϖ χ _ _ _ A B
  have := ArtinGaloisProofs.JacquetEigenFiniteDim.finiteDimensional_jacquetEigenspaceRep _ (ArtinGaloisProofs.JacquetEigenFiniteDim.admis C h) i χ
  exact Submodule.finiteDimensional_of_le (S₂ := ArtinGalois.PrincipalSeriesJacquet.JacquetEigenspaceOfRep (ArtinGalois.PrincipalSeriesJacquet.restrictedRightTranslation (ArtinGalois.PrincipalSeriesJacquet.PS C) h) i χ)
    (Submodule.span_le.2 fun y hy => hy.1)
