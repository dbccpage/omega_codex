import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.DatumConstruction
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.LevelCondition
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.Torsion
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.PlaceRepresentatives
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.SystemOfLevels
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.CoefficientTransport
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.IsotypicSpan
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.DatumStatements
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.TypeToForm
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.MembershipDescent
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.WeightsExist
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.CyclicDivisionAlgebra
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.AbstractAutomorphicData
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.CuspidalSupport
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.LocalFieldParahorics
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.AbstractDatum
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.GaloisConjugacy
import Gln.Functoriality.SmallRank.HeckeAlgebras.CongruenceInterpolation.SphericalAtGoodPlaces
import Gln.Functoriality.SmallRank.PadicGroups.JacquetModules.CuspidalSupport
import Gln.Functoriality.SmallRank.PadicGroups.PrincipalSeries.JacquetModuleEigenvalues
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.WeakProductRanks
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.UnramifiedCharacters
import Gln.Functoriality.SmallRank.HeckeAlgebras.AutomorphicSystems.SemilinearJointEigenvector
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingRings.TypeEquationsFromCongruences
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.SmallIwahoriLevels
import Gln.Functoriality.SmallRank.HeckeAlgebras.AutomorphicSystems.UnlinkedSupports
import Gln.Functoriality.SmallRank.HeckeAlgebras.AutomorphicSystems.GoodPlaces
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.IdempotentFactorisation
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.IwahoriRestriction
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.SphericalHeckeOperators
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.SegmentTwistSupports
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.PowerSumsTriangularMatrices
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.Main
import Gln.Functoriality.SmallRank.GaloisRepresentations.PolarisedDeformations.PointsAsLifts
section

set_option backward.isDefEq.respectTransparency false

namespace TameTaylorWilesSystems
namespace T
theorem unitaryDatumExists_of_local_transfer (hU : UnitaryBaseChange.UnitaryBaseChangeAscent) (hD : UnitaryBaseChange.UnitaryBaseChangeDescent) (hJ : SimpleTraceFormula.LocalJacquetLanglandsTransfer) (hLo : PolarisedDeformation.K.Lo) : DefiniteUnitaryDatumExists :=
  UnitaryDatumConstruction₂.unitaryDatumExists_of_components UnitaryDatumConstruction₂.placesAndPrimesCM_holds UnitaryDatumConstruction₂.dict exB highestWeightDatumExists₂ soft2 hJ UnitaryDatumConstruction₂.lat UnitaryDatumConstruction₂.tors UnitaryDatumConstruction₂.coef (UnitaryDatumConstruction₂.unitaryDatumSpanning₂ hU soft3' soft4'')
    UnitaryDatumConstruction₂.locP (UnitaryDatumConstruction₂.globP hJ) UnitaryDatumConstruction₂.unitaryDatumMembership (UnitaryDatumConstruction₂.unitaryDatumDescent hD hLo)
end T
end TameTaylorWilesSystems

end
section

open scoped Matrix NumberField
open IsDedekindDomain
open SymplecticTransfer SymplecticTransfer.LB

namespace TameTaylorWilesSystems
noncomputable section
namespace P1
open IwahoriCharacters IntegralUnitriangular₂ DoubleCosetRepresentatives₅ ParahoricBlocks

theorem exists_e {G V : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (hs : Smooth ρ) (I J : Subgroup G) (hI : IsCompact (I : Set G)) (ψ : G → ℂ)
    (h1 : ψ 1 = 1) (hm : ∀ x ∈ I, ∀ y ∈ I, ψ (x * y) = ψ x * ψ y) (hJo : IsOpen (J : Set G))
    (hJ1 : ∀ g ∈ J, ψ g = 1) :
    ∃ e : V →ₗ[ℂ] V, (∀ u ∈ I, ∀ x, e (ρ u x) = ψ u • e x) ∧ ∀ y, (∀ u ∈ I, ρ u y = ψ u • y) → e y = y := by
  have hinv : ∀ k : I, ψ (k : G) * ψ ((k : G)⁻¹) = 1 := fun k => by
    rw [← hm _ k.2 _ (I.inv_mem k.2), mul_inv_cancel, h1]
  let η : I →* ℂˣ :=
    { toFun := fun k => ⟨ψ ((k : G)⁻¹), ψ (k : G), by rw [mul_comm]; exact hinv k, hinv k⟩
      map_one' := Units.ext (by simp [h1])
      map_mul' := fun x y => Units.ext (by
        simp only [Subgroup.coe_mul, mul_inv_rev, Units.val_mul]
        rw [hm _ (I.inv_mem y.2) _ (I.inv_mem x.2), mul_comm]) }
  let σ : Representation ℂ I V := LocalHarmonicAnalysis.Jac.tw (ρ.comp I.subtype) η
  have hσ : ∀ (k : I) x, σ k x = ψ ((k : G)⁻¹) • ρ k x := fun k x => rfl
  have hsm : Smooth σ := fun x => by
    let H : Subgroup I :=
      { carrier := {k | σ k x = x}
        one_mem' := by simp
        mul_mem' := fun {p q} hp hq => by
          show σ (p * q) x = x
          rw [map_mul, Module.End.mul_apply, show σ q x = x from hq, show σ p x = x from hp]
        inv_mem' := fun {p} hp => by
          show σ p⁻¹ x = x
          conv_lhs => rw [← show σ p x = x from hp]
          rw [← Module.End.mul_apply, ← map_mul]; simp }
    have hU : IsOpen {k : I | (k : G) ∈ (J : Set G) ∩ {g | ρ g x = x}} :=
      (hJo.inter (hs x)).preimage continuous_subtype_val
    have : (H : Set I) ∈ nhds (1 : I) := Filter.mem_of_superset (hU.mem_nhds (by simp [J.one_mem])) fun k hk => by
      show σ k x = x
      rw [hσ, show ρ k x = x from hk.2, hJ1 _ (J.inv_mem hk.1), one_smul]
    exact Subgroup.isOpen_of_mem_nhds H this
  haveI : CompactSpace I := isCompact_iff_compactSpace.1 hI
  have hT : IsCompact ((⊤ : Subgroup I) : Set I) := by simpa using isCompact_univ
  refine ⟨LocalHarmonicAnalysis.Jac.ej hsm hT, fun u hu x => ?_, fun y hy => ?_⟩
  · have := LocalHarmonicAnalysis.Jac.ej_apply_translate hsm hT (j := (⟨u, hu⟩ : I)) trivial x
    rw [hσ, map_smul] at this
    rw [← this, smul_smul]
    have e := hinv ⟨u, hu⟩
    simp only at e
    rw [e, one_smul]
  · refine LocalHarmonicAnalysis.Jac.ej_eq_self_of_mem_fx hsm hT fun k _ => ?_
    rw [hσ, hy _ k.2, smul_smul, mul_comm, hinv, one_smul]

variable {K : CharactersWithLocalConditions.Fld} [NumberField K] {v : HeightOneSpectrum (𝓞 K)} {a : ℕ}

theorem blockDet_val_eq_diag (g : Gv v a) (i : Fin a) : blockDet v (fun i : Fin a => i.val) i.val g = g.val i i := by
  have : Subsingleton {k : Fin a // k.val = i.val} := ⟨fun p q => Subtype.ext (Fin.ext (p.2.trans q.2.symm))⟩
  rw [blockDet, Matrix.det_eq_elem_of_subsingleton _ (⟨i, rfl⟩ : {k : Fin a // k.val = i.val})]
  rfl

theorem principalCongruenceSubgroupGL_le_iwahori : PrincipalCongruenceSubgroupGL v (Fin a) 1 ≤ IwahoriSubgroup₃ v a := fun g hg => by
  have hk := (mem_principalCongruenceSubgroupGL_iff.1 hg).1
  rw [← UnitaryFormTowers.maximalCompact_eq_integralGL₃] at hk
  have hc := (mem_principalCongruenceSubgroupGL_iff.1 hg).2
  refine (memIw ParahoricHeckeTheory.finIdx).2 ⟨fun i j => ⟨(UnitaryFormTowers.mem_maximalCompact_iff₃.1 hk).1 i j, (UnitaryFormTowers.mem_maximalCompact_iff₃.1 hk).2 i j⟩, fun i j hij => ?_⟩
  have := hc i j
  rw [Matrix.sub_apply, Matrix.one_apply_ne hij.ne', sub_zero, pow_one] at this
  exact (UnitaryFormTowers.norm_lt_one_iff_valued_lt_one₂ _).1 (this.trans_lt (inv_residueCard_lt_one₂ v))

theorem blockCharacter_eq_one_of_mem_principalCongruence {χ : Fin a → Fv v → ℂ} (hχ : ∀ j, IsTameChar v (χ j)) {g : Gv v a} (hg : g ∈ PrincipalCongruenceSubgroupGL v (Fin a) 1) :
    chB v (fun i => i.val) χ g = 1 := by
  refine Finset.prod_eq_one fun j _ => ?_
  rw [blockDet_val_eq_diag]
  refine (hχ j).2.2 _ ((UnitaryFormTowers.norm_lt_one_iff_valued_lt_one₂ _).1 ?_)
  have := (mem_principalCongruenceSubgroupGL_iff.1 hg).2 j j
  rw [Matrix.sub_apply, Matrix.one_apply_eq, pow_one] at this
  exact this.trans_lt (inv_residueCard_lt_one₂ v)

theorem isCompact_iwahoriSubgroup₄ : IsCompact (IwahoriSubgroup₃ v a : Set (Gv v a)) := by
  have ho : IsOpen (IwahoriSubgroup₃ v a : Set (Gv v a)) := Subgroup.isOpen_mono principalCongruenceSubgroupGL_le_iwahori (principalCongruenceSubgroupGL_open 1)
  refine integralGLSubgroup_compact.of_isClosed_subset (Subgroup.isClosed_of_isOpen _ ho) ?_
  rw [← UnitaryFormTowers.maximalCompact_eq_integralGL₃]
  exact UnitaryFormTowers.parahoric_le_integral _

end P1
end
end TameTaylorWilesSystems
end
section

open scoped Matrix NumberField
open IsDedekindDomain
open SymplecticTransfer SymplecticTransfer.LB

namespace TameTaylorWilesSystems
noncomputable section
namespace P1
open IwahoriCharacters IntegralUnitriangular₂ DoubleCosetRepresentatives₅ ParahoricBlocks
variable {K : CharactersWithLocalConditions.Fld} [NumberField K] {v : HeightOneSpectrum (𝓞 K)} {a : ℕ}

def IsUpperUnitriangularMatrix₂ (g : Matrix (Fin a) (Fin a) (Fv v)) : Prop := (∀ i j, j < i → g i j = 0) ∧ ∀ i, g i i = 1

theorem isUpperUnitriangularMatrix_mul {g h : Matrix (Fin a) (Fin a) (Fv v)} (hg : IsUpperUnitriangularMatrix₂ g) (hh : IsUpperUnitriangularMatrix₂ h) : IsUpperUnitriangularMatrix₂ (g * h) := by
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun k _ => ?_
    rcases lt_or_ge k i with hk | hk
    · rw [hg.1 i k hk, zero_mul]
    · rw [hh.1 k j (lt_of_lt_of_le hij hk), mul_zero]
  · rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · rw [hg.2, hh.2, one_mul]
    · intro k _ hk
      rcases lt_or_gt_of_ne hk with hk | hk
      · rw [hg.1 i k hk, zero_mul]
      · rw [hh.1 k i hk, mul_zero]
    · simp

theorem unitriangular_mem_iwahori_of_mem_doubleCoset {n u d w : Gv v a} (hn : IsUpperUnitriangularMatrix₂ n.val) (hu : u ∈ IwahoriSubgroup₃ v a) (hw : w ∈ IwahoriSubgroup₃ v a)
    (hd : ∀ i j, i ≠ j → d.val i j = 0) (e : n = u * d * w) : n ∈ IwahoriSubgroup₃ v a := by
  obtain ⟨x, hx, hl⟩ := ul ParahoricHeckeTheory.finIdx hu
  obtain ⟨x', hx', hl'⟩ := ul ParahoricHeckeTheory.finIdx (Subgroup.inv_mem _ hw)
  set l := x⁻¹ * u with hldef
  set l' := x'⁻¹ * w⁻¹ with hl'def
  have hb : Matrix.BlockTriangular l.val OrderDual.toDual := fun i j h => hl i j h
  have hb' : Matrix.BlockTriangular l'.val OrderDual.toDual := fun i j h => hl' i j h
  have hbi : Matrix.BlockTriangular (l'⁻¹).val OrderDual.toDual := by
    rw [Matrix.coe_units_inv]; exact Matrix.blockTriangular_inv_of_blockTriangular hb'
  have hbd : Matrix.BlockTriangular d.val OrderDual.toDual := fun i j h => hd i j (ne_of_lt h)
  have e1 : x⁻¹ * n * x' = l * d * l'⁻¹ := by
    rw [e, hldef, hl'def]; group
  have hU : IsUpperUnitriangularMatrix₂ (x⁻¹ * n * x').val :=
    isUpperUnitriangularMatrix_mul (isUpperUnitriangularMatrix_mul ⟨hx.2.1, hx.2.2.1⟩ hn) ⟨hx'.1.1, hx'.1.2.1⟩
  have hL : Matrix.BlockTriangular (l * d * l'⁻¹).val OrderDual.toDual := (hb.mul hbd).mul hbi
  have h1 : x⁻¹ * n * x' = 1 := Units.ext (Matrix.ext fun i j => by
    rcases lt_trichotomy i j with h | h | h
    · rw [Units.val_one, Matrix.one_apply_ne h.ne, e1]; exact hL h
    · subst h; rw [Units.val_one, Matrix.one_apply_eq]; exact hU.2 i
    · rw [Units.val_one, Matrix.one_apply_ne h.ne']; exact hU.1 i j h)
  have h2 : n = x * x'⁻¹ := by
    have : n = x * (x⁻¹ * n * x') * x'⁻¹ := by group
    rw [this, h1, mul_one]
  rw [h2]
  exact (IwahoriSubgroup₃ v a).mul_mem (Nn_le ParahoricHeckeTheory.finIdx hx) ((IwahoriSubgroup₃ v a).inv_mem (Nn_le ParahoricHeckeTheory.finIdx hx'))

variable {Y : Type} [AddCommGroup Y] [Module ℂ Y] {ρ : Representation ℂ (Gv v a) Y} {χ : Fin a → Fv v → ℂ}

theorem mon_zero (hχ : ∀ j, IsTameChar v (χ j)) (hreg : ∀ i j, i ≠ j → ∃ y, Valued.v y = 1 ∧ χ i y ≠ χ j y)
    {e : Y →ₗ[ℂ] Y} (he : ∀ u ∈ IwahoriSubgroup₃ v a, ∀ x, e (ρ u x) = chB v (fun i => i.val) χ u • e x)
    {y : Y} (hy : y ∈ Iso ρ (IwahoriSubgroup₃ v a) (chB v (fun i => i.val) χ)) {w : Gv v a} {p : Equiv.Perm (Fin a)}
    (hw : ∀ i j, i ≠ p j → w.val i j = 0) {j : Fin a} (hj : p j ≠ j) : e (ρ w y) = 0 := by
  obtain ⟨c, hc1, hc⟩ := hreg _ _ hj
  have c0 : c ≠ 0 := fun h => by simp [h] at hc1
  let d : Fin a → (Fv v)ˣ := Function.update 1 (p j) (Units.mk0 c c0)
  have hd : ∀ i, Valued.v (d i : Fv v) = 1 := fun i => by
    by_cases h : i = p j
    · subst h; simpa [d] using hc1
    · simp [d, Function.update_of_ne h]
  have hd' : ∀ i, Valued.v ((d ∘ p) i : Fv v) = 1 := fun i => hd _
  have hs : dgU d * w = w * dgU (d ∘ p) := Units.ext (Matrix.ext fun i k => by
    simp only [Units.val_mul, localDiagonal_val, Matrix.diagonal_mul, Matrix.mul_diagonal, Function.comp]
    by_cases h : i = p k
    · subst h; ring
    · rw [hw i k h, mul_zero, zero_mul])
  have e1 : chB v (fun i => i.val) χ (dgU d) = χ (p j) c := by
    rw [blockCharacter_localDiagonal, Finset.prod_eq_single (p j)]
    · simp [d]
    · intro b _ hb; simp [d, Function.update_of_ne hb, (hχ b).1]
    · simp
  have e2 : chB v (fun i => i.val) χ (dgU (d ∘ p)) = χ j c := by
    rw [blockCharacter_localDiagonal, Finset.prod_eq_single j]
    · simp [d]
    · intro b _ hb
      have : p b ≠ p j := fun h => hb (p.injective h)
      simp [d, Function.update_of_ne this, (hχ b).1]
    · simp
  have h1 := he _ (localDiagonal_mem_iwahoriSubgroup ParahoricHeckeTheory.finIdx hd) (ρ w y)
  have h3 : ρ (dgU d) (ρ w y) = χ j c • ρ w y := by
    rw [← Module.End.mul_apply (ρ _) (ρ _), ← map_mul ρ, hs, map_mul, Module.End.mul_apply,
      (mem_Iso ρ).1 hy _ (localDiagonal_mem_iwahoriSubgroup ParahoricHeckeTheory.finIdx hd'), map_smul, e2]
  rw [h3, map_smul, e1] at h1
  have h2 : (χ j c - χ (p j) c) • e (ρ w y) = 0 := by rw [sub_smul, h1, sub_self]
  exact (smul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 hc.symm)

theorem proj_unitriangular_eq_zero_of_not_mem_iwahori (hχ : ∀ j, IsTameChar v (χ j)) (hreg : ∀ i j, i ≠ j → ∃ y, Valued.v y = 1 ∧ χ i y ≠ χ j y)
    {e : Y →ₗ[ℂ] Y} (he : ∀ u ∈ IwahoriSubgroup₃ v a, ∀ x, e (ρ u x) = chB v (fun i => i.val) χ u • e x)
    {y : Y} (hy : y ∈ Iso ρ (IwahoriSubgroup₃ v a) (chB v (fun i => i.val) χ)) {n : Gv v a} (hn : IsUpperUnitriangularMatrix₂ n.val)
    (hI : n ∉ IwahoriSubgroup₃ v a) : e (ρ n y) = 0 := by
  obtain ⟨u, hu, w, ⟨p, hp⟩, z, hz, rfl⟩ := ParahoricHeckeTheory.bruhat (w := (Valued.v : Valuation (Fv v) _)) n
  replace hu : u ∈ IwahoriSubgroup₃ v a := by rw [show IwahoriSubgroup₃ v a = _ from ParahoricHeckeTheory.par_eq _]; exact hu
  replace hz : z ∈ IwahoriSubgroup₃ v a := by rw [show IwahoriSubgroup₃ v a = _ from ParahoricHeckeTheory.par_eq _]; exact hz
  by_cases h1 : ∀ j, p j = j
  · exact absurd (unitriangular_mem_iwahori_of_mem_doubleCoset hn hu hz (fun i j hij => hp i j (by rwa [h1])) rfl) hI
  · push Not at h1
    obtain ⟨j, hj⟩ := h1
    rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, (mem_Iso ρ).1 hy _ hz, map_smul, map_smul, map_smul,
      he _ hu, mon_zero hχ hreg he hy hp hj, smul_zero, smul_zero]

theorem hecke_injective_on_regular_tame_isotypic (hs : Smooth ρ) (hχ : ∀ j, IsTameChar v (χ j))
    (hreg : ∀ i j, i ≠ j → ∃ y, Valued.v y = 1 ∧ χ i y ≠ χ j y) {ϖ : (Fv v)ˣ} (hϖ : Unif ϖ) {n : Fin a → ℤ}
    (hn : Antitone n) {y : Y} (hy : y ∈ Iso ρ (IwahoriSubgroup₃ v a) (chB v (fun i => i.val) χ))
    (h0 : hkR ρ (IwahoriSubgroup₃ v a) (IwahoriSubgroup₃ v a) (chB v (fun i => i.val) χ) (uniformiserDiagonal₂ ϖ n) y = 0) : y = 0 := by
  have hF := ParahoricHeckeTheory.finIdx
  have hI := hF K v a (fun i => i.val) (fun i => i.val) 1
  have hc := hI.2.2 ℂ a χ hχ
  have hψ : ChI (IwahoriSubgroup₃ v a) (chB v (fun i => i.val) χ) := ⟨hc.1, hc.2.1⟩
  have hψN : ∀ g ∈ (IntegralUnitriangularGroup : Subgroup (Gv v a)), chB v (fun i => i.val) χ g = 1 := fun g hg => blockChar_eq_one_of_unitriangular hχ hg.1
  obtain ⟨e, he, hey⟩ := exists_e ρ hs (IwahoriSubgroup₃ v a) (PrincipalCongruenceSubgroupGL v (Fin a) 1) isCompact_iwahoriSubgroup₄ (chB v (fun i => i.val) χ) hc.1 hc.2.1
    (principalCongruenceSubgroupGL_open 1) fun g hg => blockCharacter_eq_one_of_mem_principalCongruence hχ hg
  obtain ⟨X, hX, hN⟩ := reps_N hF hϖ hn
  rw [heckeOp_eq_sum_reps ρ hψ (hc.2.2 ϖ n) hX hy] at h0
  set t := uniformiserDiagonal₂ ϖ n with ht
  have h1 : ∑ x ∈ X, e (ρ (t⁻¹ * x * t) y) = 0 := by
    have := congrArg (fun z => e (ρ t⁻¹ z)) h0
    simp only [map_sum, map_zero] at this
    rw [← this]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [hψN _ ((IntegralUnitriangularGroup).inv_mem (hN x hx)), one_smul, mul_assoc, map_mul (f := ρ) t⁻¹, Module.End.mul_apply]
  obtain ⟨x0, ⟨hx0, hx0I⟩, -⟩ := hX.2 1 (IwahoriSubgroup₃ v a).one_mem
  have key : ∀ x ∈ X, t⁻¹ * x * t ∈ IwahoriSubgroup₃ v a → x = x0 := fun x hx hxi =>
    (hX.2 1 (IwahoriSubgroup₃ v a).one_mem).unique ⟨hx, by
      have := (IwahoriSubgroup₃ v a).inv_mem hxi
      simpa [mul_assoc] using this⟩ ⟨hx0, hx0I⟩
  have hx0I' : t⁻¹ * x0 * t ∈ IwahoriSubgroup₃ v a := by
    have := (IwahoriSubgroup₃ v a).inv_mem hx0I
    simpa [mul_assoc] using this
  have hUU : ∀ x ∈ X, IsUpperUnitriangularMatrix₂ (t⁻¹ * x * t).val := fun x hx =>
    ⟨fun i j hij => by rw [ht, conj_val, (hN x hx).1.1 i j hij, mul_zero],
     fun i => by rw [ht, conj_val, (hN x hx).1.2.1 i, sub_self, zpow_zero, Units.val_one, one_mul]⟩
  rw [Finset.sum_eq_single_of_mem x0 hx0 fun x hx hne =>
    proj_unitriangular_eq_zero_of_not_mem_iwahori hχ hreg he hy (hUU x hx) fun h => hne (key x hx h)] at h1
  rw [(mem_Iso ρ).1 hy _ hx0I', map_smul, hey y ((mem_Iso ρ).1 hy)] at h1
  have hv : chB v (fun i => i.val) χ (t⁻¹ * x0 * t) = 1 :=
    hψN _ (conj_Nn hF ϖ n (hN x0 hx0) hx0I')
  rwa [hv, one_smul] at h1

end P1
end
end TameTaylorWilesSystems
end
section

open scoped Matrix NumberField
open IsDedekindDomain
open SymplecticTransfer SymplecticTransfer.LB
open AutomorphicComparison (Rp GLv)

namespace TameTaylorWilesSystems
noncomputable section
namespace P1
open IwahoriCharacters IntegralUnitriangular₂ DoubleCosetRepresentatives₅ ParahoricBlocks

theorem anti_first (a j : ℕ) : Antitone fun i : Fin a => if i ∈ firstS a j then (1 : ℤ) else 0 := fun p q h => by
  have h' : p.val ≤ q.val := h
  simp only [firstS, Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs <;> omega

theorem fs_reg (x : WeilDeligneTheory.Pt) (a : ℕ) (ρ : Rp (GLv (Fin a) x.v)) (χ : Fin a → Fv x.v → ℂ) (ϖ : (Fv x.v)ˣ)
    (hg : ρ.Good) (hχ : ∀ j, IsTameChar x.v (χ j)) (hϖ : Unif ϖ)
    (hreg : ∀ i j, i ≠ j → ∃ y, Valued.v y = 1 ∧ χ i y ≠ χ j y)
    (hne : Iso ρ.π (IwahoriSubgroup₃ x.v a) (chB x.v (fun i => i.val) χ) ≠ ⊥) :
    ∃ y ∈ Iso ρ.π (IwahoriSubgroup₃ x.v a) (chB x.v (fun i => i.val) χ), y ≠ 0 ∧ ∃ u : ℕ → ℂ, ∀ j ≤ a, u j ≠ 0 ∧
      hkR ρ.π (IwahoriSubgroup₃ x.v a) (IwahoriSubgroup₃ x.v a) (chB x.v (fun i => i.val) χ) (diagonalPowerOnSet ϖ (firstS a j)) y = u j • y := by
  set W := Iso ρ.π (IwahoriSubgroup₃ x.v a) (chB x.v (fun i => i.val) χ) with hW
  have hs := hg.1
  have ha : Admis ρ.π := (LocalHarmonicAnalysis.Jac.glD x.v (Fin a)).irr_adm hs hg.2
  have hJ : W ≤ fx ρ.π (PrincipalCongruenceSubgroupGL x.v (Fin a) 1) := fun y hy g hgJ => by
    rw [(mem_Iso ρ.π).1 hy _ (principalCongruenceSubgroupGL_le_iwahori hgJ), blockCharacter_eq_one_of_mem_principalCongruence hχ hgJ, one_smul]
  haveI : FiniteDimensional ℂ (fx ρ.π (PrincipalCongruenceSubgroupGL x.v (Fin a) 1)) := fd_adm ha (principalCongruenceSubgroupGL_open 1)
  haveI : FiniteDimensional ℂ W := Submodule.finiteDimensional_of_le hJ
  haveI : Nontrivial W := Submodule.nontrivial_iff_ne_bot.2 hne
  let n : Fin (a + 1) → Fin a → ℤ := fun j i => if i ∈ firstS a j.val then (1 : ℤ) else 0
  have hn : ∀ j, Antitone (n j) := fun j => anti_first a j.val
  have hu := fun j j' (m) (hm : m ∈ W) => uComm ParahoricHeckeTheory.finIdx x.k x.v a ℂ ρ.Y ρ.π χ ϖ (n j) (n j') hχ hϖ (hn j) (hn j') m hm
  let f : Fin (a + 1) → Module.End ℂ W := fun j =>
    (hkR ρ.π (IwahoriSubgroup₃ x.v a) (IwahoriSubgroup₃ x.v a) (chB x.v (fun i => i.val) χ) (uniformiserDiagonal₂ ϖ (n j))).restrict fun m hm => (hu j j m hm).1
  have hc : ∀ i j, Commute (f i) (f j) := fun i j => LinearMap.ext fun m => Subtype.ext (by
    show hkR _ _ _ _ _ (hkR _ _ _ _ _ m.1) = hkR _ _ _ _ _ (hkR _ _ _ _ _ m.1)
    rw [(hu i j _ m.2).2, (hu j i _ m.2).2, add_comm])
  obtain ⟨m, m0, hm⟩ := TaylorWilesLevels.commonEig ℂ W (Fin (a + 1)) f hc inferInstance
  choose c hc' using hm
  have hy0 : (m : ρ.Y) ≠ 0 := fun e => m0 (Subtype.ext e)
  have hfe : ∀ j, hkR ρ.π (IwahoriSubgroup₃ x.v a) (IwahoriSubgroup₃ x.v a) (chB x.v (fun i => i.val) χ) (uniformiserDiagonal₂ ϖ (n j)) m = c j • (m : ρ.Y) :=
    fun j => congrArg Subtype.val (hc' j)
  refine ⟨m, m.2, hy0, fun j => if h : j < a + 1 then c ⟨j, h⟩ else 1, fun j hj => ?_⟩
  have hj' : j < a + 1 := Nat.lt_succ_of_le hj
  beta_reduce
  rw [dif_pos hj']
  refine ⟨fun e => hy0 (hecke_injective_on_regular_tame_isotypic hs hχ hreg hϖ (hn ⟨j, hj'⟩) m.2 ?_), hfe ⟨j, hj'⟩⟩
  rw [hfe, e, zero_smul]

open LocalHarmonicAnalysis.LinkedSegments (cl supp) in
theorem chars_reg (x : WeilDeligneTheory.Pt) (a : ℕ) (ρ : Rp (GLv (Fin a) x.v)) (χ : Fin a → Fv x.v → ℂ)
    (hg : ρ.Good) (hχ : ∀ j, IsTameChar x.v (χ j)) (hreg : ∀ i j, i ≠ j → ∃ y, Valued.v y = 1 ∧ χ i y ≠ χ j y)
    (hne : Iso ρ.π (IwahoriSubgroup₃ x.v a) (chB x.v (fun i => i.val) χ) ≠ ⊥) :
    ∃ ξ : Fin a → BaseChangeAndInduction.Chr x, (∀ i, Continuous (ξ i)) ∧
      supp (cl (x := x) ρ) = Finset.univ.val.map (fun i => BaseChangeAndInduction.ch (ξ i)) ∧
      ∀ i j, i ≠ j → ∃ u : x.Kˣ, ‖(u : x.K)‖ = 1 ∧ (ξ i u : ℂ) ≠ ξ j u := by
  obtain ⟨ϖ, hϖ⟩ := IntegralEigenvalues₂.exists_unif x.v
  obtain ⟨y, hy, y0, u, hu⟩ := fs_reg x a ρ χ ϖ hg hχ hϖ hreg hne
  obtain ⟨ξ, hc, hs, hξ, -⟩ := jac x a ρ χ ϖ u hg hχ hϖ y hy y0 hu
  have nm1 : ∀ t : (Fv x.v)ˣ, Valued.v (t : Fv x.v) = 1 → ‖(t : Fv x.v)‖ = 1 := fun t h => by
    have := SymplecticTransfer.norm_of_val x.v (x := (t : Fv x.v)) (k := 0) (by rw [h]; rfl)
    simpa using this
  refine ⟨ξ, hc, hs, fun i j ne => ?_⟩
  obtain ⟨c, hc1, hc2⟩ := hreg i j ne
  have c0 : c ≠ 0 := fun h => by simp [h] at hc1
  have hc3 : Valued.v ((Units.mk0 c c0 : (Fv x.v)ˣ) : Fv x.v) = 1 := hc1
  refine ⟨Units.mk0 c c0, nm1 _ hc3, ?_⟩
  rw [hξ i _ hc3, hξ j _ hc3]; exact hc2

end P1
end
end TameTaylorWilesSystems
end
section

open scoped Matrix NumberField Classical
open IsDedekindDomain
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicRepresentationsGL WeilDeligneTheory BaseChangeAndInduction
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
open AutomorphicTensorProduct (IsUnlinkedSegmentProduct Sm Ex str)

namespace TameTaylorWilesSystems.SphericalHeckeEigenvalues₂
noncomputable section

theorem nu_norm_one {x : Pt} (z : ℂ) {u : x.Kˣ} (hu : ‖(u : x.K)‖ = 1) : (nu x z u : ℂ) = 1 := by
  have e : ‖(u : x.K)‖ = SymplecticTransfer.qv x.v ^ (-E.F.od u) := SymplecticTransfer.norm_of_val x.v (E.F.valued_eq_exp_neg_ord₂ u)
  have q1 : 1 < SymplecticTransfer.qv x.v := SymplecticTransfer.one_lt_residueCard₇ _
  have h0 : E.F.od u = 0 := by
    have : SymplecticTransfer.qv x.v ^ (-E.F.od u) = SymplecticTransfer.qv x.v ^ (0 : ℤ) := by rw [← e, hu, zpow_zero]
    have := zpow_right_injective₀ (by linarith) q1.ne' this
    omega
  rw [PolarisedDeformation.kb.normPowerChar_apply_eq_cpow, h0]
  simp

theorem small_exponent_of_ramified_ratios {x : Pt} {a : Cl x} {M : Multiset (Cl x × ℕ)} {n : ℕ} (hM : IsUnlinkedSegmentProduct a M) (sm : Sm M)
    (ξ : Fin n → Chr x) (hc : ∀ i, Continuous (ξ i))
    (hs : supp a = Finset.univ.val.map fun i => ch (ξ i))
    (hr : ∀ i j, i ≠ j → ∃ u : x.Kˣ, ‖(u : x.K)‖ = 1 ∧ (ξ i u : ℂ) ≠ ξ j u) (i : Fin n) :
    ∃ t : ℝ, |t| < 1 / 2 ∧ ∀ u : x.Kˣ, ‖(ξ i u : ℂ)‖ = ‖(u : x.K)‖ ^ t := by
  have hsupp := AutomorphicTensorProduct.IsUnlinkedSegmentProduct.supp hM
  have sub : ∀ p ∈ M, ∀ c ∈ str p, ∃ i', c = ch (ξ i') := fun p hp c hc' => by
    have : c ∈ supp a := hsupp ▸ Multiset.mem_bind.2 ⟨p, hp, hc'⟩
    rw [hs] at this
    obtain ⟨i', -, e⟩ := Multiset.mem_map.1 this
    exact ⟨i', e.symm⟩
  have hmem : ch (ξ i) ∈ M.bind str := hsupp ▸ hs ▸ Multiset.mem_map_of_mem _ (Finset.mem_univ_val i)
  obtain ⟨⟨c, k⟩, pM, hp⟩ := Multiset.mem_bind.1 hmem
  obtain ⟨j, hj, e⟩ := Multiset.mem_map.1 hp
  have hjk : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have step : ∀ j' ≤ k, (j' : ℂ) - j ≠ 0 → (((j' : ℂ) - j).re = 1 ∨ ((j' : ℂ) - j).re = -1) → False := fun j' hj' h0 h1 => by
    have hc' : tw (nu x ((j' : ℂ) - (k : ℂ) / 2)) c ∈ str (c, k) :=
      Multiset.mem_map.2 ⟨j', (Finset.mem_range.2 (Nat.lt_succ_iff.2 hj') : j' ∈ Finset.range (k + 1)), rfl⟩
    obtain ⟨i', e'⟩ := sub _ pM _ hc'
    have e2 : tw (nu x ((j' : ℂ) - (k : ℂ) / 2)) c = ch (nu x ((j' : ℂ) - j) * ξ i) := by
      rw [← twist_charClass, ← e, AutomorphicTensorProduct.tw_nu_nu]
      congr 2
      ring
    have e3 : ξ i' = nu x ((j' : ℂ) - j) * ξ i := charClass_injective (e'.symm.trans e2)
    by_cases hi : i' = i
    · obtain ⟨u, hu⟩ := NormedField.exists_one_lt_norm x.K
      have u0 : u ≠ 0 := fun h => by simp [h] at hu; linarith
      have e4 : nu x ((j' : ℂ) - j) (Units.mk0 u u0) = 1 := by
        have := congrArg (fun f : Chr x => f (Units.mk0 u u0)) e3
        simpa [hi] using this
      have e5 := AutomorphicTensorProduct.norm_nu ((j' : ℂ) - j) (Units.mk0 u u0) (x := x)
      rw [e4] at e5
      rcases h1 with h1 | h1
      · rw [h1] at e5
        simp at e5
        linarith
      · rw [h1] at e5
        simp at e5
        have := inv_lt_one_of_one_lt₀ hu
        rw [Real.rpow_neg_one] at e5
        linarith
    · obtain ⟨u, hu, hne⟩ := hr i' i hi
      apply hne
      rw [e3, MonoidHom.mul_apply, Units.val_mul, nu_norm_one _ hu, one_mul]
  have k0 : k = 0 := by
    by_contra hk
    rcases Nat.lt_or_ge j k with h | h
    · exact step (j + 1) h (by push_cast; simp) (Or.inl (by simp))
    · obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
      exact step m (by omega) (by push_cast; simp) (Or.inr (by simp))
  subst k0
  have j0 : j = 0 := by omega
  subst j0
  have ec : c = ch (ξ i) := by
    have : tw (nu x (((0 : ℕ) : ℂ) - ((0 : ℕ) : ℂ) / 2)) c = ch (ξ i) := e
    rwa [show (((0 : ℕ) : ℂ) - ((0 : ℕ) : ℂ) / 2) = 0 by simp, AutomorphicTensorProduct.tw_nu_zero] at this
  obtain ⟨-, t, ht, ht'⟩ := sm _ pM
  refine ⟨t, ht', fun u => ?_⟩
  have := ht u
  simp only at this
  rw [ec] at this
  rwa [centralChar_charClass (hc i), dim_charClass (hc i), Nat.cast_one, one_mul] at this

theorem exists_principalSeries_of_distinct_on_units (hS : AutomorphicTensorProduct.UnitaryCuspSmallCentres) {K : Fld} [NumberField K] {n : ℕ} (π : Cusp K (Fin n)) (hn : 0 < n)
    (hu : π.Unitary) {P : Ideal Zb} (hP : P.IsMaximal) (ξ : Fin n → Chr (PolarisedDeformation.pt K P hP))
    (hc : ∀ i, Continuous (ξ i))
    (hs : supp (PolarisedDeformation.clP π P hP) = Finset.univ.val.map fun i => ch (ξ i))
    (hr : ∀ i j, i ≠ j → ∃ u : (PolarisedDeformation.pt K P hP).Kˣ, ‖(u : (PolarisedDeformation.pt K P hP).K)‖ = 1 ∧ (ξ i u : ℂ) ≠ ξ j u) :
    ∃ X, PolarisedDeformation.IsUnlinkedPrincipalSeries π P X := by
  obtain ⟨M, hM, sm⟩ := hS K (AutomorphicTensorProduct.cf π hn) (PolarisedDeformation.pt K P hP).v hu
  have ht := small_exponent_of_ramified_ratios (x := ptV K (PolarisedDeformation.pt K P hP).v) (n := n) hM sm ξ hc hs hr
  refine ⟨(Finset.univ.val.map ξ).map fun χ g => WeilDeligneTheory.chQ _ χ g, hP, Finset.univ.val.map ξ,
    by rw [hs, Multiset.map_map]; rfl, fun χ hχ => ?_, ?_⟩
  · obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hχ
    obtain ⟨t, h1, h2⟩ := ht i
    exact ⟨hc i, t, by simpa using h1, fun a => by
      rw [AutomorphicTensorProduct.norm_nu, Complex.ofReal_re]
      exact h2 a⟩
  · rw [Multiset.rel_map_right]
    exact Multiset.rel_refl_of_refl_on fun _ _ _ _ => rfl

theorem principalSeriesOfType_of_segG_glob (hS : AutomorphicTensorProduct.UnitaryCuspSmallCentres) (hG : BaseChangeAndInduction.Glob) : PrincipalSeriesOfType := by
  intro n K _ π w P p ψ β hn hu hOv hSet ⟨y, y0, hy⟩
  have hP := hOv.1
  have ew : w = (PolarisedDeformation.pt K P hP).v := HeightOneSpectrum.ext hOv.2.symm
  subst ew
  have hg := (hG K n π (PolarisedDeformation.pt K P hP).v hn).1
  obtain ⟨χ, hc, hq, h3⟩ := DefiniteUnitaryGroup.w1_chi (x := PolarisedDeformation.pt K P hP) (π.loc (PolarisedDeformation.pt K P hP).v) hg ⟨p, ψ, β, hSet, y, y0, hy⟩
  exact exists_principalSeries_of_distinct_on_units hS π hn hu hP χ hc (ParahoricBlocks.supp_of_subquotient_principalSeries hg χ hc hq) h3
end
end TameTaylorWilesSystems.SphericalHeckeEigenvalues₂
end
section

open scoped Matrix NumberField
open IsDedekindDomain
open CharactersWithLocalConditions AutomorphyLiftingStatement

namespace TameTaylorWilesSystems.SphericalHeckeEigenvalues₂
noncomputable section

theorem psuIw (hS : AutomorphicTensorProduct.UnitaryCuspSmallCentres) (hG : BaseChangeAndInduction.Glob) : PrincipalSeriesOfIwahoriVector := by
  intro n K _ π w P χ hn hu hO hχ hreg hI
  obtain ⟨hP, hund⟩ := hO
  have hv : (PolarisedDeformation.pt K P hP).v = w := IsDedekindDomain.HeightOneSpectrum.ext hund
  subst hv
  have hg := (hG K n π (PolarisedDeformation.pt K P hP).v hn).1
  obtain ⟨ξ, hc, hs, hr⟩ := P1.chars_reg (PolarisedDeformation.pt K P hP) n (π.loc (PolarisedDeformation.pt K P hP).v) χ hg hχ hreg hI
  exact exists_principalSeries_of_distinct_on_units hS π hn hu hP ξ hc hs hr
end
end TameTaylorWilesSystems.SphericalHeckeEigenvalues₂
end
section

namespace TameTaylorWilesSystems.A
theorem autOf (g : PolarisedDeformation.GaloisRepresentationAtSplitPlace) (gw : T.GaloisWeilCompatibility) (G : BaseChangeAndInduction.Glob) : T.AutOf :=
  TameTaylorWilesSystems.autOf g finIdx sphT (uComm finIdx) jac T.psi T.principalSeriesOfTraces_holds gw G
theorem sysT : T.TaylorWilesSystemsExist := TameTaylorWilesSystems.taylorWilesSystemsExist₂ T.formsFreeBaseChange_holds T.localisationIdempotentBaseChange₂ h1 h2 tW T.rc PolarisedDeformation.D.hMext
theorem iwahoriTamePrincipalCongruence_of_unitaryDatum (u : T.DefiniteUnitaryDatumExists) (fl : PolarisedDeformation.K.Fl) (lo : PolarisedDeformation.K.Lo) (S : AutomorphicTensorProduct.UnitaryCuspSmallCentres) (G : BaseChangeAndInduction.Glob) : PolarisedDeformation.IwahoriTamePrincipalCongruence :=
  TameTaylorWilesSystems.iwahoriTamePrincipalCongruence_of u fl lo SphericalHeckeEigenvalues₂.congA SphericalHeckeEigenvalues₂.sphOut SphericalHeckeEigenvalues₂.isoQ (SphericalHeckeEigenvalues₂.psuIw S G)
theorem w2 (u : T.DefiniteUnitaryDatumExists) (fl : PolarisedDeformation.K.Fl) (lo : PolarisedDeformation.K.Lo) (S : AutomorphicTensorProduct.UnitaryCuspSmallCentres) (G : BaseChangeAndInduction.Glob) : PolarisedDeformation.W2 :=
  TameTaylorWilesSystems.w2 u fl lo SphericalHeckeEigenvalues₂.congB SphericalHeckeEigenvalues₂.sphOut SphericalHeckeEigenvalues₂.isoQ (SphericalHeckeEigenvalues₂.principalSeriesOfType_of_segG_glob S G) SphericalHeckeEigenvalues₂.congruenceSubgroupTorsionFree_holds
theorem sys1 (u : T.DefiniteUnitaryDatumExists) (a : T.AutOf) (at' : PolarisedDeformation.K.At) (lo : PolarisedDeformation.K.Lo) (G : BaseChangeAndInduction.Glob) : PolarisedDeformation.MinimalTaylorWilesSystem :=
  HeckeEigensystems.sys1 u a sysT finIdx at' lo G
theorem iharaAvoidanceSystems_of_global (u : T.DefiniteUnitaryDatumExists) (a : T.AutOf) (i : T.InterpolationModPower) (gw : T.GaloisWeilCompatibility) (at' : PolarisedDeformation.K.At)
    (lo : PolarisedDeformation.K.Lo) (fl : PolarisedDeformation.K.Fl) (bc : PolarisedDeformation.K.BaseChangeExistsAlongTower) (up : PolarisedDeformation.K.Up) (S : AutomorphicTensorProduct.UnitaryCuspSmallCentres) (G : BaseChangeAndInduction.Glob) : PolarisedDeformation.IharaAvoidanceSystems :=
  TameTaylorWilesSystems.iharaAvoidanceSystems_of_heckeEigensystems u a sysT finIdx (uComm finIdx) jac T.psi T.principalSeriesOfTraces_holds gw lo at' G S T.formsFreeBaseChange_holds h1 ParahoricCharacters.blkIw
    (g4' u a i at' lo G fl bc up)
end TameTaylorWilesSystems.A
end
