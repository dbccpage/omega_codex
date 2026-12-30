import Gln.ArtinConjecture.GaloisFields.Statements.AutomorphyLifting.UnitaryGroupProperties
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.OpenSubgroupsLocal
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.IntermediateStatements
import Gln.Functoriality.SmallRank.PadicGroups.PrincipalSeries.IntegralModel
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.LocalFactors
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open scoped Matrix Classical TensorProduct
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open DefiniteUnitaryGroup (FiniteAdelicUnitaryGroup₄ LocalUnitarySubgroup₂ prG Frame splitPlaceProjection)
open AutomorphyLiftingStatement (conjPlace)
noncomputable section
namespace ArtinGaloisProofs.EquivariantMapDecomposition

variable {k : CharactersWithLocalConditions.Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} {C : AutomorphyLiftingStatement.AdConj k} {S : Finset (Pl k)}

theorem localInclusion_eq (F : Frame N B C S) (w : Pl k) (hw : w ∉ S) (h : conjPlace k w ≠ w) :
    ArtinGalois.DC.jw F w hw = (Classical.choose ((DefiniteUnitaryGroup.tFacts N k B C S F).iota w h)).comp
      (Units.map (F.ψ w hw).symm.toRingEquiv.toRingHom.toMonoidHom) := by
  unfold ArtinGalois.DC.jw; rw [dif_pos h]

theorem placeProjection_localInclusion (F : Frame N B C S) (w : Pl k) (hw : w ∉ S) (h : conjPlace k w ≠ w) (x : GLv (Fin N) w) :
    prG C w (ArtinGalois.DC.jw F w hw x) = Units.map (F.ψ w hw).symm.toRingEquiv.toRingHom.toMonoidHom x := by
  rw [localInclusion_eq F w hw h]
  exact (Classical.choose_spec ((DefiniteUnitaryGroup.tFacts N k B C S F).iota w h)).2.2.1 _

theorem localProjection_localInclusion_eq (F : Frame N B C S) (w : Pl k) (hw : w ∉ S) (h : conjPlace k w ≠ w) (x : GLv (Fin N) w) :
    splitPlaceProjection C (F.ψ w hw) (ArtinGalois.DC.jw F w hw x) = x := by
  ext i j
  simp [DefiniteUnitaryGroup.splitPlaceProjection, placeProjection_localInclusion F w hw h]

theorem placeProjection_localInclusion_localProjection (F : Frame N B C S) (w : Pl k) (hw : w ∉ S) (h : conjPlace k w ≠ w) (g : FiniteAdelicUnitaryGroup₄ B C) :
    prG C w (ArtinGalois.DC.jw F w hw (splitPlaceProjection C (F.ψ w hw) g)) = prG C w g := by
  rw [placeProjection_localInclusion F w hw h]
  ext
  simp [DefiniteUnitaryGroup.splitPlaceProjection]

theorem localInclusion_mem_localGroup (F : Frame N B C S) (w : Pl k) (hw : w ∉ S) (h : conjPlace k w ≠ w) (x : GLv (Fin N) w) :
    ArtinGalois.DC.jw F w hw x ∈ LocalUnitarySubgroup₂ B C w := by
  rw [localInclusion_eq F w hw h]
  have hm := MonoidHom.mem_range.2 (⟨_, rfl⟩ : ∃ y, (Classical.choose ((DefiniteUnitaryGroup.tFacts N k B C S F).iota w h))
    y = (Classical.choose ((DefiniteUnitaryGroup.tFacts N k B C S F).iota w h))
      (Units.map (F.ψ w hw).symm.toRingEquiv.toRingHom.toMonoidHom x))
  rw [(Classical.choose_spec ((DefiniteUnitaryGroup.tFacts N k B C S F).iota w h)).2.1] at hm
  exact hm

theorem localInclusion_mem_level_iff (F : Frame N B C S) (w : Pl k) (hw : w ∉ S) (h : conjPlace k w ≠ w) (x : GLv (Fin N) w) :
    ArtinGalois.DC.jw F w hw x ∈ F.K ↔ x ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin N) := by
  rw [localInclusion_eq F w hw h, MonoidHom.comp_apply,
    (Classical.choose_spec ((DefiniteUnitaryGroup.tFacts N k B C S F).iota w h)).2.2.2, ← TameTaylorWilesSystems.UnitaryDatumConstruction₂.maximalCompact_eq₂, TameTaylorWilesSystems.UnitaryDatumConstruction₂.mem_maximalCompact₂,
    ← SetLike.mem_coe, ← SetLike.mem_coe, F.O_spl w hw]
  simp [DefiniteUnitaryGroup.ordOf, ← map_inv]

theorem mem_Gt {w : Pl k} {h : FiniteAdelicUnitaryGroup₄ B C} : h ∈ ArtinGalois.DC.TrivialAtConjugatePair₂ C w ↔ prG C w h = 1 ∧ prG C (conjPlace k w) h = 1 := by
  simp [ArtinGalois.DC.TrivialAtConjugatePair₂, Subgroup.mem_inf, MonoidHom.mem_ker]

theorem rationalPoints_one (w : Pl k) {δ : FiniteAdelicUnitaryGroup₄ B C} (hδ : δ ∈ DefiniteUnitaryGroup.RationalPoints B C) (h1 : prG C w δ = 1) : δ = 1 := by
  rw [DefiniteUnitaryGroup.RationalPoints, Subgroup.mem_subgroupOf] at hδ
  obtain ⟨b, hb⟩ := hδ
  have e : ((prG C w δ : (DefiniteUnitaryGroup.LocalAlgebraAt B w)ˣ) : DefiniteUnitaryGroup.LocalAlgebraAt B w) = (1 : DefiniteUnitaryGroup.Ew k w) ⊗ₜ[k] (b : B) := by
    show DefiniteUnitaryGroup.pr B w ((δ : (AutomorphyLiftingStatement.Ad k ⊗[k] B)ˣ) : AutomorphyLiftingStatement.Ad k ⊗[k] B) = _
    rw [← hb]
    show Algebra.TensorProduct.map (DefiniteUnitaryGroup.ev w) (AlgHom.id k B) ((1 : AutomorphyLiftingStatement.Ad k) ⊗ₜ[k] (b : B)) = _
    simp
  rw [h1, Units.val_one] at e
  have hb1 : (b : B) = 1 := Algebra.TensorProduct.includeRight_injective (R := k) (A := DefiniteUnitaryGroup.Ew k w) (B := B)
    (algebraMap k (DefiniteUnitaryGroup.Ew k w)).injective (e.symm.trans (map_one _).symm)
  refine Subtype.ext (Units.ext ?_)
  rw [← hb]
  show Algebra.TensorProduct.includeRight (b : B) = (1 : AutomorphyLiftingStatement.Ad k ⊗[k] B)
  rw [hb1, map_one]

end ArtinGaloisProofs.EquivariantMapDecomposition
