import Gln.Functoriality.TensorProducts.Statements.AssemblyDefs
import Gln.Functoriality.SmallRank.AutomorphicForms.Definitions.ArchimedeanPlaces
import Gln.Functoriality.Statements.Assembly.LocalGlobal.RegularParameters
import Gln.Functoriality.Statements.AutomorphicForms.InducedModules.OrthogonalProjection
import Gln.Functoriality.Statements.AutomorphicForms.IrreducibleQuotient.Places
import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.Main
import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.ParameterExistence
import Gln.Functoriality.Statements.AutomorphicForms.Parameters.TemperedInfinitePlace
import Gln.Functoriality.Statements.AutomorphicForms.ConstantTerm.Admissibility
import Gln.Functoriality.Statements.AutomorphicRepresentations.GaloisParameterUniqueness
import Gln.Functoriality.Statements.ArchimedeanParameters.ContinuousCharacters
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.Twists
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.InducedEmbeddings
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.GlobalInducedFamily
import Gln.Functoriality.SmallRank.Assembly.MainTheorems.ConditionalDeclarations
import Gln.Functoriality.SmallRank.AutomorphicForms.RankOne.Lemmas
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.Basic
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.LocalHeckeOperators
import Gln.Functoriality.SmallRank.Assembly.AutomorphicComparison.LocalNonvanishing
open NumberField Filter Complex
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace FontaineMazurTheory
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands WBC
open CharactersWithLocalConditions (Fld)
open WeilDeligneTheory (ptV)
open AutomorphicComparison (Rp GLv)
open SymplecticTransfer (rt)
open AutomorphicRepComparison (Fa IsAdelicLieCompactSubmodule IsIrreducibleAdelicSubquotient IsSubquotientLocalComponent HasSubquotientSatakeParameter InIndI)
namespace SphericalConstituent
variable {K : Type} [Field K] [NumberField K] {N : ℕ}

def LocalTranslateSpan₂ (v : RamanujanSelberg.Pl K) (φ : Fa K N) : Submodule ℂ (Fa K N) :=
  Submodule.span ℂ (Set.range fun h : GLv (Fin N) v => rt (finitePlaceEmbeddingGL v h) φ)

theorem rtL_jF_mem_Ut (v : RamanujanSelberg.Pl K) (φ : Fa K N) (g : GLv (Fin N) v) : ∀ f ∈ LocalTranslateSpan₂ v φ, SymplecticTransfer.rtL (finitePlaceEmbeddingGL v g) f ∈ LocalTranslateSpan₂ v φ := by
  intro f hf
  have : LocalTranslateSpan₂ v φ ≤ (LocalTranslateSpan₂ v φ).comap (SymplecticTransfer.rtL (finitePlaceEmbeddingGL v g)) := Submodule.span_le.2 (by
    rintro _ ⟨h, rfl⟩
    exact Submodule.subset_span ⟨g * h, by simp [map_mul, SymplecticTransfer.rightTranslate_mul₂]⟩)
  exact this hf

def sU (v : RamanujanSelberg.Pl K) (φ : Fa K N) : Representation ℂ (GLv (Fin N) v) (LocalTranslateSpan₂ v φ) where
  toFun g := (SymplecticTransfer.rtL (finitePlaceEmbeddingGL v g)).restrict (rtL_jF_mem_Ut v φ g)
  map_one' := by ext f x; simp
  map_mul' a b := by ext f x; simp [map_mul, mul_assoc]

theorem localTranslateSpan_le {v : RamanujanSelberg.Pl K} {φ : Fa K N} {V : Submodule ℂ (Fa K N)} (hV : IsAdelicLieCompactSubmodule V) (hφ : φ ∈ V) : LocalTranslateSpan₂ v φ ≤ V :=
  Submodule.span_le.2 (by rintro _ ⟨h, rfl⟩; exact AutomorphicRepComparison.LocalComponent.rtF hV h φ hφ)

theorem self_mem (v : RamanujanSelberg.Pl K) (φ : Fa K N) : φ ∈ LocalTranslateSpan₂ v φ := Submodule.subset_span ⟨1, by simp⟩

theorem sph_of {v : RamanujanSelberg.Pl K} {V₀ V₁ : Submodule ℂ (Fa K N)} (hI : IsIrreducibleAdelicSubquotient V₀ V₁) (hsm : ∀ φ ∈ V₁, RankinSelbergTheory.Sm φ)
    {ρ : Rp (GLv (Fin N) v)} (gρ : ρ.Good) (lρ : IsSubquotientLocalComponent V₀ V₁ v ρ.π) {φ : Fa K N} (hφ : φ ∈ V₁) (hφ0 : φ ∉ V₀)
    (hK : ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin N), rt (finitePlaceEmbeddingGL v k) φ = φ) : ρ.Sph := by
  have l2 : IsSubquotientLocalComponent V₀ V₁ v (sU v φ) := ⟨(LocalTranslateSpan₂ v φ).subtype, ⟨⟨φ, self_mem v φ⟩, hφ0⟩, fun y => ⟨localTranslateSpan_le hI.2.1 hφ y.2, fun g => by
    show rt (finitePlaceEmbeddingGL v g) y.1 - rt (finitePlaceEmbeddingGL v g) y.1 ∈ V₀
    rw [sub_self]; exact zero_mem _⟩⟩
  obtain ⟨f, f0, hf⟩ := AutomorphicRepComparison.LocalComponent.core hI hsm lρ l2 gρ.2.2
  refine ⟨f ⟨φ, self_mem v φ⟩, fun h0 => f0 ?_, fun k hk => ?_⟩
  · ext ⟨y, hy⟩
    show f ⟨y, hy⟩ = 0
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨h, rfl⟩ := hx
      have e : (⟨rt (finitePlaceEmbeddingGL v h) φ, Submodule.subset_span ⟨h, rfl⟩⟩ : LocalTranslateSpan₂ v φ) = sU v φ h ⟨φ, self_mem v φ⟩ := rfl
      rw [e, hf, h0, map_zero]
    | zero => exact map_zero f
    | add x y hx hy ihx ihy =>
      have e : (⟨x + y, add_mem hx hy⟩ : LocalTranslateSpan₂ v φ) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
      rw [e, map_add, ihx, ihy, add_zero]
    | smul c x hx ih =>
      have e : (⟨c • x, Submodule.smul_mem _ c hx⟩ : LocalTranslateSpan₂ v φ) = c • ⟨x, hx⟩ := rfl
      rw [e, map_smul, ih, smul_zero]
  · rw [← hf]
    congr 1
    exact Subtype.ext (hK k hk)

theorem tw0 {ι : Type} [Fintype ι] [DecidableEq ι] {v : RamanujanSelberg.Pl K} (σ : Rp (GLv ι v)) : σ.tw 0 = σ :=
  congrArg (Rp.mk σ.Y) (MonoidHom.ext fun g => by simp)
end SphericalConstituent

open SymmetricPowerDeduction.Loc in
theorem sphericalConstituentParameter_holds : SphericalConstituentParameter := by
  intro hG k _ r m σ u V₀ V₁ hσ hI hV hS
  have hm : ∀ i, 0 < m i := fun i => (hσ i).1
  have hle : V₁ ≤ InducedModule.globalInducedModule σ := fun f hf => Submodule.subset_span (hV f hf)
  obtain ⟨ρ, gρ, lρ, sq, -⟩ := InducedModule.locFin k r m hm σ u V₀ V₁ (InducedModule.finSp k r m hm σ u) hI hle
  refine ⟨ρ, gρ, lρ, ?_⟩
  obtain ⟨-, φ, hφ, hφ0, hK, -⟩ := hS
  have sph : ρ.Sph := SphericalConstituent.sph_of hI (fun f hf => (hV f hf).1.sm) gρ lρ hφ hφ0
    (fun k hk => hK k (by rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]; exact hk))
  have W := LocalCoefficients.wlf
  have P := LocalLanglandsCorrespondence.recs.locP (ModusPonensForm.LL.LocalLanglandsConsequences.supercuspidalCorrespondenceExists_holds₃ hG)
  have u1 : Unr (rec' (ptV k u) _ ρ) := (P.cas (ptV k u) _ ρ gρ).1 sph
  have gi : ∀ i, ((σ i).loc u).Good := fun i => BaseChangeAndInduction.CuspFormLocalComponents₂.loc_good (σ i) u
  have hs := AutomorphicRepresentationsGL.Lc.supp (x := ptV k u) W P (InducedModule.blks hm) (InducedModule.locR σ hm u) 0 ρ (fun i => AutomorphicRepresentationsGL.Lc.good_reidx _ (gi i)) gρ sq
  rw [← AutomorphicRepresentationsGL.Lc.sup_unr u1, hs, AutomorphicRepresentationsGL.Lc.sup_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e1 : rec' (ptV k u) _ ((InducedModule.locR σ hm u i).tw ((0 : Fin r → ℂ) i)) = rec' (ptV k u) _ (InducedModule.locR σ hm u i) :=
    congrArg _ (SphericalConstituent.tw0 (v := (ptV k u).v) _)
  have e2 : rec' (ptV k u) _ (InducedModule.locR σ hm u i) = (σ i).par (ptV k u) := AutomorphicRepresentationsGL.Lc.rec_reidx P _ (gi i)
  exact (congrArg sup (e1.trans e2)).trans (AutomorphicRepresentationsGL.Lc.sup_unr ((P.cas (ptV k u) (Fin (m i)) ((σ i).loc u) (gi i)).1 (hσ i).2))

end FontaineMazurTheory
