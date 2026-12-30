import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.ReductionMap
import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.GaussFormula
import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.FunctionField
import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.GenusTransport
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.GoodReduction.PlaceReductionStatements
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionFiniteField.GeometricInstance

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V IntermediateField

def GenusInvariantUnderConstantExtension : Prop :=
  ∀ (k Om : Type) [Field k] [IsAlgClosed k] [Field Om] [IsAlgClosed Om] [Algebra k Om]
    (L : Type) [Field L] [Algebra k L] (F : Type) [Field F] [Algebra Om F] [Algebra L F],
    (∀ c : k, algebraMap Om F (algebraMap k Om c) = algebraMap L F (algebraMap k L c)) →
    (∀ (ι : Type) (b : ι → L), LinearIndependent k b →
      LinearIndependent Om (fun i => algebraMap L F (b i))) →
    IntermediateField.adjoin Om (Set.range (algebraMap L F)) = ⊤ →
    IsFunField k L → ∀ g : ℤ, IsGenus k L g → IsGenus Om F g

theorem constantCurve_gauss_goodReduction (hgen : GenusInvariantUnderConstantExtension)
    (k Om : Type) [Field k] [IsAlgClosed k] [Field Om] [Algebra k Om] (O : ValuationSubring Om)
    (hOm : IsAlgClosed Om) (hkO : ∀ c : k, algebraMap k Om c ∈ O)
    (hsurj : ∀ b : IsLocalRing.ResidueField O, ∃ c : k, ∃ h : algebraMap k Om c ∈ O,
      IsLocalRing.residue O ⟨_, h⟩ = b)
    (L : Type) [Field L] [Algebra k L] [Algebra (IsLocalRing.ResidueField O) L]
    (hres : ∀ (c : k) (h : algebraMap k Om c ∈ O),
      algebraMap (IsLocalRing.ResidueField O) L (IsLocalRing.residue O ⟨_, h⟩) = algebraMap k L c)
    (hL : IsFunField k L)
    (F : Type) [Field F] [Algebra Om F] [Algebra L F]
    (hc : ∀ c : k, algebraMap Om F (algebraMap k Om c) = algebraMap L F (algebraMap k L c))
    (hli : ∀ (ι : Type) (b : ι → L), LinearIndependent k b →
      LinearIndependent Om (fun i => algebraMap L F (b i)))
    (htop : IntermediateField.adjoin Om (Set.range (algebraMap L F)) = ⊤) :
    ∃ G : GoodRed Om O F L, (∀ a : L, ∃ h : algebraMap L F a ∈ G.A, G.res ⟨_, h⟩ = a) ∧
      G.NoDefect ∧
      (∀ (ι : Type) (b : ι → L), LinearIndependent k b → ∀ (s : Finset ι) (c : ι → Om),
        (∑ i ∈ s, algebraMap Om F (c i) * algebraMap L F (b i)) ∈ G.A ↔ ∀ i ∈ s, c i ∈ O) := by
  classical
  haveI := hOm
  obtain ⟨M, red, hO, hLM⟩ := exists_subring_reduction_hom k Om O hkO L hres F hc hli
  have hP := isConstantTimesUnitQuotient_of_reduce hsurj hres hc htop hO hLM
  obtain ⟨x, hx, hfunF, hpos, hrk⟩ := constantExtension_isFunField_finrank_eq hc hli htop hL
  obtain ⟨g, hg⟩ := PadicSections.K.exists_isGenus_of_isFunField k L hL
  let G : GoodRed Om O F L :=
    { A := GaussValuationSubringOfReduction hO hP
      int_iff := algebraMap_mem_gaussValuationSubring_iff hO hP
      val_surj := exists_gauss_valuation_eq_algebraMap hO hP
      res := GaussResidueHom hO hP
      res_surj := fun a => ⟨⟨_, (gaussResidueHom_algebraMap hO hP hLM a).1⟩, (gaussResidueHom_algebraMap hO hP hLM a).2⟩
      res_eq_zero := gaussResidueHom_eq_zero hO hP
      res_const := fun c hc' => gaussResidueHom_const hO hP ⟨c, hc'⟩ _
      genus := g
      fun_F := hfunF
      isFunField_reduction := isFunField_residueField hkO hsurj hres hL
      genus_F := hgen k Om L F hc hli htop hL g hg
      isGenus_reduction := isGenus_residueField hkO hsurj hres hg }
  refine ⟨G, gaussResidueHom_algebraMap hO hP hLM, ?_, ?_⟩
  · obtain ⟨hxA, hxr⟩ := gaussResidueHom_algebraMap hO hP hLM x
    have hred : G.red (algebraMap L F x) = x := by
      rw [Defs_red_mem G hxA]; exact hxr
    refine ⟨algebraMap L F x, hxA, ?_, hpos, ?_⟩
    · rw [hred]; exact transcendental_residueField hkO hsurj hres hx
    · rw [hred, hrk, finrank_adjoin_residueField_eq hkO hsurj hres x]
  · intro ι b hb s c
    exact sum_mem_gaussValuationSubring_iff hsurj hres hO hP hLM b hb s c

end G
end PadicSections
