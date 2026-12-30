import Gln.ArtinConjecture.GaloisFields.Lattices.CoefficientLattices.Reduction
import Gln.ArtinConjecture.GaloisFields.Families.CoefficientLattice.FinitelyGenerated
import Gln.ArtinConjecture.GaloisFields.Families.CoefficientLattice.IntegralStability
set_option autoImplicit false
open NumberField Matrix ArtinSoluble ArtinSoluble.Z ArtinGalois.Z ArtinGalois.ZZ
open scoped Classical
noncomputable section
namespace ArtinGalois.CoefficientLatticeShape

def LatticeBasisLinearIndependent : Prop := ∀ (J : ArtinGalois.Fam.Base) (D : ArtinGalois.Fam.Datum J) (c : ArtinGalois.Fam.Coef J) (W0 : ArtinGalois.Fam.BasicWeightData D) (nd : ℕ)
  (b : Module.Basis (Fin nd) c.O (ArtinGalois.Fam.DescendedBasicLattice c W0)),
  LinearIndependent (PadicAlgCl J.p) (fun i => (b i : ArtinGalois.Fam.AmbientWeightTensorSpace (ArtinGalois.Fam.WFb W0)))

def CoefficientModuleStable : Prop := ∀ (J : ArtinGalois.Fam.Base) (D : ArtinGalois.Fam.Datum J) (W0 : ArtinGalois.Fam.BasicWeightData D) (g : ArtinGalois.Fam.PadicGeneralLinearProduct D),
  ∀ x ∈ ArtinGalois.Fam.WeylModuleTensorSpan (ArtinGalois.Fam.WFb W0), ArtinGalois.Fam.WeylModulePadicRepresentation (ArtinGalois.Fam.WFb W0) g x ∈ ArtinGalois.Fam.WeylModuleTensorSpan (ArtinGalois.Fam.WFb W0)

def TensorLatticeShape : Prop := ∀ (J : ArtinGalois.Fam.Base) (B : Base J.p) (D : ArtinGalois.Fam.Datum J) (W0 : ArtinGalois.Fam.BasicWeightData D) (O : Subring ℂ_[J.p])
  (nd : ℕ) (β : Fin nd → ArtinGalois.Fam.AmbientWeightTensorSpace (ArtinGalois.Fam.WFb W0)) (C : FiniteAdelicGeneralLinear₂ D.K D.N → Matrix (Fin nd) (Fin nd) (PadicAlgCl J.p)),
  FitsZ B → LinearIndependent (PadicAlgCl J.p) β →
  Submodule.span (PadicAlgCl J.p) (Set.range β) = ArtinGalois.Fam.WeylModuleTensorSpan (ArtinGalois.Fam.WFb W0) →
  (∀ g i, ArtinGalois.Fam.WeylModulePadicRepresentation (ArtinGalois.Fam.WFb W0) (ArtinGalois.Fam.pPart D g) (β i) = ∑ j, C g j i • β j) →
  (∀ g : FiniteAdelicGeneralLinear₂ D.K D.N, (∀ w, cpt w g ∈ RamanujanSelberg.KO w D.N) → ∀ a b, ((C g a b : PadicAlgCl J.p) : ℂ_[J.p]) ∈ O) →
  IsLat B.ι (kB J D) O (fun g => (C g).map (algebraMap (PadicAlgCl J.p) ℂ_[J.p]))

theorem isIntegralAboveP_of {J : ArtinGalois.Fam.Base} (D : ArtinGalois.Fam.Datum J) (g : FiniteAdelicGeneralLinear₂ D.K D.N) (hg : ∀ w, cpt w g ∈ RamanujanSelberg.KO w D.N) :
    ArtinGalois.Fam.IsIntegralAboveP (ArtinGalois.Fam.pPart D g) := by
  intro w
  obtain ⟨h, hh⟩ := hg w.1
  have e1 : ArtinGalois.Fam.pPart D g w = cpt w.1 g := rfl
  rw [e1, ← hh]
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · exact (h.val i j).2
  · rw [← map_inv]
    exact ((h⁻¹).val i j).2

theorem coefficientLatticeBasisExists_of_stable_of_shape (hLI : LatticeBasisLinearIndependent) (hSt : CoefficientModuleStable) (hSh : TensorLatticeShape) : CoefficientLatticeBasisExists := by
  intro J B D c W0 hF
  obtain ⟨hfree, hfin, hspan⟩ := ArtinGalois.Fam.descendedLatticeFreeSpanningAllBases_holds J D c W0
  let b := Module.finBasis c.O (ArtinGalois.Fam.DescendedBasicLattice c W0)
  let nd := Module.finrank c.O (ArtinGalois.Fam.DescendedBasicLattice c W0)
  let β : Fin nd → ArtinGalois.Fam.AmbientWeightTensorSpace (ArtinGalois.Fam.WFb W0) := fun i => (b i : ArtinGalois.Fam.AmbientWeightTensorSpace (ArtinGalois.Fam.WFb W0))
  have hβ : LinearIndependent (PadicAlgCl J.p) β := hLI J D c W0 nd b
  have hexp : ∀ x : ArtinGalois.Fam.DescendedBasicLattice c W0, (x : ArtinGalois.Fam.AmbientWeightTensorSpace (ArtinGalois.Fam.WFb W0)) =
      ∑ i, ((b.repr x i : c.O) : PadicAlgCl J.p) • β i := by
    intro x
    conv_lhs => rw [← b.sum_repr x]
    rw [Submodule.coe_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Submodule.coe_smul]
    rfl
  have hspanβ : Submodule.span (PadicAlgCl J.p) (Set.range β) = ArtinGalois.Fam.WeylModuleTensorSpan (ArtinGalois.Fam.WFb W0) := by
    rw [← hspan]
    apply le_antisymm
    · apply Submodule.span_mono
      rintro _ ⟨i, rfl⟩
      exact (b i).2
    · rw [Submodule.span_le]
      intro x hx
      have e : x = _ := hexp ⟨x, hx⟩
      rw [SetLike.mem_coe, e]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hmem : ∀ g i, ArtinGalois.Fam.WeylModulePadicRepresentation (ArtinGalois.Fam.WFb W0) (ArtinGalois.Fam.pPart D g) (β i) ∈
      Submodule.span (PadicAlgCl J.p) (Set.range β) := by
    intro g i
    rw [hspanβ]
    refine hSt J D W0 _ _ ?_
    rw [← hspanβ]
    exact Submodule.subset_span ⟨i, rfl⟩
  let C : FiniteAdelicGeneralLinear₂ D.K D.N → Matrix (Fin nd) (Fin nd) (PadicAlgCl J.p) := fun g => Matrix.of fun j i =>
    hβ.repr ⟨_, hmem g i⟩ j
  have hC : ∀ g i, ArtinGalois.Fam.WeylModulePadicRepresentation (ArtinGalois.Fam.WFb W0) (ArtinGalois.Fam.pPart D g) (β i) = ∑ j, C g j i • β j := by
    intro g i
    have := hβ.linearCombination_repr ⟨_, hmem g i⟩
    rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype] at this
    · exact this.symm
    · intro j; exact zero_smul _ _
  have huniq : ∀ (x : Fin nd → PadicAlgCl J.p) (y : Fin nd → PadicAlgCl J.p),
      ∑ j, x j • β j = ∑ j, y j • β j → x = y := by
    intro x y h
    funext j
    exact Fintype.linearIndependent_iffₛ.1 hβ x y h j
  have hInt : ∀ g : FiniteAdelicGeneralLinear₂ D.K D.N, (∀ w, cpt w g ∈ RamanujanSelberg.KO w D.N) → ∀ a i,
      ((C g a i : PadicAlgCl J.p) : ℂ_[J.p]) ∈ CoefficientSubring c := by
    intro g hg a i
    have hin := ArtinGalois.Fam.descendedLatticeIntegralStableAllBases_holds J D c W0 _ (isIntegralAboveP_of D g hg) _ (b i).2
    have e1 := hexp ⟨_, hin⟩
    have e2 : (fun j => C g j i) = fun j => ((b.repr ⟨_, hin⟩ j : c.O) : PadicAlgCl J.p) := by
      apply huniq
      rw [← hC g i]
      exact e1
    have e3 : C g a i = ((b.repr ⟨_, hin⟩ a : c.O) : PadicAlgCl J.p) := congrFun e2 a
    rw [e3]
    exact ⟨_, (b.repr ⟨_, hin⟩ a).2, rfl⟩
  refine ⟨nd, b, fun g => (C g).map (algebraMap (PadicAlgCl J.p) ℂ_[J.p]),
    hSh J B D W0 (CoefficientSubring c) nd β C hF hβ hspanβ hC hInt, fun g i => ?_⟩
  rw [hC g i]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  have hs := Classical.epsilon_spec (p := fun a : PadicAlgCl J.p =>
    (a : ℂ_[J.p]) = ((C g).map (algebraMap (PadicAlgCl J.p) ℂ_[J.p])) j i) ⟨C g j i, rfl⟩
  exact (UniformSpace.Completion.coe_injective _ hs).symm

end ArtinGalois.CoefficientLatticeShape
