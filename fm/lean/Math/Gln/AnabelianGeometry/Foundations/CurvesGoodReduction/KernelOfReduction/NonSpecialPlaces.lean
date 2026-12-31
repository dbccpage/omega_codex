import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.KernelOfReduction.LocalStatements
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.MovingLemma
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.KernelOfReduction.RiemannRochSpaces
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticRiemannRoch.CodimensionOne
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticRiemannRoch.DimensionDrop

noncomputable section

namespace PadicSections
namespace V

open B

def GenusExists : Prop :=
  ∀ (E FE : Type) [Field E] [Field FE] [Algebra E FE], IsFunField E FE →
    ∃ g : ℕ, IsGenus E FE (g : ℤ)

def SpecialDivisorAddPlaceDim : Prop :=
  ∀ (E FE : Type) [Field E] [Field FE] [Algebra E FE], IsFunField E FE →
    ∀ g : ℕ, IsGenus E FE (g : ℤ) → ∀ D : HDiv E FE,
      D.deg + 1 - (g : ℤ) < (Module.finrank E (LSp D) : ℤ) →
      {Q : HPlace E FE | Q.deg = 1 ∧
        Module.finrank E (LSp (D + Finsupp.single Q 1)) ≠ Module.finrank E (LSp D)}.Finite

section

variable {E FE : Type} [Field E] [Field FE] [Algebra E FE]

theorem LocCh_le_succ {g : ℤ} (hg : IsGenus E FE g) (D : HDiv E FE) (Q : HPlace E FE)
    (hQ : Q.deg = 1) :
    Module.finrank E (LSp (D + Finsupp.single Q 1)) ≤ Module.finrank E (LSp D) + 1 := by
  have hfin := (hg.1 (D + Finsupp.single Q 1)).1
  have hfD := (hg.1 D).1
  rw [riemannRochSpace_eq_riemannRochSubspace₂] at hfin hfD ⊢
  rw [riemannRochSpace_eq_riemannRochSubspace₂]
  have h := PadicSections.K.RiemannRochCodimOne.codim1 Q hQ (D + Finsupp.single Q 1) _ hfin le_rfl
  rw [add_sub_cancel_right] at h
  have := Submodule.finrank_mono (inf_le_right :
    (PadicSections.K.RiemannRochSubspace₂.RiemannRochSpace₃ (D + Finsupp.single Q 1) ⊓ PadicSections.K.RiemannRochSubspace₂.RiemannRochSpace₃ D) ≤ PadicSections.K.RiemannRochSubspace₂.RiemannRochSpace₃ D)
  omega

theorem LocCh_one_mem : (1 : FE) ∈ LSp (0 : HDiv E FE) :=
  mem_of_InL (one_InL le_rfl)

theorem LocCh_finrank_zero (hF : IsFunField E FE) {g : ℤ} (hg : IsGenus E FE g) :
    Module.finrank E (LSp (0 : HDiv E FE)) = 1 := by
  have hfin := (hg.1 0).1
  let S : Subalgebra E FE :=
    { carrier := {f | InL (0 : HDiv E FE) f}
      mul_mem' := fun {a b} ha hb => by
        have := CPMove_mul_mem ha hb
        simpa using this
      add_mem' := fun ha hb => inL_add₅ _ ha hb
      algebraMap_mem' := fun c => by
        have := inL_smul₂ (0 : HDiv E FE) c (one_InL le_rfl)
        simpa [Algebra.smul_def] using this }
  have hS : Subalgebra.toSubmodule S = LSp 0 := by
    ext f
    exact (CPMove_mem 0 f).symm
  have hfg : (Subalgebra.toSubmodule S).FG := by
    rw [hS]
    exact Module.Finite.iff_fg.1 hfin
  have hle : LSp (0 : HDiv E FE) ≤ E ∙ (1 : FE) := by
    intro f hf
    have hfS : f ∈ S := (CPMove_mem 0 f).1 hf
    have hint : IsIntegral E f := IsIntegral.of_mem_of_fg S hfg f hfS
    obtain ⟨c, rfl⟩ := hF.2.2 f hint.isAlgebraic
    rw [Submodule.mem_span_singleton]
    exact ⟨c, by rw [Algebra.smul_def, mul_one]⟩
  have h1 : E ∙ (1 : FE) ≤ LSp 0 := (Submodule.span_singleton_le_iff_mem _ _).2 LocCh_one_mem
  rw [le_antisymm hle h1, finrank_span_singleton one_ne_zero]

end

end V
end PadicSections

namespace PadicSections
namespace V

open B

section

variable {E FE : Type} [Field E] [Field FE] [Algebra E FE]

theorem LocCh_unif (hF : IsFunField E FE) {g : ℕ} (hg : IsGenus E FE (g : ℤ))
    (Q : HPlace E FE) (hQ : Q.deg = 1) : ∃ t : FE, IsUnif Q t := by
  by_contra hno
  push Not at hno
  have heq : LSp (Finsupp.single Q ((g : ℤ) + 1)) = LSp (0 : HDiv E FE) := by
    ext f
    rw [CPMove_mem, CPMove_mem]
    constructor
    · intro h V t ht
      have hVQ : V ≠ Q := by
        rintro rfl
        exact hno t ht
      simpa [Finsupp.single_eq_of_ne hVQ] using h V t ht
    · intro h V t ht
      have hVQ : V ≠ Q := by
        rintro rfl
        exact hno t ht
      simpa [Finsupp.single_eq_of_ne hVQ] using h V t ht
  have hR := (hg.1 (Finsupp.single Q ((g : ℤ) + 1))).2
  rw [heq, LocCh_finrank_zero hF hg, PadicSections.K.RiemannRochDimensionChain.deg_single Q hQ] at hR
  push_cast at hR
  omega

theorem LocCh_deg_sum {i : ℕ} (Q : Fin i → HPlace E FE) (hQd : ∀ a, (Q a).deg = 1) :
    HDiv.deg (∑ a, Finsupp.single (Q a) (1 : ℤ)) = i := by
  have key : ∀ s : Finset (Fin i),
      HDiv.deg (∑ a ∈ s, Finsupp.single (Q a) (1 : ℤ)) = s.card := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [HDiv.deg]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, PadicSections.K.RiemannRochDimensionChain.deg_add, ih, PadicSections.K.RiemannRochDimensionChain.deg_single _ (hQd a),
        Finset.card_insert_of_notMem ha]
      push_cast
      ring
  simpa using key Finset.univ

theorem LocCh_step (hF : IsFunField E FE) (hinf : {V : HPlace E FE | V.deg = 1}.Infinite)
    (hD : SpecialDivisorAddPlaceDim) {g : ℕ} (hg : IsGenus E FE (g : ℤ)) :
    ∀ i : ℕ, i ≤ g → ∃ Q : Fin i → HPlace E FE, Function.Injective Q ∧ (∀ a, (Q a).deg = 1) ∧
      Module.finrank E (LSp (∑ a, Finsupp.single (Q a) (1 : ℤ))) = 1 := by
  intro i
  induction i with
  | zero =>
    intro _
    refine ⟨fun a => a.elim0, fun a => a.elim0, fun a => a.elim0, ?_⟩
    rw [Finset.univ_eq_empty, Finset.sum_empty]
    exact LocCh_finrank_zero hF hg
  | succ i ih =>
    intro hi
    obtain ⟨Q, hQi, hQd, hQl⟩ := ih (by omega)
    have hdeg := LocCh_deg_sum Q hQd
    have hsp : HDiv.deg (∑ a, Finsupp.single (Q a) (1 : ℤ)) + 1 - (g : ℤ) <
        (Module.finrank E (LSp (∑ a, Finsupp.single (Q a) (1 : ℤ))) : ℤ) := by
      rw [hdeg, hQl]
      push_cast
      omega
    have hfin := hD E FE hF g hg _ hsp
    obtain ⟨Q', hQ'1, hQ'2⟩ := (hinf.sdiff (hfin.union (Set.finite_range Q))).nonempty
    simp only [Set.mem_union, not_or, Set.mem_ofPred_eq] at hQ'1 hQ'2
    obtain ⟨hnS, hnR⟩ := hQ'2
    have hl : Module.finrank E (LSp ((∑ a, Finsupp.single (Q a) (1 : ℤ)) + Finsupp.single Q' 1)) =
        Module.finrank E (LSp (∑ a, Finsupp.single (Q a) (1 : ℤ))) := by
      by_contra h
      exact hnS ⟨hQ'1, h⟩
    refine ⟨Fin.cons Q' Q, Fin.cons_injective_iff.2 ⟨hnR, hQi⟩, ?_, ?_⟩
    · intro a
      refine Fin.cases ?_ (fun j => ?_) a
      · rw [Fin.cons_zero]
        exact hQ'1
      · rw [Fin.cons_succ]
        exact hQd j
    · have e : ∑ a : Fin (i + 1), Finsupp.single ((Fin.cons Q' Q : Fin (i + 1) → HPlace E FE) a) (1 : ℤ) =
          (∑ a, Finsupp.single (Q a) (1 : ℤ)) + Finsupp.single Q' 1 := by
        rw [Fin.sum_univ_succ, add_comm]
        rfl
      rw [e, hl, hQl]

theorem LocCh_choose (hG : GenusExists) (hD : SpecialDivisorAddPlaceDim) : NonspecialDegreeOnePlacesExist := by
  intro E FE _ _ _ hF hinf
  obtain ⟨g, hg⟩ := hG E FE hF
  obtain ⟨Q, hQi, hQd, hQl⟩ := LocCh_step hF hinf hD hg g le_rfl
  have ht : ∀ a, ∃ t : FE, IsUnif (Q a) t := fun a => LocCh_unif hF hg (Q a) (hQd a)
  choose t ht using ht
  refine ⟨g, hg, Q, t, ?_⟩
  unfold IsChartBasePoints
  exact ⟨hQi, hQd, ht, hQl⟩

end

end V
end PadicSections
