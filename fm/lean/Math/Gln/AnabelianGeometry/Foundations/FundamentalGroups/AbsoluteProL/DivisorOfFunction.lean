import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.Ordinarity.Frobenius.ModelPowers

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]

def divisorOfFunction (hF : IsFunField k F) (f : F) : HDiv k F :=
  haveI := Classical.propDecidable (f ≠ 0)
  if h : f ≠ 0 then Classical.choose ((PadicSections.V.CBaseT_base k F hF).2.2.1 f h) else 0

theorem absDivisorC_spec (hF : IsFunField k F) {f : F} (hf : f ≠ 0) :
    IsDivOf k F f (divisorOfFunction hF f) := by
  unfold divisorOfFunction
  rw [dif_pos hf]
  exact Classical.choose_spec ((PadicSections.V.CBaseT_base k F hF).2.2.1 f hf)

theorem absDivisorC_uniq (hF : IsFunField k F) {f : F} {D : HDiv k F} (hf : f ≠ 0)
    (hD : IsDivOf k F f D) : divisorOfFunction hF f = D := by
  ext V
  obtain ⟨t, ht⟩ := (PadicSections.V.CBaseT_base k F hF).2.1 V
  exact zpow_right_injective₀ (zero_lt_iff.2 (Voc_unif_ne_zero V ht)) ht.1.ne
    ((absDivisorC_spec hF hf V t ht).symm.trans (hD V t ht))

theorem absDivisorC_mul (hF : IsFunField k F) {f g : F} (hf : f ≠ 0) (hg : g ≠ 0) :
    divisorOfFunction hF (f * g) = divisorOfFunction hF f + divisorOfFunction hF g := by
  refine absDivisorC_uniq hF (mul_ne_zero hf hg) fun V t ht => ?_
  rw [map_mul, absDivisorC_spec hF hf V t ht, absDivisorC_spec hF hg V t ht,
    Finsupp.add_apply, zpow_add₀ (Voc_unif_ne_zero V ht)]

theorem divisorOfFunction_mem_Prin (hF : IsFunField k F) {f : F} (hf : f ≠ 0) :
    divisorOfFunction hF f ∈ Prin k F :=
  ⟨f, hf, absDivisorC_spec hF hf⟩

theorem exists_divisorOfFunction_eq_of_mem_prin (hF : IsFunField k F) {E : HDiv k F} (hE : E ∈ Prin k F) :
    ∃ f : F, f ≠ 0 ∧ divisorOfFunction hF f = E := by
  obtain ⟨f, hf, hfE⟩ := hE
  exact ⟨f, hf, absDivisorC_uniq hF hf hfE⟩

theorem absDivisorC_push (hF : IsFunField k F) (s : ConstantPreservingAut₃ k F) {f : F} (hf : f ≠ 0) :
    divisorOfFunction hF (s.σ f) = HDiv.push s (divisorOfFunction hF f) := by
  have hsf : s.σ f ≠ 0 := by simpa using hf
  refine absDivisorC_uniq hF hsf fun W t ht => ?_
  obtain ⟨V, rfl⟩ : ∃ V, HPlace.push s V = W := ⟨_, HPlace.push_inv s W⟩
  rw [HDiv.push_apply, ← map_zpow₀, HPlace.push_eq_iff, map_zpow₀, map_zpow₀,
    RingEquiv.symm_apply_apply]
  exact absDivisorC_spec hF hf V _ (IsUnif.of_push s V ht)

theorem absDivisorC_const (hF : IsFunField k F) {f : F} (hf : f ≠ 0)
    (h0 : divisorOfFunction hF f = 0) : f ∈ Set.range (algebraMap k F) := by
  have hs := absDivisorC_spec hF hf
  rw [h0] at hs
  have hfL : f ∈ LSp (0 : HDiv k F) := by
    refine Submodule.subset_span ?_
    intro V t ht
    rw [hs V t ht]
    simp
  have h1L : (1 : F) ∈ LSp (0 : HDiv k F) := by
    refine Submodule.subset_span ?_
    intro V t ht
    simp
  have hr := (PadicSections.V.CBaseT_base k F hF).2.2.2.1
  have hnz : (⟨1, h1L⟩ : LSp (0 : HDiv k F)) ≠ 0 := by
    intro h
    exact one_ne_zero (congrArg Subtype.val h)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hnz).1 hr ⟨f, hfL⟩
  refine ⟨c, ?_⟩
  have hc' := congrArg Subtype.val hc
  simp only [SetLike.val_smul] at hc'
  rw [Algebra.algebraMap_eq_smul_one]
  exact hc'

omit [IsAlgClosed k] in
theorem absDivisorC_iter (s : ConstantPreservingAut₃ k F) (n : ℕ) (x : F) :
    (ConstantPreservingAutPowers.pow s n).σ x = s.σ^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ConstantPreservingAutPowers.pow_succ_apply, ih, Function.iterate_succ_apply']

omit [IsAlgClosed k] in
theorem absDivisorC_orbit (s : ConstantPreservingAut₃ k F) (x : F) (n : ℕ) (hn : 0 < n) (hx : s.σ^[n] x = x) :
    {y | ∃ m : ℕ, (⇑s.σ)^[m] x = y}.Finite := by
  refine ((Finset.range n).finite_toSet.image fun m => (⇑s.σ)^[m] x).subset ?_
  rintro y ⟨m, rfl⟩
  refine ⟨m % n, by simpa using Nat.mod_lt m hn, ?_⟩
  show (⇑s.σ)^[m % n] x = (⇑s.σ)^[m] x
  conv_rhs => rw [← Nat.mod_add_div m n]
  rw [Function.iterate_add_apply, Function.iterate_mul, Function.iterate_fixed hx]

end G
end PadicSections

end
