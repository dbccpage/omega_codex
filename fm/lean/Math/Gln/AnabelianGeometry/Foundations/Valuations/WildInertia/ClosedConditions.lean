import Gln.AnabelianGeometry.Foundations.Valuations.WildInertia.CompactnessLemmas

namespace PadicSections
namespace G

variable (E : Type) {A : Type} [Field E] [Field A] [Algebra E A]

def WildInertiaPairCondition (W : ValuationSubring A) (i : A × A) (f : A → A) : Prop :=
  f (i.1 + i.2) = f i.1 + f i.2 ∧ f (i.1 * i.2) = f i.1 * f i.2 ∧
  (i.1 ∈ Set.range (algebraMap E A) → f i.1 = i.1) ∧ (f i.1 ∈ W ↔ i.1 ∈ W) ∧
  (i.1 ∈ W → W.valuation (f i.1 - i.1) < 1) ∧
  (i.1 ≠ 0 → W.valuation (f i.1 * i.1⁻¹ - 1) < 1)

def WildInertiaAllPairsCondition (W : ValuationSubring A) (f : A → A) : Prop := ∀ i : A × A, WildInertiaPairCondition E W i f

variable {E}

theorem pairCondition_of_wild {W : ValuationSubring A} {u : GaloisClosureAutGroup E A} (hu : IsWildInertiaElement W u) :
    WildInertiaAllPairsCondition E W u := by
  rintro ⟨a, b⟩
  refine ⟨map_add u a b, map_mul u a b, ?_, (fixesValuationSubring_iff_forall_apply_mem u W).mp hu.1.1 a, hu.1.2 a,
    hu.2 a⟩
  rintro ⟨e, rfl⟩
  exact u.commutes e

theorem exists_isWildInertiaElement_of_allPairsCondition (hal : Algebra.IsAlgebraic E A) {W : ValuationSubring A} {f : A → A}
    (hF : WildInertiaAllPairsCondition E W f) : ∃ u : GaloisClosureAutGroup E A, ⇑u = f ∧ IsWildInertiaElement W u := by
  have hadd : ∀ a b, f (a + b) = f a + f b := fun a b => (hF (a, b)).1
  have hmul : ∀ a b, f (a * b) = f a * f b := fun a b => (hF (a, b)).2.1
  have halg : ∀ e : E, f (algebraMap E A e) = algebraMap E A e :=
    fun e => (hF (algebraMap E A e, 0)).2.2.1 ⟨e, rfl⟩
  have h0 : f 0 = 0 := by
    have := hadd 0 0
    rw [add_zero] at this
    simpa using this
  have h1 : f 1 = 1 := by simpa using halg 1
  let φ : A →ₐ[E] A :=
    { toFun := f, map_one' := h1, map_mul' := hmul, map_zero' := h0, map_add' := hadd,
      commutes' := halg }
  have hb : Function.Bijective φ := Algebra.IsAlgebraic.algHom_bijective φ
  refine ⟨AlgEquiv.ofBijective φ hb, rfl, ⟨?_, ?_⟩, ?_⟩
  · exact (fixesValuationSubring_iff_forall_apply_mem _ W).mpr (fun a => (hF (a, 0)).2.2.2.1)
  · exact fun a ha => (hF (a, 0)).2.2.2.2.1 ha
  · exact fun a ha => (hF (a, 0)).2.2.2.2.2 ha

variable (E) in
theorem isClosed_wildInertiaAllPairsCondition [TopologicalSpace A] [DiscreteTopology A] (W : ValuationSubring A) :
    IsClosed {f : A → A | WildInertiaAllPairsCondition E W f} := by
  classical
  unfold WildInertiaAllPairsCondition
  rw [Set.ofPred_forall]
  refine isClosed_iInter fun i => isClosed_setOf_of_depends_on_finset {i.1 + i.2, i.1 * i.2, i.1, i.2}
    (WildInertiaPairCondition E W i) (fun f g h hg => ?_)
  have hab := h (i.1 + i.2) (by simp)
  have hm := h (i.1 * i.2) (by simp)
  have ha := h i.1 (by simp)
  have hb := h i.2 (by simp)
  unfold WildInertiaPairCondition at hg ⊢
  simp only [hab, hm, ha, hb]
  exact hg

end G
end PadicSections
