import Gln.AnabelianGeometry.Foundations.TraceFormula.LocalWeights.QuotientBasis
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.TraceFormula.ModuleCounting.PolynomialCoordinates
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics _root_.PadicSections.G.HE
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {k : ℕ} {X : Ce ka K} {x : P ka K} {t : K} {N : ℤ}

structure SumRepresentationHypotheses (ka : Type) {K : Type} [Field ka] [Field K] [Algebra ka K] (C : CoordinateChart K) (S : ValuationSubringSet K) (T : Finset (P ka K)) : Prop where
  pt : PointsAreDegreeOnePlaces
  kit : FreeVariableSumClosure
  ok : IsAdmissibleCurveCoordinates C ka S
  hT : ∀ x, x ∈ T ↔ x.1 ∈ S

def IsRepresentedBySum (ka : Type) [Field ka] [Algebra ka K] (C : CoordinateChart K) [Fact C.p.Prime] (σ : Type)
    (F : ∀ X : Ce ka K, (X.L →ₐ[K] Cl K) → (σ → X.kb) → HR.Qb) : Prop :=
  ∃ h, R0 C σ h ∧ ∀ X ι a, X.IsValidConstantExtension → h X.n (cv X ι ∘ a) = F X ι a
variable {C : CoordinateChart K} [Fact C.p.Prime] {S : ValuationSubringSet K} {T : Finset (P ka K)} {σ τ : Type}

theorem isRepresentedBySum_add_and_mul (H : SumRepresentationHypotheses ka C S T) {F F'} (h : IsRepresentedBySum ka C σ F) (h' : IsRepresentedBySum ka C σ F') :
    IsRepresentedBySum ka C σ (fun X ι a => F X ι a + F' X ι a) ∧ IsRepresentedBySum ka C σ fun X ι a => F X ι a * F' X ι a := by
  have k := (H.kit ka K C S T H.ok H.hT).2 σ Unit
  obtain ⟨u, u1, u2⟩ := h
  obtain ⟨g, g1, g2⟩ := h'
  exact ⟨⟨_, (k.1 u g u1 g1).1, fun X ι a hX => by simp only [Pi.add_apply, u2 X ι a hX, g2 X ι a hX]⟩,
    ⟨_, (k.1 u g u1 g1).2, fun X ι a hX => by simp only [Pi.mul_apply, u2 X ι a hX, g2 X ι a hX]⟩⟩

theorem isRepresentedBySum_const_mul_pow (H : SumRepresentationHypotheses ka C S T) {c} (hc : Cyc c) (g : HR.Qbˣ) : IsRepresentedBySum ka C σ fun X _ _ => c * (g : HR.Qb) ^ X.n :=
  ⟨_, ((H.kit ka K C S T H.ok H.hT).2 σ Unit).2.1 c g hc, fun _ _ _ _ => rfl⟩

theorem isRepresentedBySum_finset_sum_and_prod (H : SumRepresentationHypotheses ka C S T) {I : Type} (s : Finset I) (F : I → _) (hF : ∀ i, IsRepresentedBySum ka C σ (F i)) :
    IsRepresentedBySum ka C σ (fun X ι a => ∑ i ∈ s, F i X ι a) ∧ IsRepresentedBySum ka C σ fun X ι a => ∏ i ∈ s, F i X ι a := by
  induction s using Finset.induction_on with
  | empty => exact ⟨by simpa using isRepresentedBySum_const_mul_pow H (zero_mem _) 1, by simpa using isRepresentedBySum_const_mul_pow H (one_mem _) 1⟩
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi, Finset.prod_insert hi]
    exact ⟨(isRepresentedBySum_add_and_mul H (hF i) ih.1).1, (isRepresentedBySum_add_and_mul H (hF i) ih.2).2⟩

theorem isRepresentedBySum_finsum_sumElim (H : SumRepresentationHypotheses ka C S T) [Fintype τ] {F} (hf : IsRepresentedBySum ka C (σ ⊕ τ) F) :
    IsRepresentedBySum ka C σ fun X ι a => ∑ᶠ z : τ → X.kb, F X ι (Sum.elim a z) := by
  obtain ⟨g, g1, g2⟩ := hf
  refine ⟨_, ((H.kit ka K C S T H.ok H.hT).2 σ τ).2.2.2 g g1, fun X ι a hX => ?_⟩
  have hr := ((H.pt ka K C S T H.ok H.hT).2.2 _ ι hX).1
  have hm : ∀ w, Fx C X.n w ↔ ∃ c, cv _ ι c = w := fun w => (Set.ext_iff.1 hr w).symm
  refine finsum_eq_finsum_of_rel (fun y z => y = cv _ ι ∘ z) _ _ ?_ ?_ (fun z _ => ⟨_, rfl⟩) ?_ ?_
  · rintro _ z rfl
    rw [finsum_eq_if, if_pos (by exact fun i => (hm _).2 ⟨_, rfl⟩), ← g2 X ι (Sum.elim a z) hX, Sum.comp_elim]
  · intro y hy
    rw [finsum_eq_if] at hy
    choose z hz using fun i => (hm _).1 ((ite_ne_right_iff.1 hy).1 i)
    exact ⟨z, (funext hz).symm⟩
  · rintro _ z z' rfl e
    exact funext fun i => cv_injective₂ _ _ (congrFun e i)
  · rintro _ _ _ rfl rfl; rfl

theorem isRepresentedBySum_indicator_zeroLocus_and_comp_aeval (H : SumRepresentationHypotheses ka C S T) [Fintype τ] (p : τ → MvPolynomial σ ka) :
    (IsRepresentedBySum ka C σ fun _ _ a => if ∀ i, MvPolynomial.aeval a (p i) = 0 then 1 else 0) ∧
    ∀ g, R0 C τ g → IsRepresentedBySum ka C σ fun X ι a => g X.n (cv _ ι ∘ fun i => MvPolynomial.aeval a (p i)) := by
  let φ : ka →+* Cl K := (algebraMap K (Cl K)).comp (algebraMap ka K)
  have := H.ok.2.2.1
  have := Fintype.ofFinite ka
  have k := ((H.kit ka K C S T H.ok H.hT).2 σ τ).2.2.1 (fun i => (p i).map φ) fun i u => by
    rw [CompatibilityTheory.MvPolynomial.coeff_map, Fx, mul_one, ← H.ok.2.1, ← map_pow, Nat.card_eq_fintype_card, FiniteField.pow_card]
  have e : ∀ (X : Ce ka K) ι a, X.IsValidConstantExtension → ∀ q : MvPolynomial σ ka, MvPolynomial.eval (cv X ι ∘ a) (q.map φ) = cv X ι (MvPolynomial.aeval a q) := by
    intro X ι a hX q
    induction q using MvPolynomial.induction_on with
    | C c => simp [cv, φ, hX.2.2.2.2.1]
    | add p q hp hq => simp only [map_add, cv] at *; rw [hp, hq]
    | mul_X p n hp => simp only [map_mul, cv] at *; rw [hp]; simp [cv]
  refine ⟨⟨_, k.1, fun X ι a hX => ?_⟩, fun g hg => ⟨_, k.2 g hg, fun X ι a hX => ?_⟩⟩
  · simp only [e X ι a hX]; simp only [cv, map_eq_zero]
  · simp only [e X ι a hX]; rfl

theorem isRepresentedBySum_rename (H : SumRepresentationHypotheses ka C S T) [Fintype τ] (p : τ → σ) {g} (hg : R0 C τ g) :
    IsRepresentedBySum ka C σ fun X ι a => g X.n (cv _ ι ∘ fun i => a (p i)) := by
  simpa using (isRepresentedBySum_indicator_zeroLocus_and_comp_aeval H fun i => (MvPolynomial.X (p i) : MvPolynomial σ ka)).2 g hg

def IsPolynomialMatrixFamily (σ : Type) (g : ∀ X : Ce ka K, (σ → X.kb) → Matrix (Fin k) (Fin k) X.L) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (p : I → MvPolynomial σ ka) (y : I → Matrix (Fin k) (Fin k) K), ∀ X a, g X a = ExtendedConstantCombination X y fun w => MvPolynomial.aeval a (p w)

theorem isPolynomialMatrixFamily_combination {I : Type} [Fintype I] (y : I → Matrix (Fin k) (Fin k) K) (p : I → σ) :
    IsPolynomialMatrixFamily σ fun (X : Ce ka K) a => ExtendedConstantCombination X y fun w => a (p w) :=
  ⟨I, inferInstance, fun w => MvPolynomial.X (p w), y, fun X a => by simp⟩

theorem isPolynomialMatrixFamily_one : IsPolynomialMatrixFamily σ fun (X : Ce ka K) _ => (1 : Matrix (Fin k) (Fin k) X.L) :=
  ⟨Unit, inferInstance, fun _ => 1, fun _ => 1, fun X a => by simp [ExtendedConstantCombination]⟩

theorem isPolynomialMatrixFamily_add_sub_mul {g g' : ∀ X : Ce ka K, (σ → X.kb) → Matrix (Fin k) (Fin k) X.L} (h : IsPolynomialMatrixFamily σ g) (h' : IsPolynomialMatrixFamily σ g') :
    IsPolynomialMatrixFamily σ (fun X a => g X a + g' X a) ∧ IsPolynomialMatrixFamily σ (fun X a => g X a - g' X a) ∧ IsPolynomialMatrixFamily σ fun X a => g X a * g' X a := by
  obtain ⟨I, _, p, y, e⟩ := h
  obtain ⟨I', _, p', y', e'⟩ := h'
  refine ⟨⟨I ⊕ I', inferInstance, Sum.elim p p', Sum.elim y y', fun X a => ?_⟩, ⟨I ⊕ I', inferInstance, Sum.elim p (-p'), Sum.elim y y', fun X a => ?_⟩,
    ⟨I × I', inferInstance, fun w => p w.1 * p' w.2, fun w => y w.1 * y' w.2, fun X a => ?_⟩⟩
  · simp only [e, e', ExtendedConstantCombination, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  · simp only [e, e', ExtendedConstantCombination, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, map_neg, neg_smul, Finset.sum_neg_distrib, sub_eq_add_neg]
  · simp only [e, e', ExtendedConstantCombination, Fintype.sum_prod_type, map_mul, Finset.sum_mul_sum, smul_mul_smul_comm]

theorem isRepresentedBySum_indicator_mem_constantExtensionSpan (H : SumRepresentationHypotheses ka C S T) {g : ∀ X : Ce ka K, (σ → X.kb) → Matrix (Fin k) (Fin k) X.L} (h : IsPolynomialMatrixFamily σ g)
    (U : Submodule ka (Matrix (Fin k) (Fin k) K)) : IsRepresentedBySum ka C σ fun X _ a => if g X a ∈ ConstantExtensionSpan X U then 1 else 0 := by
  obtain ⟨I, _, p, y, e⟩ := h
  obtain ⟨r, l, hl⟩ := exists_extendedConstantCombination_mem_span_iff U y
  obtain ⟨f, f1, f2⟩ := (isRepresentedBySum_indicator_zeroLocus_and_comp_aeval H fun u : Fin r => ∑ w, p w * MvPolynomial.C (l w u)).1
  refine ⟨f, f1, fun X ι a hX => ?_⟩
  rw [f2 X ι a hX]
  simp only [e, hl X _ hX, map_sum, map_mul, MvPolynomial.aeval_C]
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
