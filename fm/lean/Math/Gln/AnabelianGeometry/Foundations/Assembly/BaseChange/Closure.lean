import Gln.AnabelianGeometry.Foundations.Statements.BaseChange.Closure
import Gln.AnabelianGeometry.Foundations.TraceFormula.ModuleCounting.SumClosureProperties
noncomputable section
open Classical MvPolynomial
namespace PadicSections.G.FunctionFieldLanglands
open ConstantExtensionBaseChange OrbitSumCombinatorics _root_.PadicSections.G.HE

theorem iff_exists_isTermSum_on_rationalChartPoints {K : Type} [Field K] {C : CoordinateChart K} [Fact C.p.Prime] {S : ValuationSubringSet K} {e s h} : IsFiniteSumOfTermsOnPoints C S e s h ↔ ∃ g, IsTermSum C e (Fin s × Fin C.m) g ∧
    ∀ n, 1 ≤ n → e ∣ n → ∀ x : Fin s → ClosureCoordinateTuple C, (∀ i, x i ∈ RationalChartPoints C S n) → h n x = g n fun u => x u.1 u.2 :=
  ⟨fun ⟨L, a⟩ => ⟨_, ⟨L, fun _ _ _ _ => rfl⟩, a⟩, fun ⟨_, ⟨L, a⟩, b⟩ => ⟨L, fun n hn he x hx => (b n hn he x hx).trans (a n hn he _)⟩⟩

theorem rationalPointSumClosure_of_premise : CurveCutOutByPolynomials → RationalPointSumClosure := by
  intro xd ka K _ _ _ C _ S S' e ok hS hS' _
  obtain ⟨_, hf⟩ := charP_closure_and_one_le_degree ok
  refine ⟨fun s h h' => ⟨⟨[], fun _ _ _ _ _ => rfl⟩, fun ⟨L, a⟩ => ⟨L, fun n hn he x hx => a n hn he x fun i =>
    ⟨(hx i).1.imp fun _ q => ⟨q.1, fun r => q.2 (hS r)⟩, (hx i).2⟩⟩, ?_⟩, fun h tv => ?_⟩
  · simp only [iff_exists_isTermSum_on_rationalChartPoints]
    exact fun ⟨g, a, b⟩ => ⟨fun ⟨g', a', b'⟩ => ⟨_, isTermSum_add a a', fun n hn he x hx => congrArg₂ (· + ·) (b n hn he x hx) (b' n hn he x hx)⟩,
      fun c u hc => ⟨_, isTermSum_mul hf (isTermSum_const_mul_pow hf hc u) a, fun n hn he x hx => congrArg (_ * ·) (b n hn he x hx)⟩⟩
  simp only [iff_exists_isTermSum_on_rationalChartPoints]
  rintro ⟨g, a, b⟩ ⟨g', a', b'⟩
  obtain ⟨T, hT⟩ := exists_finset_places_mem_iff (ka := ka) hS'
  obtain ⟨d, d1, d2⟩ := iff_exists_isTermSum_one_on_fixed.1 (xd ka K C S' T ⟨ok.1, ok.2.1, ok.2.2.1, ok.2.2.2.1, hS', fun V hV => ok.2.2.2.2.2.1 V fun r => hV (hS r), ok.2.2.2.2.2.2⟩ hT).1
  refine ⟨_, isTermSum_fixedPointSum (τ := Fin C.m) hf (isTermSum_mul hf (isTermSum_rename hf (isTermSum_of_one hf d1) Sum.inr) (isTermSum_mul hf
    (isTermSum_rename hf (isTermSum_of_one hf a) fun u => ![Sum.inl (0, u.2), Sum.inr u.2] u.1) (isTermSum_rename hf a' fun u => Sum.inr u.2))), fun n hn he x hx => ?_⟩
  rw [← finsum_fixed_eq_fixedPointSum hf hn]
  refine finsum_congr fun y => ?_
  rw [finsum_eq_if, finsum_eq_if]
  simp only [Sum.elim_inr]
  split_ifs with p q q
  · rw [← d2 n hn y q, if_pos p, one_mul, b' n hn he _ fun _ => p, b n hn (one_dvd n) _ (Fin.forall_fin_two.2 ⟨hx 0, p⟩)]
    congr 2
    ext ⟨i, j⟩
    fin_cases i <;> rfl
  · exact (q p.2).elim
  · rw [← d2 n hn y q, if_neg p, zero_mul]
  · rfl
end PadicSections.G.FunctionFieldLanglands
