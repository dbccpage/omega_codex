import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GoodField.Reciprocity
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CompletionsAndLevels.Main
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.AllNumberFields.VarietiesFromTransfers

open NumberField Filter RamanujanSelberg Complex
open scoped Classical ComplexConjugate
noncomputable section
namespace GeneralLinearForms.Fields
open GeneralLinearForms.MainTheorems₃ GeneralLinearForms.MainTheorems₃.MaassForms₂ GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Link GeneralLinearForms.Local GeneralLinearForms.Link.G GeneralLinearForms.Main.Top
variable {K : Type} [Field K] [NumberField K]

open Matrix Topology GeneralLinearForms.Twisted in
theorem polesSumsAt (t : GlobalAt K) : PolesOfSums K := fun Y γ l T hY W u => by
  have api := t.systems
  have f := eventually_cofinite.1 hY.2
  have : ∀ v, ∃ b : Fin Y.r → Multiset ℂ, v ∉ f.toFinset → (∀ i, Sat v (Y.f i).φ (b i)) ∧ γ v = ∑ i, b i := fun v => by
    by_cases s : Y.HasIsobaricSatakeParameters v (γ v)
    · exact ((LocalInverseRoots.sat_iff hY.1).1 s).imp fun b e _ => e
    · exact ⟨0, fun n => absurd (f.mem_toFinset.2 s) n⟩
  choose b hb using this
  have ev := f.toFinset.eventually_cofinite_notMem
  choose L T' _ _ w sat po _ using fun i => t.riemann.2.2.1 (Y.f i) f.toFinset (b · i) fun v hv => (hb v hv).1 i
  have s := Link.Y.Whole.sum api Finset.univ (fun i => (api.sat ⟨1, fun _ => Y.f i, 0⟩ (b · i) ⟨fun _ => rfl, ev.mono fun v hv => ⟨fun _ => b v i, fun _ => (hb v hv).1 i, by simp⟩⟩).1) w
  rw [Whole, ← api.congr γ _ (ev.mono fun v hv => by rw [(hb v hv).2, Finset.sum_apply])] at s
  rw [poles_unique W s, Multiset.count_sum', Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with h
  · rw [shifted (S := (eventually_cofinite.1 h).toFinset) (u := u) (w i) fun v hv => (sat i v).2 _ (by simpa using hv), Multiset.count_singleton_self]
  · obtain e | ⟨u', e, -, k⟩ := po i <;> rw [e]
    · rfl
    · exact Multiset.count_eq_zero.2 fun x => h (ev.mono fun v hv => by rw [Multiset.mem_singleton.1 x, ← k v hv]; exact (hb v hv).1 i)

open GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.MainTheorems₃.MaassForms₂.Ord GeneralLinearForms.Proofs₂.SelbergMembership_one in
theorem orderAt (o₀ : GlobalAt ℚ) (o : GlobalAt K) (wi : WeakInduction ℚ K) : FiniteOrder K := by
  rintro γ wa S β μ N ε T Λ ⟨hN, d, fe, L, hL, e⟩ hβ hμ
  obtain ⟨wq, li⟩ := ((inverseRootsTwistInduction_holds K).2 o.systems).2 o₀.systems wi γ wa
  obtain ⟨S₀, H, T₀, fo, eu⟩ := sums o₀.systems wq
  have b := le_one o.riemann.2.1 wa
  have b₀ := fun v (_ : v ∈ S₀) => le_one o₀.riemann.2.1 wq v
  obtain ⟨Y, -, r⟩ := o.systems.full γ wa
  obtain ⟨C, hC⟩ := right (fun v => ⟨(r v).1, b v⟩) hL
  obtain ⟨fP, ⟨D, hD⟩, -⟩ := poly T
  obtain ⟨-, -, R, hR⟩ := poly T₀
  have m : HasOrderOneGrowthRightHalfPlane fun s => (N : ℂ) ^ (s / 2) * (loc S β μ s)⁻¹ := by
    simpa only [loc, mul_inv, Multiset.prod_map_inv, inv_inv] using (pow hN).mul ((euler_product_and_inv_growth hβ).2.mul (prod μ _ fun x hx => gamma (hμ x hx)))
  have n : ∀ s : ℂ, 0 < s.re → loc S β μ s ≠ 0 := fun s hs => mul_ne_zero (prod_eulerFactor_ne_zero hβ hs) (invGammaProd_ne_zero_of_re_pos μ hμ s hs)
  refine Ord.main (R := R) d fe (m.mul (bdd (f := fun _ => (C * D : ℝ)) _ fun _ _ => le_rfl)) (m.mul ((euler_product_and_inv_growth (S := S) fun v _ => b v).1.mul (euler_product_and_inv_growth b₀).2))
    (converseParameterLists_fo_holds.1 _ _ fP fo) (fun s hs => ?_) fun s hs hi => ?_
  · rw [(eq_mul_inv_iff_mul_eq₀ (n s (by linarith))).2 (e s (by linarith)), mul_assoc _ _ (L s), mul_right_comm, norm_mul, norm_mul (_ * _), mul_assoc ‖_‖, norm_mul _ (L s), norm_real]
    refine mul_le_mul_of_nonneg_left ((mul_le_mul (hD s) (hC s (by linarith)) (norm_nonneg _) ((norm_nonneg _).trans (hD s))).trans ?_) (norm_nonneg _)
    rw [mul_right_comm, mul_comm D]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  have i := idt (((d.mul (pol_diff T₀)).mul (loc_diff S β μ)).mul (differentiable_prod_eulerFactor S₀ (lr (inductionToRat γ)))).differentiableOn
    (((pow_diff hN).mul (differentiable_prod_eulerFactor S (lr γ))).mul (fP.1.mul fo.1)).differentiableOn (fun s hs => by
      have p := G.up (S₀ := ∅) (fun _ => by simp) (less (g := fun v => (eulerFactorPolynomial (lr γ v) (qs v s))⁻¹) (Finset.empty_subset S) (hL s hs))
      rw [← inductionToRat, ← li] at p
      have x := p.unique (less (g := fun v => (eulerFactorPolynomial (lr (inductionToRat γ) v) (qs v s))⁻¹) (Finset.empty_subset S₀) (eu s hs))
      simp only [Finset.sdiff_empty, Finset.prod_inv_distrib, ← div_eq_mul_inv, div_div] at x
      rw [div_eq_div_iff (prod_eulerFactor_ne_zero (fun v _ => b v) (by linarith)) (mul_ne_zero (pol_ne T₀ (by linarith)) (prod_eulerFactor_ne_zero b₀ (by linarith)))] at x
      simp only [Pi.mul_apply]
      linear_combination (G.pol T₀ s * ∏ v ∈ S₀, eulerFactorPolynomial (lr (inductionToRat γ) v) (qs v s)) * e s hs + (N : ℂ) ^ (s / 2) * (T.map fun τ : ℝ => (s - τ * I) * (s - 1 - τ * I)).prod * x) (s := s) (by linarith)
  refine (le_mul_of_one_le_right (norm_nonneg _) (hR s hi)).trans_eq ?_
  have := n s (by linarith)
  have := prod_eulerFactor_ne_zero b₀ (s := s) (by linarith)
  simp only [← norm_mul, Pi.mul_apply] at i ⊢
  congr 1
  field_simp
  linear_combination i

theorem automorphicAt (X : Frame) (t : GlobalAt K) : AllVarietiesAt K IsAutomorphic ∧ EachDegree K IsOfWeight := by
  refine ⟨fun d c S hS => ?_, fun d c S s α h j l =>
    (VarietiesAutomorphy.algebraic varietiesAreParameters GaussianCohomology.Weil.riemannHypothesis FiniteCoverTheory.Main.integral K d c S s α h j l).2 t.covers.2.2.1⟩
  obtain ⟨L, _, _, Θ, hE, h⟩ := varietiesAreParameters
  exact ⟨(h K d c S hS).1, fun α x j l => (VarietiesAutomorphy.au ((t.covers.2.1 L Θ hE _).1 ((h K d c S hS).2 α x j l))).auto X t.ramanujan.1 t.transfers.1⟩

theorem s_more : St_more := fun C t₀ K _ _ g t => by
  obtain ⟨L, _, _, ⟨Θ⟩, hE⟩ := LanglandsGroupTheory.Main.equipped_exists
  obtain ⟨X, -⟩ := C.frame L Θ hE
  exact {
    poles := polesSumsAt t
    completions := ⟨zeros K, orderAt t₀ t g.1⟩
    product := EpsilonFactors₂.joinEps FormsOfAllRanks.Main.riemannHypothesis FormsOfAllRanks.Main.rankOne t₀.ramanujan.1 K (Descent.unr K) g.1
    level := Level.bound (EpsilonFactors₂.base_of (Descent.unr K) t.riemann.2.1)
    roots := fun _ => eigenU t.systems
    automorphic := automorphicAt X.toFrame t
    reciprocity := SingleFieldReciprocity.reciprocity t }

end GeneralLinearForms.Fields
