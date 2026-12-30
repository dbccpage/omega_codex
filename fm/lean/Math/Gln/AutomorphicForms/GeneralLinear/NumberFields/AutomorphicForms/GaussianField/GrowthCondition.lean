import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GaussianField.EulerProducts
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ConductorGrowth.Statement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverse.ChoiceOfPlaces
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ParameterConductorBound.InducedFrobeniusLemmas

open NumberField Filter Complex RamanujanSelberg MeasureTheory Topology
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.NoTransfers
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Main.Top
open GeneralLinearForms.ProductsFromTransfers (tn)
open GeneralLinearForms.Descent (IR auxiliary_assembly_step_holds degs allFieldsUnramifiedCharacterRules_holds was waP unr fl)
open GeneralLinearForms.Growth (Cond analyticConductor)

theorem prod_le_pow (l : Multiset ℂ) {f g : ℂ → ℝ} {t : ℝ} (h : ∀ z, 0 ≤ f z ∧ f z ≤ t * g z) : (l.map f).prod ≤ t ^ l.card * (l.map g).prod := by
  simpa using Multiset.prod_map_le_prod_map₀ f (fun z => t * g z) (fun z _ => (h z).1) fun z (_ : z ∈ l) => (h z).2

theorem growth_of (h : ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k], Growth.St_cond k ∧ Growth.StandardLFunctionGrowth k ∧ Growth.RankinSelbergStripBound k) : St_growth := by
  intro k _ _
  have := s_Ra_adelesLocallyCompact k
  obtain ⟨co, ha, hb⟩ := h k
  obtain ⟨S₁, un⟩ := Steinberg.Places.additiveCharacter_unramified_off_finite (k := k)
  obtain ⟨u, -⟩ := (degs k).inf.exists
  refine ⟨insert u S₁, fun S hS => ?_⟩
  have ne : S.Nonempty := ⟨u, hS (by simp)⟩
  replace un := un S fun v hv => hS (Finset.mem_insert_of_mem hv)
  have eig {f : Form k} {α} (p : Par f S α) : Eigen f := (ev_notMem S).mono fun v hv => ⟨_, p v hv⟩
  have ex : ∀ α : Sys k, ∃ a l, ∀ M, IsCuspidalSystemOfRank S M α → ∃ f : Form k, f.n = M ∧ Par f S α ∧ Cond f S a l := fun α => by
    by_cases e : ∃ f, Par f S α
    · obtain ⟨f, p⟩ := e
      obtain ⟨a, l, c⟩ := co.ex f S (eig p)
      obtain ⟨v, -, hv⟩ := ((degs k).inf.and_eventually (ev_notMem S)).exists
      exact ⟨a, l, fun M r => ⟨f, (p v hv).1.symm.trans (r.card v hv).1, p, c⟩⟩
    · exact ⟨0, 0, fun M ⟨f, _, p⟩ => (e ⟨f, p⟩).elim⟩
  choose a l ex using ex
  have Q1 (α) : 1 ≤ ∏ v ∈ S, q v ^ a α v := by
    simpa using Finset.prod_le_prod₀ (s := S) (f := fun _ => (1 : ℝ)) (fun _ _ => zero_le_one) fun v _ => one_le_pow₀ (n := a α v) (one_le_two.trans ((numberFieldPlaces_residueCard_holds k).1 v))
  have one (α y) : 1 ≤ analyticConductor S (a α) (l α) y := one_le_mul_of_one_le_of_one_le (Q1 α) (by
    simpa using prod_le_pow (∑ σ, l α σ) (f := fun _ => 1) (g := fun z => 1 + ‖z + y * I‖) (t := 1) fun z => by simp)
  have move (α) (y y' : ℝ) : analyticConductor S (a α) (l α) y' ≤ (1 + |y' - y|) ^ (∑ σ, l α σ).card * analyticConductor S (a α) (l α) y := by
    rw [analyticConductor, analyticConductor, mul_left_comm]
    refine mul_le_mul_of_nonneg_left (prod_le_pow _ fun z => ⟨by positivity, ?_⟩) (zero_le_one.trans (Q1 α))
    have := norm_add_le (z + y * I) (((y' - y : ℝ) : ℂ) * I)
    rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, show z + y * I + ((y' - y : ℝ) : ℂ) * I = z + y' * I by push_cast; ring] at this
    nlinarith [mul_nonneg (abs_nonneg (y' - y)) (norm_nonneg (z + y * I))]
  have slow (M α) (r : IsCuspidalSystemOfRank S M α) (y y' : ℝ) (e : |y' - y| ≤ 1) : analyticConductor S (a α) (l α) y' ≤ 2 ^ (Fintype.card (k →+* ℂ) * M) * analyticConductor S (a α) (l α) y := by
    obtain ⟨f, rfl, -, c⟩ := ex α M r
    refine (move α y y').trans (mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans (one α y)))
    rw [Multiset.card_sum, Finset.sum_congr rfl fun σ _ => co.card f S _ _ c σ, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have both : ∀ M ≥ 2, ∀ j ≥ 2, Even j → ∀ ε > (0 : ℝ), ∃ C : ℝ, ∀ α, IsCuspidalSystemOfRank S M α → ∃ L Λ, Arcs.IsStd (lr α) L ∧ IsEntirePartialLFunction₃ S α Λ ∧ ∀ y : ℝ, volume {t ∈ Set.Icc y (y + 1) |
      ¬(analyticConductor S (a α) (l α) y ^ j ≤ C * ‖L (1 / 2 - (j : ℕ) + (t : ℝ) * I)‖ ∧ analyticConductor S (a α) (l α) y ^ j ≤ C * ‖Λ (1 / 2 - (j : ℕ) + (t : ℝ) * I)‖)} ≤ .ofReal ε := by
    intro M hM j hj ev ε hε
    obtain ⟨e1, e2⟩ := ha M hM S ne un
    obtain ⟨C, -, hC⟩ := e2 j hj ev ε hε
    refine ⟨(2 ^ (Fintype.card (k →+* ℂ) * M)) ^ j * C, fun α r => ?_⟩
    obtain ⟨f, e, p, c⟩ := ex α M r
    obtain ⟨β, L, Λ, rt, st, pt⟩ := e1 f α e p
    obtain rfl : lr α = β := ((s_lr k (unr k)).congr _ _ ((ev_notMem S).mono fun v hv => (FunctorialLifts₂.sat_eq (p v hv)).symm)).trans (B.hasRoots (s_lr k (unr k)) f β (eig p) rt).2
    refine ⟨L, Λ, ⟨Link.G.mero st.1, fun s _ => st.1.analyticAt s, st.2⟩, pt, fun y => le_trans (measure_mono ?_)
      (hC f α _ _ _ L Λ e p rt c st pt y).2.2.2.2⟩
    refine fun t ⟨ht, n⟩ => ⟨ht, fun g => n ?_⟩
    have := pow_le_pow_left₀ (zero_le_one.trans (one α y)) (slow M α r t y (abs_le.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩)) j
    rw [mul_pow] at this
    simp only [mul_assoc]
    exact ⟨this.trans (mul_le_mul_of_nonneg_left g.1 (by positivity)), this.trans (mul_le_mul_of_nonneg_left g.2 (by positivity))⟩
  refine ⟨fun α => analyticConductor S (a α) (l α), one, fun M _ => ⟨_, slow M⟩, fun M _ α _ => ⟨_, _, fun y => by simpa [mul_comm] using move α 0 y⟩,
    fun M hM j hj ev => ?_, fun M hM j hj ev ε hε => ?_, ?_⟩
  · obtain ⟨C, hC⟩ := both M hM j hj ev (1 / 2) one_half_pos
    refine ⟨C, fun α r => ?_⟩
    obtain ⟨L, Λ, st, -, m⟩ := hC α r
    refine ⟨L, st, fun y => by_contra fun n => ?_⟩
    have := (measure_mono (s := Set.Icc y (y + 1)) fun t ht => by
      exact ⟨ht, fun g => n ⟨t, abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩, g.1⟩⟩).trans (m y)
    rw [Real.volume_Icc, ENNReal.ofReal_le_ofReal_iff (by positivity)] at this
    linarith
  · obtain ⟨C, hC⟩ := both M hM j hj ev ε hε
    refine ⟨C, fun α r => ?_⟩
    obtain ⟨L, Λ, -, st, m⟩ := hC α r
    exact ⟨Λ, st, fun y => le_trans (measure_mono (by exact fun t ⟨ht, n⟩ => ⟨ht, fun g => n.not_ge g.2⟩)) (m y)⟩
  · rintro M n γ l ⟨π, rfl, p⟩
    obtain ⟨e1, b, e2⟩ := hb M (by linarith [π.pos]) S ne un π γ l p
    refine ⟨b, fun R => (e2 R).imp fun C hC α r => ?_⟩
    obtain ⟨f, e, p', c⟩ := ex α M r
    obtain ⟨Λ, pt⟩ := e1 f α e p'
    exact ⟨Λ, by simp only [tensor_comm₃ (γ _)]; exact pt, hC f α _ _ Λ e p' c pt⟩

end GeneralLinearForms.NoTransfers
