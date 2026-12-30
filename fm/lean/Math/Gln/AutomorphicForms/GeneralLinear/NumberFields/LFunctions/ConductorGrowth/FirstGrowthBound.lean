import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ConductorGrowth.FiniteEulerFactors
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodZetaIntegrals.LocalTheory

open NumberField Filter Complex RamanujanSelberg MeasureTheory
open scoped Classical ComplexConjugate Topology

noncomputable section
namespace GeneralLinearForms.Growth
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Main.Top
open GeneralLinearForms.Arcs (HasRoots eulerTw)
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {S : Finset (Pl k)} {α β : Sys k} {L L' : ℂ → ℂ} {M : ℕ}
namespace A

theorem all {f : Pl k → ℂ} {x : ℂ} : HasProd (fun v : {v // v ∉ (∅ : Finset (Pl k))} => f v) x ↔ HasProd f x :=
  hasProd_subtype_iff_of_mulSupport_subset (s := {v | v ∉ (∅ : Finset (Pl k))}) (by simp)

theorem tw_one (s : ℂ) : eulerTw 1 β s = ∏' v : {v // v ∉ (∅ : Finset (Pl k))}, (eulerFactorPolynomial (β v) (qs v.1 s))⁻¹ := by
  refine .trans ?_ (tprod_subtype_eq_of_mulSupport_subset (s := {v | v ∉ (∅ : Finset (Pl k))}) (f := fun v => (eulerFactorPolynomial (β v) (qs v s))⁻¹) (by simp)).symm
  simp [eulerTw, Arcs.pol, eulerFactorPolynomial, Arcs.placeNormNegPow, qs, q, GaussianFoundations.Ideles.pnorm]

theorem part_std (h : ∀ v, (β v).card ≤ M ∧ ∀ z ∈ β v, ‖z‖ ^ 2 < q v) (s : Std β L) : IsEntirePartialLFunction ∅ β L :=
  let ⟨_, e⟩ := s.2; part_of (fun v _ => ⟨(h v).1, fun z hz => ((h v).2 z hz).le⟩) s.1 fun s hs => (e s hs).trans (tw_one s)

theorem uniq (h : IsEntirePartialLFunction S α L) (h' : IsEntirePartialLFunction S α L') : L = L' := funext fun _ =>
  eq_of_right (s₀ := 3) (σ := 2) isOpen_univ convex_univ h.1.differentiableOn h'.1.differentiableOn trivial (by norm_num) (fun s _ hs => (h.2 s hs).unique (h'.2 s hs)) trivial

theorem size (k : Type) [Field k] [NumberField k] (M : ℕ) : ∃ B ≥ (1 : ℝ), ∀ (β : Sys k) L, (∀ v, (β v).card ≤ M ∧ ∀ z ∈ β v, ‖z‖ ^ 2 < q v) → IsEntirePartialLFunction ∅ β L →
    ∀ s : ℂ, 2 < s.re → ‖L s‖ ≤ B ∧ 1 ≤ B * ‖L s‖ := by
  obtain ⟨B, H⟩ := euler k M
  refine ⟨max B 1, le_max_right _ _, fun β L h p s hs => ?_⟩
  obtain ⟨P, -, e, b⟩ := H ∅ β fun v _ => ⟨(h v).1, fun z hz => ((h v).2 z hz).le⟩
  rw [(p.2 s hs).unique (e s hs)]
  exact ⟨(b s hs).1.trans (le_max_left _ _), (b s hs).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))⟩

theorem cut (h : ∀ v, (β v).card ≤ M ∧ ∀ z ∈ β v, ‖z‖ ^ 2 < q v) (p : IsEntirePartialLFunction ∅ β L) (e : ∀ v ∉ S, β v = α v) : IsEntirePartialLFunction S α fun s => (∏ v ∈ S, eulerFactorPolynomial (β v) (qs v s)) * L s := by
  refine ⟨.mul (.fun_finsetProd fun v _ => ?_) p.1, fun s hs => ?_⟩
  · induction β v using Multiset.induction_on with
    | empty => simp [eulerFactorPolynomial]
    | cons a m ih =>
      simp only [eulerFactorPolynomial, Multiset.map_cons, Multiset.prod_cons] at ih ⊢
      exact .mul (by simp only [residueCpow_eq_exp_log]; fun_prop) ih
  obtain ⟨B, H⟩ := euler k M
  obtain ⟨P, -, eP, -⟩ := H S β fun v _ => ⟨(h v).1, fun z hz => ((h v).2 z hz).le⟩
  obtain ⟨B, -, H⟩ := size k M
  have key {f : Pl k → ℂ} {x} (g : HasProd (fun v : {v // v ∉ S} => f v) x) : HasProd f ((∏ v ∈ S, f v) * x) := (S.hasProd f).mul_compl g
  have e1 := ((all (f := fun v => (eulerFactorPolynomial (β v) (qs v s))⁻¹)).1 (p.2 s hs)).unique (key (eP s hs))
  have n : L s ≠ 0 := fun z => by have := (H β L h p s hs).2; simp [z] at this; linarith
  rw [Finset.prod_inv_distrib] at e1
  beta_reduce
  rw [e1, mul_inv_cancel_left₀ fun z => n (by simp [e1, z])]
  exact (eP s hs).congr_fun fun v => by rw [← e v v.2]

theorem card_sum_eq_card_embeddings_mul (cd : St_cond k) {f : Form k} {a l} (h : Cond f S a l) : (∑ σ, l σ).card = Fintype.card (k →+* ℂ) * f.n := by
  simp [Multiset.card_sum, cd.card f S a l h]

theorem level (S : Finset (Pl k)) (a : Pl k → ℕ) (h : ∀ v, (β v).card ≤ M) : ‖∏ v ∈ S, (q v : ℂ) ^ ((a v : ℤ) - (β v).card)‖ ≤ ∏ v ∈ S, q v ^ a v ∧
    ∏ v ∈ S, q v ^ a v ≤ (∏ v ∈ S, q v ^ M) * ‖∏ v ∈ S, (q v : ℂ) ^ ((a v : ℤ) - (β v).card)‖ := by
  have q1 (v : Pl k) : 1 ≤ q v := by linarith [(numberFieldPlaces_residueCard_holds k).1 v]
  simp only [norm_prod, norm_zpow, fun v : Pl k => Complex.norm_of_nonneg (q_pos v).le, ← Finset.prod_mul_distrib, ← zpow_natCast, fun v : Pl k => (zpow_add₀ (q_pos v).ne' · · |>.symm)]
  constructor <;> exact Finset.prod_le_prod₀ (fun v _ => (zpow_pos (q_pos v) _).le) fun v _ => zpow_le_zpow_right₀ (q1 v) (by have := h v; omega)

end A
open A

theorem s_a (cd : St_cond k) (sh : St_shift k) : StandardLFunctionGrowth k := by
  intro M hM S ne un
  obtain ⟨C, C0, H⟩ := sh M hM
  replace H := H S ne un
  refine ⟨fun f α n p => ?_, ?_⟩
  · have eg : Eigen f := S.eventually_cofinite_notMem.mono fun v hv => ⟨_, p v hv⟩
    choose β hβ _ using Arcs.LocalZetaIntegralTheory.roots eg
    obtain ⟨a, l, c⟩ := cd.ex f S eg
    obtain ⟨h, L, s, -⟩ := H f α β a l n p hβ c
    have h' := fun v => And.intro (h v).1 (h v).2.1
    exact ⟨β, L, _, hβ, s, cut h' (part_std h' s) fun v hv => ((h v).2.2 hv).1⟩
  rintro j j2 ⟨i, hi⟩ ε ε0
  obtain rfl : j = 2 * i := by omega
  set D := Fintype.card (k →+* ℂ) * M
  set η := ε / (D + S.card * M + 1) with hη
  have η0 : 0 < η := by positivity
  obtain ⟨δ, ⟨⟨d1, d2⟩, d3⟩, δ0⟩ := (((((S.eventually_all).2 fun v _ => circ v η0).and (nhdsWithin_le_nhds (eventually_le_nhds ε0))).and
    (nhdsWithin_le_nhds (eventually_le_nhds (half_pos η0)))).and self_mem_nhdsWithin).exists
  obtain ⟨B, B1, hB⟩ := size k M
  obtain ⟨K₂, K2, h2⟩ := arch D (2 * i) δ0
  obtain ⟨K₃, K3, h3⟩ := fin S M (1 / 2 - (2 * i : ℕ)) δ0
  have c0 : 0 < ‖C‖ ^ i := by positivity
  have T0 : 0 < (∏ v ∈ S, q v ^ M) ^ (2 * i) := pow_pos (Finset.prod_pos fun v _ => pow_pos (q_pos v) _) _
  obtain ⟨K₁, K1, k1, k2⟩ : ∃ K ≥ (1 : ℝ), B ≤ K * ‖C‖ ^ i ∧ (∏ v ∈ S, q v ^ M) ^ (2 * i) * B * ‖C‖ ^ i ≤ K :=
    ⟨max 1 (max _ _), le_max_left _ _, (div_le_iff₀ c0).1 ((le_max_left _ _).trans (le_max_right _ _)), (le_max_right _ _).trans (le_max_right _ _)⟩
  have up {x y c : ℝ} (h : x ≤ c * y) (y0 : 0 ≤ y) (hc : c ≤ K₁ * K₂ * K₃) : x ≤ K₁ * K₂ * K₃ * y := h.trans (mul_le_mul_of_nonneg_right hc y0)
  have m2 : K₁ * K₂ ≤ K₁ * K₂ * K₃ := le_mul_of_one_le_right (by positivity) K3
  have m1 := (le_mul_of_one_le_right (by positivity : 0 ≤ K₁) K2).trans m2
  refine ⟨K₁ * K₂ * K₃, by positivity, fun f α β a l L L' n p hβ c s s' => ?_⟩
  obtain ⟨h, L₀, s₀, eq⟩ := H f α β a l n p hβ c
  have h' := fun v => And.intro (h v).1 (h v).2.1
  have pL := part_std h' s
  obtain rfl := uniq pL (part_std h' s₀)
  obtain rfl := uniq s' (cut h' pL fun v hv => ((h v).2.2 hv).1)
  have lc : (∑ σ, l σ).card = D := (card_sum_eq_card_embeddings_mul cd c).trans (by rw [n])
  obtain ⟨q1, q2⟩ := level S a fun v => (h v).1
  have it := iter s.1 (fun s hs z => by have := (hB β L h' pL s hs).2; simp [z] at this; linarith) eq i
  generalize ∏ v ∈ S, (q v : ℂ) ^ ((a v : ℤ) - (β v).card) = Q' at q1 q2 it
  simp only [analyticConductor, mul_pow, norm_mul]
  have Q0 := (norm_nonneg _).trans q1
  generalize ∏ v ∈ S, q v ^ a v = Q at q1 q2 Q0
  generalize ∑ σ, l σ = m at lc it
  have a0 (y : ℝ) : 0 ≤ Q ^ (2 * i) * (m.map fun z => 1 + ‖z + y * I‖).prod ^ (2 * i) := mul_nonneg (by positivity) ((even_two_mul i).pow_nonneg _)
  have a1 (y : ℝ) : ‖L (1 / 2 - (2 * i : ℕ) + y * I)‖ ≤ K₁ * (Q ^ (2 * i) * PP m (2 * i) y) ∧ Q ^ (2 * i) * PP m (2 * i) y ≤ K₁ * ‖L (1 / 2 - (2 * i : ℕ) + y * I)‖ := by
    obtain ⟨b1, b2⟩ := hB β L h' pL (1 / 2 + (2 * i : ℕ) + y * I) (by have : (1 : ℝ) ≤ i := mod_cast (by omega : 1 ≤ i); simp; linarith)
    have p0 := (h2 m y lc).1
    constructor
    · refine le_of_mul_le_mul_left ((it y).trans_le (le_of_le_of_eq (b := Q ^ (2 * i) * PP m (2 * i) y * (K₁ * ‖C‖ ^ i)) ?_ (by ring))) c0
      gcongr
      exact b1.trans k1
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right k2 (norm_nonneg _))
      rw [mul_assoc, it y]
      calc _ ≤ ((∏ v ∈ S, q v ^ M) * ‖Q'‖) ^ (2 * i) * PP m (2 * i) y * 1 := by rw [mul_one]; gcongr
        _ ≤ _ := (mul_le_mul_of_nonneg_left b2 (mul_nonneg ((even_two_mul i).pow_nonneg _) p0)).trans_eq (by ring)
  have a2 (y : ℝ) : ‖L (1 / 2 - (2 * i : ℕ) + y * I)‖ ≤ K₁ * K₂ * (Q ^ (2 * i) * (m.map fun z => 1 + ‖z + y * I‖).prod ^ (2 * i)) :=
    (a1 y).1.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h2 m y lc).2.1 (by positivity)) (by positivity)).trans_eq (by ring))
  have a3 (y : ℝ) (g : ∀ z ∈ m, δ ≤ |y + z.im|) : Q ^ (2 * i) * (m.map fun z => 1 + ‖z + y * I‖).prod ^ (2 * i) ≤ K₁ * K₂ * ‖L (1 / 2 - (2 * i : ℕ) + y * I)‖ :=
    calc _ ≤ K₂ * (Q ^ (2 * i) * PP m (2 * i) y) := (mul_le_mul_of_nonneg_left ((h2 m y lc).2.2 g) (by positivity)).trans_eq (by ring)
      _ ≤ _ := (mul_le_mul_of_nonneg_left (a1 y).2 (by positivity)).trans_eq (by ring)
  refine fun y => ⟨?_, up (a2 y) (a0 y) m2, (mul_le_mul (h3 β y h').1 (a2 y) (norm_nonneg _) (by positivity)).trans_eq (by ring),
    fun g => up (a3 y fun z hz => le_trans d2 (g z hz)) (norm_nonneg _) m2, ?_⟩
  · rintro _ rfl
    exact ⟨up (a1 y).1 (mul_nonneg (by positivity) (h2 m y lc).1) m1, up (a1 y).2 (norm_nonneg _) m1⟩
  have v1 := volume_union_le_card_mul m (p := fun z => Metric.ball (-z.im) δ) η0.le (fun z => by rw [Real.volume_ball]; exact ENNReal.ofReal_le_ofReal (by linarith )) lc.le
  have v2 := (measure_biUnion_finset_le S _).trans (Finset.sum_le_sum fun v hv => volume_union_le_card_mul (β v) η0.le (fun z => d1 v hv (1 / 2 - (2 * i : ℕ)) z y) (h v).1)
  refine ((measure_mono ?_).trans (measure_union_le _ _)).trans ((add_le_add v1 v2).trans ?_)
  · rintro t ⟨ht, bad⟩
    by_contra g
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, ht, true_and, not_or, not_exists, not_and, not_lt, Metric.mem_ball, Real.dist_eq, sub_neg_eq_add] at g
    refine bad ⟨up (a3 t g.1) (norm_nonneg _) m2, (a3 t g.1).trans ?_⟩
    exact (le_mul_of_one_le_right (by positivity) ((h3 β t h').2 g.2)).trans_eq (by ring)
  · rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity, ← ENNReal.ofReal_add (by positivity) (by positivity), Finset.sum_const, nsmul_eq_mul]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [eq_div_iff (by positivity)] at hη
    nlinarith

end GeneralLinearForms.Growth
