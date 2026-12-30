import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.TripleSequences

namespace ArtinSoluble.D.BoundaryPointRing

open Filter Topology

variable {p : ℕ} [Fact p.Prime] {C : Type} [NormedField C] [NormedAlgebra (PadicAlgCl p) C]

def Dom (a b : Idx → ℝ) : Prop := ∀ r : ℝ, 1 < r → ∀ᶠ t in U3, a t ≤ r * b t

theorem Dom.trans {a b c : Idx → ℝ} (h : Dom a b) (k : Dom b c) : Dom a c := fun r hr => by
  have s : 1 < √r := by rwa [Real.lt_sqrt zero_le_one, one_pow]
  filter_upwards [h _ s, k _ s] with t h k
  grw [h, k, ← mul_assoc, Real.mul_self_sqrt (by linarith)]

theorem Dom.of_le {a : Idx → ℝ} {b : Idx → C} (h : ∀ᶠ t in U3, a t ≤ ‖b t‖) : Dom a (‖b ·‖) :=
  fun _ hr => h.mono fun _ h => h.trans (le_mul_of_one_le_left (norm_nonneg _) hr.le)

theorem valuation_le {a b : Idx → C} : (Val p C).valuation (Lim.mk a) ≤ (Val p C).valuation (Lim.mk b) ↔ Dom (‖a ·‖) (‖b ·‖) := by
  rw [ValuationSubring.valuation_le_iff]
  constructor
  · rintro ⟨⟨c, hc⟩, e⟩ r hr
    obtain ⟨c, rfl⟩ := Lim.mk_surjective c
    filter_upwards [mk_mem_val.1 hc r hr, Lim.mk_eq.1 ((map_mul Lim.mk c b).trans e)] with t h e
    exact e ▸ norm_mul_le_of_le h le_rfl
  · refine fun h => ⟨⟨Lim.mk (a / b), mk_mem_val.2 fun r hr => (h r hr).mono fun t h => ?_⟩,
      (map_mul Lim.mk _ _).symm.trans (Lim.mk_eq.2 ((h 2 one_lt_two).mono fun t h => ?_))⟩
    · exact (norm_div _ _).trans_le (div_le_of_le_mul₀ (norm_nonneg _) (by linarith) h)
    · exact div_mul_cancel_of_imp fun z => by simpa [z] using h

theorem valuation_congr {a b : Idx → C} (h : ∀ᶠ t in U3, ‖a t‖ = ‖b t‖) :
    (Val p C).valuation (Lim.mk a) = (Val p C).valuation (Lim.mk b) :=
  (valuation_le.2 (.of_le (h.mono fun _ => Eq.le))).antisymm (valuation_le.2 (.of_le (h.mono fun _ => Eq.ge)))

variable (p) in
def HasSequenceValuation (a : Lim C) (N : ℕ → ℝ) : Prop :=
  ∃ u, (Val p C).valuation a = (Val p C).valuation (Lim.mk u) ∧ Dom (‖u ·‖) (N ·.1) ∧ Dom (N ·.1) (‖u ·‖)

variable {a b : Lim C} {N M : ℕ → ℝ}

theorem HasSequenceValuation.congr {a b : Idx → C} (h : HasSequenceValuation p (Lim.mk a) N) (e : ∀ᶠ t in U3, ‖a t‖ = ‖b t‖) : HasSequenceValuation p (Lim.mk b) N :=
  h.imp fun _ h => ⟨(valuation_congr e).symm.trans h.1, h.2⟩

variable (p) in
theorem sz_const (c : ℕ → C) : HasSequenceValuation p (Lim.mk (c ·.1)) (‖c ·‖) := ⟨_, rfl, .of_le (by simp), .of_le (by simp)⟩

theorem HasSequenceValuation.le_iff (h : HasSequenceValuation p a N) (k : HasSequenceValuation p b M) :
    (Val p C).valuation a ≤ (Val p C).valuation b ↔ ∀ r : ℝ, 1 < r → ∀ᶠ j in NatHyperfilter, N j ≤ r * M j := by
  obtain ⟨u, e, u1, u2⟩ := h
  obtain ⟨v, e', v1, v2⟩ := k
  rw [e, e', valuation_le]
  exact Iff.trans ⟨fun h => (u2.trans h).trans v1, fun h => (u1.trans h).trans v2⟩ (by simp [Dom, eventually_tripleUltrafilter_iff])

theorem HasSequenceValuation.le (h : HasSequenceValuation p a N) (k : HasSequenceValuation p b M) (h0 : ∀ j, 0 ≤ N j) (le : ∀ j, N j ≤ M j) : (Val p C).valuation a ≤ (Val p C).valuation b :=
  (h.le_iff k).2 fun _ hr => .of_forall fun j => (le j).trans (le_mul_of_one_le_left ((h0 j).trans (le j)) hr.le)

theorem HasSequenceValuation.le_of_tendsto (h : HasSequenceValuation p a N) (k : HasSequenceValuation p b M) {x y : ℝ} (hx : Tendsto N NatHyperfilter (𝓝 x)) (hy : Tendsto M NatHyperfilter (𝓝 y))
    (le : x ≤ y) (y0 : 0 < y) : (Val p C).valuation a ≤ (Val p C).valuation b :=
  (h.le_iff k).2 fun r hr => (hx.eventually_lt (hy.const_mul r) (by nlinarith)).mono fun _ => le_of_lt

theorem sz_of {u : Idx → C} {φ : ℕ → ℕ → ℝ} (le : ∀ j i, φ j i ≤ N j) (h2 : ∀ j, Tendsto (φ j) atTop (𝓝 (N j)))
    (h1 : ∀ j i, Tendsto (fun t => ‖u (j, i, t)‖) atTop (𝓝 (φ j i))) (h0 : ∀ j i, φ j i ≤ 0 → ∀ᶠ t in atTop, u (j, i, t) = 0) :
    HasSequenceValuation p (Lim.mk u) N := by
  suffices ∀ r : ℝ, 1 < r → ∀ᶠ t in U3, ‖u t‖ ≤ r * N t.1 ∧ N t.1 ≤ r * ‖u t‖ from
    ⟨u, rfl, fun r h => (this r h).mono fun _ h => h.1, fun r h => (this r h).mono fun _ h => h.2⟩
  have uf {P : ℕ → Prop} (h : ∀ᶠ n in atTop, P n) : ∀ᶠ n in NatHyperfilter, P n := Nat.hyperfilter_le_atTop h
  refine fun r hr => eventually_tripleUltrafilter_iff.2 (.of_forall fun j => uf ?_)
  rcases ((ge_of_tendsto' (h1 j 0) fun _ => norm_nonneg _).trans (le j 0)).eq_or_lt' with e | e
  · exact .of_forall fun i => uf ((h0 j i ((le j i).trans e.le)).mono fun t h => by simp [h, e])
  have lt : N j < r * N j := by nlinarith
  have := (eventually_le_nhds lt).and ((tendsto_id.const_mul r).eventually_const_le lt)
  exact ((h2 j).eventually this.eventually_nhds).mono fun i h => uf ((h1 j i).eventually h)

end ArtinSoluble.D.BoundaryPointRing
