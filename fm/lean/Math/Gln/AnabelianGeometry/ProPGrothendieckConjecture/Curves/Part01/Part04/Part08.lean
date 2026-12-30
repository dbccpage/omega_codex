import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part04.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part04.Part07

noncomputable section
namespace ProPGrothendieck.CurveTowers.A.H
open ProPGrothendieck.CurveTowers.S Module Polynomial
open scoped Pointwise
variable {p : ℕ} {X : S.CharPTower p} {W W' : ValuationSubring X.E} {V : Subgroup X.F} {a b z y : X.E}
theorem l3_ev (w : IsPlaceTrivialOnConstants X.k W) {c d} (h : X.HasValueAtPlace₈ W a c) (g : X.HasValueAtPlace₈ W b d) : X.HasValueAtPlace₈ W (a + b) (c + d) ∧ X.HasValueAtPlace₈ W (a * b) (c * d) ∧ X.HasValueAtPlace₈ W (-a) (-c) ∧ W.valuation a ≤ 1 ∧ (W.valuation a < 1 ↔ c = 0) := by
  have k : ∀ c, W.valuation (algebraMap X.k X.E c) ≤ 1 := fun c => (W.valuation_le_one_iff _).2 (w.2 _ (isAlgebraic_algebraMap c))
  have l : W.valuation a ≤ 1 := by simpa using W.valuation.map_add_le h.le (k c)
  unfold CharPTower.HasValueAtPlace₈ at *
  refine ⟨?_, ?_, ?_, l, fun o => value_at_place_unique w h (by simpa [CharPTower.HasValueAtPlace₈] using o), fun o => by simpa [o] using h⟩
  · rw [map_add, add_sub_add_comm]; exact W.valuation.map_add_lt h g
  · rw [map_mul, show ∀ c d, a * b - c * d = a * (b - d) + d * (a - c) from fun _ _ => by ring]
    exact W.valuation.map_add_lt (by rw [map_mul]; exact (mul_le_of_le_one_left' l).trans_lt g) (by rw [map_mul]; exact (mul_le_of_le_one_left' (k d)).trans_lt h)
  · rwa [map_neg, neg_sub_neg, Valuation.map_sub_swap]
def constantTranslatePairs (σ : X.k ≃+* X.k) (z : X.E) : Subring (X.E × X.E) := Subring.closure (Set.range (fun c => (algebraMap _ _ c, algebraMap _ _ (σ c))) ∪ Set.range fun δ : X.F => (δ • z, δ • z))
theorem l3_g {σ : X.k ≃+* X.k} (w : IsPlaceTrivialOnConstants X.k W) (w' : IsPlaceTrivialOnConstants X.k W') (k : ∀ δ : X.F, δ • z ∈ levelIntermediateField X V ∧ ∃ c, X.HasValueAtPlace₈ W (δ • z) c ∧ X.HasValueAtPlace₈ W' (δ • z) (σ c)) : ∀ g ∈ constantTranslatePairs σ z,
    g.1 ∈ levelIntermediateField X V ∧ g.2 ∈ levelIntermediateField X V ∧ ∀ δ : X.F, ∃ c, X.HasValueAtPlace₈ W (δ • g.1) c ∧ X.HasValueAtPlace₈ W' (δ • g.2) (σ c) := by
  intro g m
  induction m using Subring.closure_induction with
  | mem g m =>
    obtain ⟨c, rfl⟩ | ⟨δ, rfl⟩ := m
    · exact ⟨algebraMap_mem _ _, algebraMap_mem _ _, fun δ => ⟨c, by simp [CharPTower.HasValueAtPlace₈]⟩⟩
    · exact ⟨(k δ).1, (k δ).1, fun ε => by simpa only [mul_smul] using (k (ε * δ)).2⟩
  | zero => exact ⟨zero_mem _, zero_mem _, fun δ => ⟨0, by simp [CharPTower.HasValueAtPlace₈]⟩⟩
  | one => exact ⟨one_mem _, one_mem _, fun δ => ⟨1, by simp [CharPTower.HasValueAtPlace₈]⟩⟩
  | add g h _ _ i j => exact ⟨add_mem i.1 j.1, add_mem i.2.1 j.2.1, fun δ => let ⟨c, s, t⟩ := i.2.2 δ; let ⟨d, u, v⟩ := j.2.2 δ
      ⟨c + d, by simpa using (l3_ev w s u).1, by simpa using (l3_ev w' t v).1⟩⟩
  | neg g _ i => exact ⟨neg_mem i.1, neg_mem i.2.1, fun δ => let ⟨c, s, t⟩ := i.2.2 δ
      ⟨-c, by simpa using (l3_ev w s s).2.2.1, by simpa using (l3_ev w' t t).2.2.1⟩⟩
  | mul g h _ _ i j => exact ⟨mul_mem i.1 j.1, mul_mem i.2.1 j.2.1, fun δ => let ⟨c, s, t⟩ := i.2.2 δ; let ⟨d, u, v⟩ := j.2.2 δ
      ⟨c * d, by simpa [smul_mul'] using (l3_ev w s u).2.1, by simpa [smul_mul'] using (l3_ev w' t v).2.1⟩⟩
variable (rr : ∀ D : levelPlaces₂ X V →₀ ℤ, 0 < D.degree → finrank X.k (l3L D) = D.degree)
include rr
theorem l3_kill (cm : ∀ a b : X.F, a * b = b * a) (w : IsPlaceTrivialOnConstants X.k W) (fr : ∀ γ : X.F, γ • W = W → γ = 1) {D : levelPlaces₂ X V →₀ ℤ} (le : 0 ≤ D) (n : D.degree < V.index) (n0 : V.index ≠ 0) (m : a ∈ l3L D)
    (h : ∀ δ : X.F, W.valuation (δ • a) < 1) : a = 0 := by
  classical
  have := Subgroup.fintypeOfIndexNeZero n0
  let c := fun q : X.F ⧸ V => l3c V (place_smul_group_element q.out w)
  have i : Function.Injective c := fun q q' e => by
    obtain ⟨γ, m, e⟩ := l3_eq.1 e
    have := fr (q'.out⁻¹ * (γ * q.out)) (by rw [mul_smul, mul_smul, e, inv_smul_smul])
    rw [← q.out_eq', ← q'.out_eq']
    refine QuotientGroup.eq.2 ?_
    rwa [inv_mul_eq_one.1 this, cm γ, inv_mul_cancel_left]
  refine l3_neg rr (l3c V w) ?_ (zeros_at_level_places m (Finset.univ.image c) fun q o => ⟨le q, ?_⟩)
  · rw [map_sub, map_sum]
    simpa [Finset.card_image_of_injective _ i, V.index_eq_card] using n
  · obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 o
    exact ⟨_, _, rfl, by simpa using (valuation_smul_lt_one_iff₂ q.out W _).2 (h q.out⁻¹)⟩
variable {A B : levelPlaces₂ X V →₀ ℤ} (i : oneAndIndependentOverPolynomials X.k z y) (A0 : 0 ≤ A) (B0 : 0 ≤ B) (A2 : A.degree = 2) (B2 : B.degree = 2) (zA : z ∈ l3L A) (yB : y ∈ l3L B)
include A0 B0 zA yB
omit rr in
theorem aeval_add_aeval_mul_mem_levelSections {n : ℕ} {u v : X.k[X]} (h : u.natDegree ≤ n) (g : v.natDegree ≤ n) : aeval z u + aeval z v * y ∈ l3L (n • A + B) :=
  add_mem (l3_mono (le_add_of_nonneg_right B0) (l3_pol zA A0 h)) (l3_mul (l3_pol zA A0 g) yB)
include i A2 B2
theorem exists_eq_aeval_add_aeval_mul {n : ℕ} (m : a ∈ l3L (n • A + B)) : ∃ u v : X.k[X], a = aeval z u + aeval z v * y := by
  have d : (n • A + B).degree = 2 * n + 2 := by rw [map_add, map_nsmul, A2, B2]; simp [mul_comm]
  have f := rr _ (by omega : 0 < (n • A + B).degree)
  have : Module.Finite X.k (l3L (n • A + B)) := Module.finite_of_finrank_pos (by omega)
  obtain ⟨w, u, v, w0, w1, -, -, e⟩ := l3_dep (e := a) (m := 0) (n := n) i (l3L (n • A + B)) (by omega) fun w u v w1 h g =>
    sub_mem (by simpa using l3_mul (l3_pol zA A0 w1) m) (aeval_add_aeval_mul_mem_levelSections A0 B0 zA yB h g)
  obtain ⟨c, rfl⟩ := natDegree_eq_zero.1 (Nat.le_zero.1 w1)
  have : algebraMap X.k X.E c ≠ 0 := by simpa using w0
  refine ⟨C c⁻¹ * u, C c⁻¹ * v, ?_⟩
  simp only [map_mul, aeval_C, map_inv₀] at e ⊢
  rw [mul_assoc, ← mul_add, ← e, inv_mul_cancel_left₀ this]
theorem l3_loc (w : IsPlaceTrivialOnConstants X.k W) {D} (D0 : 0 ≤ D) (Dw : D (l3c V w) = 0) (m : a ∈ l3L D) : ∃ u v u' v' : X.k[X],
    a = (aeval z u + aeval z v * y) / (aeval z u' + aeval z v' * y) ∧ ¬ W.valuation (aeval z u' + aeval z v' * y) < 1 := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, D.degree ≤ n := ⟨_, Int.self_le_toNat _⟩
  have d : (n • A + B - D).degree = 2 * n + 2 - D.degree := by rw [map_sub, map_add, map_nsmul, A2, B2]; simp [mul_comm]
  have d' : (n • A + B - D - ∑ q ∈ {l3c V w}, Finsupp.single q 1).degree = 2 * n + 2 - D.degree - 1 := by rw [map_sub, d]; simp
  have f := rr _ (by omega : 0 < (n • A + B - D).degree)
  have g := rr _ (lt_of_lt_of_eq (by omega) d'.symm)
  have : Module.Finite X.k (l3L (n • A + B - D - ∑ q ∈ {l3c V w}, Finsupp.single q 1)) := Module.finite_of_finrank_pos (by omega)
  obtain ⟨r, r1, r2⟩ := SetLike.not_le_iff_exists.1 fun o : l3L (n • A + B - D) ≤ l3L (n • A + B - D - ∑ q ∈ {l3c V w}, Finsupp.single q 1) => by
    have := Submodule.finrank_mono o
    omega
  obtain ⟨u, v, e⟩ := exists_eq_aeval_add_aeval_mul rr i A0 B0 A2 B2 zA yB (n := n) (by simpa using l3_mul r1 m)
  obtain ⟨u', v', e'⟩ := exists_eq_aeval_add_aeval_mul rr i A0 B0 A2 B2 zA yB (l3_mono (sub_le_self _ D0) r1)
  refine ⟨u, v, u', v', ?_, e' ▸ fun o => r2 (zeros_at_level_places r1 _ fun q s => ?_)⟩
  · rw [← e, ← e', mul_div_cancel_left₀ _ fun o : r = 0 => r2 (o ▸ zero_mem _)]
  obtain rfl := Finset.mem_singleton.1 s
  exact ⟨by rw [Finsupp.sub_apply, Dw, sub_zero]; exact add_nonneg (nsmul_nonneg A0 n) B0 _, W, w, rfl, o⟩
end ProPGrothendieck.CurveTowers.A.H
