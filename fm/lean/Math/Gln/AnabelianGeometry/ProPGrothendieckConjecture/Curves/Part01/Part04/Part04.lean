import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Statements.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasNineteen.Part19

noncomputable section
namespace ProPGrothendieck.CurveTowers.A.H
open IntermediateField ProPGrothendieck.CurveTowers.S Filter
open scoped Pointwise Classical
variable {p : ℕ} {X : S.CharPTower p} {W : ValuationSubring X.E}
theorem l2_s0 {s} (a : X.IsParameterAtPlace W s) : s ≠ 0 := by
  rintro rfl
  refine a.1.1 (top_unique fun b _ => by_contra fun n => n ?_)
  have := a.2.2.2 b⁻¹ (W.mem_nonunits_iff.1 (W.mem_nonunits_iff_or.2 (.inr (by simpa using n))))
  obtain rfl : b = 0 := by simpa using this
  exact zero_mem W
theorem hasOrderAt_iff_valuation_eq_zpow {s a n} (h : X.IsParameterAtPlace W s) : HasOrderAt₂ X W a n ↔ W.valuation a = W.valuation s ^ n :=
  ⟨(· s h), fun e s' h' => by rw [e, (h.2.2.2 s' h'.2.2.1).antisymm (h'.2.2.2 s h.2.2.1)]⟩
variable (X) in
structure l2O (o : ValuationSubring X.E → X.E → ℤ) : Prop where
  od : ∀ {W}, IsPlaceTrivialOnConstants X.k W → ∀ {a}, a ≠ 0 → ∀ n, HasOrderAt₂ X W a n ↔ o W a = n
  mem : ∀ {W}, IsPlaceTrivialOnConstants X.k W → ∀ {a}, a ≠ 0 → (a ∈ W ↔ 0 ≤ o W a)
  one : ∀ {W}, IsPlaceTrivialOnConstants X.k W → ∀ {a}, a ≠ 0 → (W.valuation a = 1 ↔ o W a = 0)
  mul : ∀ {W}, IsPlaceTrivialOnConstants X.k W → ∀ {a b}, a ≠ 0 → b ≠ 0 → o W (a * b) = o W a + o W b
  pow : ∀ {W}, IsPlaceTrivialOnConstants X.k W → ∀ {a}, a ≠ 0 → ∀ n : ℤ, o W (a ^ n) = n * o W a
  par : ∀ {W}, IsPlaceTrivialOnConstants X.k W → ∃ s, X.IsParameterAtPlace W s ∧ o W s = 1
  inv : ∀ {W}, IsPlaceTrivialOnConstants X.k W → ∀ {a}, a ≠ 0 → X.IsFixedBySubgroup₆ ⊤ a → ∀ γ : X.F, o (γ • W) a = o W a
theorem l2_ord (h : ∀ W, IsPlaceTrivialOnConstants X.k W → (∃ s, X.IsParameterAtPlace W s) ∧ ∀ a ≠ 0, ∃ n, HasOrderAt₂ X W a n) : ∃ o, l2O X o := by
  choose! s hs using fun W w => (h W w).1
  choose! o ho using fun W w => (h W w).2
  have v := fun W w a a0 => (hasOrderAt_iff_valuation_eq_zpow (hs W w)).1 (ho W w a a0)
  have p0 : ∀ W, IsPlaceTrivialOnConstants X.k W → 0 < W.valuation (s W) := fun W w => (Valuation.pos_iff _).2 (l2_s0 (hs W w))
  have st := fun W w => zpow_right_strictAnti₀ (p0 W w) (hs W w).2.2.1
  have od : ∀ {W}, IsPlaceTrivialOnConstants X.k W → ∀ {a}, a ≠ 0 → ∀ n, HasOrderAt₂ X W a n ↔ o W a = n := fun w a a0 n => by rw [hasOrderAt_iff_valuation_eq_zpow (hs _ w), v _ w a a0, (st _ w).injective.eq_iff]
  refine ⟨o, od, fun w a a0 => ?_, fun w a a0 => ?_, fun w a b a0 b0 => ?_, fun w a a0 n => ?_, fun w => ⟨_, hs _ w, (od w (l2_s0 (hs _ w)) 1).1 ((hasOrderAt_iff_valuation_eq_zpow (hs _ w)).2 (zpow_one _).symm)⟩, fun {W} w a a0 f γ => ?_⟩
  · rw [← ValuationSubring.valuation_le_one_iff, v _ w a a0, ← (st _ w).le_iff_ge, zpow_zero]
  · rw [v _ w a a0, ← (st _ w).injective.eq_iff, zpow_zero]
  · rw [← od w (mul_ne_zero a0 b0), hasOrderAt_iff_valuation_eq_zpow (hs _ w), map_mul, v _ w a a0, v _ w b b0, zpow_add₀ (p0 _ w).ne']
  · rw [← od w (zpow_ne_zero n a0), hasOrderAt_iff_valuation_eq_zpow (hs _ w), map_zpow₀, v _ w a a0, ← zpow_mul, mul_comm]
  · have e := v W w a a0
    have g : γ • s W ^ o W a = s W ^ o W a := by
      rw [← MulSemiringAction.toRingHom_apply, map_zpow₀, MulSemiringAction.toRingHom_apply, (hs W w).2.1 γ trivial]
    rw [← od (place_smul_group_element γ w) a0, hasOrderAt_iff_valuation_eq_zpow (extendsImageOnConstants_smul γ (hs W w)), ← map_zpow₀, ← g]
    rw [← map_zpow₀] at e
    conv_lhs => rw [← f γ trivial]
    exact ((valuation_smul_le_smul_iff ..).2 e.le).antisymm ((valuation_smul_le_smul_iff ..).2 e.ge)
def orbitIndicator (W U : ValuationSubring X.E) : ℤ := if ∃ γ : X.F, γ • W = U then 1 else 0
theorem l2_x1 (γ : X.F) (U) : orbitIndicator (γ • W) U = orbitIndicator W U :=
  if_congr ⟨fun ⟨δ, e⟩ => ⟨δ * γ, by rwa [mul_smul]⟩, fun ⟨δ, e⟩ => ⟨δ * γ⁻¹, by rwa [mul_smul, inv_smul_smul]⟩⟩ rfl rfl
theorem l2_x2 {I : Type} [DecidableEq I] {S : I → _} (d : PlacesInDistinctOrbits X ⊤ S) (i j) (γ : X.F) : orbitIndicator (S i) (γ • S j) = if j = i then 1 else 0 :=
  if_congr ⟨fun ⟨δ, e⟩ => ((d i).2 j (γ⁻¹ * δ) trivial (by rw [mul_smul, e, inv_smul_smul])).symm, fun e => ⟨γ, by rw [e]⟩⟩ rfl rfl
theorem l2_x3 {I : Type} {S : I → _} (d : PlaceCondition X ⊤ S W) (i) : orbitIndicator (S i) W = 0 := if_neg fun ⟨γ, e⟩ => d.2 i γ trivial e
theorem l2_cs {I : Type} (S : I → ValuationSubring X.E) (w : IsPlaceTrivialOnConstants X.k W) : PlaceCondition X ⊤ S W ∨ ∃ i, ∃ γ : X.F, γ • S i = W :=
  (em _).symm.imp_left fun n => ⟨w, fun i γ _ e => n ⟨i, γ, e⟩⟩
theorem l2_ext {n} {S : Fin n → _} (d : PlacesInDistinctOrbits X ⊤ S) (w : IsPlaceTrivialOnConstants X.k W) : ∃ (m : ℕ) (T : Fin m → _) (i : _) (γ : X.F), PlacesInDistinctOrbits X ⊤ T ∧ γ • T i = W ∧ ∀ U, PlaceCondition X ⊤ T U → PlaceCondition X ⊤ S U := by
  obtain o | ⟨i, γ, e⟩ := l2_cs S w
  · refine ⟨n + 1, Fin.cons W S, 0, 1, fun i => ⟨Fin.cases w (fun i => (d i).1) i, fun j γ _ => ?_⟩, one_smul _ _, fun U u => ⟨u.1, fun i => u.2 i.succ⟩⟩
    induction i using Fin.cases <;> induction j using Fin.cases <;> simp only [Fin.cons_zero, Fin.cons_succ] <;> intro e
    · trivial
    · exact (o.2 _ γ⁻¹ trivial (by rw [← e, inv_smul_smul])).elim
    · exact (o.2 _ γ trivial e).elim
    · exact congrArg _ ((d _).2 _ γ trivial e)
  · exact ⟨n, S, i, γ, d, e, fun _ => id⟩
theorem l2_sum {n} {e : Fin n → ℤ} (h : ∀ i, 0 ≤ e i) (s : ∑ i, e i = 1) : ∃ k, ∀ i, e i = if i = k then 1 else 0 := by
  obtain ⟨k, -, c⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s.trans_ne one_ne_zero)
  have a := Finset.single_le_sum (fun i _ => h i) (Finset.mem_univ k)
  have := h k
  refine ⟨k, fun i => ?_⟩
  split_ifs with o
  · subst o; omega
  · have := Finset.add_le_sum (fun i _ => h i) (Finset.mem_univ i) (Finset.mem_univ k) o
    have := h i
    omega
theorem l2_of (l0 : L0) : L2 := by
  intro p X t hp p2 ok tM t0 r S ⟨ds, g2, _⟩ n A
  obtain ⟨a1, a2, -, a4⟩ := l0 p X t hp p2 ok tM t0
  obtain ⟨a3, a4⟩ := a4 ⊤
  obtain ⟨o, O⟩ := l2_ord fun W w => ⟨(a1 W w).1, (a1 W w).2.2.2.1⟩
  have w0 := (ds 0).1
  generalize S 0 = Z at w0
  have pz : (p : X.E) = 0 := by rw [← map_natCast (algebraMap X.k X.E), CharP.cast_eq_zero, map_zero]
  have dp : ∀ (b : X.E) j, X.d (b ^ p ^ (j + 1)) = 0 := fun b j => by simp [X.d.leibniz_pow, pz]
  have pw : ∀ {W}, IsPlaceTrivialOnConstants X.k W → ∀ {a}, a ≠ 0 → ∀ n : ℕ, o W (a ^ n) = n * o W a := fun w a a0 n => by rw [← O.pow w a0, zpow_natCast]
  have sp : ∀ a ≠ 0, X.IsFixedBySubgroup₆ ⊤ a → ∃ (m : ℕ) (T : Fin m → _) (i : _) (γ : X.F), PlacesInDistinctOrbits X ⊤ T ∧ γ • T i = Z ∧ (∀ U, PlaceCondition X ⊤ T U → o U a = 0) ∧ ∑ i, o (T i) a = 0 := fun a a0 f => by
    obtain ⟨_, S, _, d, -, -, u⟩ := a3 a a0 f
    obtain ⟨m, T, i, γ, d', e, k⟩ := l2_ext d w0
    exact ⟨m, T, i, γ, d', e, fun U v => (O.one v.1 a0).1 (u U (k U v)), (a4 m T _ d').1 a ⟨f, fun i => (O.od (d' i).1 a0 _).2 rfl, fun U v => u U (k U v)⟩⟩
  have cs : ∀ a b, a ≠ 0 → b ≠ 0 → (∀ U, IsPlaceTrivialOnConstants X.k U → o U a = o U b) → X.d b = 0 → X.d a = 0 := fun a b a0 b0 h d => by
    obtain ⟨c, e⟩ := a2 (a * b ^ (-1 : ℤ)) fun U u => (O.mem u (mul_ne_zero a0 (zpow_ne_zero _ b0))).2 (by rw [O.mul u a0 (zpow_ne_zero _ b0), O.pow u b0, h U u]; omega)
    rw [zpow_neg_one, mul_inv_eq_iff_eq_mul₀ b0] at e
    simp [e, d]
  have ex : ∀ j, ∃ W h, IsPlaceTrivialOnConstants X.k W ∧ h ≠ 0 ∧ X.IsFixedBySubgroup₆ ⊤ h ∧ X.d h ≠ 0 ∧ ∀ U, IsPlaceTrivialOnConstants X.k U → o U h = p ^ (j + 1) * (orbitIndicator W U - orbitIndicator Z U) := fun j => by
    obtain ⟨f, f1, f2, f3⟩ := g2 (j + 1)
    have f0 : f ≠ 0 := fun e => t0 (by rw [f2, e, div_zero])
    have q0 : (p : ℤ) ^ (j + 1) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hp.ne_zero)
    choose! m hm using f3
    replace hm : ∀ U, IsPlaceTrivialOnConstants X.k U → o U f = p ^ (j + 1) * m U := fun U u => (O.od u f0 _).1 (hm U u)
    have mi : ∀ U, IsPlaceTrivialOnConstants X.k U → ∀ γ : X.F, m (γ • U) = m U := fun U u γ => mul_left_cancel₀ q0 (by rw [← hm U u, ← hm _ (place_smul_group_element γ u), O.inv u f0 f1])
    obtain ⟨g, g0, g1, g2⟩ : ∃ g ≠ 0, X.IsFixedBySubgroup₆ ⊤ g ∧ ∀ U, IsPlaceTrivialOnConstants X.k U → 0 ≤ o U g + m U + orbitIndicator Z U := by
      obtain ⟨n, T, i, γ, d, rfl, u, s⟩ := sp f f0 f1
      simp only [fun i => hm _ (d i).1, ← Finset.mul_sum, mul_eq_zero, q0, false_or] at s
      have s1 : ∑ k, (m (T k) + if k = i then 1 else 0) = 1 := by simp [Finset.sum_add_distrib, s]
      have := (a4 n T _ d).2 (by rw [s1]; exact one_pos)
      rw [s1] at this
      have b : DivisorSectionSpace X ⊤ T (fun k => m (T k) + if k = i then 1 else 0) ≠ ⊥ := fun e => by
        erw [e] at this
        simp at this
      rw [DivisorSectionSpace, Ne, Submodule.span_eq_bot] at b
      push Not at b
      obtain ⟨g, ⟨g1, g2, g3⟩, g0⟩ := b
      refine ⟨g, g0, g1, fun U w => ?_⟩
      rw [l2_x1]
      obtain v | ⟨k, δ, rfl⟩ := l2_cs T w
      · have := (O.mem w g0).1 (g3 U v)
        have := u U v
        rw [hm U w, mul_eq_zero] at this
        rw [l2_x3 v, this.resolve_left q0]
        omega
      · obtain ⟨s, s1, s2⟩ := O.par (d k).1
        have := (O.mem (d k).1 (mul_ne_zero g0 (zpow_ne_zero _ (l2_s0 s1)))).1 (g2 k s s1)
        rwa [O.mul (d k).1 g0 (zpow_ne_zero _ (l2_s0 s1)), O.pow (d k).1 (l2_s0 s1), s2, mul_one, ← add_assoc, ← l2_x2 d i k δ, ← O.inv (d k).1 g0 g1 δ, ← mi _ (d k).1 δ] at this
    have h0 := mul_ne_zero (pow_ne_zero (p ^ (j + 1)) g0) f0
    have h1 : X.IsFixedBySubgroup₆ ⊤ (g ^ p ^ (j + 1) * f) := fun γ _ => by rw [smul_mul', smul_pow', g1 γ trivial, f1 γ trivial]
    have h2 : ∀ U, IsPlaceTrivialOnConstants X.k U → o U (g ^ p ^ (j + 1) * f) = p ^ (j + 1) * (o U g + m U) := fun U u => by
      rw [O.mul u (pow_ne_zero _ g0) f0, pw u g0, hm U u, mul_add, Nat.cast_pow]
    obtain ⟨n, T, i, γ, d, rfl, u, s⟩ := sp _ h0 h1
    simp only [fun i => h2 _ (d i).1, ← Finset.mul_sum, mul_eq_zero, q0, false_or] at s
    simp only [l2_x1] at g2 ⊢
    obtain ⟨k, e⟩ := l2_sum (e := fun k => o (T k) g + m (T k) + if k = i then 1 else 0) (fun k => by simpa only [← l2_x2 d i k 1, one_smul] using g2 _ (d k).1) (by rw [Finset.sum_add_distrib, s]; simp)
    refine ⟨T k, _, (d k).1, h0, h1, fun z => t0 ?_, fun U w => ?_⟩
    · rw [X.d.leibniz, dp, smul_zero, add_zero, smul_eq_mul, mul_eq_zero] at z
      rw [f2, z.resolve_left (pow_ne_zero _ g0), zero_div]
    obtain v | ⟨l, δ, rfl⟩ := l2_cs T w
    · rw [u U v, l2_x3 v, l2_x3 v, sub_self, mul_zero]
    · rw [O.inv (d l).1 h0 h1, h2 _ (d l).1, l2_x2 d, l2_x2 d, ← e l, add_sub_cancel_right]
  choose W h w h0 h1 h2 h3 using ex
  have ne : ∀ j k, j < k → ∀ γ : X.F, γ • W j ≠ W k := fun j k l γ e => by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_lt l
    refine h2 (j + i + 1) (cs _ _ (h0 _) (pow_ne_zero _ (h0 j)) (fun U u => ?_) (dp (h j) i))
    rw [pw u (h0 j), h3 _ U u, h3 _ U u, ← e, l2_x1]
    push_cast
    ring
  obtain ⟨j, v⟩ : ∃ j, PlaceCondition X ⊤ A (W j) := by_contra fun c => by
    choose i γ e using fun j => (l2_cs A (w j)).resolve_left fun v => c ⟨j, v⟩
    obtain ⟨j, k, l, s⟩ := Finite.exists_ne_map_eq_of_infinite i
    have : ∀ j k, i j = i k → (γ k * (γ j)⁻¹) • W j = W k := fun j k s => by rw [mul_smul, ← e j, inv_smul_smul, s, e]
    exact l.lt_or_gt.elim (fun l => ne _ _ l _ (this _ _ s)) fun l => ne _ _ l _ (this _ _ s.symm)
  have nz : ∀ γ : X.F, γ • W j ≠ Z := fun γ e => h2 j (cs _ 1 (h0 j) one_ne_zero (fun U u => by
    rw [h3 j U u, ← e, l2_x1, sub_self, mul_zero, (O.one u one_ne_zero).1 (map_one _)]) X.d.map_one_eq_zero)
  have d : PlacesInDistinctOrbits X ⊤ ![W j, Z] := Fin.forall_fin_two.2 ⟨⟨w j, Fin.forall_fin_two.2 ⟨fun _ _ _ => rfl, fun γ _ e => (nz γ e).elim⟩⟩,
    w0, Fin.forall_fin_two.2 ⟨fun γ _ e => (nz γ⁻¹ (inv_smul_eq_iff.2 e.symm)).elim, fun _ _ _ => rfl⟩⟩
  refine ⟨W j, j + 1, h j, v, d, h1 j, fun i => (O.od (d i).1 (h0 j) _).2 ?_, fun U u => (O.one u.1 (h0 j)).2 ?_⟩
  · have a := l2_x2 d 0 i 1
    have b := l2_x2 d 1 i 1
    rw [one_smul] at a b
    rw [h3 j _ (d i).1]
    erw [a, b]
    fin_cases i <;> simp
  · rw [h3 j U u.1]
    erw [l2_x3 u 0, l2_x3 u 1]
    simp
end ProPGrothendieck.CurveTowers.A.H
