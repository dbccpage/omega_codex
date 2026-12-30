import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Statements.Part04

noncomputable section
namespace ProPGrothendieck.CurveTowers.A.H
open Module Polynomial
variable {k E : Type} [Field k] [Field E] [Algebra k E] {x y e : E}
theorem l3_val {W : ValuationSubring E} (w : IsPlaceTrivialOnConstants k W) (h : x ∉ W) : 1 < W.valuation x ∧ ∀ u : k[X], u ≠ 0 → W.valuation (aeval x u) = W.valuation x ^ u.natDegree := by
  have : W.valuation.IsTrivialOn k := .of_le_one _ fun c => (W.valuation_le_one_iff _).2 (w.2 _ (isAlgebraic_algebraMap c))
  have o := not_le.1 (mt (W.valuation_le_one_iff _).1 h)
  exact ⟨o, fun u => valuation_aeval_eq_valuation_X_pow_natDegree_of_one_lt_valuation_X x o⟩
def oneAndIndependentOverPolynomials (k : Type) [Field k] [Algebra k E] (x y : E) : Prop := ∀ u v : k[X], aeval x u + aeval x v * y = 0 → u = 0 ∧ v = 0
theorem l3_ind {W U : ValuationSubring E} (w : IsPlaceTrivialOnConstants k W) (w' : IsPlaceTrivialOnConstants k U) (a : x ∉ W) (b : x ∉ U) (c : y ∈ W) (d : y ∉ U) : oneAndIndependentOverPolynomials k x y := fun u v e => by
  obtain ⟨a, a'⟩ := l3_val w a
  obtain ⟨b, b'⟩ := l3_val w' b
  have n : ∀ u : k[X], aeval x u = 0 → u = 0 := fun u z => by_contra fun o => (pow_pos (zero_lt_one.trans a) _).ne ((a' u o).symm.trans (by simp [z])).symm
  by_cases v0 : v = 0
  · exact ⟨n u (by simpa [v0] using e), v0⟩
  have u0 : u ≠ 0 := fun u0 => d ((mul_eq_zero.1 (by simpa only [u0, map_zero, zero_add] using e)).resolve_left (mt (n v) v0) ▸ zero_mem U)
  have e := eq_neg_of_add_eq_zero_left e
  have f := a' u u0
  have g := b' u u0
  rw [e, Valuation.map_neg, map_mul] at f g
  rw [a' v v0] at f
  rw [b' v v0] at g
  have := (pow_le_pow_iff_right₀ a).1 (f.ge.trans (mul_le_of_le_one_right' ((W.valuation_le_one_iff _).2 c)))
  have := (pow_lt_pow_iff_right₀ b).1 ((lt_mul_of_one_lt_right (pow_pos (zero_lt_one.trans b) _) (l3_val w' d).1).trans_eq g)
  omega
theorem l3_dep (i : oneAndIndependentOverPolynomials k x y) (L : Submodule k E) [Module.Finite k L] {m n : ℕ} (h : finrank k L < m + 1 + (n + 1 + (n + 1)))
    (o : ∀ w u v : k[X], w.natDegree ≤ m → u.natDegree ≤ n → v.natDegree ≤ n → aeval x w * e - (aeval x u + aeval x v * y) ∈ L) :
    ∃ w u v : k[X], w ≠ 0 ∧ w.natDegree ≤ m ∧ u.natDegree ≤ n ∧ v.natDegree ≤ n ∧ aeval x w * e = aeval x u + aeval x v * y := by
  have f : ∀ n, Module.Finite k (degreeLT k n) := fun n => .equiv (degreeLTEquiv k n).symm
  have g : ∀ n, finrank k (degreeLT k n) = n := fun n => (degreeLTEquiv k n).finrank_eq.trans (by simp)
  have d : ∀ {n} (u : degreeLT k (n + 1)), u.1.natDegree ≤ n := fun u => natDegree_le_of_degree_le (mem_degreeLE.1 (degreeLT_succ_eq_degreeLE.le u.2))
  let A := fun (n : ℕ) (z : E) => LinearMap.mulRight k z ∘ₗ (aeval x).toLinearMap ∘ₗ (degreeLT k (n + 1)).subtype
  obtain ⟨⟨w, u, v⟩, z, z0⟩ := (Submodule.ne_bot_iff _).1 (LinearMap.ker_ne_bot_of_finrank_lt (f := ((A m e).coprod (-(A n 1).coprod (A n y))).codRestrict L fun ⟨w, u, v⟩ => by
    simpa [A, sub_eq_add_neg] using o w u v (d w) (d u) (d v)) (by simpa [g] using h))
  have z : aeval x w.1 * e = aeval x u.1 + aeval x v.1 * y := sub_eq_zero.1 (by simpa [A, sub_eq_add_neg] using congrArg Subtype.val z)
  refine ⟨w, u, v, fun w0 => z0 ?_, d w, d u, d v, z⟩
  obtain ⟨a, b⟩ := i u v (by rw [← z, w0]; simp)
  exact Prod.ext (Subtype.ext w0) (Prod.ext (Subtype.ext a) (Subtype.ext b))
theorem exists_fraction_field_map_of_ring_of_pairs (G : Subring (E × E)) (K : Subfield E) (z : ∀ g ∈ G, g.1 ∈ K ∧ g.2 ∈ K ∧ (g.1 = 0 ↔ g.2 = 0)) (a : ∀ a ∈ K, (∃ g ∈ G, ∃ h ∈ G, a = g.1 / h.1) ∧ ∃ g ∈ G, ∃ h ∈ G, a = g.2 / h.2) :
    ∃ β, Set.BijOn β K K ∧ (∀ g ∈ G, ∀ h ∈ G, β (g.1 / h.1) = g.2 / h.2) ∧ ∀ a ∈ K, ∀ b ∈ K, β (a + b) = β a + β b ∧ β (a * b) = β a * β b := by
  have q : ∀ g ∈ G, ∀ h ∈ G, ∃ g' ∈ G, ∃ h' ∈ G, h'.1 ≠ 0 ∧ h'.2 ≠ 0 ∧ g.1 / h.1 = g'.1 / h'.1 ∧ g.2 / h.2 = g'.2 / h'.2 := fun g m h n => by
    by_cases o : h.1 = 0
    · exact ⟨0, zero_mem _, 1, one_mem _, one_ne_zero, one_ne_zero, by simp [o], by simp [(z h n).2.2.1 o]⟩
    · exact ⟨g, m, h, n, o, mt (z h n).2.2.2 o, rfl, rfl⟩
  have r : ∀ g ∈ G, ∀ h ∈ G, ∀ g' ∈ G, ∀ h' ∈ G, g.1 / h.1 = g'.1 / h'.1 ↔ g.2 / h.2 = g'.2 / h'.2 := fun g m h n g' m' h' n' => by
    obtain ⟨g, m, h, n, a, b, c, d⟩ := q g m h n
    obtain ⟨g', m', h', n', a', b', c', d'⟩ := q g' m' h' n'
    rw [c, d, c', d', div_eq_div_iff a a', div_eq_div_iff b b', ← sub_eq_zero, ← sub_eq_zero (a := g.2 * _)]
    exact (z _ (sub_mem (mul_mem m n') (mul_mem m' n))).2.2
  choose! g m h n e using fun b o => (a b o).1
  have s : ∀ u ∈ G, ∀ v ∈ G, (g (u.1 / v.1)).2 / (h (u.1 / v.1)).2 = u.2 / v.2 := fun u i v j =>
    have o := div_mem (z u i).1 (z v j).1
    (r _ (m _ o) _ (n _ o) u i v j).1 (e _ o).symm
  refine ⟨fun b => (g b).2 / (h b).2, ⟨fun b o => div_mem (z _ (m b o)).2.1 (z _ (n b o)).2.1, fun b o c o' f => (e b o).trans (((r _ (m _ o) _ (n _ o) _ (m _ o') _ (n _ o')).2 f).trans (e c o').symm),
    fun b o => ?_⟩, s, fun b o c o' => ?_⟩
  · obtain ⟨u, i, v, j, rfl⟩ := (a b o).2
    exact ⟨_, div_mem (z u i).1 (z v j).1, s u i v j⟩
  obtain ⟨u, i, v, j, a1, a2, a3, a4⟩ := q _ (m b o) _ (n b o)
  obtain ⟨u', i', v', j', b1, b2, b3, b4⟩ := q _ (m c o') _ (n c o')
  rw [← e b o] at a3
  rw [← e c o'] at b3
  simp only
  rw [a4, b4, div_add_div _ _ a2 b2, div_mul_div_comm, a3, b3, div_add_div _ _ a1 b1, div_mul_div_comm]
  exact ⟨s _ (add_mem (mul_mem i j') (mul_mem j i')) _ (mul_mem j j'), s _ (mul_mem i i') _ (mul_mem j j')⟩
theorem l3_nf {R : Type} [CommRing R] (ψ : k[X] →+* R) (Y : R) (T : Set R) (N : R → Prop) (hN : ∀ g, N g ↔ ∃ w u v, w ≠ 0 ∧ ψ w * g = ψ u + ψ v * Y) (h : ∀ g ∈ T, N g) (o : N (Y * Y)) :
    ∀ g ∈ Subring.closure T, N g := by
  intro g m
  obtain ⟨A, B, C, a, b⟩ := (hN _).1 o
  induction m using Subring.closure_induction with
  | mem g m => exact h g m
  | zero => exact (hN _).2 ⟨1, 0, 0, one_ne_zero, by simp⟩
  | one => exact (hN _).2 ⟨1, 1, 0, one_ne_zero, by simp⟩
  | add g h _ _ i j =>
    obtain ⟨w, u, v, c, d⟩ := (hN _).1 i
    obtain ⟨w', u', v', c', d'⟩ := (hN _).1 j
    exact (hN _).2 ⟨w * w', w' * u + w * u', w' * v + w * v', mul_ne_zero c c', by simp only [map_mul, map_add]; linear_combination ψ w' * d + ψ w * d'⟩
  | neg g _ i =>
    obtain ⟨w, u, v, c, d⟩ := (hN _).1 i
    exact (hN _).2 ⟨w, -u, -v, c, by simp only [map_neg]; linear_combination -d⟩
  | mul g h _ _ i j =>
    obtain ⟨w, u, v, c, d⟩ := (hN _).1 i
    obtain ⟨w', u', v', c', d'⟩ := (hN _).1 j
    exact (hN _).2 ⟨A * (w * w'), A * u * u' + v * v' * B, A * (u * v' + v * u') + v * v' * C, mul_ne_zero a (mul_ne_zero c c'), by
      simp only [map_mul, map_add]; linear_combination ψ A * ψ w' * h * d + ψ A * (ψ u + ψ v * Y) * d' + ψ v * ψ v' * b⟩
end ProPGrothendieck.CurveTowers.A.H
