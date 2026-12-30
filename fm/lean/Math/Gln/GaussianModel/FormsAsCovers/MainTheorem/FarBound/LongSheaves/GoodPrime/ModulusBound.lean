import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.DeepSheafBounds

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Far.Prime
open CategoryTheory RamanujanBound Filter Topology Set Transport
open Grand.Limit (Divisors IsConvex)

variable {P I : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {H : I → (convex P).Convex} {l l' : Filter I} {t : ∀ i, Test (H i)} {D : I → Set (P → ℝ)}
  {h : ∀ i, Deg (H i)} {a : ℝ}

theorem exists_common {u : I → ℝ → ℝ} {C : ℝ} (pos : 0 ≤ u) (le : ∀ j, ∀ x ∈ Ioc (0 : ℝ) 1, u j x ≤ C) (small : ∀ η > 0, ∀ᶠ x in 𝓝[>] 0, ∀ j, u j x ≤ η) :
    ∃ ω : ℝ → ℝ, Tendsto ω (𝓝[>] 0) (𝓝 0) ∧ ∀ j, ∀ x ∈ Ioc (0 : ℝ) 1, u j x ≤ ω x :=
  ⟨fun x => ⨆ j, u j x, tendsto_order.2 ⟨fun _ z => .of_forall fun x => z.trans_le (Real.iSup_nonneg (pos · x)), fun _ z =>
    (small _ (half_pos z)).mono fun _ k => (Real.iSup_le k (half_pos z).le).trans_lt (half_lt_self z)⟩,
    fun j x m => le_ciSup (f := (u · x)) ⟨C, forall_mem_range.2 (le · x m)⟩ j⟩

theorem exists_modulus {H : ℕ → (convex P).Convex} {Y : ℕ → X.Over} {h : ∀ j, Deg (H j)} {E : ∀ j, (Y j).Cx (H j)} {m θ : ℕ → ℝ} (nef : ∀ j, IsConvex (h j).1)
    (thick : ∀ j, IsThick (E j)) (pos : ∀ j, 0 < m j) (le : ∀ j, size (h j) (E j) ≤ m j) (mem : ∀ k, θ k ∈ Ioc 0 1)
    (thin : ∀ j, ∀ k ≤ j, (k + 1) * thinAt (h j) (θ k) (E j) ≤ m j) : ∃ ω, Tendsto ω (𝓝[>] 0) (𝓝 0) ∧ ∀ j, HasModulus (h j) ω (m j) (E j) := by
  have c0 := cost_twist_constant_pos d 1
  obtain ⟨ω, lim, k⟩ := exists_common (u := fun j x => thinAt (h j) x (E j) / m j) (C := 1 + cost d 1) (fun j x => div_nonneg (thin_nonneg ..) (pos j).le)
    (fun j x o => (div_le_iff₀ (pos j)).2 <| (thin_le_size (A := (Y j).all.rich (H j)) (K := 1) (nef j)
      ⟨((nef j).const_mul (c := 1 + x) (by linarith [o.1])).congr fun _ => by simp; ring,
        ((nef j).const_mul (sub_nonneg.2 o.2)).congr fun _ => by simp; ring⟩ _ _).trans (by grw [le j])) fun η z => by
    obtain ⟨k, large⟩ := exists_nat_ge ((1 + cost d 1) / η)
    rw [div_le_iff₀ z] at large
    filter_upwards [Ioc_mem_nhdsGT (mem k).1, (finite_Iio k).eventually_all.2 fun j _ => ((thick j).tendsto (nef j)).eventually_le_const (mul_pos z (pos j))] with x o few j
    rw [div_le_iff₀ (pos j)]
    obtain lt | ge := lt_or_ge j k
    · exact few j lt
    have : 0 ≤ thinAt (h j) (θ k) (E j) := thin_nonneg ..
    grw [thinAt_mono (nef j) o.2 (by linarith [o.1, (mem k).2]), ← thin j k ge, large]; nlinarith
  exact ⟨ω, lim, fun j => ⟨le j, fun x o => (div_le_iff₀' (pos j)).1 (k j x o)⟩⟩

theorem deep_mono (k : Deep X l t D h a) (le : l' ≤ l) : Deep X l' t D h a := fun _ lim ε z =>
  let ⟨ι, _, b, θ, w, s, k⟩ := k lim ε z; ⟨ι, ‹_›, b, θ, w, s, k.filter_mono le⟩

theorem deep_of_modulus [l.IsCountablyGenerated] (nef : ∀ᶠ i in l, IsConvex (h i).1) (a0 : 0 ≤ a)
    (bound : ∀ ⦃ω : ℝ → ℝ⦄, Tendsto ω (𝓝[>] 0) (𝓝 0) → ∀ ε > 0, ∀ᶠ i in l, ∀ ⦃Y : X.Over⦄ ⦃E : Y.Cx (H i)⦄ ⦃m⦄, IsFine (D i) (h i) E → HasModulus (h i) ω m E →
      |value (t i) E| ≤ a * size (h i) E + ε * m) : Deep X l t D h a := fun ω lim ε z => by
  have (k : ℕ) : ∃ θ ∈ Ioc 0 (min ε 1), (k + 1) * ε * ω θ ≤ ε / 2 / 2 ^ k :=
    (Eventually.and (Ioc_mem_nhdsGT (lt_min z one_pos)) ((lim.const_mul _).eventually_le_const (by rw [mul_zero]; positivity))).exists
  choose θ mem small using this
  by_contra no
  obtain ⟨s, basis⟩ := l.exists_antitone_basis
  have (j : ℕ) : ∃ i ∈ s j, IsConvex (h i).1 ∧ ∃ (Y : X.Over) (E : Y.Cx (H i)), IsFine (D i) (h i) E ∧
      (a + ε) * size (h i) E + gauges (h i) (fun k : Fin (j + 1) => (k + 1) * ε) (θ ·) E < |value (t i) E| := by
    by_contra! k
    exact no ⟨Fin (j + 1), inferInstance, _, _, ⟨fun _ => by positivity, fun k => (mem k).1, fun k => (mem k).2.trans (min_le_left ..)⟩,
      (Finset.sum_le_sum fun (k : Fin _) _ => small k).trans ((Fin.sum_univ_eq_sum_range (ε / 2 / 2 ^ ·) _).trans_le
        (sum_le_hasSum _ (fun _ _ => by positivity) (hasSum_geometric_two' ε))), (nef.and (basis.mem j)).mono fun i m Y E => k i m.2 m.1 Y E⟩
  choose i late nef Y E fine lt using this
  have term j (k : Fin (j + 1)) (_ : k ∈ Finset.univ) : 0 ≤ (k + 1) * ε * Transport.gauge (h (i j)) (θ k) (E j) := mul_nonneg (by positivity) (gauge_nonneg (mem k).1.le)
  have all j := And.intro (And.intro (Finset.sum_nonneg (term j)) (lt j)) (mul_nonneg z.le (size_nonneg (h (i j)) (E j)))
  simp only [gauges] at all
  obtain ⟨ω', lim, has⟩ := exists_modulus (m := fun j => (|value (t (i j)) (E j)| - a * size (h (i j)) (E j)) / ε) nef (fine · |>.thick)
    (fun j => div_pos (by linarith [all j]) z) (fun j => (le_div_iff₀ z).2 (by linarith [all j])) (fun k => ⟨(mem k).1, (mem k).2.trans (min_le_right ..)⟩) fun j k le => by
      have x := Finset.single_le_sum (term j) (Finset.mem_univ ⟨k, by omega⟩)
      have y : 0 ≤ (k + 1) * ε * (θ k * size (h (i j)) (E j)) := mul_nonneg (by positivity) (mul_nonneg (mem k).1.le (size_nonneg ..))
      nth_rw 1 [Transport.gauge] at x
      rw [le_div_iff₀ z]; dsimp only at x; linarith [all j]
  obtain ⟨j, k⟩ := ((basis.tendsto late).eventually (bound lim _ (half_pos z))).exists
  have := k (fine j) (has j)
  rw [div_mul_div_cancel₀' z.ne'] at this
  linarith [all j]

end FormsAsCovers.Summit.Far.Prime
