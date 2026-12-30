import Mathlib

noncomputable section
namespace UnramifiedPlaces.WeightOne
open Filter Matrix

theorem compactSpace_unitary (n : ℕ) : CompactSpace (unitaryGroup (Fin n) ℂ) := isCompact_iff_compactSpace.1 <|
  (isCompact_closedBall (0 : ℂ) 1).matrix.of_isClosed_subset isClosed_unitary fun _ m i j => by simpa using entry_norm_bound_of_unitary m i j

theorem euler_identity {ι : Type} (S : Finset ι) (c : ι → ℂ) (f : ι → ℕ) (pos : ∀ v, 0 < f v) {q : ℕ} (hq : 1 < q) (a : ℂ)
    (h : ∀ s : ℂ, ∏ v ∈ S, (1 - c v / ((q ^ f v : ℕ) : ℂ) ^ (s - 1 / 2))⁻¹ = (1 - a * (q : ℂ) ^ (-s) + (q : ℂ) ^ (1 - 2 * s))⁻¹) (x : ℂ) :
    ∏ v ∈ S, (1 - c v * x ^ f v) = 1 - a / (√q : ℝ) * x + x ^ 2 := by
  obtain rfl | ne := eq_or_ne x 0
  · simp [zero_pow (pos _).ne']
  have q0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have lg : Complex.log q ≠ 0 := by
    rw [← Complex.natCast_log]
    exact Complex.ofReal_ne_zero.2 (Real.log_pos (by exact_mod_cast hq)).ne'
  obtain ⟨w, e⟩ : ∃ w : ℂ, (q : ℂ) ^ w = x :=
    ⟨Complex.log x / Complex.log q, by rw [Complex.cpow_def_of_ne_zero q0, mul_div_cancel₀ _ lg, Complex.exp_log ne]⟩
  have half : (q : ℂ) ^ (1 / 2 : ℂ) = (√q : ℝ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (Nat.cast_nonneg q)]; simp
  have e1 (n : ℕ) : ((q ^ n : ℕ) : ℂ) ^ (1 / 2 - w - 1 / 2) = (x ^ n)⁻¹ := by
    rw [show 1 / 2 - w - 1 / 2 = -w by ring, Complex.cpow_neg, Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul, e]
  have e2 : (q : ℂ) ^ (-(1 / 2 - w)) = x / (√q : ℝ) := by rw [neg_sub, Complex.cpow_sub _ _ q0, e, half]
  have e3 : (q : ℂ) ^ (1 - 2 * (1 / 2 - w)) = x ^ 2 := by
    rw [show 1 - 2 * (1 / 2 - w) = (2 : ℕ) * w by push_cast; ring, Complex.cpow_nat_mul, e]
  have k := h (1 / 2 - w)
  simp only [e1, e2, e3, div_inv_eq_mul, Finset.prod_inv_distrib, _root_.inv_inj] at k
  rw [k]; ring

theorem exists_root (b : ℂ) : ∃ u : ℂ, u ≠ 0 ∧ u + u⁻¹ = b := by
  obtain ⟨r, e⟩ := IsAlgClosed.exists_eq_mul_self (b ^ 2 - 4)
  have k : (b + r) / 2 * ((b - r) / 2) = 1 := by linear_combination e / 4
  exact ⟨(b + r) / 2, left_ne_zero_of_mul_eq_one k, by rw [← eq_inv_of_mul_eq_one_right k]; ring⟩

theorem prod_roots {u b : ℂ} (n : u ≠ 0) (e : u + u⁻¹ = b) (x : ℂ) : ((({u, u⁻¹} : Multiset ℂ).map (1 - · * x)).prod) = 1 - b * x + x ^ 2 := by
  have := mul_inv_cancel₀ n
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton, ← e]
  linear_combination x ^ 2 * this

theorem zero_notMem {u : ℂ} (n : u ≠ 0) : 0 ∉ ({u, u⁻¹} : Multiset ℂ) := by simp [n.symm]

theorem add_inv_of_mem {u b z : ℂ} (e : u + u⁻¹ = b) (m : z ∈ ({u, u⁻¹} : Multiset ℂ)) : z + z⁻¹ = b := by
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at m
  obtain rfl | rfl := m
  · exact e
  · rw [inv_inv, add_comm, e]

theorem eq_zero_of_even {ι : Type} {S : Finset ι} {c : ι → ℂ} {f : ι → ℕ} {b : ℂ} (ev : ∀ v ∈ S, Even (f v))
    (h : ∀ x : ℂ, ∏ v ∈ S, (1 - c v * x ^ f v) = 1 - b * x + x ^ 2) : b = 0 := by
  have e : ∏ v ∈ S, (1 - c v * (-1) ^ f v) = ∏ v ∈ S, (1 - c v * 1 ^ f v) := Finset.prod_congr rfl fun v m => by rw [(ev v m).neg_pow]
  rw [h, h] at e
  linear_combination e / 2

theorem pos_of_roots {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} {u w : ℂ} (h : A.charpoly.roots = {u, w}) : 0 < d := by
  have := A.charpoly.card_roots'
  rw [h, charpoly_natDegree_eq_dim] at this
  simp at this; omega

theorem charpoly_of_isConj {d : ℕ} {A B : unitaryGroup (Fin d) ℂ} (h : IsConj A B) : B.1.charpoly = A.1.charpoly := by
  obtain ⟨g, rfl⟩ := isConj_iff.1 h
  have : (g⁻¹ * (g * A)).1 = A.1 := by rw [inv_mul_cancel_left]
  rw [← this]
  exact charpoly_mul_comm (g * A).1 (g⁻¹).1

theorem exists_field : ∃ (E : Type) (_ : Field E) (_ : NumberField E), IsCyclotomicExtension {3} ℚ E :=
  ⟨CyclotomicField 3 ℚ, _, inferInstance, CyclotomicField.isCyclotomicExtension 3 ℚ⟩

variable {G : Type} [Group G] {H : Subgroup G}

theorem even_of_mem (two : H.index = 2) {θ g : G} {f : ℕ} (n : θ ∉ H) (m : g⁻¹ * θ ^ f * g ∈ H) : Even f := by
  have normal := H.normal_of_index_eq_two two
  have m' : θ ^ f ∈ H := by simpa [mul_assoc] using normal.conj_mem _ m g
  by_contra odd
  obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.1 odd
  rw [pow_succ, pow_mul] at m'
  exact n ((H.mul_mem_cancel_left (pow_mem (Subgroup.sq_mem_of_index_two two θ) k)).1 m')

theorem central_eq_one (two : H.index = 2) {d : ℕ} (ρ : G →* unitaryGroup (Fin d) ℂ) (h : ∀ w ∉ H, (ρ w).1 + star (ρ w).1 = 0)
    {e : G} (c : ∀ z, e * z = z * e) : ρ (e * e * (e * e)) = 1 := by
  obtain ⟨w, n⟩ : ∃ w, w ∉ H := by
    by_contra! k
    rw [(H.eq_top_iff').2 k] at two
    simp at two
  have sq (w) (n : w ∉ H) : (ρ (w * w)).1 = -1 := by
    have u : (ρ w).1 * star (ρ w).1 = 1 := (ρ w).2.2
    rw [map_mul, Submonoid.coe_mul, ← u, ← mul_neg, ← eq_neg_of_add_eq_zero_left (h w n)]
  have n' : w * (e * e) ∉ H := fun m => n ((H.mul_mem_cancel_right (Subgroup.mul_self_mem_of_index_two two e)).1 m)
  have k : w * (e * e) * (w * (e * e)) = w * w * (e * e * (e * e)) := by
    have : e * e * w = w * (e * e) := by rw [mul_assoc, c w, ← mul_assoc, c w, mul_assoc]
    rw [mul_assoc w, ← mul_assoc (e * e), this]; simp only [mul_assoc]
  have a : ρ (w * w * (e * e * (e * e))) = ρ (w * w) := Subtype.ext (by rw [← k, sq _ n', sq _ n])
  rw [map_mul] at a
  exact mul_eq_left.1 a

theorem add_star_of_dense [TopologicalSpace G] [IsTopologicalGroup G] (two : H.index = 2) (op : IsOpen (H : Set G)) {d : ℕ}
    (ρ : G →ₜ* unitaryGroup (Fin d) ℂ) {ι : Type} {l : Filter ι} {Fr : ι → G → Prop}
    (dense : ∀ (M : Type) [Group M] [TopologicalSpace M] [IsTopologicalGroup M] [CompactSpace M] (γ : G →ₜ* M) (C : Set M), IsClosed C →
      (∀ᶠ p in l, ∀ u, Fr p u → γ u ∈ C) → ∀ z, γ z ∈ C)
    (h : ∀ᶠ p in l, ∀ u, Fr p u → u ∉ H → (ρ u).1 + star (ρ u).1 = 0) : ∀ w ∉ H, (ρ w).1 + star (ρ w).1 = 0 := by
  have normal := H.normal_of_index_eq_two two
  have := compactSpace_unitary d
  have : DiscreteTopology (G ⧸ H) := QuotientGroup.discreteTopology op
  have : Finite (G ⧸ H) := Nat.finite_of_card_ne_zero (show H.index ≠ 0 by omega)
  have cl : IsClosed {x : unitaryGroup (Fin d) ℂ × G ⧸ H | x.2 = 1 ∨ x.1.1 + star x.1.1 = 0} :=
    (isClosed_eq continuous_snd continuous_const).union (isClosed_eq (by fun_prop) continuous_const)
  intro w n
  have k := dense _ (ρ.prod ⟨QuotientGroup.mk' H, QuotientGroup.continuous_mk⟩) _ cl
    (h.mono fun p h u fr => (em (u ∈ H)).imp (QuotientGroup.eq_one_iff u).2 (h u fr)) w
  exact k.resolve_left fun e => n ((QuotientGroup.eq_one_iff w).1 e)

end UnramifiedPlaces.WeightOne
