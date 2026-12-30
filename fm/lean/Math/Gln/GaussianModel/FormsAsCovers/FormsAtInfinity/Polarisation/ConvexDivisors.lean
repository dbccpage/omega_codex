import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Polarisation.PolynomialFrame

noncomputable section

namespace FormsAsCovers.Infinity.Polar

open Grand.Limit hiding Tame
open Filter Topology Set

theorem exists_net (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] : ∃ C : ℕ, ∀ R ≥ (2 : ℝ), ∀ {X : Type} (v : X → V),
    (∀ a, ‖v a‖ ≤ R) → ∃ s : Finset X, s.card ≤ R ^ C ∧ ∀ a, ∃ b ∈ s, ‖v a - v b‖ ≤ R⁻¹ := by
  classical
  let e := (Module.finBasis ℝ V).equivFunL
  obtain ⟨A, A0, a⟩ := e.toContinuousLinearMap.bound
  obtain ⟨B, B0, b⟩ := e.symm.toContinuousLinearMap.bound
  obtain ⟨C, c⟩ := pol fun R => (2 * (A * R * (B * R) + 1) + 1) ^ Module.finrank ℝ V
  refine ⟨C, fun R R2 X v le => ?_⟩
  obtain h | h := isEmpty_or_nonempty X
  · exact ⟨∅, by simp; positivity, isEmptyElim⟩
  let key (x) i := ⌊e (v x) i * (B * R)⌋
  let N := ⌈A * R * (B * R)⌉₊
  refine ⟨(Fintype.piFinset fun _ => Finset.Icc (-N : ℤ) N).image (Function.invFun key), le_trans ?_ (c R R2), fun x =>
    ⟨_, Finset.mem_image_of_mem _ (a := key x) (Fintype.mem_piFinset.2 fun i => ?_), ?_⟩⟩
  · grw [Finset.card_image_le, Fintype.card_piFinset_const, Int.card_Icc, show (N + 1 - -N : ℤ).toNat = 2 * N + 1 by omega]
    push_cast; gcongr; exact (Nat.ceil_lt_add_one (by positivity)).le
  · have : |e (v x) i * (B * R)| ≤ N := by
      grw [← Nat.le_ceil, abs_mul, abs_of_pos (a := B * R) (by positivity)]; gcongr; exact (norm_le_pi_norm (e (v x)) i).trans ((a _).trans (by grw [le]))
    exact Finset.mem_Icc.2 ⟨Int.le_floor.2 (by simpa using (abs_le.1 this).1), Int.cast_le.1 ((Int.floor_le _).trans (abs_le.1 this).2)⟩
  have k : key (Function.invFun key (key x)) = key x := Function.invFun_eq ⟨x, rfl⟩
  generalize Function.invFun key (key x) = y at k
  have : ‖e (v x - v y)‖ ≤ 1 / (B * R) := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (le_div_iff₀ (by positivity)).2 (by
    have := (Int.abs_sub_lt_one_of_floor_eq_floor (congrFun k i).symm).le
    rwa [← sub_mul, abs_mul, abs_of_pos (a := B * R) (by positivity), ← Pi.sub_apply, ← map_sub] at this)
  exact le_of_eq_of_le (by simp) ((b _).trans ((mul_le_mul_of_nonneg_left this B0.le).trans_eq (by field_simp)))

theorem nat_eq_of_near {a b : ℕ} {R : ℝ} (R2 : 2 ≤ R) (h : ‖(a - b : ℝ)‖ ≤ R⁻¹) : a = b := by
  have : |(a - b : ℤ)| < 1 := by exact_mod_cast (show |(a - b : ℝ)| < 1 from h.trans_lt (inv_lt_one_of_one_lt₀ (by linarith)))
  grind

variable {P X : Type} [Divisors P] {u v H H' : P → ℝ} {S S' c : ℝ}

theorem convex_sum {s : Finset X} {f : X → P → ℝ} (h : ∀ a ∈ s, IsConvex (f a)) : IsConvex fun p => ∑ a ∈ s, f a p :=
  (Dominates.sum fun a m => (h a m).dominates).convex

theorem exists_combine (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] : ∃ C : ℕ, ∀ R ≥ (2 : ℝ), ∀ S ≥ 0, ∀ {X : Type}
    (v : X → V) (Q : X → (P → ℝ) → Prop), (∀ a, ‖v a‖ ≤ R) → (∀ a, ∃ H, IsConvex H ∧ SizeLE H S ∧ ∀ b, ‖v b - v a‖ ≤ R⁻¹ → Q b H) →
    ∃ H : P → ℝ, IsConvex H ∧ SizeLE H (R ^ C * S) ∧ ∀ a, ∃ H', (IsConvex fun p => H p - H' p) ∧ Q a H' := by
  classical
  refine (exists_net V).imp fun C h R R2 S S0 X v Q le each => ?_
  obtain ⟨s, card, near⟩ := h R R2 v le
  choose H a b c using each
  refine ⟨_, convex_sum (s := s) fun x _ => a x, (SizeLE.sum fun x _ => b x).mono (by simp; gcongr), fun x => ?_⟩
  obtain ⟨y, m, l⟩ := near x
  exact ⟨H y, (convex_sum (s := s.erase y) fun x _ => a x).congr fun p => Finset.sum_erase_eq_sub m, c y x l⟩

variable (P) in
def large : Filter (P → ℝ) where
  sets := {s | ∃ H₀ : P → ℝ, IsConvex H₀ ∧ ∀ H : P → ℝ, (IsConvex fun p => H p - H₀ p) → H ∈ s}
  univ_sets := ⟨_, .of_unit (zero_mem _), fun _ _ => trivial⟩
  sets_of_superset := fun ⟨H, a, b⟩ l => ⟨H, a, fun H' h => l (b H' h)⟩
  inter_sets := fun ⟨_, a, b⟩ ⟨_, a', b'⟩ => ⟨_, a.add a', fun H h =>
    ⟨b H ((h.add a').congr fun p => by ring), b' H ((h.add a).congr fun p => by ring)⟩⟩

theorem eventually_above (h : IsConvex u) : ∀ᶠ H in large P, IsConvex fun p => H p - u p := ⟨u, h, fun _ => id⟩

theorem eventually_convex : ∀ᶠ H in large P, IsConvex H := by simpa using eventually_above (P := P) (.of_unit (zero_mem _))

instance : (large P).NeBot := forall_mem_nonempty_iff_neBot.1 fun _ ⟨H, _, h⟩ => ⟨H, h H ((IsConvex.of_unit (zero_mem _)).congr (by simp))⟩

theorem eventually_series {f : X → P → ℝ} {S : X → ℝ} (h : ∀ a, IsConvex (f a)) (s : ∀ a, SizeLE (f a) (S a)) (sum : Summable S) :
    ∀ᶠ H in large P, ∀ a, IsConvex fun p => H p - f a p := by
  classical
  refine (eventually_above (.tsum h s sum)).mono fun H c a => (c.add (IsConvex.tsum (f := fun b p => if b = a then 0 else f b p)
    (fun b => by split_ifs; exacts [.of_unit (zero_mem _), h b]) (fun b => (s b).of_le fun p => by split_ifs <;> simp) sum)).congr fun p => ?_
  rw [(SizeLE.summable s sum p).tsum_eq_add_tsum_ite a]; ring

theorem eventually_absorbs [Countable X] {f : X → P → ℝ} (h : ∀ a, IsConvex (f a)) : ∀ᶠ H in large P, ∀ a, ∃ c > 0, IsConvex fun p => c * H p - f a p := by
  obtain ⟨e, inj⟩ := exists_injective_nat X
  choose S s using fun a => (h a).exists_size
  have p (a) : 0 < (1 / 2 : ℝ) ^ e a / (S a + 1) := by have := (s a).nonneg; positivity
  refine (eventually_series (fun a => (h a).const_mul (p a).le) (fun a => (((s a).mono (le_add_of_nonneg_right zero_le_one)).const_mul (p a).le).mono
    (div_mul_cancel₀ _ (by linarith [(s a).nonneg])).le) (summable_geometric_two.comp_injective inj)).mono fun H c a =>
    ⟨_, inv_pos.2 (p a), ((c a).const_mul (inv_pos.2 (p a)).le).congr fun _ => by rw [mul_sub, inv_mul_cancel_left₀ (p a).ne']⟩

theorem domLE_max (h : DominatedSizeLE u S) (k : DominatedSizeLE v S) : DominatedSizeLE (fun p => max (u p) (v p)) (5 * S) := by
  obtain ⟨a, H, b, c⟩ := h
  obtain ⟨a', H', b', c'⟩ := k
  exact ⟨(a.max a').mono (by linarith [a.nonneg]), _, ((a.max a').add ((b.add b').const_mul two_pos.le)).mono (by linarith),
    (c.add_convex c'.convex).max (c.convex.add_dominates c')⟩

theorem domLE_min (h : DominatedSizeLE u S) (k : DominatedSizeLE v S) : DominatedSizeLE (fun p => min (u p) (v p)) (5 * S) :=
  (domLE_max h.neg k.neg).neg.congr (by simp [max_neg_neg])

theorem domLE_truncation (h : DominatedSizeLE u S) (k : DominatedSizeLE v S) : DominatedSizeLE (fun p => clip (u p) (v p)) (5 * (5 * S)) :=
  domLE_max (h.neg.mono (by linarith [h.1.nonneg])) (domLE_min k h)

structure Family (V : X → P → ℝ) (S : ℝ) : Prop where
  convex (x) : IsConvex (V x)
  size (x) : SizeLE (V x) S
  net : ∀ ε > 0, ∃ (I : Type) (_ : Finite I) (i : X → I), ∀ x y, i x = i y → SizeLE (fun p => V x p - V y p) ε

namespace Family

variable {U V : X → P → ℝ}

theorem add (h : Family U S) (k : Family V S') : Family (fun x p => U x p + V x p) (S + S') :=
  ⟨fun x => (h.1 x).add (k.1 x), fun x => (h.2 x).add (k.2 x), fun ε p =>
    let ⟨I, _, i, a⟩ := h.3 _ (half_pos p); let ⟨J, _, j, b⟩ := k.3 _ (half_pos p)
    ⟨I × J, inferInstance, fun x => (i x, j x), fun x y e =>
      (((a x y (congrArg Prod.fst e)).add (b x y (congrArg Prod.snd e))).mono (by simp)).congr fun _ => by ring⟩⟩

theorem sum {ι} (s : Finset ι) {U : ι → X → P → ℝ} (h : ∀ i, Family (U i) S) : Family (fun x p => ∑ i ∈ s, U i x p) (s.card * S) := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨fun _ => .of_unit (zero_mem _), fun _ => .zero (by simp), fun ε p => ⟨PUnit, inferInstance, default, fun _ _ _ => by simpa using .zero p.le⟩⟩
  | cons i s m ih => simpa [add_mul, add_comm S] using (h i).add ih

theorem of_lipschitz {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (a : ∀ x, IsConvex (V x)) (b : ∀ x, SizeLE (V x) S)
    (v : X → E) {K : ℝ} (le : ∀ x, ‖v x‖ ≤ c) (h : ∀ x y, SizeLE (fun p => V x p - V y p) (K * ‖v x - v y‖)) : Family V S := by
  refine ⟨a, b, fun ε p => ?_⟩
  obtain ⟨R, R2, Rc, RK⟩ := ((eventually_ge_atTop 2).and ((eventually_ge_atTop c).and (eventually_ge_atTop (2 * |K| / ε)))).exists
  obtain ⟨s, -, near⟩ := (exists_net E).choose_spec R R2 v fun x => (le x).trans Rc
  choose i m l using near
  refine ⟨s, inferInstance, fun x => ⟨i x, m x⟩, fun x y e => (h x y).mono ?_⟩
  grw [le_abs_self K, norm_sub_le_norm_sub_add_norm_sub (v x) (v (i x)), l, Subtype.mk.inj e, norm_sub_rev, l]
  rw [div_le_iff₀ p] at RK; field_simp; linarith

theorem of_dominates (h : Dominates H u) (s : SizeLE H S) (t : SizeLE u S) {a : X → ℝ} (le : ∀ x, |a x| ≤ c) :
    Family (fun x p => c * H p + a x * u p) (2 * (c * S)) :=
  of_lipschitz (K := S) (fun x => (h.mul (le x)).1) (fun x => ((s.const_mul ((abs_nonneg _).trans (le x))).add (t.mul_left _)).mono
    (by nlinarith [le x, s.nonneg, Real.norm_eq_abs (a x)])) a le fun x y => ((t.mul_left (a x - a y)).mono (mul_comm ..).le).congr fun _ => by ring

theorem exists_sup [Nonempty X] (h : Family V S) : ∃ w, IsConvex w ∧ SizeLE w S ∧ ∀ p, IsLUB (range (V · p)) (w p) := by
  have bdd (p) : BddAbove (range (V · p)) := ⟨_, forall_mem_range.2 fun x => (h.2 x).le p⟩
  obtain ⟨x₀⟩ := id ‹Nonempty X›
  refine ⟨fun p => ⨆ x, V x p, .of_limit fun ε p => ?_, fun p => abs_le.2 ⟨((h.2 x₀).neg_le p).trans (le_ciSup (bdd p) _), ciSup_le fun x => (h.2 x).le p⟩,
    fun p => isLUB_ciSup (bdd p)⟩
  obtain ⟨I, _, i, a⟩ := h.3 ε p
  have := Fintype.ofFinite I; have : Nonempty I := ⟨i x₀⟩
  refine ⟨_, .sup' Finset.univ_nonempty fun j _ => h.1 (Function.invFun i j), fun p => ?_⟩
  rw [Real.norm_of_nonneg (sub_nonneg.2 (Finset.sup'_le _ _ fun _ _ => le_ciSup (bdd p) _)), sub_le_iff_le_add]
  exact ciSup_le fun x => by
    linarith [(a x _ (Function.invFun_eq ⟨x, rfl⟩).symm).le p, Finset.le_sup' (fun j => V (Function.invFun i j) p) (Finset.mem_univ (i x))]

end Family

namespace Labels

variable {n : ℕ} (L : Labels n P)

theorem z_nonneg (p) : 0 ≤ L.z p := let ⟨_, _, e⟩ := L.unit; e p ▸ le_max_right ..

theorem convex_z : IsConvex L.z := let ⟨_, m, e⟩ := L.unit; ((IsConvex.of_unit m).max (.of_unit (zero_mem _))).congr fun p => (e p).symm

theorem exists_unit : ∃ u ∈ units P, ∀ p, 0 < L.z p → u p = L.z p := let ⟨u, m, e⟩ := L.unit; ⟨u, m, fun p h => by have := e p; grind⟩

theorem exists_square : ∃ C ≥ 0, ∀ {V V' : P → ℝ} {S μ : ℝ}, IsConvex V → IsConvex V' → SizeLE V S → SizeLE V' S → 0 < μ → μ ≤ S →
    ∃ G : P → ℝ, IsConvex G ∧ SizeLE G (C * S) ∧ ∀ X₀, |X₀| ≤ μ → ∃ v : P → ℝ, IsConvex v ∧ ∀ p E X, 0 < L.z p → |X| ≤ μ →
      V p = E + L.z p * X → V' p = E - L.z p * X → v p = G p - L.z p * ((X - X₀) ^ 2 / (2 * μ)) := by
  obtain ⟨ζ, m, e⟩ := L.exists_unit
  obtain ⟨Z, sz⟩ := (IsConvex.of_unit m).exists_size
  have Z0 := sz.nonneg
  refine ⟨4 + Z, by positivity, fun {V V' S μ} a b s t μ0 μS => ?_⟩
  have d : Dominates (fun p => 2⁻¹ * (V p + V' p)) fun p => 2⁻¹ * (V p - V' p) := ⟨a.congr fun _ => by ring, b.congr fun _ => by ring⟩
  have : Nonempty {c : ℝ // |c| ≤ 1} := ⟨0, by simp⟩
  have q (c : {c : ℝ // |c| ≤ 1}) : ‖-(μ / 2 * c.1 ^ 2)‖ ≤ S := by
    grw [norm_neg, Real.norm_of_nonneg (by positivity), (sq_le_one_iff_abs_le_one _).2 c.2]; linarith
  obtain ⟨G, g, sg, top⟩ := ((Family.of_dominates d ((s.add t).const_mul (by norm_num)) ((s.sub t).const_mul (by norm_num))
    fun c : {c : ℝ // |c| ≤ 1} => c.2).add (.of_lipschitz (V := fun c p => -(μ / 2 * c.1 ^ 2) * ζ p) (K := Z) (fun _ => .of_unit (Submodule.smul_mem _ _ m))
    (fun c => (sz.mul_left _).mono (mul_le_mul_of_nonneg_right (q c) Z0)) _ q fun _ _ => ((sz.mul_left _).mono (mul_comm ..).le).congr fun _ => by ring)).exists_sup
  have one {X} (h : |X| ≤ μ) : |X / μ| ≤ 1 := by rwa [abs_div, abs_of_pos μ0, div_le_one μ0]
  refine ⟨G, g, sg.mono (by linarith), fun X₀ l => ⟨_, (d.shrink (one l)).1.add (.of_unit (Submodule.smul_mem _ (-(X₀ ^ 2 / (2 * μ))) m)),
    fun p E X z l' e₁ e₂ => ?_⟩⟩
  have : G p = E + L.z p * (X ^ 2 / (2 * μ)) := (top p).unique (IsGreatest.isLUB ⟨⟨⟨_, one l'⟩, by simp only [e₁, e₂, e p z]; field_simp; ring⟩,
    forall_mem_range.2 fun c => sub_nonneg.1 ((show 0 ≤ L.z p * (X - μ * c) ^ 2 / (2 * μ) by positivity).trans_eq
      (by simp only [e₁, e₂, e p z]; field_simp; ring))⟩)
  simp only [Pi.smul_apply, smul_eq_mul, this, e₁, e₂, e p z]; field_simp; ring

end Labels

end FormsAsCovers.Infinity.Polar
