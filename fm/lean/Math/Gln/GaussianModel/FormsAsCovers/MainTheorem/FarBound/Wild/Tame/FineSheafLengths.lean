import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Tame.FreeSheafThinness

noncomputable section

namespace FormsAsCovers.Summit.Far.Tame

open CategoryTheory RamanujanBound GenericFibreTheory.Rational Filter Finset Transport Transport.Frame Robustness.Ranks
open Grand.Limit (Divisors IsConvex)

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y Y' : X.Over} {H : (convex P).Convex} {h : Deg H} {F : Y'.Cx H} {Q E : Y.Cx H} {c N Λ θ : ℝ}

theorem dominatedByMultiple_nsmul {i j : ℕ} (nef : h ∈ (Y.all.rich H).nef) (l : i ≤ j) : DominatedByMultiple X (j • h) 1 (i • h) :=
  (Dom.of_nef (nsmul_mem nef i) (nef_sub nef l)).congr (one_smul ..).symm rfl

theorem Under.linear (u : Under h c F Q) (am : IsAmple (Y.all.rich H) h) (c0 : 0 ≤ c) (b : Below (Y.all.rich H) h N 1 Q E)
    (l : Transport.size h E ≤ Λ ∧ ∀ θ ∈ Set.Icc 0 1, thinAt h θ E ≤ θ * Λ) (m : θ ∈ Set.Ioc 0 1) : thinAt h θ F ≤ (6 + 2 * cost d 1) * (c * N) * Λ * θ := by
  have := b.nonneg; have := (size_nonneg ..).trans l.1; have p := m.1; have := cost_twist_constant_pos d 1
  have s : Transport.size h Q ≤ N * Λ := by grw [← l.1, ← b.size, one_mul]
  obtain le | lt := le_or_gt (2 * θ) 1
  · have dom := Dom.refl (am.smul (mul_pos two_pos p)).nef
    have t : thinAt h (2 * θ) Q ≤ N * (2 * θ * Λ + 2 * θ * Λ) := thin_le_of (by positivity) fun s i j =>
      ((one_mul _).ge.trans (b.loss s (by positivity) le dom)).trans (by grw [loss_le_thin i j, ← thinAt, l.2 _ ⟨by positivity, le⟩, l.1])
    grw [thinAt, u.thin (v := θ • h) (g := (2 * θ) • h) ⟨by positivity, le⟩ (am.smul p).nef (by convert am.smul p using 1; module) dom, ← thinAt, t, s, ← sub_nonneg]
    ring_nf; positivity
  grw [thinAt, thin_le_size (A := Y'.all.rich H) (K := 1) am.nef (.of_abs am.nef ((abs_of_pos p).trans_le m.2)), u.size, s, ← show 1 / 2 ≤ θ by linarith, ← sub_nonneg]
  ring_nf; positivity

variable (d) in
set_option maxHeartbeats 1000000 in
theorem exists_core [NeZero d] (K : ℕ) : ∃ κ ≥ K + d + 4, ∀ o : ℕ, ∃ (I : Type) (_ : Fintype I) (w : I → ℝ), ∀ᶠ c : ℝ in atTop, ∀ n : ℕ, ∃ C ≥ 1,
    ∀ ⦃P : Type⦄ [Divisors P] ⦃X : Summit.Model P d⦄ ⦃Y : X.Over⦄ ⦃H⦄ ⦃𝕋 : Summit.Near.EvenSiteBaseChange Y⦄ ⦃ν R S⦄ ⦃D : Finset (P → ℝ)⦄ ⦃h u : Deg H⦄ ⦃ρ η m⦄ ⦃k : ℕ⦄ ⦃𝒞 : Finset (Deg H)⦄,
    IsSet (𝕋 := 𝕋) (n := ν) R S D (κ • h) u ρ η m → IsAmple (Y.all.rich H) h → h = k • u → 1 ≤ k → AreSmall Y D ((κ : ℝ)⁻¹ • h) → #D + #𝒞 ≤ n →
    (∀ c ∈ 𝒞, c ∈ (Y.all.rich H).nef ∧ K • h - c ∈ (Y.all.rich H).nef) → C * η ≤ m → ∃ (Y' : X.Over) (F : I → Y'.Cx H),
      (∀ c ∈ 𝒞, ∀ j ≤ d, |∑ i, w i * (F i).obj.chi (c + (j + 2) • h + o • h) - len (S.obj (c + (j + 2) • h))| ≤ C * η) ∧ ∀ i,
      IsFine D ((K : ℝ) • h) (F i) ∧ size h (F i) ≤ c * m ∧ (∀ θ ∈ Set.Ioc 0 1, thinAt h θ (F i) ≤ c * k ^ d * ρ⁻¹ * θ * m) ∧
      ∀ g ∈ 𝒞, ∀ ⦃θ r : ℝ⦄ ⦃v : Deg H⦄, θ ∈ Set.Icc 0 1 → Dom (Y.all.rich H) (θ • h) g → IsConvex v.1 → IsAmple (Y.all.rich H) (g - v) →
        (∀ j ≤ d, FillsOdd R ((j + K + 3) • h - u - g) ((j + K + 3) • h) r) → thin (injective Y' H) h v (F i) ≤ c * (|r| + θ * m) + C * η := by
  obtain ⟨N, N0, sheaves⟩ := exists_sheaves d (K + 2 + (d + 1))
  refine ⟨K + 2 + (d + N + d + 5), by omega, fun o => ?_⟩
  obtain ⟨c, c1, I, _, w, sheaves⟩ := sheaves K o
  have := cost_twist_constant_pos d 1; have μ0 := nearRegularLossBoundCost_pos d (K + 2 + (d + 1) : ℕ)
  refine ⟨I, ‹_›, w, ?_⟩
  filter_upwards [eventually_ge_atTop (c * (cost d 1 * (d + 1) * 2)), eventually_ge_atTop ((6 + 2 * cost d 1) * (c * N) * ((d + 1) * 2 * (d + 2) ^ d)),
    eventually_ge_atTop (c * (nearRegularLossBoundCost d (K + 2 + (d + 1) : ℕ) + 1) * (cost d 1 * (d + 1) * 2 + 1))] with c' l₁ l₂ l₃ n
  obtain ⟨C, C1, rays⟩ := exists_rays d (K + 2) (d + N) (n + n + 1 + 1)
  obtain ⟨C', one, k₁, k₂⟩ := ((eventually_ge_atTop (1 : ℝ)).and ((eventually_ge_atTop ((N + 1) * C)).and
    (eventually_ge_atTop (c * nearRegularLossBoundCost d (K + 2 + (d + 1) : ℕ) * (4 * N + 1) * C)))).exists
  refine ⟨C', one, fun P _ X Y H 𝕋 ν R S D h u ρ η m k 𝒞 set am e k1 small few convex le => ?_⟩
  obtain ⟨η0, ρ0⟩ := set.pos
  have m0 : 0 < m := le.trans_lt' (by positivity); have vol := set.big.pos; have pos : 0 < 2 * m / (X.vol u * ρ) := by positivity
  let ℛ := insert 0 (image ((K + 2) • h - u - ·) (insert 0 𝒞) ∪ image (· + h) 𝒞)
  have base : ∀ c ∈ ℛ, (c = 0 ∨ c - h ∈ (Y.all.rich H).nef) ∧ (K + 2) • h - c ∈ (Y.all.rich H).nef := by
    have zero (n : ℕ) : n • h - 0 ∈ (Y.all.rich H).nef := (sub_zero (n • h)).symm ▸ nsmul_mem am.nef _
    have nef : u ∈ (Y.all.rich H).nef := set.big.convex
    refine (forall_mem_insert ..).2 ⟨⟨.inl rfl, zero _⟩, forall_mem_union.2 ⟨forall_mem_image.2 fun c i => ?_, forall_mem_image.2 fun c i =>
      ⟨.inr ((add_sub_cancel_right c h).symm ▸ (convex c i).1), by convert add_mem (convex c i).2 am.nef using 1; module⟩⟩⟩
    obtain ⟨a, b⟩ := (forall_mem_insert ..).2 ⟨⟨zero_mem _, zero K⟩, convex⟩ c i
    exact ⟨.inr (by convert add_mem b (nef_sub nef k1) using 1; rw [← e]; module), by convert add_mem a nef using 1; module⟩
  obtain ⟨M, p, 𝔸, _, rfl, kill, rows⟩ := rays set am (one_smul ℝ h ▸ small_mono small am.nef (Nat.cast_inv_le_one _))
    ⟨by grw [card_insert_le, card_union_le, card_image_le, card_image_le, card_insert_le]; omega, by omega⟩ base pos (by field_simp; norm_num)
  obtain ⟨Q, F, fine, chi, below, tracks⟩ := sheaves (Free.sheaf 𝕋.base pos H) (hasRows 𝕋 pos) p ‹_› set.large.1 am set.big.convex D.finite_toSet
    (small_mono small am.nef (by gcongr; omega)) kill
  have serves {c j} (i : c ∈ ℛ) (l : j ≤ d) : Serves (𝕋.base.flat.all.rich H) 𝔸 M (K + 2 + (d + 1)) N (C * η) (c + j • 𝔸.h + 𝔸.h) :=
    ⟨(Y.all.rich H).nef.add_mem (add_mem ((base c i).1.elim (· ▸ zero_mem _) fun m => sub_add_cancel c _ ▸ add_mem m am.nef) (nsmul_mem am.nef j)) am.nef,
      show _ ∈ (Y.all.rich H).nef by convert add_mem (base c i).2 (nef_sub am.nef l) using 1; module,
      fun t _ => ⟨(rows _ ⟨0, mem_insert_self .., t, by omega, by module⟩).1, (rows _ ⟨c, i, j + t, by omega, by module⟩).1⟩⟩
  have near {c j} (i : c ∈ ℛ) (l : j ≤ d) := And.intro (tracks (serves i l)).1 (rows _ ⟨c, i, j, by omega, rfl⟩).2.1
  replace k₁ := mul_le_mul_of_nonneg_right k₁ η0.le
  have bound : size 𝔸.h Q ≤ cost d 1 * (d + 1) * (2 * m) := size_le_rows (A := 𝕋.base.flat.all.rich H) (a := 𝔸.h) am.nef ((Dom.refl am.nef).congr (one_smul ..).symm rfl) fun j l => by
    have a := near (mem_insert_self ..) l
    rw [zero_add] at a
    linarith [a.1, le_abs_self (len ((Language.Thick.coh 0 Q).obj (j • 𝔸.h + 𝔸.h)) - len (M.obj (j • 𝔸.h + 𝔸.h))), le_of_abs_le a.2,
      set.size (a := j • 𝔸.h + 𝔸.h) (succ_nsmul 𝔸.h j ▸ dominatedByMultiple_nsmul am.nef (by omega))]
  refine ⟨_, F, fun a i j l => ?_, fun i => ⟨(fine i).1, by grw [(fine i).2.size, bound, ← l₁]; linarith, fun θ t => ?_, fun g mem θ r v t dom cv ample fills => ?_⟩⟩
  · have b := near (mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ i))) l
    rw [show a + 𝔸.h + j • 𝔸.h + 𝔸.h = a + (j + 2) • 𝔸.h by module] at b
    grw [chi, ← Real.dist_eq, dist_triangle4 _ (len ((Language.Thick.coh 0 Q).obj (a + (j + 2) • 𝔸.h))) (len (M.obj (a + (j + 2) • 𝔸.h)))]
    simp only [Real.dist_eq]; linarith [b.1, b.2, abs_chi_le Q (a + (j + 2) • 𝔸.h)]
  · have := t.1
    grw [(fine i).2.linear am (by positivity) below (e ▸ free_le 𝕋 pos set.big k1) t, ← l₂, mul_pow]; exact le_of_eq (by field_simp)
  have := t.1
  have ray {c} (i : c ∈ insert 0 𝒞) : (K + 2) • 𝔸.h - u - c ∈ ℛ := mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ i))
  have a := ray (mem_insert_of_mem mem); have b := ray (mem_insert_self ..)
  have loss : thin (injective _ H) 𝔸.h g Q ≤ nearRegularLossBoundCost d (K + 2 + (d + 1) : ℕ) * (|r| + (4 * N + 1) * C * η + θ * size 𝔸.h Q) := by
    have := size_nonneg 𝔸.h Q
    refine thin_le_units (by positivity) fun s sec unit => (loss_eq_sum ..).ge.trans <| loss_le_rows (A := 𝕋.base.flat.all.rich H) am t dom
      ((Dom.of_nef (serves a d.zero_le).1 (serves a d.zero_le).2.1).congr (Nat.cast_smul_eq_nsmul ..).symm rfl) fun j l => ?_
    have gap : (K + 2) • 𝔸.h - u - 0 + j • 𝔸.h + 𝔸.h - ((K + 2) • 𝔸.h - u - g + j • 𝔸.h + 𝔸.h) = g := by module
    have x := (rows _ ⟨_, b, j, by omega, rfl⟩).2.2 _ r ⟨_, a, j, by omega, rfl⟩
    rw [gap] at x
    grw [show j • 𝔸.h + ((K + 2) • 𝔸.h - u - g + 0 • 𝔸.h + 𝔸.h) = (K + 2) • 𝔸.h - u - g + j • 𝔸.h + 𝔸.h by module,
      show j • 𝔸.h + g + ((K + 2) • 𝔸.h - u - g + 0 • 𝔸.h + 𝔸.h) = (K + 2) • 𝔸.h - u - 0 + j • 𝔸.h + 𝔸.h by module, (tracks (serves a l)).2 _ _ (serves b l),
      x (convex g mem).1 (by convert fills j l using 1 <;> module) s sec unit, le_of_add_le_of_nonneg_right (near a l).1 (abs_nonneg _),
      le_of_add_le_of_nonneg_right (near b l).1 (abs_nonneg _)]
    linarith [le_abs_self r]
  grw [(fine i).2.thin t cv ample dom, loss, bound, ← l₃, ← k₂, ← sub_nonneg]
  generalize nearRegularLossBoundCost d _ = μ at μ0
  ring_nf; positivity

end FormsAsCovers.Summit.Far.Tame
