import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.ImagesCokernels

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Transport
open CategoryTheory Limits Real RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large FormsAsCovers.Language Finset Grand.GradedComplexes
open FormsAsCovers.Tests.Mods (tw twAdd twZero res)
open FormsAsCovers.Rate.Fast (abs_proj)

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r k j K : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {σ : Stability (𝔸.Mod R)} {E : 𝔸.Mod R} {h : G} {C δ : ℝ} {s : Form 𝒜} [Module ℝ G] {A : Rich 𝔸}

theorem size_le_loss (k : Kills s (𝟙 E.obj)) : size h E ≤ loss h s.g s.x E := by
  obtain ⟨u, v, e⟩ := Tests.Mods.exists_factor k
  let i := FinPart.shiftIso (res s E) (-1)
  rw [← size_res, ← (isSize_size h).shift (res s E) (-1)]
  exact (isSize_size h).retract ⟨ObjectProperty.homMk (u ≫ i.inv), ObjectProperty.homMk (i.hom ≫ v), ObjectProperty.hom_ext _ (by simpa using e)⟩

variable (F : IsFrame A h C σ) (nef : h ∈ A.nef)
include F nef

theorem AreImages.loss_le {y β I Q} (i : AreImages σ E y k β I Q) (l : j < k) (m : δ ∈ Set.Icc 0 (20 * C)⁻¹) (d : Dom A (δ • h) (y j).g) :
    loss h (y j).g (y j).x (I j) ≤ cost r 1 * (C * (7 * σ.mass (Q j) + 6 * (C * δ * σ.mass (I j)))) := by
  obtain ⟨t, -, L, c⟩ := i.step j l
  have := F.one_le; have := cost_twist_constant_pos r 1; have := pi_gt_three
  have d' : Dom A (δ • h) (-(y j).g) := ⟨sub_eq_add_neg (δ • h) _ ▸ d.2, (sub_neg_eq_add (δ • h) _).symm ▸ d.1⟩
  have one : δ ≤ 1 := m.2.trans (inv_le_one_of_one_le₀ (by linarith))
  have e : (tw (y j).g).obj ((tw (-(y j).g)).obj (I j)) ≅ I j := twAdd _ rfl ≪≫ twZero _ (neg_add_cancel _)
  have u := (Tests.Mods.ext_res (y j) _).of_iso (.refl _) e (.refl _)
  have hi := (i.narrow j l.le).above
  have sector := σ.mass_mul_cos_le (θ := -(2 * π / 3)) (w := π / 2 - π / 12) (E := L)
    ⟨c.isExt.above₁ (u.above₃ ((F.gentle (d'.of_le nef m.2)).above hi) hi.mono) c.above, c.below.mono⟩ (by angles)
  have sine : 1 / 6 ≤ sin (π / 12) := (mul_le_sin (by angles) (by angles)).trans_eq' (by field_simp; norm_num)
  have slow : σ.proj (-(2 * π / 3)) (res (y j) ((tw (-(y j).g)).obj (I j))) ≤ C * δ * σ.mass (I j) := by
    grw [σ.proj_eq_re, Complex.re_le_norm, ← F.moves m.1 one d', σ.additive u, norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]; simp
  rw [cos_pi_div_two_sub] at sector
  grw [← (isSize_loss ..).iso e, loss_tw nef (d.of_le nef one), ← size_res, F.le_mass]
  gcongr
  nlinarith [σ.mass_cuts c, σ.proj_additive (-(2 * π / 3)) c.isExt, abs_le.1 (abs_proj σ (-(2 * π / 3)) (Q j)), σ.mass_nonneg L]

theorem IsFrame.exists_even (b : σ.Between (-(1 / 10)) (1 / 10) E) (pos : 0 < K) (m : δ ∈ Set.Icc 0 (20 * C)⁻¹) (d : Dom A (δ • h) (K • s.g)) :
    letI x := 145 * C ^ 2 * (loss h (s ^ K).g (s ^ K).x E + δ * size h E)
    ∃ J T, IsExt J E T ∧ σ.Between (-(1 / 10)) (3 / 20) J ∧ IsShare σ E J h C (145 * C ^ 2) A ∧ IsShare σ E T h C (145 * C ^ 2) A ∧ size h T ≤ x ∧
      K * loss h s.g s.x J ≤ 20 * cost r 1 * C ^ 3 * x := by
  have C1 := F.one_le; have := cost_twist_constant_pos r 1; have := pi_gt_three; have δ0 := m.1; have := size_nonneg h E; have l0 := loss_nonneg h (s ^ K).g (s ^ K).x E
  have one : δ ≤ 1 := m.2.trans (inv_le_one_of_one_le₀ (by linarith))
  have root (n : ℕ) : Dom A ((n / K * δ) • h) (n • s.g) := by
    have := d.smul (x := n / K) (by positivity)
    rwa [smul_smul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, div_mul_cancel₀ _ (by positivity), Nat.cast_smul_eq_nsmul] at this
  obtain ⟨I, Q, i⟩ := F.exists_images (y := fun _ => s) (d := (· • s.g)) (k := K) (by simp [add_smul]) (fun a c l top => by
    rw [sub_eq_add_neg, ← sub_nsmul _ l]
    exact (root _).of_le nef ((mul_le_of_le_one_left δ0 (div_le_one_of_le₀ (mod_cast by omega) K.cast_nonneg)).trans m.2)) b
  have quot {j} (l : j ≤ K) : ∃ T, IsExt (I j) E T ∧ IsShare σ E T h C (145 * C ^ 2) A ∧ size h T ≤ 145 * C ^ 2 * (loss h (s ^ K).g (s ^ K).x E + δ * size h E) := by
    obtain ⟨T, t, a, k⟩ := i.quot j l
    have p := (F.pieces b.mono t (i.narrow j l).below.mono a).2
    rw [prod_const, card_range] at k
    exact ⟨T, t, p, (size_le_loss (k.of_dvd (pow_dvd_pow s l))).trans (p.3 _ δ0 one (by simpa using d))⟩
  obtain ⟨T, t, -, small⟩ := quot le_rfl
  obtain ⟨j, l, best⟩ := exists_le_of_sum_le (nonempty_range_iff.2 pos.ne') (f := fun j => K * σ.mass (Q j)) (g := fun _ => 2 * σ.mass T) (by
    rw [← mul_sum, sum_const, card_range, nsmul_eq_mul]; gcongr
    linarith [i.sum_mass le_rfl, σ.proj_additive 0 t, le_of_abs_le (abs_proj σ 0 T)])
  rw [mem_range] at l
  obtain ⟨T', t', p, small'⟩ := quot l.le
  refine ⟨I j, T', t', (i.narrow j l.le).mono, i.image F l.le, p, small', ?_⟩
  grw [i.loss_le F nef l (δ := δ / K) ⟨by positivity, (div_le_self δ0 (mod_cast pos)).trans m.2⟩ (by simpa [inv_mul_eq_div] using root 1)]
  calc _ = cost r 1 * C * (7 * 1 * (K * σ.mass (Q j)) + 6 * C * (δ * σ.mass (I j) + C * (145 * C ^ 2) * 0)) := by field_simp; ring
    _ ≤ cost r 1 * C * (7 * C * (2 * (C * size h T)) + 6 * C * (δ * (C * size h (I j)) + C * (145 * C ^ 2) * loss h (s ^ K).g (s ^ K).x E)) := by
      gcongr _ * (7 * ?_ * ?_ + _ * (_ * ?_ + _ * ?_))
      exacts [mul_nonneg K.cast_nonneg (σ.mass_nonneg _), by grw [best, F.mass_le], F.mass_le _]
    _ ≤ _ := by grw [small, (i.image F l.le).2]; exact le_of_eq (by ring)

omit F nef in
def lastPiecesConstCost (C : ℝ) : ℝ := 4 * (145 * C ^ 2) ^ 3

theorem IsFrame.alternate (narrow : σ.Between (-(1 / 10)) (1 / 10) E) (pos : 0 < K) (m : δ ∈ Set.Icc 0 (20 * C)⁻¹) (dom : Dom A (δ • h) (K • s.g))
    {y : ℕ → Form 𝒜} {d : ℕ → G} (e : ∀ i, (y i).g = d (i + 1) - d i) (small : ∀ i j, i ≤ j → j ≤ k → IsSmall h C A (d j - d i))
    (kills : Kills (∏ i ∈ range k, y i) (𝟙 E.obj)) {τ : 𝔸.Mod R → ℝ} {a b c : ℝ} {w : ℕ → ℝ} (a0 : 0 ≤ a) (c0 : 0 ≤ c) (w0 : 0 ≤ w) (few : ∑ j ∈ range k, w j ≤ K * c)
    (add : ∀ ⦃I J T⦄, IsExt I J T → IsShare σ E I h C (lastPiecesConstCost C) A → IsShare σ E T h C (lastPiecesConstCost C) A → τ J = τ I + τ T)
    (bound : ∀ ⦃I⦄, IsShare σ E I h C (lastPiecesConstCost C) A → |τ I| ≤ c * size h I)
    (each : ∀ j < k, ∀ ⦃I⦄, IsShare σ E I h C (lastPiecesConstCost C) A → σ.Between (-(π / 4)) (1 / 4) I → Kills (y j) (𝟙 I.obj) →
      |τ I| ≤ a * size h I + w j * loss h s.g s.x I + b) :
    |τ E| ≤ 290 * C ^ 4 * a * size h E + 11 * lastPiecesConstCost C * cost r 1 * C ^ 3 * c * (loss h (s ^ K).g (s ^ K).x E + δ * size h E) + k * b := by
  have C1 := F.one_le; have κ := cost_one_le_constant r 1; have δ0 := m.1; have := size_nonneg h E; have l0 := loss_nonneg h (s ^ K).g (s ^ K).x E
  obtain ⟨J, T, t, bJ, pJ, pT, lT, even⟩ := F.exists_even nef narrow pos m dom
  obtain ⟨I, Q, i⟩ := F.exists_images e small bJ
  have x1 : 1 ≤ 145 * C ^ 2 := by nlinarith
  have le {n : ℕ} {c : ℝ} (l : n ≤ 3) (k : c ≤ 4) : c * (145 * C ^ 2) ^ n ≤ lastPiecesConstCost C := by unfold lastPiecesConstCost; gcongr
  have pI {j} (l : j ≤ k) := (pJ.trans (i.image F l) (by positivity) (by positivity)).mono (sq (145 * C ^ 2) ▸ le (c := 2) (by simp) (by norm_num))
  have pQ {j} (l : j < k) := (pJ.trans (i.cokernel F l) (by positivity) (by positivity)).mono ((le le_rfl le_rfl).trans_eq' (by ring))
  have first : 145 * C ^ 2 ≤ lastPiecesConstCost C := by simpa using le (c := 1) (n := 1) (by simp) (by simp)
  have last : τ (I k) = 0 := by
    have z := i.last (pJ.4 (Tests.Mods.Respects.prod_g e k ▸ small 0 k k.zero_le le_rfl) kills)
    simpa [(isSize_size h).iso z.isoZero, (isSize_size (𝔸 := 𝔸) (R := R) h).zero] using bound (pI le_rfl)
  have sum : τ J = ∑ j ∈ range k, τ (Q j) := by
    rw [← sub_zero (τ J), ← last, ← i.zero, ← sum_range_sub' (τ <| I ·)]
    exact sum_congr rfl fun n m => by rw [mem_range] at m; linarith [add (i.step n m).1 (pI m) (pQ m)]
  have root : Dom A ((δ / K) • h) s.g := by
    have := dom.smul (x := (K : ℝ)⁻¹) (by positivity)
    rwa [smul_smul, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ (by positivity), inv_mul_eq_div] at this
  have term j (l : j ∈ range k) : |τ (Q j)| ≤ a * size h (Q j) + w j * (2 * (145 * C ^ 2 * (145 * C ^ 2)) * (loss h s.g s.x J + δ / K * size h J)) + b := by
    rw [mem_range] at l
    have : 0 ≤ w j := w0 j
    grw [each j l (pQ l) (i.between l).mono (i.step j l).2.1, (i.cokernel F l).3 _ (by positivity)
      ((div_le_self δ0 (mod_cast pos)).trans (m.2.trans (inv_le_one_of_one_le₀ (by linarith)))) root]
  have := size_nonneg h J; have := loss_nonneg h s.g s.x J
  grw [add t (pJ.mono first) (pT.mono first), abs_add_le, bound (pT.mono first), lT, sum, abs_sum_le_sum_abs, sum_le_sum term, sum_add_distrib, sum_add_distrib,
    ← mul_sum, ← sum_mul, few, i.sum_size F le_rfl, pJ.2, (le_div_iff₀' (by positivity)).2 even, sum_const, card_range, nsmul_eq_mul, lastPiecesConstCost]
  have big : 1 ≤ cost r 1 * C ^ 3 := one_le_mul_of_one_le_of_one_le κ (one_le_pow₀ C1)
  calc _ = 290 * C ^ 4 * a * size h E + c * (145 * C ^ 2) * (40 * (145 * C ^ 2) ^ 2 * (cost r 1 * C ^ 3) * (loss h (s ^ K).g (s ^ K).x E + δ * size h E) +
        2 * (145 * C ^ 2) ^ 2 * 1 * (0 + δ * size h E) + 1 * 1 ^ 2 * 1 * (loss h (s ^ K).g (s ^ K).x E + δ * size h E)) + k * b := by field_simp; ring
    _ ≤ 290 * C ^ 4 * a * size h E + c * (145 * C ^ 2) * (40 * (145 * C ^ 2) ^ 2 * (cost r 1 * C ^ 3) * (loss h (s ^ K).g (s ^ K).x E + δ * size h E) +
        2 * (145 * C ^ 2) ^ 2 * (cost r 1 * C ^ 3) * (loss h (s ^ K).g (s ^ K).x E + δ * size h E) +
        2 * (145 * C ^ 2) ^ 2 * (cost r 1 * C ^ 3) * (loss h (s ^ K).g (s ^ K).x E + δ * size h E)) + k * b := by gcongr; simp
    _ = _ := by ring

end FormsAsCovers.Summit.Transport
