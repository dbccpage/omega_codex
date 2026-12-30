import Gln.GaussianModel.FiniteCovers.Probes.PrimeMultiples
import Gln.GaussianModel.FiniteCovers.Probes.ChainRanks
import Gln.GaussianModel.FiniteCovers.Probes.CostsPrice

noncomputable section
namespace FiniteCoverTheory
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Rules GaussianFoundations.Motives MeasureTheory Set Filter Real Probes
open Integers (placesOver PrimePlace)

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} (P : Plane L Z)

variable {P} in
theorem Marking.Good.piece_V_le {M : Marking P} {y} {w : ℕ} {W : ℕ → L.Sub Unit} (g : M.Good y) (m : mass M.ψ < w) (mono : Monotone W)
    (c : ∀ i, P.ConstW (W i)) (d : ∀ i, y.Dom (W i)) (t i) : piece W (M.V w t) i ≤ piece W (M.avg y t) i := by
  rw [piece_eq mono, piece_eq mono, ← y.emb.exc_apply_apply (Class.inf _ (g.dom_V m t) (d _)) (d i), y.emb.map_inf (g.dom_V m t) (d _), y.map_const (c _).1, y.map_const (c _).1]
  refine le_trans (excess_mono₃ ?_ le_rfl) (P.excess_sections_le₅ (M.width_pos m) (Class.inf _ (g.rat t) (P.rat_of_const (c _).1)) (Class.inf _ (g.inW t) (c _).2) (c i).1 (c i).2)
  exact (inf_le_inf (g.V_le m t) (P.Γ_const w (c _).1 (c _).2).ge).trans (Factor.Γ_inf ..).ge

namespace Plane

theorem le_ht_inside : ∃ C ≥ (1 : ℝ), ∀ ⦃w : ℕ⦄ ⦃β : Z → ℝ⦄ ⦃ξ η : ℝ⦄, 0 < w → P.IsTestProfile β ξ η → ∀ ⦃B Y⦄, P.ConstW B → Bdl Y → P.K w β ⊓ B ≤ Y → Y ≤ B →
    comass β * (1 - C * η) * (sh (P.K w β) B - sh (P.K w β) Y) ≤ ht Y := by
  obtain ⟨p, g⟩ := Probes.Zeros.exists_good P
  have lp := Probes.Zeros.log_pos p
  refine ⟨3 + log p, by linarith, fun w β ξ η n b B Y c y l k => ?_⟩
  have w1 := (Nat.one_le_cast (α := ℝ)).2 n
  have m := b.mass_lt n
  have μ := b.pos
  have e := b.η_pos
  have x := P.neutral_of_const (Class.inf _ (P.const_mult w p (w - mass β)) c.1)
  have top : P.mult w p (w - mass β) ⊔ P.K w β = ⊤ := by
    refine eq_of_le_of_rk_le le_top ?_
    have i := P.rk_van_K n (P.regular_prime p (w - mass β)) b.profile.profile le_rfl
    rw [P.T_width n, inf_top_eq, integral_prime, max_eq_left (sub_nonneg.2 m.le), ← mult, max_eq_right (by linarith)] at i
    have := congr(w * $(rk_sup_add_inf (P.mult w p (w - mass β)) (P.K w β)))
    rw [(b.fibred n).rk_top]
    exact le_of_mul_le_mul_left (by linarith [P.rk_mult n p (s := w - mass β) ⟨by linarith, by linarith⟩, P.mul_rk_K n b.profile.profile m.le]) (Nat.cast_pos.2 n)
  have top : P.mult w p (w - mass β) ⊓ B ⊔ Y = B := by
    refine eq_of_le_of_rk_le (sup_le inf_le_right k) (le_trans (le_of_eq ?_) (rk_mono (sup_le_sup_left l _)))
    have r {X : L.Sub Unit} (o : On P.sites X) : rk (X ⊓ B) = rk X * rk B := (On.indep o c.2 disjoint_compl_right).rk_inf
    have a := rk_sup_add_inf (P.mult w p (w - mass β)) (P.K w β)
    have a' := rk_sup_add_inf (P.mult w p (w - mass β) ⊓ B) (P.K w β ⊓ B)
    rw [top, (b.fibred n).rk_top] at a
    rw [← inf_inf_distrib_right, r (P.on_mult ..), r (P.on_K ..), r (Class.inf _ (P.on_mult ..) (P.on_K ..))] at a'
    linear_combination rk B * a - a'
  have key : (w - mass β - η * log p) * exp ξ * (rk B - rk Y) ≤ ht Y := by
    obtain d | d := le_or_gt (w - mass β - η * log p) 0
    · exact (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg d (exp_pos ξ).le) (sub_nonneg.2 (rk_mono k))).trans (ht_nonneg y)
    have c' := c
    have c := ((cost_lengthBound_sup x.1 y).le (K := ht Y) (by linarith [x.2, ht_nonneg (Bdl.inf x.1 y), ht_nonneg (Bdl.sup x.1 y)])).integral_le P.D p (mul_pos d (exp_pos ξ))
    rw [← le_div_iff₀' (by positivity)]
    refine le_trans (le_of_eq ?_) ((integral_congr_ae (g := fun _ => rk B - rk Y) ?_).ge.trans c)
    · simp
    filter_upwards [P.ae_at g, ae_liesOver P.D p] with v t o
    rw [top, sup_eq_right.2 (((redAt ..).inf_le ..).trans ((inf_le_inf_right _ (b.redAt_mult_le t o.regular n d)).trans
      ((redAt_inf_indep (On.indep (P.on_K w β) c'.2 disjoint_compl_right)).ge.trans ((redAt ..).mono l)))), Spec.rk_eq]
  have c : rk B - rk Y = mass β / w * (sh (P.K w β) B - sh (P.K w β) Y) := by
    rw [← (b.fibred n).jetCorank_eq_mass_div₂, mul_sub, corank_mul_share, corank_mul_share, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂,
      show Y ⊓ P.K w β = B ⊓ P.K w β from (inf_le_inf_right _ k).antisymm (le_inf ((inf_comm ..).trans_le l) inf_le_right)]; ring
  rw [c, ← mul_assoc] at key
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (sub_nonneg.2 (sh_mono k))) key
  have : 1 - (1 + log p) * η ≤ (w - mass β - η * log p) / w := by rw [le_div_iff₀ (by linarith)]; nlinarith [b.mass_le, mul_pos lp e]
  linear_combination (exp ξ * mass β) * this + b.comass_le + ((3 + log p) * η) * b.le_comass

theorem le_sh_between : ∃ C ≥ (1 : ℝ), ∀ ⦃w : ℕ⦄ ⦃β : Z → ℝ⦄ ⦃ξ η : ℝ⦄, 0 < w → P.IsTestProfile β ξ η → ∀ ⦃A B X⦄, P.ConstW A → P.ConstW B → Bdl X → A ≤ X → X ≤ B →
    rk X - sh (P.K w β) X ≤ ht X / comass β + C * η * (rk B - rk A) := by
  obtain ⟨C, c1, H⟩ := P.le_ht_inside
  refine ⟨C + 1, by linarith, fun w β ξ η n b A B X a c x l k => ?_⟩
  have f := b.fibred n
  have ν := b.comass_pos
  have bK := P.isBundle_K w b.fin.1
  have hK : ht (P.K w β) ≤ comass β * (rk (P.K w β) + η) := by
    refine le_of_mul_le_mul_left ?_ f.pos
    rw [P.ht_K n b.fin.1 (b.mass_lt n), ← P.mul_rk_K n b.profile.profile (b.mass_lt n).le]
    linarith [b.fin.2, mul_le_mul_of_nonneg_right ((Nat.one_le_cast (α := ℝ)).2 n) (mul_pos b.η_pos ν).le]
  have ind {A} (a : P.ConstW A) : ht (A ⊓ P.K w β) = rk A * ht (P.K w β) := by
    have u := P.neutral_of_const a.1
    rw [(On.indep a.2 (P.on_K w β) disjoint_compl_left).ht_inf u.1 bK, u.2]; ring
  have u := P.neutral_of_const a.1
  have slopes := (adds_inf (R' := A) (R := ⊤) (Q' := ⊥) (Q := P.K w β) ⟨u.1, Class.top _, le_top⟩ ⟨Class.bot _, bK, bot_le⟩
    (On.indep (Class.prod _ a.2 (Class.top _)) (Class.prod _ (Class.bot _) (P.on_K w β)) disjoint_compl_left)).le (a := 0) (b := -comass β)
    (slopesLe_zero.2 fun Y y _ _ => by linarith [u.2, ht_nonneg y]) (slopesLe_zero.2 fun Y y _ l => by simpa using P.comass_mul_le b.profile y l)
  rw [inf_bot_eq, sup_bot_eq, top_inf_eq] at slopes
  have s := slopesLe_zero.1 slopes (X ⊓ P.K w β) (Bdl.inf x bK) (inf_le_inf_right _ l) inf_le_right
  have bB := Bdl.inf (P.neutral_of_const c.1).1 bK
  have h := H n b c (Bdl.sup x bB) ((inf_comm ..).trans_le le_sup_right) (sup_le k inf_le_left)
  have sub := ht_sup_add_inf x bB
  rw [← sh_sup_self _ (X ⊔ _), sup_assoc, sup_eq_right.2 (inf_le_right (a := B)), sh_sup_self, f.sh_eq b.pos c.2] at h
  rw [← inf_assoc, inf_eq_left.2 k, ind c] at sub
  rw [ind a, f.rk_inf β a.2] at s
  have e := corank_mul_share (P.K w β) X
  rw [excess_eq_rank_sub_rank_inf₂, cork, f.rk_top] at e
  have z := mul_nonneg (sub_nonneg.2 (rk_le_one (P.K w β))) (sub_nonneg.2 ((sh_mono k).trans_eq (f.sh_eq b.pos c.2)))
  have z' := mul_le_mul_of_nonneg_left ((f.sh_eq b.pos a.2).ge.trans (sh_mono l)) (show 0 ≤ C * η * comass β by have := b.η_pos; positivity)
  rw [← sub_le_iff_le_add, le_div_iff₀ ν]
  linear_combination z' + h + sub + s + mul_le_mul_of_nonneg_left hK (sub_nonneg.2 (rk_mono (l.trans k))) - comass β * e + comass β * z

theorem surplus_jet : ∃ C ≥ (1 : ℝ), ∀ ⦃w : ℕ⦄ ⦃β : Z → ℝ⦄ ⦃ξ η : ℝ⦄, 0 < w → P.IsTestProfile β ξ η → ∀ ⦃W : ℕ → L.Sub Unit⦄ ⦃n : ℕ⦄, Monotone W → W 0 = ⊥ →
    W n = ⊤ → (∀ i, P.ConstW (W i)) → ∀ ⦃X⦄, Bdl X → ht X ≤ η * comass β →
      surplus n (piece W X) (piece (fun i => jet (P.K w β) (W i)) (jet _ X)) ≤ (C + 1) * η := by
  obtain ⟨C, c1, H⟩ := P.le_sh_between
  refine ⟨C, c1, fun w β ξ η pw b W n mono bot top c X x l => ?_⟩
  have ν := b.comass_pos
  have e := b.η_pos
  have u (i) := P.neutral_of_const (c i).1
  have bX (i) := Bdl.inf x (u i).1
  have sub (i) : ht (X ⊓ W (i + 1) ⊔ W i) ≤ ht (X ⊓ W (i + 1)) - ht (X ⊓ W i) := by
    have := ht_sup_add_inf (bX (i + 1)) (u i).1
    rw [inf_assoc, inf_eq_right.2 (mono i.le_succ), (u i).2] at this; linarith
  refine (surplus_le (e := fun i => (ht (X ⊓ W (i + 1)) - ht (X ⊓ W i)) / comass β + C * η * (rk (W (i + 1)) - rk (W i))) (fun i => ?_) fun i => ?_).trans ?_
  · have := (ht_nonneg (Bdl.sup (bX _) (u i).1)).trans (sub i)
    have := sub_nonneg.2 (rk_mono (mono i.le_succ))
    positivity
  · grw [← sub i, ← H pw b (c i) (c (i + 1)) (Bdl.sup (bX _) (u i).1) le_sup_right (sup_le inf_le_right (mono i.le_succ)), piece_eq mono,
      piece_eq (W := fun i => jet (P.K w β) (W i)) ((jet _).mono'.comp mono), ← (jet _).inf_le, exc, exc, ← jet_sup, rk_jet, rk_jet, (b.fibred pw).sh_eq b.pos (c i).2]
    linarith
  rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum, Finset.sum_range_sub fun i => ht (X ⊓ W i), Finset.sum_range_sub fun i => rk (W i), bot, top]
  have := (div_le_iff₀ ν).2 l
  simp; linarith

theorem leading : ∃ C : ℕ, ∀ ⦃M : Marking P⦄ ⦃w : ℕ⦄ ⦃β : Z → ℝ⦄ ⦃ξ η Q R : ℝ⦄, M.Probed w β ξ η Q R → R * Q ^ C ≤ exp ξ →
    ∀ ⦃W : ℕ → L.Sub Unit⦄ ⦃n : ℕ⦄, Monotone W → W 0 = ⊥ → W n = ⊤ → (∀ i, P.ConstW (W i)) → ∀ᶠ y in P.c.generic,
      ∑ i ∈ Finset.range n, |((M.on w β).meanOn (jet _ (W (i + 1))) - (M.on w β).meanOn (jet _ (W i))) -
        ((M.avg y).meanOn (W (i + 1)) - (M.avg y).meanOn (W i))| ≤ C * (w * η + (1 + mass M.ψ) ^ 2 / w) := by
  obtain ⟨C, c1, H⟩ := P.surplus_jet
  obtain ⟨N, big⟩ := exists_nat_ge (2 * C + 8)
  refine ⟨N, fun M w β ξ η Q R h far W n mono bot top c => ?_⟩
  filter_upwards [M.eventually_good, eventually_countable_forall.2 fun i => P.c.eventually_dom (P.rat_of_const (c i).1)] with y g d
  obtain ⟨f, b, ⟨w2, wQ⟩, lm, R1, cost⟩ := h
  have m := f.mass_lt
  have pw := M.width_pos m
  have μ := mass_nonneg M.profile.profile
  have e := b.η_pos
  have pm := b.pos
  have Q1 : 1 ≤ Q := by linarith
  have ηQ : 1 ≤ Q * η := (inv_le_iff_one_le_mul₀' (by positivity)).1 (lm.trans b.mass_le)
  have mQ : 1 ≤ Q * mass β := (inv_le_iff_one_le_mul₀' (by positivity)).1 lm
  let W' (i) := jet (P.K w β) (W i)
  have mono' : Monotone W' := (jet _).mono'.comp mono
  have bot' : W' 0 = ⊥ := by simp [W', bot]
  have top' : W' n = ⊤ := by simp [W', top]
  have r (i) : rk (W' i) = rk (W i) := (rk_jet ..).trans (f.fibred.sh_eq pm (c i).2)
  have step (t) (l : t ∈ Ioc (-mass M.ψ) 0) : surplus n (piece W (M.avg y t)) (piece W' (M.on w β t)) ≤
      rk (M.avg y t) - rk (M.avg y (t + η)) + ((C + 3) * η + (1 + mass M.ψ) / w) := by
    obtain ⟨k, k1, k2⟩ : ∃ k : ℕ, k * η ≤ w + t ∧ w + t < (k + 1) * η := ⟨⌊(w + t) / η⌋₊,
      (le_div_iff₀ e).1 (Nat.floor_le (div_nonneg (by linarith [l.1]) e.le)), (div_lt_iff₀ e).1 (Nat.lt_floor_add_one _)⟩
    have kQ : k ≤ Q ^ 2 := calc
      _ ≤ k * (Q * η) := le_mul_of_one_le_right k.cast_nonneg ηQ
      _ ≤ _ := by nlinarith [l.2]
    obtain ⟨Ξ, le, ⟨X, x, hx, dx⟩, rank⟩ := M.exists_nearBoundedHeightSubbundle_le_V m cost e.le k k1
    have a1 : surplus n (piece W (M.avg y t)) (piece W Ξ) ≤ rk (M.avg y t) - rk Ξ :=
      (surplus_le (fun i => sub_nonneg.2 ((piece_mono mono le i).trans (g.piece_V_le m mono c d t i))) fun _ => le_rfl).trans_eq
        (by rw [Finset.sum_sub_distrib, sum_piece bot top, sum_piece bot top])
    have near : dist Ξ X ≤ η * cork (P.K w β) := calc
      _ ≤ Q ^ 2 * Q⁻¹ ^ 10 * Q ^ 5 := by grw [dx, kQ]; exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ Q1)
      _ = Q⁻¹ * (Q⁻¹ / Q) := by field_simp
      _ ≤ _ := by rw [f.fibred.jetCorank_eq_mass_div₂]; gcongr; exact lm.trans b.mass_le
    have a2 := (surplus_piece_le mono bot top Ξ X).trans ((excess_le_dist₂ ..).trans
      (near.trans (mul_le_of_le_one_right e.le (by rw [cork, f.fibred.rk_top]; simp))))
    have a3 := H pw b mono bot top c x (calc
      _ ≤ Q ^ 2 * R * ((Q * η) * (Q * mass β)) := by grw [hx, kQ]; exact le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le ηQ mQ)
      _ = η * (R * Q ^ 4 * mass β) := by ring
      _ ≤ _ := by grw [← b.le_comass, ← far]; gcongr; rify; linarith)
    have a4 : surplus n (piece W' (jet _ X)) (piece W' (M.on w β t)) ≤ η := by
      grw [surplus_piece_le mono' bot' top', Jets.excess_jets_eq_div_corank]
      exact div_le_of_le_mul₀ (jetCorank_nonneg _) e.le ((excess_sup_right_le ..).trans ((excess_mono₃ le_rfl le).trans ((excess_le_dist₂ ..).trans ((dist_comm ..).trans_le near))))
    have a5 : rk (M.avg y (t + η)) - rk Ξ ≤ (1 + mass M.ψ) / w := by
      rw [← g.law, law_Ici] at rank
      rw [le_div_iff₀ (by positivity)]
      have : w - k * η ≤ 1 + mass M.ψ := by linarith [l.1, b.η_le]
      linarith [mul_le_mul this (rk_le_one (M.avg y (t + η))) (rk_nonneg _) (by positivity)]
    linarith [surplus_triangle n (piece W (M.avg y t)) (piece W Ξ) (piece W' (M.on w β t)), surplus_triangle n (piece W Ξ) (piece W X) (piece W' (M.on w β t)),
      surplus_triangle n (piece W X) (piece W' (jet _ X)) (piece W' (M.on w β t))]
  refine (sum_abs_le (fun i => ((integrates_meanOn _ (W' (i + 1))).sub (integrates_meanOn _ (W' i))).sub ((integrates_meanOn ..).sub (integrates_meanOn ..)))
    (((integrates_rk_shift (M.avg y) η).add (integrates_Ioc (neg_nonpos.2 μ) ((C + 3) * η + (1 + mass M.ψ) / w))).mul 2) fun t => ?_).trans ?_
  · refine le_trans (b := ∑ i ∈ .range n, |piece W' (M.on w β t) i - piece W (M.avg y t) i|)
      (Finset.sum_le_sum fun i _ => le_of_eq (congrArg _ (by simp only [piece, r]; ring))) ?_
    have anti := rk_mono ((M.avg y).antitone (le_add_of_nonneg_right (a := t) e.le))
    obtain l | l := le_or_gt t (-mass M.ψ)
    · simpa [piece, M.V_eq_top l, g.avg_eq_top l, r, l.not_gt] using anti
    obtain p | p := lt_or_ge 0 t
    · simpa [piece, M.V_eq_bot p, (lawSupportedIn_Icc_iff.1 g.lawSupportedIn_avg_Icc_neg_mass).2 t p, p.not_ge, (lawSupportedIn_Icc_iff.1 g.lawSupportedIn_avg_Icc_neg_mass).2 (t + η) (add_pos p e)]
    rw [sum_abs_sub (by rw [sum_piece bot top, sum_piece bot' top', f.rk_on pm, ← g.law, law_Ici]), indicator_of_mem (show t ∈ Ioc _ _ from ⟨l, p⟩)]
    linarith [step t ⟨l, p⟩]
  have a : mass M.ψ * ((1 + mass M.ψ) / w) ≤ (1 + mass M.ψ) ^ 2 / w := by rw [sq, mul_div_assoc]; gcongr; linarith
  have z : 0 ≤ (C + 3) * ((1 + mass M.ψ) ^ 2 / w) := by positivity
  grw [← big, f.fibred.rk_top]
  linarith [mul_le_mul_of_nonneg_right m.le (show 0 ≤ (C + 3) * η by positivity), mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ w by linarith) e.le]

theorem leading_pair : ∃ C : ℕ, ∀ ⦃M : Marking P⦄ ⦃w : ℕ⦄ ⦃β : Z → ℝ⦄ ⦃ξ η Q R : ℝ⦄, M.Probed w β ξ η Q R → R * Q ^ C ≤ exp ξ →
    ∀ ⦃W : ℕ → L.Sub Unit⦄ ⦃n : ℕ⦄, Monotone W → W 0 = ⊥ → W n = ⊤ → (∀ i, P.ConstW (W i)) → ∀ᶠ y in P.c.generic,
      ∀ ⦃τ : Z → L.SubspaceFlag⦄ (x : ℕ → ℝ) (b ε : ℝ), CellIn P.IsSubspaceOfW τ → (∀ i, |x i| ≤ b) →
        (∀ᵐ z, β z ≠ 0 → ∑ i ∈ Finset.range n, dist ((τ z).map (induce (W i) (W (i + 1)))) (const (x i)) ≤ ε) →
        pair (M.on w β) (cellFlag (P.K w) β τ) ≤ ∑ i ∈ Finset.range n, x i * ((M.avg y).meanOn (W (i + 1)) - (M.avg y).meanOn (W i)) +
          C * b * (w * η + (1 + mass M.ψ) ^ 2 / w) + mass M.ψ * ε := by
  obtain ⟨C, H⟩ := P.leading
  refine ⟨C, fun M w β ξ η Q R h far W n mono bot top c => (H h far mono bot top c).mono fun y H τ x b ε t l near => ?_⟩
  have μ := mass_nonneg M.profile.profile
  refine (pair_le_graded (W := fun i => jet (P.K w β) (W i)) (n := n) ((jet _).mono'.comp mono) (by simp [bot]) (by simp [top])
    ((M.on_lawSupportedIn_Icc w β).mono (Icc_subset_Icc_right μ)) _ x).trans (add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ μ))
  · rw [mul_comm (C : ℝ), mul_assoc]
    refine le_trans ?_ (add_le_add_right (mul_le_mul_of_nonneg_left H ((abs_nonneg _).trans (l 0))) _)
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    grw [← sub_le_iff_le_add', ← mul_sub, ← l i, ← abs_mul]; exact le_abs_self _
  rw [sum_dist_induce h.free.fibred t mono fun i => (c i).2]
  exact meanOver_le h.free.profile h.probe.pos (t.stepwise.comp fun y => ∑ i ∈ .range n, dist (y.map (induce (W i) (W (i + 1)))) (const (x i))) near

end Plane
end FiniteCoverTheory
