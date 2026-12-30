import Gln.GaussianModel.FiniteCovers.Square.Lattice
import Gln.GaussianModel.FiniteCovers.Square.GenericPoints
import Gln.GaussianModel.Foundations.CurveSquare.Smoothing.ImposingZeros

noncomputable section
namespace FiniteCoverTheory.Cost.Exchange
open GaussianFoundations GaussianFoundations.Rules GaussianFoundations.Graphs GaussianFoundations.Sheaf Filter Topology MeasureTheory Set

theorem select {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] [CompleteSpace α] (S : Finset ℕ → Super α) {a : α} {p : ℕ → α → ℝ}
    {x v c : ℝ} {k : ℕ} (mem : ∀ s t X, (S s).P X → (S t).P X) (ins : ∀ s, ∀ i ∉ s, ∀ X, (S (insert i s)).d X = (S s).d X - p i X)
    (lip : ∀ i X Y, p i X ≤ p i Y + exc X Y) (lim : ∀ X, (S ∅).P X → Tendsto (p · X) atTop (𝓝 (exc X a)))
    (le : ∀ s : Finset ℕ, s.card ≤ k → v ≤ (S s).H x) (lt : (S ∅).H (x + 1) - k * c < v) : ∃ s : Finset ℕ, s.card ≤ k ∧ exc ((S s).best x) a ≤ c := by
  by_contra! far
  have key j (l : j ≤ k) : ∃ s : Finset ℕ, s.card = j ∧ (S s).H (x + 1) ≤ (S ∅).H (x + 1) - j * c := by
    induction j with
    | zero => exact ⟨∅, rfl, by simp⟩
    | succ j ih =>
      obtain ⟨s, e, h⟩ := ih (by omega)
      have y := (S s).best_mem x
      have best := (S s).H_eq x
      obtain ⟨i, big, new⟩ := (((lim _ (mem _ _ _ y)).eventually (lt_mem_nhds (far s (by omega)))).and
        (Nat.cofinite_eq_atTop ▸ s.eventually_cofinite_notMem)).exists
      generalize (S s).best x = Y at y best big
      refine ⟨insert i s, by simp [new, e], (S _).H_le fun X m => ?_⟩
      have m := mem _ s _ m
      rw [ins s i new]; push_cast
      have := lip i Y X
      rw [exc] at this
      linarith [(S s).super y m, (S s).le_H ((S s).inf y m) x, (S s).le_H ((S s).sup y m) (x + 1), congr(x * $(rk_sup_add_inf Y X))]
  obtain ⟨s, e, h⟩ := key k le_rfl
  linarith [le s e.le, (S s).H_mono (by linarith : x ≤ x + 1)]

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} (P : Plane L Z) {M A B X : L.Sub Unit} {γ : Z → ℝ} {w k : ℕ} {x v c : ℝ}

theorem tendsto_excMod {J : ℕ → L.Place → ℝ} (r : ∀ i, P.c.Regular (J i)) (one : ∀ i, ∫ v, J i v = 1) (d : Pairwise fun i j => Coprime (J i) (J j))
    (x : Bdl X) (a : Bdl A) : Tendsto (fun i => excMod (J i) X A) atTop (𝓝 (exc X A)) := by
  have i j := Constants.Regular.integrable (r j)
  have p j := Constants.Regular.nonneg (r j)
  have le j Y : excMod (J j) Y A ≤ exc Y A := by simpa [one] using excMod_le_exc_mul_integral (i j) (p j) Y A
  have s : Summable fun j => exc X A - excMod (J j) X A := summable_of_sum_le (fun j => sub_nonneg.2 (le j X)) fun s => by
    refine le_trans (Finset.sum_le_sum fun j _ => ?_) (sum_integral_mul_excess_le_height d i p s (sheaf X) a)
    have := excMod_nonneg (J j) A A
    rw [excMod_eq (i j) (p j) a a, sup_idem, one] at this
    rw [excMod_eq (i j) (p j) x a, lenOver, one, sat_sheaf x]; linarith
  simpa using s.tendsto_atTop_zero.const_sub (exc X A)

theorem exists_divisors (w) (g : IsProfile γ) (m : P.Const M) (a : P.Const A) : ∃ J : ℕ → L.Place → ℝ,
    (∀ i, P.c.Regular (J i) ∧ ∫ v, J i v = mass γ ∧ exc M (A ⊔ P.van w (J i)) = exc M (A ⊔ P.K w γ)) ∧ Pairwise fun i j => Coprime (J i) (J j) := by
  have : Std.Symm (Coprime (L := L)) := ⟨fun _ _ => .symm⟩
  refine exists_seq_of_forall_finset_exists' (fun J => P.c.Regular J ∧ ∫ v, J v = mass γ ∧ exc M (A ⊔ P.van w J) = exc M (A ⊔ P.K w γ)) Coprime fun s h => ?_
  obtain ⟨y, gen, d, d', c⟩ := (P.eventually_generic.and <| (P.c.eventually_dom (P.rat_of_const m)).and <|
    (P.c.eventually_dom (P.rat_of_const a)).and <| s.eventually_all.2 fun J k => P.eventually_coprime (h J k).1).exists
  refine ⟨y.graph γ, ⟨gen.regular g, gen.integral g, ?_⟩, fun J k => (c J k γ).symm⟩
  have := y.emb.exc_apply_apply d (Class.sup _ d' (gen.dom_K w g))
  rwa [PHom.map_sup _ d' (gen.dom_K w g), y.map_const m, y.map_const a, gen.apply_K w g] at this

theorem exists_bundle (n : 0 < w) (g : IsProfile γ) (one : mass γ = 1) (m : P.Const M) (a : P.Rat A) (oa : On P.sitesᶜ A) (b : P.Const B)
    (ob : On P.sitesᶜ B) (l : M ≤ B ⊓ P.T w x) (hx : x ∈ Icc (0 : ℝ) w) (hv : v ≤ w * rk M - k * (w * exc M (P.Γ w A ⊔ P.K w γ)))
    (lt : (x + 1) * rk B - k * c < v) : ∃ X, Bdl X ∧ X ≤ B ∧ v ≤ x * rk X - ht X ∧ exc X A ≤ c := by
  wlog bd : Bdl A generalizing A
  · obtain ⟨X, p, q, r, s⟩ := this (A := peak A (P.F w).width) (P.c.reg_le_alg (Square.reg_peak (P.off w a oa).reg _)) (on_peak oa _)
      (by rwa [Plane.Γ, (P.F w).Γ_peak A (P.off w a oa)]) (subbundle_peak ..)
    exact ⟨X, p, q, r, (excess_mono₃ le_rfl (peak_le ..)).trans s⟩
  obtain ⟨J, h, d⟩ := exists_divisors P w g m (P.const_Γ w A)
  choose r deg e using h
  rw [one] at deg
  have i j := Constants.Regular.integrable (r j)
  have p j := Constants.Regular.nonneg (r j)
  let Λ (s : Finset ℕ) : P.Lat s := ⟨(J ·), fun _ => A, (r ·), fun _ _ h => d (Subtype.coe_ne_coe.2 h), fun _ => a, fun _ => bd, fun _ => oa⟩
  have eq s X : (Λ s).deg X = -ht X - ∑ i ∈ s, excMod (J i) X A := by rw [← Finset.sum_coe_sort]; rfl
  have nn (s : Finset ℕ) X : 0 ≤ ∑ i ∈ s, excMod (J i) X A := Finset.sum_nonneg fun _ _ => excMod_nonneg ..
  let S (s : Finset ℕ) := (inside B).subContinuous (fun X => ∑ i ∈ s, excMod (J i) X A)
    (continuous_finsetSum _ fun j _ => continuous_excMod (i j) (p j) continuous_id continuous_const) (nn s) fun x y => by
      have := (Λ s).deg_supermodular x.1 y.1; simp only [eq] at this; exact this
  have le (s : Finset ℕ) (card : s.card ≤ k) : v ≤ (S s).H x := by
    have h := (Λ s).rk_sections_le n hx.2 P.c.C.regularLaws.zero (fun _ => .zero _) (P.rat_of_const b) ob
    simp only [P.van_zero, inf_top_eq, Pi.zero_apply, integral_zero, sub_zero, P.Γ_const w b ob] at h
    have h' : (Λ s).h0 B x ≤ (S s).H x := (Λ s).h0_le fun X p q => by rw [eq]; exact (S s).le_H ⟨p, q⟩ x
    have ex (t : Finset ℕ) : exc M (t.inf fun i => P.Γ w A ⊔ P.van w (J i)) ≤ t.card * exc M (P.Γ w A ⊔ P.K w γ) := by
      induction t using Finset.cons_induction with
      | empty => simp [exc]
      | cons j t _ ih => rw [Finset.inf_cons, Finset.card_cons]; refine (excess_inf_le₂ ..).trans ?_; rw [e]; push_cast; linarith
    have ex := (ex s).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 card) (exc_nonneg ..))
    rw [excess_eq_rank_sub_rank_inf₂] at ex
    have sub : M ⊓ s.inf (fun i => P.Γ w A ⊔ P.van w (J i)) ≤ (Λ s).sections w ⊓ B ⊓ P.T w x := fun z h =>
      ⟨⟨Lin.Sub.mem_inter.2 fun j => by rw [sup_comm]; exact Lin.Sub.mem_finsetInf.1 h.2 j j.2, (l h.1).1⟩, (l h.1).2⟩
    have w0 := w.cast_nonneg (α := ℝ)
    linarith [mul_le_mul_of_nonneg_left (rk_mono sub) w0, mul_le_mul_of_nonneg_left ex w0]
  obtain ⟨s, card, h⟩ := select S (a := A) (c := c) (p := fun i X => excMod (J i) X A) (fun _ _ _ => id)
    (fun s j h X => by simp only [S, Super.subContinuous, Finset.sum_insert h]; ring) (fun j X Y => by simpa [deg] using excMod_le (i j) (p j) X A Y A)
    (fun X h => tendsto_excMod P r deg d h.1 bd) le (lt.trans_le' <| sub_le_sub_right ((S ∅).H_le fun X h => by
      change -ht X - _ + _ ≤ _
      linarith [nn ∅ X, ht_nonneg h.1, mul_le_mul_of_nonneg_left (rk_mono h.2) (by linarith [hx.1] : 0 ≤ x + 1)]) _)
  have y := (S s).best_mem x
  refine ⟨_, y.1, y.2, (le s card).trans ?_, h⟩
  rw [(S s).H_eq]; change -ht _ - _ + _ ≤ _; linarith [nn s ((S s).best x)]

end FiniteCoverTheory.Cost.Exchange
