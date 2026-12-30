import Gln.GaussianModel.FiniteCovers.Square.Basic

noncomputable section
namespace FiniteCoverTheory.Square
open GaussianFoundations GaussianFoundations.Graphs GaussianFoundations.Sheaf GaussianFoundations.Places Lin.Sub Filter Topology MeasureTheory Set

variable {L : Lin} [World L] [Sheaves L] [Places L] {ι : Type} {J J' : L.Place → ℝ} {E : ι → L.Place → ℝ} {X Y : L.Sub Unit} {S : Set Site}

theorem lenMod_add (i : Integrable J) (i' : Integrable J') (h : Coprime J J') (F : L.Sheaf Unit) : lenMod (J + J') F = lenMod J F + lenMod J' F := by
  rw [lenMod, lenMod, lenMod, ← integral_add (integrable_lenTo F i) (integrable_lenTo F i')]
  exact integral_congr_ae (h.mono fun v h => by rcases h with h | h <;> simp [h])

theorem lenMod_sum (i : ∀ k, Integrable (E k)) (h : Pairwise fun k l => Coprime (E k) (E l)) (s : Finset ι) (F : L.Sheaf Unit) :
    lenMod (∑ k ∈ s, E k) F = ∑ k ∈ s, lenMod (E k) F := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons k s m e => rw [Finset.sum_cons, Finset.sum_cons, ← e,
      lenMod_add (i k) (integrable_finsetSum' _ fun k _ => i k) (.sum fun l n => h (ne_of_mem_of_not_mem n m).symm)]

theorem ht_sat_add_le [Fintype ι] (i : ∀ k, Integrable (E k)) (p : ∀ k, 0 ≤ᵐ[volume] E k) (h : Pairwise fun k l => Coprime (E k) (E l))
    (G : L.Sheaf Unit) (H : ι → L.Sheaf Unit) :
    ht (sat G) + ∑ k, lenMod (E k) (sheaf (sat G) ⊔ H k) ≤ height G + ∑ k, lenMod (E k) (G ⊔ H k) := by
  have a := ht_add_le_height (integrable_finsetSum' Finset.univ fun k _ => i k) G
  have b := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => lenMod_sup_sub_le (i k) (le_sheaf_sat G) (H k)
  simp only [lenMod_sum i h, Finset.sum_apply, integral_finsetSum _ fun k _ => i k, Finset.mul_sum] at a
  simp only [Finset.sum_sub_distrib, lenMod_sheaf (p _) (isBundle_sat G)] at b
  linarith

theorem tendsto_height_cut {I : ℕ → L.Sheaf Unit} (t : TendsTo I J) (l : ∀ n, Lies Sᶜ (I n)) (x : Bdl X) (y : Bdl Y) (o : On S X) (o' : On S Y) :
    Tendsto (fun n => height (sheaf X ⊓ (sheaf Y ⊔ I n))) atTop (𝓝 (ht X + excMod J X Y)) := by
  have k {F : L.Sheaf Unit} (f : Lies S F) : Tendsto (fun n => height (F ⊓ I n) - height F) atTop (𝓝 (lenMod J F)) := by
    simpa using (Vanishing.tendsto_height_inf (F := F) t fun n => ⟨_, l n, by rwa [compl_compl]⟩).sub_const (height F)
  rw [excMod_eq t.integrable t.nonneg x y, ← lenMod_sheaf t.nonneg y]
  refine (((k (Class.sup _ (lies_sheaf o) (lies_sheaf o'))).sub (k (lies_sheaf o'))).const_add (ht X)).congr fun n => ?_
  have := height_sup_add_inf (sheaf X) (sheaf Y ⊔ I n)
  rw [← sup_assoc, height_sheaf x] at this
  linarith [height_sup_add_inf (sheaf Y) (I n), height_sup_add_inf (sheaf X ⊔ sheaf Y) (I n)]

def loss (x : ℝ) (F G : L.Sheaf Unit) : ℝ := H0 ⊥ F x + height (F ⊓ G) - x * rk (sat (F ⊓ G))

theorem loss_inf_le (x : ℝ) (F G H : L.Sheaf Unit) : loss x F (G ⊓ H) ≤ loss x F G + loss x F H := by
  have a := le_H0 bot_le (sup_le inf_le_left inf_le_left : F ⊓ G ⊔ F ⊓ H ≤ F) x
  have b := height_sup_add_inf (F ⊓ G) (F ⊓ H)
  have c := rk_sup_add_inf (sat (F ⊓ G)) (sat (F ⊓ H))
  rw [← Hom.map_sup, ← Hom.map_inf] at c
  rw [← inf_inf_distrib_left] at b c
  simp only [height_bot, Lax.map_bot, rk_bot] at a
  unfold loss; linarith [congrArg (x * ·) c]

theorem loss_finsetInf_le (x : ℝ) (F : L.Sheaf Unit) (s : Finset ι) (G : ι → L.Sheaf Unit) :
    loss x F (s.inf G) ≤ H1 ⊥ F x + ∑ k ∈ s, loss x F (G k) := by
  induction s using Finset.cons_induction with
  | empty => simp [loss, H0_bot]; linarith
  | cons k s m e => rw [Finset.inf_cons, Finset.sum_cons]; linarith [loss_inf_le x F (G k) (s.inf G)]

theorem eventually_le_H0 [Fintype ι] {I : ι → ℕ → L.Sheaf Unit} {N : ι → L.Sub Unit} (t : ∀ k, TendsTo (I k) (E k)) (l : ∀ k n, Lies Sᶜ (I k n))
    (b : Bdl X) (b' : ∀ k, Bdl (N k)) (o : On S X) (o' : ∀ k, On S (N k)) {x a : ℝ} (lt : a < -ht X - (∑ k, excMod (E k) X (N k)) + x * rk X) :
    ∀ᶠ n in atTop, a < H0 ⊥ (sheaf X ⊓ Finset.univ.inf fun k => sheaf (N k) ⊔ I k n) x := by
  obtain ⟨W, le, small⟩ := ((eventually_ge_atTop x).and
    (((tendsto_H1 (bot_le : ⊥ ≤ sheaf X)).const_mul (Fintype.card ι + 1 : ℝ)).eventually_lt_const ((mul_zero _).trans_lt (sub_pos.2 lt)))).exists
  have e := H0_bot (sheaf X) W
  rw [sat_sheaf b, height_sheaf b] at e
  have lim k : Tendsto (fun n => loss W (sheaf X) (sheaf (N k) ⊔ I k n)) atTop (𝓝 (H1 ⊥ (sheaf X) W + excMod (E k) X (N k))) := by
    have top : Tendsto (fun n => sat (I k n)) atTop (𝓝 ⊤) := tendsto_iff_dist_tendsto_zero.2 (by simpa [dist_of_le] using (t k).rk.const_sub 1)
    convert ((tendsto_height_cut (t k) (l k) b (b' k) o (o' k)).const_add (H0 ⊥ (sheaf X) W)).sub
      (((by fun_prop : Continuous fun Y => W * rk (X ⊓ (N k ⊔ Y))).tendsto ⊤).comp top) using 2
    · simp [loss, sat_sheaf b, sat_sheaf (b' k)]
    · simp [e]; ring
  filter_upwards [(tendsto_finsetSum Finset.univ fun k _ => lim k).eventually_lt_const
    (show _ < -ht X + x * rk X - a - H1 ⊥ (sheaf X) W by simp [Finset.sum_add_distrib]; linarith)] with n h
  have m := loss_finsetInf_le W (sheaf X) .univ fun k => sheaf (N k) ⊔ I k n
  rw [loss] at m
  set G := sheaf X ⊓ Finset.univ.inf fun k => sheaf (N k) ⊔ I k n
  have r : rk (sat G) ≤ rk X := rk_mono ((le_sheaf_iff b).1 inf_le_left)
  nlinarith [H0_bot G x, H1_nonneg (bot_le : ⊥ ≤ G) x, H1_nonneg (bot_le : ⊥ ≤ sheaf X) W]

end FiniteCoverTheory.Square
