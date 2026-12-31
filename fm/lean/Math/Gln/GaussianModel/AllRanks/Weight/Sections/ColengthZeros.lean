import Gln.GaussianModel.AllRanks.Weight.Sections.Degree
import Gln.GaussianModel.Foundations.Sheaves.MonoidAction

noncomputable section

namespace Grand.Sections

open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Sheaf

variable {Ω : Lin} [World Ω] [Sheaves Ω] {A B N X Y : Ω.Sub Unit} {I J : Ω.Sheaf Unit} {V : Ω.Div} {R S T : Set Site} {g : ℕ → Equiv.Perm Site} {m : ℝ}

theorem sheaf_sup_of_ht (a : Bdl A) (b : Bdl B) (h : ht A + ht B ≤ ht (A ⊔ B) + ht (A ⊓ B)) : sheaf (A ⊔ B) = sheaf A ⊔ sheaf B := by
  have e : sat (sheaf A ⊔ sheaf B) = A ⊔ B := by simp [sat_sheaf a, sat_sheaf b]
  rw [← e, sheaf_sat_eq_iff, e, height_sheaf_sup a b]; linarith

theorem height_sheaf_inf_ideal (p : 0 ≤ V) (b : Bdl X) : height (sheaf X ⊓ ideal V) = ht X + rk X * ddeg V := by simpa using height_inf_ideal p b

theorem height_sheaf_sup_ideal (p : 0 ≤ V) (b : Bdl X) : height (sheaf X ⊔ ideal V) = (1 - rk X) * ddeg V := by
  linarith [height_sup_add_inf (sheaf X) (ideal V), height_sheaf_inf_ideal p b, height_sheaf b, height_ideal p]

theorem height_mul_sup (a : Bdl A) (b : Bdl B) (oa : On S A) (ob : On T B) (i : Lies S I) (j : Lies T J) (d : Disjoint S T) (k : sheaf A ≤ I) (l : sheaf B ≤ J)
    (s : sat I = ⊤) (t : sat J = ⊤) : height (I * J ⊔ sheaf (A ⊔ B)) = (1 - rk B) * height I + (1 - rk A) * height J := by
  have n := On.indep oa ob d
  have ij := Lies.apart i j d
  have aj := Lies.apart (lies_sheaf oa) j d
  have ib := Lies.apart i (lies_sheaf ob) d
  have u := mul_le_inf I J
  have e : I * J ⊓ sheaf A = sheaf A * J := by
    have y := ij.mul_le_mul_left k
    rw [sheaf_mul aj] at y ⊢; clear * - u y; order
  have f : (I * J ⊔ sheaf A) ⊓ sheaf B = I * sheaf B := by
    have y := ij.mul_le_mul_right l
    rw [mul_sheaf ib] at y ⊢; clear * - u y k; order
  have x := height_sup_add_inf (I * J) (sheaf A)
  have y := height_sup_add_inf (I * J ⊔ sheaf A) (sheaf B)
  rw [e, height_mul ij, height_mul aj] at x
  rw [f, height_mul ib] at y
  simp [s, t, a, b, sat_sheaf] at x y
  rw [sheaf_sup_of_ht a b (by linarith [n.ht_sup a b, n.ht_inf a b]), ← sup_assoc]
  linarith

theorem exists_power (b : Bdl B) (t : B ≠ ⊤) (y : Neutral Y) (p : 0 ≤ V) (d : Spaced R g) (ob : On R B) (oy : On R Y) (o : Lies R J) (s : sat J = ⊤)
    (lb : sheaf B ≤ J) (ly : sheaf Y ≤ J) (lv : ideal V ≤ J) (n : ℕ) : ∃ I, Lies (upTo g R n) I ∧ sheaf (join g B n) ≤ I ∧ sat I = ⊤ ∧
      height I = (1 - rk B) ^ n * (n * (height J / (1 - rk B))) ∧ ∀ k i : ℕ, n ≤ k + i → ideal (i • V) * sheaf (words g Y n k) ≤ I := by
  induction n with
  | zero => exact ⟨⊤, Class.top _, by simp⟩
  | succ n ih =>
    obtain ⟨I, oi, li, si, hi, w⟩ := ih
    have oj := Lies.image o (g n)
    have ij := Lies.apart oi oj (d.upTo n)
    have le {k i H} (l : n ≤ k + i) (h : H ≤ J) : ideal (i • V) * sheaf (words g Y n k) * move (g n) H ≤ I * move (g n) J :=
      ((Lies.apart (Lies.mul (lies_ideal _) (lies_sheaf (on_words oy g n k))) oj (d.upTo n)).mul_le_mul_right (by simpa)).trans (ij.mul_le_mul_left (w k i l))
    have more {k i} (l : n + 1 ≤ k + i) : ideal (i • V) * sheaf (words g Y n k) ≤ I * move (g n) J := by
      obtain _ | i := i
      · simp [words_eq_bot (show n < k by omega)]
      · rw [succ_nsmul, ideal_add (nsmul_nonneg p i) p, mul_right_comm, ← move_ideal (g n) V]
        exact le (by omega) lv
    have c k : Neutral (words g Y n k) := Class.atLeast _ fun _ _ => by simpa
    have c' : Neutral (perm (g n) Y) := by simpa
    refine ⟨I * move (g n) J ⊔ sheaf (join g B (n + 1)), Class.sup _ (Lies.mul (Lies.mono oi (Set.iUnion₂_subset fun _ l => subset_upTo (by omega)))
      (Lies.mono oj (subset_upTo (by omega)))) (lies_sheaf (on_join ob ..)), le_sup_right, by simp [sat_mul ij, si, s], ?_, fun k i l => le_sup_of_le_left ?_⟩
    · rw [join_succ, height_mul_sup (A := join g B n) (Class.finsetSup _ fun _ _ => by simpa) (by simpa) (on_join ob g n) (On.image ob _) oi oj (d.upTo n) li
        (by simpa [← move_sheaf]) si (by simp [s]), hi, rk_join d ob, height_move, show rk (perm (g n) B) = rk B by simp]
      have := unit_pos t
      push_cast; field
    obtain _ | k := k
    · simpa using more l
    rw [words_succ d oy, sheaf_sup (c _) (Class.inf _ (c k) c'), Apart.mul_sup .ideal_left .ideal_left, sheaf_inf (c k).1 c'.1,
      ← mul_sheaf (apart_sheaf (On.indep (on_words oy g n k) (On.image oy _) (d.upTo n))), ← mul_assoc, ← move_sheaf]
    exact sup_le (more l) (le (by omega) ly)

variable [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {C : Maass.Curve Ω G P} {v : C.Var} (W : v.IsFunctionFieldOf)
include W

theorem hasZeros_height (b : Bdl B) (t : B ≠ ⊤) (y : Neutral Y) (p : 0 ≤ V) (e : B ⊔ Y = ⊤) :
    HasZeros v ⊤ B Y (height (sheaf B ⊔ sheaf Y ⊔ ideal V) / (1 - rk B)) (ddeg V) := by
  obtain ⟨R, r, ob, oy⟩ := Site.exists_large ((eventually_on B).and (eventually_on Y))
  obtain ⟨g, d⟩ := exists_spaced r
  refine .of_top (W.neutral_iff.1 y) (height_ideal p ▸ height_nonneg _) ob oy d fun n i => ?_
  obtain ⟨I, -, l, -, h, w⟩ := exists_power (J := sheaf B ⊔ sheaf Y ⊔ ideal V) b t y p d ob oy
    (Class.sup _ (Class.sup _ (lies_sheaf ob) (lies_sheaf oy)) (lies_ideal V)) (by simp [sat_ideal]) (le_sup_left.trans le_sup_left)
    (le_sup_right.trans le_sup_left) le_sup_right n
  have a : Bdl (join g B n) := Class.finsetSup _ fun _ _ => by simpa
  have x : Neutral (words g Y n (n - i)) := Class.atLeast _ fun _ _ => by simpa
  have s := join_sup_words d ob oy e (n.sub_le i)
  have u := height_anti (sup_le l (w (n - i) i (by omega))) (by simp [sat_mul, sat_ideal, sat_sheaf a, sat_sheaf x.1, s])
  have f := height_sup_add_inf (sheaf (join g B n)) (sheaf (words g Y n (n - i)) ⊓ ideal (i • V))
  have q := rk_sup_add_inf (join g B n) (words g Y n (n - i))
  have j := ht_join (W.bdl_iff.1 b) t d ob n
  rw [mul_sheaf .ideal_left, inf_comm, h] at u
  rw [← inf_assoc, ← sheaf_inf a x.1, height_sheaf_inf_ideal (nsmul_nonneg p i) x.1, height_sheaf_inf_ideal (nsmul_nonneg p i) (Class.inf _ a x.1),
    height_sheaf a, x.2, map_nsmul, nsmul_eq_mul] at f
  rw [s, rk_join d ob, show rk (⊤ : Ω.Sub Unit) = 1 by simp] at q
  simp only [← W.ht_eq] at j ⊢
  linear_combination u + f + j - i * ddeg V * q

theorem hasZeros_len (b : v.Subbundle₃ B) (n : v.const N) (l : B < N) (x : v.const X) (p : 0 ≤ V) (e : B ⊔ X = N)
    (h : (rk N - rk B) * m ≤ len (sheaf N) (sheaf B ⊔ sheaf X ⊔ ideal V)) (y : v.const Y) (s : Y ≤ N) :
    HasZeros v N B Y (m - ddeg V * (exc Y X / (rk N - rk B))) (ddeg V) := by
  obtain ⟨N', n', c⟩ := v.rich.exists_isCompl (v.field_le_overfield_const (v.const_le n))
  have z := Class.sup _ y x
  have sz : Y ⊔ X ≤ N := sup_le s (e ▸ le_sup_right)
  obtain ⟨-, t, u⟩ := sup_compl b n l.le n' c
  have r := (sup_compl (bundle_of_const z) n sz n' c).2.2
  have pos := sub_pos.2 (rk_strictMono l)
  have b' := Class.sup _ b (bundle_of_const n')
  have z' := Class.sup _ z n'
  have bd {Z : Ω.Sub Unit} (z : v.const Z) : Bdl Z := W.bdl_iff.2 (bundle_of_const z)
  have ne : B ⊔ N' ≠ ⊤ := fun q => by simp [← u, q] at pos
  refine ((HasZeros.compl_iff b n l.le n' c z sz).1 ((hasZeros_height W (W.bdl_iff.2 b') ne (W.neutral_iff.2 z') p
    (by have := c.sup_eq_top; clear * - this e; order)).mono b' (Class.top _) ne.lt_top z' le_rfl ?_ le_rfl)).mono b n l y le_sup_left le_rfl le_rfl
  rw [u, le_div_iff₀ pos, sub_mul, mul_assoc, div_mul_cancel₀ _ pos.ne', sheaf_sup_of_ht (W.bdl_iff.2 b) (bd n') (by
    simp only [W.ht_eq]; linarith [ht_const n', v.ht_nonneg (Class.inf _ b (bundle_of_const n'))])]
  have i₁ := sheaf_mono (bd z') le_sup_right
  have i₂ := sheaf_mono (bd z') (le_sup_right.trans le_sup_left)
  have i₃ := sheaf_mono (bd n) l.le
  have i₄ := sheaf_mono (bd n) (le_sup_right.trans sz)
  have w := len_anti_right (F := sheaf (Y ⊔ X ⊔ N')) (sup_le_sup_right (le_sup_right (a := sheaf B) (b := sheaf X)) (ideal V)) (by simp [sat_ideal])
  rw [len, show sheaf N ⊔ (sheaf B ⊔ sheaf X ⊔ ideal V) = sheaf N ⊔ ideal V by clear * - i₃ i₄; order, height_sheaf_sup_ideal p (bd n)] at h
  rw [len, len, ← sup_assoc _ (sheaf X), sup_eq_left.2 i₂, height_sheaf_sup_ideal p (bd x), height_sheaf_sup_ideal p (bd z'),
    show sheaf (Y ⊔ X ⊔ N') ⊔ (sheaf B ⊔ sheaf X ⊔ ideal V) = sheaf B ⊔ sheaf N' ⊔ sheaf (Y ⊔ X ⊔ N') ⊔ ideal V by clear * - i₁ i₂; order] at w
  rw [exc]
  linear_combination h + w - ddeg V * r

end Grand.Sections
