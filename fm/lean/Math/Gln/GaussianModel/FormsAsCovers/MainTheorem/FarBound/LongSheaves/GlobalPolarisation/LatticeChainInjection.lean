import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Tiles.Defs

noncomputable section
namespace FormsAsCovers.Summit.Far.Long
open QuaternionForms Submodule
open Finset (range sum_le_sum sum_add_distrib sum_range_succ)
open scoped ENNReal NNReal

variable {R N : Type} [Ring R] [AddCommGroup N] [Module R N] (G : Gauge R) {X Y Z : Submodule R N}

theorem gauge_split (X) (l : Y ≤ Z) : G X Y = G (X ⊓ Z) Y + G X Z := by
  nth_rw 1 [← sup_eq_right.2 (inf_le_left : X ⊓ Z ≤ X), G.sup_left]
  exact congrArg _ (((G.anti_right le_sup_left).trans_eq (by rw [G.self_inf])).antisymm (G.anti_right (sup_le inf_le_right l)))

theorem exists_stage {Z : ℕ → Submodule R N} (mono : Monotone Z) (fin : G X (Z 0) ≠ ∞) {r} (l : G X (⨆ n, Z n) < r) : ∃ n, G X (Z n) < r := by
  by_contra! bad
  have : G (X ⊓ ⨆ n, Z n) (Z 0) ≤ ⨆ n, G (X ⊓ Z n) (Z 0) := G.le_of_fg fun W le fg => by
    obtain ⟨_, ⟨n, rfl⟩, m⟩ := (fg_iff_compact W).1 fg (.range Z) _ (Set.range_nonempty Z) (directedOn_range.2 mono.directed_le) isLUB_iSup (le.trans inf_le_right)
    exact le_iSup_of_le n (G.mono_left (le_inf (le.trans inf_le_left) m))
  refine (ENNReal.add_lt_add_left (ne_top_of_le_ne_top fin (G.mono_left inf_le_left)) l).not_ge (le_of_le_of_eq ?_ (gauge_split G X (le_iSup Z 0)))
  grw [this, ENNReal.iSup_add]
  exact iSup_le fun n => by grw [bad n, ← gauge_split G X (mono n.zero_le)]

variable (N) in
structure Chain where
  V : ℕ → Submodule R N
  (x ξ : Module.End R N)
  j : ℕ
  mono : Monotone V
  injective : Function.Injective x
  comm : Commute x ξ
  lower (s) : (V (s + j)).map x ≤ V s
  raise (s) : (V s).map ξ ≤ V (s + 1)
  divide (s t) : G (V (s + t)) (V s ⊔ (V t).map (ξ ^ s)) = 0
  finite (s) : G (V s) ((V (s + j)).map x) ≠ ∞

namespace Chain
variable {G} (c : Chain N G) {a b s t : ℕ}

def hi : Submodule R N := ⨆ s, c.V s

def deep (a s : ℕ) : Submodule R N := (c.V (s + c.j * a)).map (c.x ^ a)

def rel (a b : ℕ) : Submodule R N := c.hi.map (c.x ^ a) ⊔ c.hi.map (c.ξ ^ b)

def layer (s : ℕ) : ℝ≥0∞ := G (c.V s) ((c.V (s + c.j)).map c.x)

theorem map_map (f g : Module.End R N) : (X.map g).map f = X.map (f * g) := (map_comp ..).symm

theorem raise_pow (t) : ∀ s, (c.V t).map (c.ξ ^ s) ≤ c.V (s + t)
  | 0 => by simp [Module.End.one_eq_id]
  | s + 1 => by grw [pow_succ', ← map_map, raise_pow t s, c.raise, add_right_comm]

theorem deep_succ : c.deep (a + 1) s = ((c.V (s + c.j * a + c.j)).map c.x).map (c.x ^ a) := by rw [map_map, add_assoc]; rfl

theorem deep_zero : c.deep 0 s = c.V s := map_id _

theorem deep_le : ∀ a, c.deep a s ≤ c.V s
  | 0 => c.deep_zero.le
  | a + 1 => c.deep_succ.trans_le ((map_mono (c.lower _)).trans (deep_le a))

theorem deep_mono (l : s ≤ t) : c.deep a s ≤ c.deep a t := map_mono (c.mono (by omega))

theorem deep_le_rel : c.deep a s ≤ c.rel a b := le_sup_of_le_left (map_mono (le_iSup ..))

theorem length_eq (s) : ∀ a, G (c.V s) (c.deep a s) = ∑ i ∈ range a, c.layer (s + c.j * i)
  | 0 => G.eq_zero c.deep_zero.ge
  | a + 1 => by
    rw [deep_succ, gauge_split G (Z := c.deep a s) _ (map_mono (c.lower _)), inf_eq_right.2 (c.deep_le a), length_eq s a, sum_range_succ, add_comm, deep, G.map_left,
      comap_map_eq_of_injective (Module.End.iterate_injective c.injective a), layer]

theorem length_ne : G (c.V s) (c.deep a s) ≠ ∞ := c.length_eq s a ▸ ENNReal.sum_ne_top.2 fun _ _ => c.finite _

theorem step (a s t) : G (c.V (s + t)) (c.deep a (s + t)) ≤ G (c.V t) (c.deep a t) + G (c.V s) ((c.V t).map (c.ξ ^ s) ⊔ c.deep a (s + t)) := by
  grw [G.triangle _ (c.V s ⊔ (c.V t).map (c.ξ ^ s)) (c.deep a (s + t)), c.divide, zero_add, sup_comm (c.V s), G.sup_left, G.map_left]
  refine add_le_add (G.anti_right (map_le_iff_le_comap.1 ?_)) le_rfl
  grw [deep, map_map, ← (c.comm.pow_pow a s).eq, ← map_map, c.raise_pow, deep, add_assoc]

def slope : ℝ≥0∞ := ⨅ t : ℕ, c.layer (t + 1) / (t + 1 : ℕ)

theorem slope_le : ∀ t : ℕ, c.slope * t ≤ c.layer t
  | 0 => by simp
  | t + 1 => ENNReal.mul_le_of_le_div (iInf_le _ t)

theorem slope_ne : c.slope ≠ ∞ := ne_top_of_le_ne_top (c.finite 1) (by simpa using! c.slope_le 1)

theorem exists_layer {ε : ℝ≥0∞} (pos : ε ≠ 0) : ∃ C ≠ ∞, ∀ t : ℕ, c.layer t ≤ (c.slope + ε) * t + C := by
  obtain ⟨s, l⟩ := iInf_lt_iff.1 (ENNReal.lt_add_right c.slope_ne pos)
  refine ⟨∑ t ∈ range (s + 1), c.layer t, ENNReal.sum_ne_top.2 fun _ _ => c.finite _, fun t => ?_⟩
  induction t using Nat.strongRecOn with | _ t ih
  obtain lt | le := lt_or_ge t (s + 1)
  · exact le_add_left (Finset.single_le_sum (by simp) (Finset.mem_range.2 lt))
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le le
  have := (c.step 1 (s + 1) t).trans (add_le_add le_rfl (G.anti_right (le_sup_of_le_right (c.deep_mono le))))
  simp only [length_eq, Finset.sum_range_one, mul_zero, add_zero] at this
  grw [this, ih t (by omega), (ENNReal.div_le_iff (by simp) (by simp)).1 l.le, ← slope]; push_cast; apply le_of_eq; ring

theorem area_le (a s : ℕ) : a * (c.slope * s) ≤ G (c.V s) (c.rel a s) := le_of_forall_gt_imp_ge_of_dense fun r l => by
  have mono : Monotone fun t => (c.V t).map (c.ξ ^ s) ⊔ c.deep a (s + t) := fun _ _ l => sup_le_sup (map_mono (c.mono l)) (c.deep_mono (by omega))
  obtain ⟨t, small⟩ := exists_stage G (X := c.V s) mono (ne_top_of_le_ne_top c.length_ne (G.anti_right le_sup_right)) <| lt_of_le_of_lt (G.anti_right <| by
    simp only [rel, hi, Submodule.map_iSup]
    exact sup_le (iSup_mono fun _ => le_sup_of_le_right (map_mono (c.mono (by omega)))) (iSup_mono fun _ => le_sup_left)) l
  have upper (n : ℕ) : G (c.V (s * n + t)) (c.deep a (s * n + t)) ≤ G (c.V t) (c.deep a t) + n * r := by
    induction n with
    | zero => simp
    | succ n ih => grw [show s * (n + 1) + t = s + (s * n + t) by ring, c.step, ih, (G.anti_right (mono (t.le_add_left _))).trans small.le]; push_cast; apply le_of_eq; ring
  have lower (n : ℕ) : n * (a * (c.slope * s)) ≤ G (c.V t) (c.deep a t) + n * r := by
    grw [← upper, length_eq, ← sum_le_sum fun i _ => (show c.slope * (s * n : ℕ) ≤ _ by gcongr; omega).trans (c.slope_le (s * n + t + c.j * i))]
    apply le_of_eq; simp; ring
  by_contra! bad
  obtain ⟨n, big⟩ := ENNReal.exists_nat_mul_gt (tsub_pos_of_lt bad).ne' (c.length_ne (s := t) (a := a))
  exact (ENNReal.add_lt_add_right (ENNReal.mul_ne_top (by simp) bad.ne_top) big).not_ge (by simpa only [← mul_add, tsub_add_cancel_of_le bad.le] using lower n : n * (_ - r) + n * r ≤ _)

theorem rel_anti (l : s ≤ b) : c.rel a b ≤ c.rel a s := sup_le_sup_left (by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le l
  rw [pow_add, ← map_map]; exact map_mono ((Submodule.map_iSup ..).trans_le (iSup_le fun _ => le_iSup_of_le _ (c.raise_pow ..)))) _

theorem coker_le (s b) : ∀ a, G c.hi (c.V s ⊔ c.rel a b) ≤ ∑ i ∈ range a, G c.hi (c.V (s + c.j * i) ⊔ c.rel 1 b)
  | 0 => (G.eq_zero (le_sup_of_le_right (le_sup_of_le_left (map_id _).ge))).le
  | a + 1 => by
    grw [sum_range_succ, ← coker_le s b a, G.triangle c.hi (c.V s ⊔ c.rel a b) (c.V s ⊔ c.rel (a + 1) b)]
    refine add_le_add le_rfl ?_
    grw [rel, G.sup_le_add, G.sup_le_add, G.eq_zero le_sup_left, G.eq_zero (X := c.hi.map (c.ξ ^ b)) (Y := c.V s ⊔ c.rel (a + 1) b) (le_sup_of_le_right le_sup_right), zero_add, add_zero, G.map_left]
    refine G.anti_right (map_le_iff_le_comap.1 ?_)
    simp only [rel, Submodule.map_sup, map_map, ← pow_add]
    refine sup_le_sup (c.deep_le a) (sup_le_sup_left ?_ _)
    rw [c.comm.pow_pow, ← map_map]
    exact map_mono ((Submodule.map_iSup ..).trans_le (iSup_mono fun _ => (map_mono (c.mono (by omega))).trans (c.deep_le a)))

theorem coker_add (l : t ≤ b) : G c.hi (c.V t ⊔ c.rel 1 b) + c.slope * t ≤ c.layer b := by
  have zero : G c.hi (c.V b ⊔ c.rel 1 b) = 0 := G.iSup_eq_zero.2 fun n => bot_unique <|
    (G.mono (c.mono (n.le_add_left b)) (sup_le_sup_left (le_sup_of_le_right (map_mono (le_iSup ..))) _)).trans (c.divide b n).le
  grw [← one_mul (_ * _), ← Nat.cast_one (R := ℝ≥0∞), (c.area_le 1 t).trans (G.anti_right (c.rel_anti l)), add_comm, ← G.sup_left, sup_eq_right.2 (show c.V t ≤ c.hi from le_iSup ..),
    G.triangle _ (c.V b ⊔ c.rel 1 b), zero, zero_add, G.sup_self, G.anti_right (c.deep_le_rel (s := b)), length_eq]
  simp

theorem exists_ker {ε : ℝ≥0∞} (pos : ε ≠ 0) : ∃ C ≠ ∞, ∀ ⦃a b s : ℕ⦄, s + c.j * a ≤ b → G (c.V s ⊓ c.rel a b) (c.deep a s) ≤ 2 * a * (ε * b + C) := by
  obtain ⟨C, fin, top⟩ := c.exists_layer pos
  have := c.slope_ne
  refine ⟨C, fin, fun a b s long => ?_⟩
  have le {i} (m : i ∈ range a) : s + c.j * i ≤ b := by grw [(Finset.mem_range.1 m).le, long]
  have first : G (c.V s ⊓ c.rel a b) (c.deep a s) + a * (c.slope * b) ≤ G (c.V s) (c.deep a s) + G c.hi (c.V s ⊔ c.rel a b) := by
    grw [c.area_le, G.mono_left (show c.V b ≤ c.V s ⊔ c.hi from le_sup_of_le_right (le_iSup ..)), G.sup_left, ← add_assoc, ← gauge_split G _ c.deep_le_rel]
  refine ENNReal.le_of_add_le_add_right (a := a * (c.slope * b) + ∑ i ∈ range a, c.slope * (s + c.j * i : ℕ))
    (ENNReal.add_ne_top.2 ⟨by finiteness, ENNReal.sum_ne_top.2 fun _ _ => by finiteness⟩) ?_
  grw [← add_assoc, first, length_eq, coker_le, add_assoc, ← sum_add_distrib, ← sum_add_distrib,
    sum_le_sum (g := fun i => c.slope * (s + c.j * i : ℕ) + (ε * b + C + ((c.slope + ε) * b + C))) fun i m => ?_]
  · rw [sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; apply le_of_eq; ring
  grw [c.coker_add (le m), top, top, add_mul, show ε * (s + c.j * i : ℕ) ≤ ε * b by gcongr; exact le m]; apply le_of_eq; ring

end FormsAsCovers.Summit.Far.Long.Chain
