import Gln.GaussianModel.FormsAsCovers.Bounds.BandSheaves.MeanRank
import Gln.GaussianModel.Ramanujan.Module.Defs

noncomputable section
namespace FormsAsCovers.Boundary.Hodge
open CategoryTheory Limits Real RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large RamanujanBound.Lines FormsAsCovers.Bound.Layers
open scoped ENNReal

section
variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [IsTriangulated D] (σ : Stability D) {A B C X Y : D}

theorem rankAt_nonneg (a) (f : A ⟶ B) : 0 ≤ rankAt σ a f := rank_nonneg _

theorem rankAt_id (a) (A : D) : rankAt σ a (𝟙 A) = σ.rk (a + π / 2) A := by rw [rankAt, CategoryTheory.Functor.map_id, rank_of_mono, Hall.len_cohomology]

theorem rankAt_left (a) (f : A ⟶ B) (g : B ⟶ C) : rankAt σ a (f ≫ g) ≤ rankAt σ a f := by
  rw [rankAt, Functor.map_comp]; exact rank_comp_le_left (C := σ.Heart a) ..

theorem rankAt_right (a) (f : A ⟶ B) (g : B ⟶ C) : rankAt σ a (f ≫ g) ≤ rankAt σ a g := by
  rw [rankAt, Functor.map_comp]; exact rank_comp_le_right (C := σ.Heart a) ..

theorem rankAt_ghost (a) {f : A ⟶ B} {g : B ⟶ C} (t : IsTri f g) (u : X ⟶ B) (v : B ⟶ Y) : rankAt σ a (u ≫ v) ≤ rankAt σ a (u ≫ g) + rankAt σ a (f ≫ v) :=
  have key {H : Type _} [Category H] [Abelian H] [SemiLength H] (F : D ⥤ H) [F.IsHomological] :
      rank (F.map (u ≫ v)) ≤ rank (F.map (u ≫ g)) + rank (F.map (f ≫ v)) := by
    simp only [F.map_comp]; exact rank_comp_le_of_exact (F.map_distinguished_exact _ t.choose_spec) (F.map u) (F.map v)
  key (Hall.cohomology σ.toSlicing a)

def heartRank (a : ℝ) : RankFn D where
  rk f := .ofReal (rankAt σ a f)
  zero := by simp [rankAt]
  mono := fun ⟨_, _, e⟩ => ENNReal.ofReal_le_ofReal (e ▸ (rankAt_right ..).trans (rankAt_left ..))
  ghost t u v := (ENNReal.ofReal_le_ofReal (rankAt_ghost σ a t u v)).trans ENNReal.ofReal_add_le

end

variable {r : ℕ} {R : Type} [Ring R] [BigLength R] {A V X Y Z : (lines r).Mod R} {m : ℤ} {c C : ℝ≥0∞}

theorem exists_fin_trunc (m : ℤ) (X : (lines r).Mod R) :
    ∃ (A V : (lines r).Mod R) (f : A ⟶ X) (g : X ⟶ V), IsTri f g ∧ BoxCohomologyVanishesAbove 0 m A.obj ∧ BoxCohomologyVanishesBelow 0 (m + 1) V.obj := by
  obtain ⟨A, V, f, g, t, h, k⟩ := exists_trunc 0 m X.obj
  have a : isFin _ A := Box.isFin_of_le (c := 0) X.property fun a m n => by rw [cohomologyLength_trunc_left t.isExt h k m]; split_ifs <;> simp
  exact ⟨⟨A, a⟩, ⟨V, t.isExt.fin₃ a X.2⟩, ObjectProperty.homMk f, ObjectProperty.homMk g, FinPart.isTri_iff.2 t, h, k⟩

theorem exists_box_image (u : A ⟶ V) (le : BoxCohomologyVanishesAbove 0 (m + 1) A.obj) (ge : BoxCohomologyVanishesBelow 0 (m + 1) V.obj) :
    ∃ (I : (lines r).Mod R) (p : A ⟶ I) (i : I ⟶ V), p ≫ i = u ∧ ∀ a ∈ box r 0, ∀ n, I.obj.hl a n ≤ hrank u.hom a n := by
  obtain ⟨K, g, t⟩ := IsTri.cone u
  obtain ⟨L, H, l, h, cut, lo, hi⟩ := exists_fin_trunc m K
  obtain ⟨I, i, s⟩ := IsTri.cocone (g ≫ h)
  obtain ⟨p, e⟩ := s.lift u (by rw [t.zero_assoc, zero_comp])
  refine ⟨I, p, i, e, fun a mem n => ?_⟩
  rw [FinPart.isTri_iff] at t cut s
  obtain ⟨k, ek⟩ := cut.lift (i.hom ≫ g.hom) ((Category.assoc ..).trans s.zero)
  have x : hrank i.hom a n ≤ hrank u.hom a n := by
    obtain b | b := lt_or_ge n (m + 1)
    · grw [hrank_le_tgt i.hom, ge a mem n b, zero_le]
    · grw [hrank_le_comp_add t i.hom, ← ek, hrank_comp_le_right, hrank_le_src l.hom, lo a mem n b, zero_add]
  obtain ⟨d, s', s''⟩ : ∃ d : H.obj ⟶ I.obj⟦(1 : ℤ)⟧, IsTri (g ≫ h).hom d ∧ IsTri d (-i.hom⟦(1 : ℤ)⟧') := by
    obtain ⟨d, m⟩ := s
    replace m := Pretriangulated.rot_of_distTriang _ m
    exact ⟨d, isTri_of_mem m, isTri_of_mem (Pretriangulated.rot_of_distTriang _ m)⟩
  have y : hrank d a (n - 1) = 0 := by
    obtain b | b := lt_or_ge (n - 1) (m + 1)
    · grw [← nonpos_iff_eq_zero, hrank_le_src, hi a mem _ b]
    obtain ⟨v, cut'⟩ := cut.rot
    obtain ⟨w, t'⟩ := t.rot
    grw [← nonpos_iff_eq_zero, ← Category.id_comp d, hrank_comp_le_add cut', ← Category.id_comp (h.hom ≫ d), hrank_comp_le_add t' (𝟙 _),
      show g.hom ≫ h.hom ≫ d = 0 from (Category.assoc ..).symm.trans s'.zero, hrank_zero, hrank_le_tgt, hrank_le_tgt]
    simp [lo a mem n (by omega), le a mem n (by omega)]
  have z := cohomologyLength_eq_hrank_add s'' a (n - 1)
  rw [y, cohomologyLength_shift₂, hrank_neg, hrank_shift, sub_add_cancel, zero_add] at z
  exact z.trans_le x

def Low (τ : RankFn ((lines r).Mod R)) (m : ℤ) (c : ℝ≥0∞) (f : X ⟶ Y) : Prop :=
  ∀ V (g : Y ⟶ V), BoxCohomologyVanishesBelow 0 (m + 1) V.obj → τ.rk (f ≫ g) ≤ c

variable {τ : RankFn ((lines r).Mod R)} {f : X ⟶ Y}

theorem Low.comp (h : Low τ (m + 1) c f) (b : ∀ X : (lines r).Mod R, τ.rk (𝟙 X) ≤ C * ∑ a ∈ box r 0, ∑' n, X.obj.hl a n) (g : Y ⟶ Z) :
    Low τ m (c + C * ∑ a ∈ box r 0, hrank g.hom a (m + 1)) (f ≫ g) := fun V k ge => by
  obtain ⟨A, W, i, p, t, le, hi⟩ := exists_fin_trunc (m + 1) Y
  obtain ⟨I, u, v, e, im⟩ := exists_box_image (i ≫ g ≫ k) le ge
  grw [Category.assoc, τ.ghost t, h W p hi, ← e, τ.le_mid, b]
  gcongr with a mem
  grw [ENNReal.tsum_le_tsum (im a mem), tsum_eq_single (m + 1)]
  · exact (hrank_comp_le_right i.hom ..).trans (hrank_comp_le_left g.hom ..)
  · exact fun n ne => nonpos_iff_eq_zero.1 (ne.lt_or_gt.elim ((hrank_le_tgt ..).trans_eq <| ge a mem n ·) ((hrank_le_src ..).trans_eq <| le a mem n ·))

theorem Low.le (h : Low τ m c f) (z : ∀ X : (lines r).Mod R, BoxCohomologyVanishesAbove 0 m X.obj → τ.rk (𝟙 X) = 0) : τ.rk f ≤ c := by
  obtain ⟨A, W, i, p, t, le, hi⟩ := exists_fin_trunc m Y
  grw [τ.le_comp_add t, h W p hi, ← Category.id_comp i, τ.le_left, z A le, add_zero]

variable (r) in
theorem exists_boxGE_shift (c : ℤ) : ∃ w : ℕ, ∀ {R : Type} [Ring R] [BigLength R] {X : (lines r).Large R} {j}, BoxCohomologyVanishesBelow 0 (j + w) X → BoxCohomologyVanishesBelow c j X := by
  have (a : Fin r → ℤ) : ∀ᶠ w : ℕ in Filter.atTop, ∀ (R : Type) [Ring R] [BigLength R] (X : (lines r).Large R) j n, BoxCohomologyVanishesBelow 0 j X → n + w < j → X.hl a n = 0 := by
    induction a using Box.induction' 0 with
    | base a m => exact .of_forall fun _ _ _ _ _ _ n h _ => h a m n (by omega)
    | step a b d s le x y =>
      obtain ⟨v, x, y⟩ := (x.and y).exists
      filter_upwards [Filter.eventually_ge_atTop (v + s.natAbs)] with w _ R _ _ X j n h _
      simpa [x R X j n h (by omega), y R X j (n + s) h (by omega)] using le R X n
  exact ((Filter.eventually_all_finset (box r c)).2 fun a _ => this a).exists.imp fun w h R _ _ X j ge a m n _ => h a m R X _ n ge (by omega)

variable [NeZero r] (s : Scale r)

theorem heartRank_id (θ) (X : (lines r).Mod R) : (heartRank (s.lines R) θ).rk (𝟙 X) = .ofReal ((s.lines R).rk (θ + π / 2) X) := by
  simp only [heartRank, rankAt_id]

theorem exists_heartRank_le : ∃ C : ℕ, ∀ (R : Type) [Ring R] [BigLength R] (θ) (X : (lines r).Mod R),
    (heartRank (s.lines R) θ).rk (𝟙 X) ≤ C * ∑ a ∈ box r 0, ∑' n, X.obj.hl a n := by
  obtain ⟨C, size⟩ := exists_esize_le r 0
  refine ⟨s.K * C, fun R _ _ θ X => ?_⟩
  obtain ⟨_, _, a, b⟩ := Box.exists_bounds X.2 0
  grw [heartRank_id, Stability.rk_le_mass, (s.mass_le_K X).1, ENNReal.ofReal_mul s.K.cast_nonneg, FinPart.ofReal_norm, size R _ _ _ a b,
    ENNReal.ofReal_natCast, Nat.cast_mul, mul_assoc]

omit [NeZero r] in
theorem low_product {Y : ℕ → (lines r).Mod R} {f : ∀ k, X ⟶ Y k} {ρ : ℕ → ℤ → ℝ≥0∞} (z : Low τ m 0 (f 0))
    (h : ∀ k, ∃ g, f k ≫ g = f (k + 1) ∧ ∀ n, ∑ a ∈ box r 0, hrank g.hom a n ≤ ρ k n)
    (b : ∀ X : (lines r).Mod R, τ.rk (𝟙 X) ≤ C * ∑ a ∈ box r 0, ∑' n, X.obj.hl a n) (k : ℕ) : Low τ (m - k) (C * ∑ k ∈ .range k, ρ k (m - k)) (f k) := by
  induction k with
  | zero => simpa
  | succ k ih =>
    obtain ⟨g, e, le⟩ := h k
    have n : m - (k + 1 : ℕ) + 1 = m - k := by omega
    rw [← n] at ih
    rw [← e]
    exact fun V v ge => (ih.comp b g V v ge).trans (by grw [le, n, Finset.sum_range_succ, mul_add])

theorem exists_ghost (zero : s.b₀ = 0) : ∃ K C : ℕ, ∀ {R : Type} [Ring R] [BigLength R] {X : (lines r).Mod R} {Y : ℕ → (lines r).Mod R} (f : ∀ k, X ⟶ Y k)
    (ρ : ℕ → ℤ → ℝ≥0∞), (∀ k, ∃ g, f k ≫ g = f (k + 1) ∧ ∀ n, ∑ a ∈ box r 0, hrank g.hom a n ≤ ρ k n) → ∀ (θ : ℝ) (m : ℤ), |θ - m * π| ≤ π →
    .ofReal (rankAt (s.lines R) θ (f K)) ≤ C * ∑ k ∈ .range K, ρ k (m - 2 + K - k) := by
  obtain ⟨w, lag⟩ := exists_boxGE_shift r s.far
  obtain ⟨C, size⟩ := exists_heartRank_le s
  obtain ⟨K, big⟩ : ∃ K : ℕ, K = w + 4 := ⟨_, rfl⟩
  refine ⟨K, C, fun {R} _ _ X Y f ρ h θ m near => ?_⟩
  have ⟨_, _⟩ := abs_le.1 near
  have := s.le
  have := two_le_pi
  refine Low.le (τ := heartRank (s.lines R) θ) (low_product (m := m - 2 + K) (fun V g ge => ?_) h (size R θ) K) fun X le => ?_
  · have up := s.upper_of_box (θ := θ + π) (lag (X := V.obj) (j := m + 3) (by rwa [show m + 3 + w = m - 2 + K + 1 by omega])) (by push_cast; linarith)
    have z := (s.lines R).rk_of_above (θ := θ + π / 2) (E := V) ((s.lines R).above_iff.2 fun A b => FinPart.perp_iff.2 (up A b)) (by linarith)
    rw [← Category.comp_id (_ ≫ g)]
    exact (RankFn.le_right ..).trans_eq (by rw [heartRank_id, z, ENNReal.ofReal_zero])
  · rw [heartRank_id, Stability.rk_of_below _ (s.below_of_box (θ := θ) (j := m - 2 + K - K) (zero ▸ le) (by push_cast; linarith)) le_rfl, ENNReal.ofReal_zero]

end FormsAsCovers.Boundary.Hodge
