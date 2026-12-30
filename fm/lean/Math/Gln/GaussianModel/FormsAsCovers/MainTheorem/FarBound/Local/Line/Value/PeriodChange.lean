import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.Value.Level

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 400000

noncomputable section
namespace FormsAsCovers.Summit.Far.Line
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Transport Finset Filter Topology GenericFibreTheory.Rational Tests.Filtration Robustness.Ranks
open Grand.Limit (Divisors IsConvex)
open Language.Thick (coh)
open Transport.Frame (irreg)
open scoped Grand.GradedComplexes

section
variable {r N : ℕ} {l : Stage r} {M M' Z : l.Mod} {Q : l.Cx} {a η : ℝ} {t : l.Cx → ℝ} {σ : l.Mod → ℝ} (h : IsTestValue l N a t σ)
include h

theorem IsTestValue.span (q : l.κ.Has l.h Q) (u : Z ⟶ M) (v : Z ⟶ coh 0 Q) (k : ∀ n ∈ Icc 1 N, IsIso (u.app (n • l.h)) ∧ isoError (v.app (n • l.h)) + irreg Q (n • l.h) ≤ η) :
    |σ M - t Q| ≤ 2 * (a * (N * η)) := by
  have x := h.near (η := 0) u fun n m => by have := (k n m).1; rw [isoError_eq_sub]; linarith [rank_of_mono (u.app (n • l.h)), rank_of_epi (u.app (n • l.h))]
  have y := h.near v fun n m => (le_add_of_nonneg_right (side_nonneg.trans pos_le_irreg)).trans (k n m).2
  have z := h.rows q fun n m => (le_add_of_nonneg_left (isoError_nonneg _)).trans (k n m).2
  refine abs_le.2 ⟨?_, ?_⟩ <;> linarith [abs_le.1 x, abs_le.1 y, abs_le.1 z]

omit h in
theorem exists_tile {A : Type} [Fintype A] [Nonempty A] (φ : A → (M ⟶ M')) (onto : ∀ c V (π : M'.obj c ⟶ V), (∀ α, (φ α).app c ≫ π = 0) → π = 0) :
    ∃ (P : l.Mod) (ψ : P ⟶ M'), (∀ μ : l.Mod → ℝ, (∀ M M', μ (M ⊞ M') = μ M + μ M') → μ P = Fintype.card A * μ M) ∧
      ∀ c, len (M'.obj c) = Fintype.card A * len (M.obj c) → isoError (ψ.app c) ≤ 0 := by
  have (s : Finset A) (n : s.Nonempty) : ∃ (P : l.Mod) (ψ : P ⟶ M'), (∀ μ : l.Mod → ℝ, (∀ M M', μ (M ⊞ M') = μ M + μ M') → μ P = #s * μ M) ∧ ∀ α ∈ s, ∃ j, j ≫ ψ = φ α := by
    induction n using Nonempty.cons_induction with
    | singleton α => exact ⟨M, φ α, by simp, fun _ m => ⟨𝟙 _, by simp [mem_singleton.1 m]⟩⟩
    | cons α s _ _ ih =>
      obtain ⟨P, ψ, x, z⟩ := ih
      refine ⟨P ⊞ M, biprod.desc ψ (φ α), fun μ h => by simp [h, x μ h, add_mul], (forall_mem_cons ..).2 ⟨⟨_, biprod.inr_desc ..⟩, fun β m => ?_⟩⟩
      exact (z β m).elim fun j e => ⟨j ≫ biprod.inl, by simpa⟩
  obtain ⟨P, ψ, x, z⟩ := this _ univ_nonempty
  refine ⟨P, ψ, x, fun c size => ?_⟩
  have := Preadditive.epi_of_cancel_zero (ψ.app c) fun π e => onto _ _ π fun α => (z α (mem_univ _)).elim fun _ k => by simp [← k, e]
  rw [isoError_eq_sub, rank_of_epi, x (len <| ·.obj c) fun M M' => isAdditive_len.comp (GrMod.eval _ _ c) _ (ShortComplex.Splitting.ofHasBinaryBiproduct M M').shortExact,
    size, card_univ]
  linarith

end

variable {P P' ι : Type} [Divisors P] [Divisors P'] [Fintype ι] [DecidableEq ι] {d d' n b : ℕ} {X : Summit.Model P d} {X' : Summit.Model P' d'} {f : Lines ι X X'}
  {H : (convex P).Convex} {H' : (convex P').Convex} {Y : X.Over} {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] {W : WideMod Y H R} {m η : ℝ}

namespace Shift
variable (S : Shift f Y) (k : f.Fits H H') (W)

section
variable {W} {T : ℕ+} {U V : WideMod Y H R}

theorem freeMap_zero {φ : U ⟶ V} {ψ : V ⟶ W} (z : φ ≫ ψ = 0) : S.freeMap k T φ ≫ S.freeMap k T ψ = 0 := GrMod.hom_ext fun c =>
  zero_of_comp_mono ((S.corner k T W).incl.app c) <| (Category.assoc ..).trans <| (_ ≫= S.freeMap_incl k T ψ c).trans <|
    (S.freeMap_incl_assoc k T φ c _).trans ((_ ≫= GrMod.congr_app z (k.mid c)).trans comp_zero)

theorem inexact_free (φ : U ⟶ V) (ψ : V ⟶ W) {c} (i : f.Within T c) :
    inexact ((S.freeMap k T φ).app c) ((S.freeMap k T ψ).app c) = f.share T c * inexact (φ.app (k.mid c)) (ψ.app (k.mid c)) := by
  rw [inexact, S.len_free k i, S.len_free k i, S.len_free k i, S.rank_freeMap k φ i, S.rank_freeMap k ψ i, inexact]; ring

end

theorem slide_mem (w) (a : Deg H) : S.slide H w ∈ Y.wide.deg H (a - a) := (sub_self a).symm ▸ of_mem ..

def slideMap (w : ι → ℚ) : (S.toWide k).res W ⟶ (S.toWide k).res W := GrMod.homMk (fun a => W.act (k.mid a) (k.mid a) (S.slide H w)) fun a b x m => by
  obtain ⟨s, n, rfl⟩ := exists_of m
  have o : S.ring s ∈ Y.wide.sec (k.mid (b - a)) := S.mem n
  rw [GrMod.restrict_act _ _ _ _ m, Map.alg_of _ n]
  refine (W.act_comp' (S.slide_mem ..) ..).trans (.trans (congrArg _ ?_) (W.act_comp (S.slide_mem ..) ..).symm)
  refine (of_mul (g := 0) (S.ring_unit_mem w) o (zero_add _)).symm.trans (.trans (congrArg _ ?_) (of_mul (g' := 0) o (S.ring_unit_mem w) (add_zero _)))
  rw [← map_mul, ← Subring.mem_center_iff.1 (f.central w), map_mul]

theorem exists_tiles (q T : ℕ+) : ∃ φ : (ι → Fin q) → (S.free k (q * T) W ⟶ S.free k T W), ∀ c V (π : _ ⟶ V), (∀ α, (φ α).app c ≫ π = 0) → π = 0 := by
  let w (α : ι → Fin q) (i : ι) : ℚ := (α i : ℕ) * (T : ℕ)
  refine ⟨fun α => (S.corner k T W).lift ((S.corner k (q * T) W).incl ≫ S.slideMap W k (w α)) fun c => ?_, fun c V π z => ?_⟩
  · rw [← cancel_epi ((S.corner k (q * T) W).proj c), GrMod.comp_app, Category.assoc, Corner.proj_incl_assoc, Corner.proj_incl_assoc]
    refine (_ ≫= W.act_comp (S.slide_mem ..) ..).trans ((W.act_comp (S.only_mem ..) ..).trans (.trans (congrArg _ ?_) (W.act_comp (S.only_mem ..) ..).symm))
    rw [only_slide, mul_assoc, only_mul, Set.inter_eq_right.2]
    exact fun v h i => (h i).elim fun m h => ⟨m * (q : ℕ) - (α i : ℕ), Set.mem_of_eq_of_mem (by simp [w]; ring) h⟩
  let ρ (a : (ι → ℚ) → ℚ) := W.act (k.mid c) (k.mid c) (level S.diag S.diag_mem a) ≫ (S.corner k T W).proj c ≫ π
  let A α : (ι → ℚ) → ℚ := ((-w α + ·) ⁻¹' cell (q * T : ℕ+) (f.slope c)).indicator 1
  have one α a : ρ (A α * a) = 0 := by
    have e : level S.diag S.diag_mem (A α) = S.slide H (w α) * S.only H (cell (q * T : ℕ+) (f.slope c)) * S.slide H (-w α) := by
      rw [mul_assoc, only_slide, ← mul_assoc, slide_neg, one_mul]; rfl
    have := (S.corner k (q * T) W).proj c ≫= z α
    simp only [Corner.lift, GrMod.comp_app, Category.assoc, Corner.proj_incl_assoc, comp_zero] at this
    unfold ρ
    rw [map_mul, W.act_mul (x := level S.diag S.diag_mem a) _ _ (of_mem 0 _) (zero_add _), e, ← W.act_comp (S.slide_mem ..), ← W.act_comp (S.only_mem ..)]
    simp only [Category.assoc]; erw [this]; simp
  rw [← cancel_epi ((S.corner k T W).proj c), comp_zero, ← (S.corner k T W).incl_proj_assoc c π, Corner.proj_incl_assoc]
  obtain ⟨a, e⟩ : ∑ α, A α ∣ (cell T (f.slope c)).indicator 1 := pi_dvd_iff.2 fun v => by
    by_cases h : v ∈ cell T (f.slope c); swap; · simp [h]
    choose m h using h
    refine (Ne.isUnit (ne_of_gt ?_)).dvd
    rw [Finset.sum_apply]
    refine sum_pos' (fun _ _ => Set.indicator_nonneg (by simp) _) ⟨fun i => ⟨(-m i).natMod (q : ℕ), Int.natMod_lt q.ne_zero⟩, mem_univ _,
      ?_⟩
    refine lt_of_lt_of_eq one_pos (Set.indicator_of_mem (a := v) ?_ (1 : (ι → ℚ) → ℚ)).symm
    refine fun i => ⟨-(-m i / (q : ℕ)), Set.mem_of_eq_of_mem ?_ (h i)⟩
    have : (((-m i).natMod (q : ℕ) : ℕ) : ℝ) = (-m i - (q : ℕ) * (-m i / (q : ℕ)) : ℤ) := by
      rw [← Int.emod_def, ← Int.cast_natCast, Int.natMod, Int.toNat_of_nonneg (Int.emod_nonneg _ (by simp))]
    simp [w, this]; ring
  refine (congrArg ρ (e.trans (sum_mul ..))).trans (.trans ?_ (sum_eq_zero fun α (_ : α ∈ univ) => one α a))
  unfold ρ; rw [map_sum, map_sum, Preadditive.sum_comp]

end Shift

namespace Levels
variable {L : Levels f H H'} {S : Shift f Y} {z : Sizes d d' (Fintype.card ι)}

variable (L S W n) in
theorem exists_tiling (q T : ℕ+) : ∃ (P : (L.stage R n).Mod) (ψ : P ⟶ S.free L.fits T W), (∀ μ : (L.stage R n).Mod → ℝ, (∀ M M', μ (M ⊞ M') = μ M + μ M') →
    μ P = (q : ℕ) ^ Fintype.card ι * μ (S.free L.fits (q * T) W)) ∧ ∀ c, f.Within T c → isoError (ψ.app c) ≤ 0 := by
  obtain ⟨φ, onto⟩ := S.exists_tiles W L.fits q T
  have card : (Fintype.card (ι → Fin q) : ℝ) = (q : ℕ) ^ Fintype.card ι := by simp
  have share (D : Deg H') : (q : ℕ) ^ Fintype.card ι * f.share (q * T) D = f.share T D := by simp [Lines.share, mul_pow]; field_simp
  rw [← card] at share ⊢
  obtain ⟨P, ψ, x, y⟩ := exists_tile (l := L.stage R n) φ onto
  exact ⟨P, ψ, x, fun c u => y c <| (S.len_free L.fits u).trans <| by
    rw [← share, mul_assoc, ← S.len_free L.fits fun i => ⟨(u i).1, (u i).2.trans (Nat.cast_le.2 (Nat.le_mul_of_pos_left _ q.pos))⟩]⟩

variable (L z) in
structure IsRounded (n : ℕ) (M : (L.stage R n).Mod) (m η : ℝ) (Q : (X'.self.all.axes H').Mod R) : Prop where
  has : L.Has Q
  size : size (L.pol n) Q ≤ z.L * m
  near : ∃ (Z : (L.stage R n).Mod) (u : Z ⟶ M) (v : Z ⟶ coh 0 Q), ∀ c : Deg H', IsConvex c.1 → IsConvex ((2 * z.N) • L.pol n - c).1 →
    IsIso (u.app c) ∧ (L.IsRow n (2 * z.N) c → isoError (v.app c) + irreg Q c ≤ z.L * η)

namespace Late
variable (l : L.Late z n)
include l

theorem within_pol {j} (m : j ∈ Icc 1 z.N) : f.Within (z.period n) (j • L.pol n) :=
  l.within (by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (mem_Icc.1 m).1
    rw [add_smul, one_smul]
    exact l.isRow_add (N := 1) ⟨fun i => by rw [Nat.cast_one]; constructor <;> linarith [l.breadth i], (Dom.refl L.nef_mid).congr (by module) (L.mid_pol n).symm⟩ (mem_Icc.1 m).2)
    (show z.N ≤ _ by have := z.le; omega) le_rfl

theorem testExtension_free_period_mul {a t σ} (h : IsTestValue (L.stage R n) z.N a t σ) (q : ℕ+) :
    σ (S.free L.fits (z.period n) W) = (q : ℕ) ^ Fintype.card ι * σ (S.free L.fits (q * z.period n) W) := by
  obtain ⟨P, ψ, x, y⟩ := exists_tiling n W L S q (z.period n)
  exact (sub_eq_zero.1 (abs_nonpos_iff.1 ((h.near ψ fun j m => y _ (l.within_pol m)).trans_eq (by simp)))).symm.trans (x σ h.sum)

variable (w : L.IsRegular S z.M W m η) (q : ℕ+)
include w

theorem defect_free_period_le {c} (row : L.IsRow n (2 * z.N + z.L) c) :
    koszulHomologyLength₃ (L.ample_pol n).axes (S.free L.fits (q * z.period n) W) c ≤ z.error n m η / (q : ℕ) ^ Fintype.card ι := by
  obtain ⟨P, ψ, x, y⟩ := exists_tiling n W L S q (z.period n)
  refine (le_div_iff₀' (by simp)).2 ((x (koszulHomologyLength₃ (L.ample_pol n).axes · c) fun _ _ => defect_biprod ..).symm.trans_le ((defect_le_add_of_isoError_le ψ fun j m =>
    y _ (l.within (l.isRow_add row le_rfl) (le_trans (by unfold reach; omega) z.le) le_rfl)).1.trans ?_))
  rw [mul_zero, add_zero]; exact l.koszulDefect_free_le_error w row

theorem exists_rounded : ∃ Q, L.IsRounded z n (S.free L.fits (q * z.period n) W) (m / (q : ℕ) ^ Fintype.card ι) (z.error n m η / (q : ℕ) ^ Fintype.card ι) Q := by
  obtain ⟨Q, h⟩ := z.bare (L.stage R n) (S.free L.fits (q * z.period n) W)
  have more : z.period n ≤ q * z.period n := Nat.le_mul_of_pos_left _ q.pos
  have top : z.L ≤ z.M := le_add_self.trans (le_self_add.trans z.le)
  have k := (l.isFair_free_of_flaw_le w more fun _ => l.defect_free_period_le w q).mono (N := z.L) le_add_self le_rfl
  have bound c (u : c ∈ (L.stage R n).window z.L) : len ((S.free L.fits (q * z.period n) W).obj c) ≤ m / (q : ℕ) ^ Fintype.card ι := by
    have share (T) : (q : ℕ) ^ Fintype.card ι * f.share (q * T) c = f.share T c := by simp [Lines.share, mul_pow]; field_simp
    rw [S.len_free L.fits (l.within (l.isRow u) top more), le_div_iff₀' (by simp), ← mul_assoc, share]
    exact (mul_le_of_le_one_left (len_nonneg _) (l.within (l.isRow u) top le_rfl).share.2).trans (w.len_le (dom_of_window (window_mono top u)))
  obtain ⟨Z, u, v, near⟩ := h.near
  exact ⟨Q, has_iff.1 (h.has bound rfl (l.isSmall z.pos.2 le_add_self) k.kill k.thick), h.size bound, Z, u, v, fun c x y => (near c x y).imp_right fun h row =>
    h _ fun j o => ⟨k.flaw _ (mem_Icc.2 ⟨le_add_self, o⟩), l.defect_free_period_le w q (l.isRow_add row (Nat.add_le_add_left o.le _))⟩⟩

end Late
end Levels
end FormsAsCovers.Summit.Far.Line
