import Gln.GaussianModel.FormsAsCovers.HallTheorem.Angles.ProductOfLines.Main
import Gln.GaussianModel.FormsAsCovers.HallTheorem.Angles.ProductOfLines.TopDegreeMonomial

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Hall.Angles.OnLines

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large RamanujanBound.Symmetric Real FormsAsCovers.Hall.Angles.Free

variable {r : ℕ} [NeZero r]

section

variable {R : Type} [Ring R]

variable (r R) in
theorem exists_trace : ∃ j, j ≫ component R (stair r) = 𝟙 _ := by
  classical
  obtain ⟨s, h⟩ : ∃ s : ∀ b : RamanujanBound.Symmetric.Descent (1 : Fin r → ℤ), GrMod.twistF (spaceDeg r) (ModuleCat.{0} R) (stair r).deg ⟶ GrMod.twistF _ _ b.deg,
    s (stair r) = 𝟙 _ := ⟨Pi.single _ _, Pi.single_eq_same ..⟩
  have l (E) := componentsLimit (R := R) (e := (1 : Fin r → ℤ)) E (by simp)
  have ex (E) : ∃ j, ∀ b, j ≫ (component R b).app E = (s b).app E := ⟨_, Fan.IsLimit.fac (l E) fun b => (s b).app E⟩
  choose j e using ex
  refine ⟨⟨j, fun E F f => Fan.IsLimit.hom_ext (l F) _ _ fun b => ?_⟩, .trans (NatTrans.ext (funext fun E => e E _)) h⟩
  rw [fan_mk_proj, Category.assoc, Category.assoc, (component R b).naturality, e, reassoc_of% e, NatTrans.naturality]

variable (j : GrMod.twistF (spaceDeg r) (ModuleCat.{0} R) r ⟶ (lines r).toSpace.coind R ⋙ GrMod.twistF _ _ 1 ⋙ (lines r).toSpace.res R)

def traceAt (c : ℤ) : GrMod.eval (spaceDeg r) (ModuleCat.{0} R) (c + r) ⟶ (lines r).toSpace.coind R ⋙ GrMod.eval _ _ ((lines r).toSpace.deg c + 1) :=
  Functor.whiskerRight j (GrMod.eval _ _ c)

variable [BigLength R]

def upMap (c : ℤ) : O (lines r) R ((lines r).toSpace.deg c + 1) ⟶ O (space r) R (c + r) ⋙ FinPart.map (up r R) :=
  mateO (Φ := up r R) (traceAt j c) (by unfold up; exact deriveOf (space r) (lines r) ((lines r).toSpace.coind R))

theorem le_hrank_upMap (h : j ≫ component R (stair r) = 𝟙 _) (c) (W : Val R) : elen W.obj ≤ hrank ((upMap j c).app W).hom ((lines r).toSpace.deg c + 1) 0 := by
  let f := (mate (traceAt j c)).app W.obj
  let g := ((lines r).toSpace.res R).map ((GrMod.twistF _ _ 1).map f) ≫ (component R (stair r)).app _
  have u := (good_iff.1 (((lines r).toSpace.good_res_iff (a' := c)).2 (good_twist.2 (Cells.good W.obj (le_add_ρ (lines r) (le_refl (_ + 1))))))).1
  have v := (good_iff.1 (good_twist.2 (Cells.good W.obj (le_add_ρ (space r) (le_refl (c + r)))))).1
  have e : gen _ _ W.obj ≫ g.app c = gen _ (c + r) W.obj :=
    (gen_lift_assoc (M := ((lines r).toSpace.coind R).obj _) ..).trans ((_ ≫= GrMod.congr_app (NatTrans.congr_app h _) c).trans (Category.comp_id _))
  calc elen W.obj = erank (gen _ _ W.obj ≫ g.app c) := ((congrArg erank e).trans (imageLength_of_mono (gen _ (c + r) W.obj))).symm
    _ ≤ hrank (((space r).of R).map g) c 0 := (imageLength_comp_le_right ..).trans (@hrank_of_map_eq_imageLength _ _ _ _ _ _ _ _ _ _ _ (space r) _ _ _ _ _ g c (@IsIso.epi_of_iso _ _ _ _ _ u) (@IsIso.mono_of_iso _ _ _ _ _ v)).ge
    _ ≤ hrank (((lines r).of R).map f) ((lines r).toSpace.deg c + 1) 0 := by
      have a := hrank_congr (((lines r).twistOf R 1).app _) (((lines r).twistOf R 1).app _) (((lines r).twistOf R 1).hom.naturality f)
      have b := hrank_congr (((lines r).toSpace.pushOf R).app _) (((lines r).toSpace.pushOf R).app _)
        (((lines r).toSpace.pushOf R).hom.naturality ((GrMod.twistF _ _ 1).map f))
      rw [Functor.map_comp]
      exact (hrank_comp_le_left ..).trans_eq ((b c 0).symm.trans ((Hom.hrank_push ..).trans ((a ..).symm.trans (hrank_twist ..))))
    _ = _ := (hrank_comp_iso ..).symm

theorem isIso_upMap (h : j ≫ component R (stair r) = 𝟙 _) (c W) : IsIso ((upMap j c).app W) := by
  obtain ⟨Z, _, t⟩ := IsTri.cone ((upMap j c).app W)
  refine t.isIso_left.2 (FinPart.isZero_iff.2 (Lines.Box.isZero (c := c) fun a m n => ?_))
  obtain ⟨e, rfl⟩ := add_left_surjective ((lines r).toSpace.deg c) a
  have he (i) : e i = 0 ∨ e i = 1 := by simpa using Lines.mem_box.1 m i
  have s (n) := hrank_up_eq_sum (𝟙 ((O (space r) R (c + r)).obj W).obj) (Lines.mem_box.2 he) c n (a := (lines r).toSpace.deg c + e) (by simp)
  rw [CategoryTheory.Functor.map_id] at s
  have z (b : RamanujanBound.Symmetric.Descent e) (k : b.deg ≠ r) (n) : ((O (space r) R (c + r)).obj W).obj.hl (c + b.deg) n = 0 := by
    have : IsEmpty (Mon (fun _ : Fin (r + 1) => (1 : ℤ)) (c + r) (c + b.deg)) :=
      ⟨fun m => k (add_left_cancel (m.2.eq (show c + b.deg ≤ c + r by simpa using b.mem.2))).symm⟩
    rw [cohomologyLength_O_eq_ite W (by simpa using b.mem.1), Fintype.card_eq_zero]; simp
  obtain rfl | k := eq_or_ne e 1
  · have y (n) := (s n).trans (Fintype.sum_eq_single (stair r) fun b k => z b (fun h => k (RamanujanBound.Symmetric.Descent.ext h (eq_stair he b h).2)) n)
    have x (n) : ((O (lines r) R ((lines r).toSpace.deg c + 1)).obj W).obj.hl ((lines r).toSpace.deg c + 1) n =
        ((O (space r) R (c + r)).obj W).obj.hl (c + r) n := by
      obtain rfl | k := eq_or_ne n 0
      · rw [cohomologyLength_O_self, cohomologyLength_O_self]
      · rw [cohomologyLength_O_of_ne_zero W (le_add_ρ _ le_rfl) k, cohomologyLength_O_of_ne_zero W (le_add_ρ _ le_rfl) k]
    have f (n) := (hrank_le_src ((upMap j c).app W).hom ((lines r).toSpace.deg c + 1) n).antisymm (by
      obtain rfl | k := eq_or_ne n 0
      exacts [(cohomologyLength_O_self W).trans_le (le_hrank_upMap j h c W), (cohomologyLength_O_of_ne_zero W (le_add_ρ _ le_rfl) k).trans_le zero_le])
    have := (homology_length_cone t _ n).trans (congrArg _ ((y n).trans (x n).symm))
    rw [f, f, ENNReal.add_left_inj (cohomologyLength_ne_top₂ ((O ..).obj W).2 _ _)] at this
    exact (ENNReal.add_left_inj (cohomologyLength_ne_top₂ ((O ..).obj W).2 _ _)).1 (this.trans (zero_add _).symm)
  · obtain ⟨i, o⟩ := Function.ne_iff.1 k
    exact nonpos_iff_eq_zero.1 ((homology_length_cone_le t.isExt _ n).trans (add_eq_zero.2 ⟨(s n).trans
      (Finset.sum_eq_zero fun b _ => z b (fun h => k (eq_stair he b h).1) n), vanishes_O _ W i _ (by simp [(he i).resolve_right o]) _⟩).le)

variable (R) in
theorem exists_up {a b : ℤ} {a' b' : Fin r → ℤ} (h : ∀ i, a' i = a - r + 1) (k : ∀ i, b' i = b - r + 1) :
    ∃ (e : O (lines r) R a' ⟶ O (space r) R a ⋙ FinPart.map (up r R)) (e' : O (lines r) R b' ⟶ O (space r) R b ⋙ FinPart.map (up r R)),
      (∀ W, IsIso (e.app W)) ∧ (∀ W, IsIso (e'.app W)) ∧ ∀ x ∈ spaceDeg r (b - a), ∀ W,
      (timesO _ R (psi r x) _ _).app W ≫ e.app W = e'.app W ≫ (FinPart.map (up r R)).map ((timesO _ R x _ _).app W) := by
  obtain ⟨a, rfl⟩ : ∃ c : ℤ, c + r = a := add_right_surjective ..
  obtain ⟨b, rfl⟩ : ∃ c : ℤ, c + r = b := add_right_surjective ..
  obtain rfl : a' = (lines r).toSpace.deg a + 1 := funext (by simpa using h)
  obtain rfl : b' = (lines r).toSpace.deg b + 1 := funext (by simpa using k)
  obtain ⟨j, h⟩ := exists_trace r R
  refine ⟨_, _, isIso_upMap j h a, isIso_upMap j h b, fun x m => times_mateO (Φ := up r R) (traceAt j a) (traceAt j b) _ fun E => ?_⟩
  exact (((j.app E).comm a b x).trans (_ ≫= GrMod.restrict_act _ _ (lines r).toSpace.mem (((lines r).toSpace.coindObj E).twist 1)
    (by rwa [add_sub_add_right_eq_sub] at m))).symm

theorem corank_up (G : RankFn ((lines r).Mod R)) (d : ℤ) :
    corank d .X (G.comap (FinPart.map (up r R))) = corank (fun _ => d - r + 1) (fun i => psi r (.X i)) G :=
  have ⟨e, e', i, j, h⟩ := exists_up R (a := d) (b := d + (space r).h) (b' := (fun _ : Fin r => d - r + 1) + (lines r).h) (fun _ => rfl) fun _ => by simp; ring
  corank_comap G _ e e' i j fun i => h _ (by rw [add_sub_cancel_left]; exact (space r).mem i)

theorem fits_up {G : RankFn ((lines r).Mod R)} (h : Fits G) : Fits (G.comap (FinPart.map (up r R))) := by
  refine ⟨fun Y z => (G.comap_dim ..).trans (h.low _ fun b l j m => ?_), fun a W l j m => ?_⟩
  · have := Cells.spread (Y := ((up r R).obj Y.obj)⟦(-1 : ℤ)⟧) (d := 1) (fun b u v j p => ?_) b (by simpa) (j + 1) (by omega)
    · simpa using this
    rw [cohomologyLength_shift₂, hl, ← CategoryTheory.Functor.map_id, hrank_up_eq_sum (e := b) _ (Lines.mem_box.2 fun i => ?_) 0 _ (by simp)]
    · exact Finset.sum_eq_zero fun b _ => z _ (by simpa using b.mem.1) _ (by omega)
    · have a := u i; have b := v i; simp at a b; omega
  obtain ⟨e, -, _, -⟩ := exists_up (r := r) R (a := a) (b := a) (fun _ => rfl) fun _ => rfl
  rw [G.comap_dim]
  exact (G.dim_iso (((FinPart.map (up r R)).commShiftIso j).app _ ≪≫ (shiftFunctor _ j).mapIso (asIso (e.app W)).symm)).trans
    (h.free _ W (fun _ => show _ ≤ (0 : ℤ) by have := NeZero.pos r; omega) j m)

end

theorem point_right (s : Scale r) (h : -s.b₀ ≤ s.v) : r * (Lines.low s.point + π) ≤ 1 / 2 := by
  have p := s.pos
  have l := s.le
  have one : (1 : ℝ) ≤ r := mod_cast NeZero.one_le
  have half : 512 * r * (r + 1) / s.ε ≤ Scale.half r s.ε := by
    rw [Scale.half, Nat.cast_succ]
    exact le_trans (by gcongr; nlinarith) (Nat.lt_floor_add_one _).le
  have big : 1 ≤ r * (r + 1) / s.ε := (one_le_div p).2 (by nlinarith)
  have v : (0 : ℝ) ≤ s.v + 1 := by positivity
  obtain ⟨z, e⟩ : ∃ z, (-1 : ℝ) +ᵥ s.point = z := ⟨_, rfl⟩
  have k : r * z.im ≤ 1 / 2 * z.re := by
    rw [← e, UpperHalfPlane.vadd_im, UpperHalfPlane.vadd_re]
    show r * (64 * (r + 1) * (s.v + 1) / s.ε) ≤ 1 / 2 * (-1 + (s.b₀ + Scale.half r s.ε * (s.v + 1) : ℝ))
    have a := mul_le_mul_of_nonneg_right half v
    have b := mul_le_mul_of_nonneg_right big v
    have c : (-s.b₀ : ℝ) ≤ s.v := mod_cast h
    linear_combination a / 2 + 192 * b + c / 2 + 383 / 2 * v
  have q : 0 < z.re := by nlinarith [z.im_pos]
  have := le_tan (Lines.top_nonneg z) (Complex.arg_lt_pi_div_two_iff.2 (.inl q))
  rw [neg_vadd_eq_iff.1 e, Lines.low_vadd, sub_add_cancel]
  grw [this]
  rw [Lines.top, Complex.tan_arg, ← mul_div_assoc]
  exact (div_le_iff₀ q).2 k

variable (F : Type) [GaussianFoundations.Laurent.OpField F] [Algebra ℚ F] [IsHard (GaussianFoundations.Laurent.lin F)] {J : Type 1} (R : J → Type) [∀ j, Ring (R j)] [∀ j, Algebra ℚ (R j)]
  [∀ j, BigLength (R j)] [∀ j, Split (R j)] [∀ j, Acts F (Val (R j))] (s : Scale r) (h : -s.b₀ ≤ s.v) {θ : ℝ} (l : |θ| ≤ 1) {d : ℤ} (neg : d < 0)

include h l neg

theorem explicit_up : (∀ j, Fits (((s.lines (R j)).rankFn θ).comap (FinPart.map (up r (R j))))) ∧
    Explicit F fun j => corank d .X (((s.lines (R j)).rankFn θ).comap (FinPart.map (up r (R j)))) := by
  rw [abs_le] at l
  obtain ⟨f, e⟩ := explicit_stab F R (r := r) (z := s.point) (θ := θ) (by linarith [point_right s h, pi_gt_three, l.1]) (by linarith [pi_gt_three, l.2])
  simp only [corank_up]
  exact ⟨fun j => fits_up (f j), e _ (fun _ => by have := NeZero.pos r; simp; omega) _ fun i => psi_X i ▸ elementary_mem ..⟩

theorem explicit_twist {n : ℤ} (p : 0 ≤ n) :
    (∀ j, IsGood d ((((s.lines (R j)).rankFn θ).comap (FinPart.map (up r (R j)))).comap (FinPart.map ((space r).twist (R j) n)))) ∧
    Explicit F fun j => corank d .X ((((s.lines (R j)).rankFn θ).comap (FinPart.map (up r (R j)))).comap (FinPart.map ((space r).twist (R j) n))) := by
  obtain ⟨f, e⟩ := explicit_up F R s h l (d := d - n) (by omega)
  exact ⟨fun j => ((f j).twist p).isGood neg, by simpa only [corank_twist] using e⟩

end FormsAsCovers.Hall.Angles.OnLines
