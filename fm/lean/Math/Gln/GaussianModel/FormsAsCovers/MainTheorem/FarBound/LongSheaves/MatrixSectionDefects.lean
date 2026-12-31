import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.StabilityConditions.FunctorImage
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.ImagesCokernels

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far.Long
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Slicing FormsAsCovers.Language Real Finset Transport Transport.Frame GenericFibreTheory.Rational
open FormsAsCovers.Shear (tw twAdd twZero)
open FormsAsCovers.Language.Thick (coh len_coh)
open FormsAsCovers.Tests.Mods (row)
open FormsAsCovers.Rate (Moves)
open FormsAsCovers.Rate.Fast (low mass_le_wide abs_proj)

theorem rank_ghost {C : Type*} [Category C] [Abelian C] [SemiLength C] {T : ShortComplex C} (h : T.Exact) {X Y} (u : X ⟶ T.X₂) (v : T.X₂ ⟶ Y) :
    rank (u ≫ v) ≤ rank (u ≫ T.g) + rank (T.f ≫ v) := by
  have := h.mono_cokernelDesc
  have a := rank_comp_mono (u ≫ cokernel.π T.f) (cokernel.desc T.f T.g T.zero)
  have b := rank_comp_le_left (u ≫ cokernel.π T.f) (cokernel.desc T.f (v ≫ cokernel.π (T.f ≫ v)) (by rw [← Category.assoc, cokernel.condition]))
  have c := rank_sylvester (u ≫ v) (cokernel.π (T.f ≫ v))
  simp only [Category.assoc, cokernel.π_desc] at a b c
  linarith [rank_of_epi (cokernel.π (T.f ≫ v)), len_cokernel (T.f ≫ v)]

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r k : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {σ : Stability (𝔸.Mod R)} {a g h q : G} {ε δ C : ℝ} {X Y Z E : 𝔸.Mod R} {I Q : ℕ → 𝔸.Mod R}

def rankAt (a b : G) (s : B) (X : 𝔸.Mod R) : ℝ := (row X a + row X b - lossAt a b s X) / 2

theorem hasSum_rankAt (a b s) (X : 𝔸.Mod R) : HasSum (fun j => rank ((coh j X).act a b s)) (rankAt a b s X) := by
  simpa [isoError_eq] using! (((hasSum_row X a).add (hasSum_row X b)).sub (hasSum_lossAt a b s X)).div_const 2

theorem rankAt_ghost {b s} (m : s ∈ 𝒜 (b - a)) (c u) : IsExt X Y Z → rankAt a c (u * s) Y ≤ rankAt a b s Z + rankAt b c u X := by
  rintro ⟨f, g, _, t⟩
  refine hasSum_le (fun j => ?_) (hasSum_rankAt ..) ((hasSum_rankAt ..).add (hasSum_rankAt ..))
  let F := Ordinary.spaces 𝔸 R [] j
  rw [← GrMod.act_comp _ m]
  exact (rank_ghost ((GrMod.exact_iff _).1 (F.map_distinguished_exact _ t) b) _ _).trans (add_le_add
    ((congrArg rank ((F.map g).comm a b s)).trans_le (rank_comp_le_right ..)) ((congrArg rank ((F.map f).comm b c u)).ge.trans (rank_comp_le_left ..)))

theorem exists_product (U : Submonoid B) {s : ℕ → B} (m : ∀ j, s j ∈ U ∧ s j ∈ 𝒜 g) (t : ∀ j < k, IsExt (I (j + 1)) (I j) (Q j)) (z : ∀ a, row (I k) a ≤ 0) (a) :
    ∃ u ∈ U, u ∈ 𝒜 (k • g) ∧ rankAt a (a + k • g) u (I 0) ≤ ∑ j ∈ range k, rankAt (a + j • g) (a + j • g + g) (s j) (Q j) := by
  induction k generalizing I Q s a with
  | zero => exact ⟨1, U.one_mem, by simpa using SetLike.one_mem_graded 𝒜, by grw [rankAt, z, z, ← (isSize_lossAt ..).nonneg]; simp⟩
  | succ k ih =>
    obtain ⟨u, p, q, l⟩ := ih (I := (I <| · + 1)) (fun j => m (j + 1)) (fun j l => t (j + 1) (by omega)) z (a + g)
    refine ⟨u * s 0, mul_mem p (m 0).1, succ_nsmul g k ▸ SetLike.mul_mem_graded q (m 0).2, ?_⟩
    simp only [sum_range_succ', succ_nsmul', ← add_assoc, zero_smul, add_zero]
    grw [rankAt_ghost (b := a + g) (by simpa using (m 0).2) _ _ (t 0 k.succ_pos), l, add_comm]

variable [Module ℝ G] {A : Rich 𝔸} {z : Fin (r + 1) → ℂ}

def rowCost (r : ℕ) (C : ℝ) : ℝ := C * (Frame.slope r + cost r 1)
def totalLossCostConstant (r : ℕ) (C : ℝ) : ℝ := cost r 1 * C * (24 + 10 * C * Frame.slope r * cost r 1)
def sumCost (r : ℕ) (C : ℝ) : ℝ := totalLossCostConstant r C * (lensCostConstant r C + (2 * rowCost r C + 1) * (2 * C ^ 2 + 1))

section
variable (f : IsSharp A h C z σ) (L : Lens A σ 0 ε q) (pos : 0 ≤ ε) (small : C * ε ≤ 1 / 24) (dom : Dom A (ε • h) a) (b : σ.Between (-(π / 4)) (1 / 4) X)
include f pos small dom b

theorem abs_row_le : |L.w * row (L.on X) a - σ.proj 0 X| ≤ rowCost r C * (ε * size h X) := by
  have C1 := f.one_le; have := pi_gt_three
  have one : ε ≤ 1 := by nlinarith
  have T := (f.turns pos dom).mono small
  have hi := T.above b.above; have lo := T.below b.below
  have sum : HasSum (fun n : ℤ => σ.rk (0 + n * π) ((tw 𝔸 R a).obj X)) (σ.proj 0 ((tw 𝔸 R a).obj X)) := by
    convert hasSum_single (0 : ℤ) (f := fun n : ℤ => σ.rk (0 + n * π) ((tw 𝔸 R a).obj X)) fun n ne => ?_
    · simpa using (σ.rk_eq_proj (θ := 0) ⟨hi.mono, lo.mono⟩).symm
    obtain l | l : (n : ℝ) ≤ -1 ∨ (1 : ℝ) ≤ n := by norm_cast; omega
    exacts [σ.rk_of_above hi (by nlinarith), σ.rk_of_below lo (by nlinarith)]
  have near := le_of_tendsto' (((hasSum_row (L.on X) a).mul_left L.w).sub sum).abs fun J => (abs_sum_le_sum_abs ..).trans (L.ranks X a J)
  grw [abs_sub_le _ (σ.proj 0 ((tw 𝔸 R a).obj X)), near, f.mass_le, size_tw f.ample.nef (dom.of_le f.ample.nef one),
    abs_tw_le f.ample (σ.proj_additive 0) (by positivity) (fun X => (abs_proj ..).trans (f.mass_le X)) pos one dom X, rowCost]
  linarith

theorem loss_le_lens (M : Moves 𝒜 .univ) (p : δ ∈ Set.Icc 0 ε) (d : Dom A (δ • h) g) (s) :
    loss h g s X ≤ totalLossCostConstant r C * (L.w * lossAt a (a + g) s (L.on X) + δ * size h X) := by
  have C1 := f.one_le; have := pi_gt_three; have n := f.ample.nef; have δ0 := p.1; have := Frame.slope_pos r; have := cost_twist_constant_pos r 1
  have one : ε ≤ 1 / 24 := by nlinarith
  have dom' := dom.of_le n (y := 1) (by linarith)
  obtain ⟨Θ, comm, same, tri, -⟩ := exists_cone (𝔸 := 𝔸) (R := R) M g s
  have T := (f.turns pos dom).mono small
  have T' := (f.turns pos (d.of_le n p.2)).mono small
  have U := turns_of_rk (f.rk_on M)
  have hi := T.above b.above; have lo := T.below b.below
  have rows X : row (Θ X) a = lossAt a (a + g) s X := by
    have := same 0 ((tw 𝔸 R a).obj X)
    rw [← (isSize_size 0).iso (comm.tw a X).some, size_eq_sum, loss_eq_sum] at this
    simpa [lossAt_tw, add_comm g, Nat.cast_add_one_ne_zero, Tests.Mods.row_tw] using this
  have seen := (abs_le.1 (L.abs_le (Θ X) a (-1))).1
  have w0 := L.pos
  grw [len_le_row, Lens.on, (isSize_row a).shift, (isSize_row a).iso (comm.apply L.V X).some, rows, ← (isSize_lossAt ..).shift _ L.j, ← Lens.on,
    σ.rk_iso (comm.tw a X).some, σ.mass_iso (comm.tw a X).some] at seen
  set X' := (tw 𝔸 R a).obj X
  have top : σ.below (-(π / 3) + π / 2) (Θ X') := (tri X').below₃ (U.below lo).mono ((U.below (T'.below lo)).of_iso (M.onTw g X')).mono
  have bot : σ.above (-(π / 3) - π) (Θ X') := (tri X').above₃ (U.above hi).mono ((U.above (T'.above hi)).of_iso (M.onTw g X')).mono
  have pr φ : |σ.proj φ (Θ X')| ≤ C * Frame.slope r * (δ * (cost r 1 * size h X)) := by
    have add := σ.proj_additive φ
    rw [← sub_eq_of_eq_add' (add (tri X')), f.proj_on, f.proj_on, add.iso (twZero rfl X')]
    grw [abs_tw_le f.ample add (by positivity) (fun X => (abs_proj ..).trans (f.mass_le X)) δ0 (by linarith [p.2]) d X', size_tw n dom']
  have part := bot.between_lo (-(π / 3) - π / 3)
  have sector := σ.mass_mul_cos_le (θ := -π) (w := π / 3) part.mono (by linarith)
  grw [cos_pi_div_three, ← σ.rk_eq_proj part.mono, σ.rk_lo_le] at sector
  have key : σ.mass (Θ X') ≤ 24 * (L.w * lossAt a (a + g) s (L.on X)) + 10 * (C * Frame.slope r * (δ * (cost r 1 * size h X))) := by
    have := mass_le_wide top
    simp only [low, Int.cast_neg, Int.cast_one, neg_one_mul, zero_add] at this seen
    linarith [abs_le.1 (pr (-(π / 3))), abs_le.1 (pr (-(π / 3) - π / 2)), mul_le_mul_of_nonneg_right one (σ.mass_nonneg (Θ X'))]
  have := size_nonneg h X; have := (isSize_lossAt a (a + g) s).nonneg (L.on X)
  grw [← (isSize_loss h g s).iso (twAdd (add_neg_cancel a) X ≪≫ twZero rfl X), loss_tw n dom'.neg, ← same, f.le_mass, key, totalLossCostConstant, ← sub_nonneg]
  ring_nf; positivity

end

theorem sum_loss_le (f : IsSharp A h C z σ) (M : Moves 𝒜 .univ) {y β} (i : AreImages σ E y k β I Q) (last : IsZero (I k)) (U : Submonoid B) {s : ℕ → B}
    (m : ∀ j, s j ∈ U ∧ s j ∈ 𝒜 g) (k0 : 0 < k) (pos : 0 < ε) (small : C * ε ≤ 1 / 24) (d : Dom A ((ε / k) • h) g) :
    ∑ j ∈ range k, loss h g (s j) (Q j) ≤ sumCost r C * (thin U h (k • g) E + ε * size h E) := by
  have C1 := f.one_le; have := pi_gt_three; have := Frame.slope_pos r; have := cost_twist_constant_pos r 1; have := cost_twist_constant_pos r r; have := size_nonneg h E
  have one : ε ≤ 1 := by nlinarith
  obtain ⟨L⟩ := f.lens (θ := 0) (by simp) pos one_pos
  have w0 := L.pos
  have dom {j : ℕ} (l : j ≤ k) : Dom A (ε • h) (j • g) := Dom.of_le (x := j / k * ε) f.ample.nef (d.smul j.cast_nonneg).congr
    (mul_le_of_le_one_left pos.le (div_le_one_of_le₀ (mod_cast l) k.cast_nonneg))
  have less : ε / k ≤ ε := div_le_self pos.le (mod_cast k0)
  obtain ⟨u, p, q, le⟩ := exists_product U m (I := (L.on <| I ·)) (Q := (L.on <| Q ·)) (k := k) (fun j l => L.ext (i.step j l).1) 
    (fun a => nonpos_of_mul_nonpos_right ((L.row_le _ a).trans_eq (by rw [σ.isNorm.zero ((tw 𝔸 R a).map_isZero last), mul_zero])) w0) 0
  have ends {j} (l : j ≤ k) := (abs_le.1 (abs_row_le f L pos.le small (dom l) (X := E) (i.zero ▸ (i.narrow 0 k0.le).mono (by linarith) i.le))).1
  have each j (l : j ∈ range k) : loss h g (s j) (Q j) ≤ totalLossCostConstant r C * (2 * σ.proj 0 (Q j) + (2 * rowCost r C + 1) * ε * (C * σ.mass (Q j)) -
      2 * L.w * rankAt (j • g) (j • g + g) (s j) (L.on (Q j))) := by
    rw [mem_range] at l
    have b := (i.between l).mono le_rfl i.le
    have x := (abs_le.1 (abs_row_le f L pos.le small (dom l.le) b)).2
    have y := (abs_le.1 (abs_row_le f L pos.le small (dom l) b)).2
    refine (loss_le_lens f L pos.le small (dom l.le) b M ⟨by positivity, less⟩ d _).trans (mul_le_mul_of_nonneg_left ?_ (by unfold totalLossCostConstant; positivity))
    have : 0 ≤ rowCost r C := by unfold rowCost; positivity
    rw [succ_nsmul] at y
    grw [← f.le_mass, rankAt]; linarith [mul_le_mul_of_nonneg_right less (size_nonneg h (Q j))]
  have sum := i.sum (σ.proj_additive 0) le_rfl
  have mass := i.sum_mass le_rfl
  rw [(σ.proj_additive 0).zero last, sub_zero] at sum mass
  grw [le_of_abs_le (abs_proj σ 0 E), f.mass_le] at mass
  have whole := (L.below f M one E).loss u pos.le one (dom le_rfl)
  have : 0 ≤ lensCostConstant r C := by unfold lensCostConstant; positivity
  have r0 : 0 ≤ rowCost r C := by unfold rowCost; positivity
  grw [← lossAt_le_loss, loss_le_thin (U := U) p q] at whole
  grw [sum_le_sum each, ← mul_sum, sumCost, mul_assoc (totalLossCostConstant r C)]
  refine mul_le_mul_of_nonneg_left ?_ (by unfold totalLossCostConstant; positivity)
  have first := ends k0.le
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, zero_add, zero_smul, i.zero] at le first ⊢
  have := thin_nonneg U h (k • g) E
  grw [sum, mass, ← le, rankAt]
  linarith [ends le_rfl, show 0 ≤ (2 * rowCost r C + 1) * (2 * C ^ 2 + 1) * thin U h (k • g) E + ε * size h E by positivity]

end FormsAsCovers.Summit.Far.Long
