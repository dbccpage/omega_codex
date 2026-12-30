import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.Value.WideComplexRows
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.Value.Offset
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.Value.Chord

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
open Product (back)

section
variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {R : Type} [Ring R] [BigLength R]
  (U V : GrMod 𝒜 (Spaces R))

theorem len_sum_obj (a) : len ((U ⊞ V).obj a) = len (U.obj a) + len (V.obj a) :=
  isAdditive_len.comp (GrMod.eval _ _ a) _ (ShortComplex.Splitting.ofHasBinaryBiproduct U V).shortExact

theorem isoError_sum_le (a b s) : isoError ((U ⊞ V).act a b s) ≤ isoError (U.act a b s) + isoError (V.act a b s) := by
  have := rank_frobenius ((biprod.inl (X := U) (Y := V)).app a) ((U ⊞ V).act a b s) ((biprod.snd (X := U) (Y := V)).app b)
  rw [GrMod.Hom.comm, ← GrMod.Hom.comm, rank_comp_mono (U.act a b s), rank_epi_comp _ (V.act a b s), ← GrMod.comp_app_assoc, biprod.inl_snd, GrMod.zero_app, zero_comp,
    RamanujanBound.rank_zero] at this
  simp only [isoError_eq_sub, len_sum_obj]; linarith

variable {U V}

theorem act_sum_zero {a b s} (u : U.act a b s = 0) (v : V.act a b s = 0) : (U ⊞ V).act a b s = 0 := by
  rw [← Category.comp_id ((U ⊞ V).act a b s), ← GrMod.id_app, ← biprod.total, GrMod.add_app, Preadditive.comp_add, GrMod.comp_app, GrMod.comp_app, ← Category.assoc,
    ← Category.assoc, GrMod.Hom.comm, GrMod.Hom.comm, u, v]
  simp

theorem inexact_square {W} {x y : U ⟶ V} {x' y' : V ⟶ W} {a η} (ker : ∀ {O} (φ : O ⟶ _), φ ≫ x.app a = 0 → φ ≫ y.app a = 0 → rank φ ≤ η)
    (coker : ∀ {O} (φ : _ ⟶ O), rank φ ≤ rank (x'.app a ≫ φ) + rank (y'.app a ≫ φ) + η) (size : 2 * len (V.obj a) ≤ len (U.obj a) + len (W.obj a) + η) :
    inexact ((biprod.lift x y).app a) ((biprod.desc y' (-x')).app a) ≤ 5 * η := by
  have p := ker (kernel.ι ((biprod.lift x y).app a)) ((_ ≫= GrMod.congr_app (biprod.lift_fst x y) a).symm.trans ((kernel.condition_assoc ..).trans zero_comp))
    ((_ ≫= GrMod.congr_app (biprod.lift_snd x y) a).symm.trans ((kernel.condition_assoc ..).trans zero_comp))
  have q := coker (cokernel.π ((biprod.desc y' (-x')).app a))
  have z {s : V ⟶ W} (j) (e : j ≫ biprod.desc y' (-x') = s) : s.app a ≫ cokernel.π ((biprod.desc y' (-x')).app a) = 0 := by simp [← e]
  rw [z (s := y') biprod.inl (by simp), z (s := x') (-biprod.inr) (by simp), RamanujanBound.rank_zero, rank_of_epi, len_cokernel] at q
  rw [rank_of_mono, len_kernel] at p
  rw [inexact, len_sum_obj]; linarith

theorem inexact_sum (a) : inexact ((biprod.inl (X := U) (Y := V)).app a) ((biprod.snd (X := U) (Y := V)).app a) = 0 := by
  rw [inexact, len_sum_obj, rank_of_mono, rank_of_epi]; ring

theorem exists_koszul {G' B' S' : Type} [AddCommGroup G'] [DecidableEq G'] [Ring B'] [SetLike S' B'] [AddSubgroupClass S' B'] {𝒜' : G' → S'} [GradedRing 𝒜'] (δ : G' →+ G)
    (ρ : B' →+* B) (mem : ∀ g, ∀ x ∈ 𝒜' g, ρ x ∈ 𝒜 (δ g)) (W : GrMod 𝒜 (Spaces R)) (x y : Subring.center B) {g₁ g₂} (p : x.1 ∈ 𝒜 (g₂ - g₁)) (q : y.1 ∈ 𝒜 (g₂ - g₁)) (g₃) :
    letI V g := (W.twist g).restrict δ ρ mem
    ∃ (φ : V g₁ ⟶ V g₂ ⊞ V g₂) (ψ : _ ⟶ V g₃), φ ≫ ψ = 0 ∧ ∀ (a) {η},
      (∀ {O} (φ : O ⟶ _), φ ≫ W.act (δ a + g₁) (δ a + g₂) x = 0 → φ ≫ W.act (δ a + g₁) (δ a + g₂) y = 0 → rank φ ≤ η) →
      (∀ {O} (φ : _ ⟶ O), rank φ ≤ rank (W.act (δ a + g₂) (δ a + g₃) x ≫ φ) + rank (W.act (δ a + g₂) (δ a + g₃) y ≫ φ) + η) →
      2 * len (W.obj (δ a + g₂)) ≤ len (W.obj (δ a + g₁)) + len (W.obj (δ a + g₃)) + η → inexact (φ.app a) (ψ.app a) ≤ 5 * η := by
  let μ x g g' := (GrMod.restrictF _ δ ρ mem).map ((twistMultiplication 𝒜 _ x g g').app W)
  refine ⟨biprod.lift (μ x g₁ g₂) (μ y g₁ g₂), biprod.desc (μ y g₂ g₃) (-μ x g₂ g₃), ?_, fun a _ => inexact_square (x := μ x g₁ g₂) (y := μ y g₁ g₂) (x' := μ x g₂ g₃) (y' := μ y g₂ g₃)⟩
  rw [biprod.lift_desc, Preadditive.comp_neg, add_neg_eq_zero]
  exact GrMod.hom_ext fun a => (W.act_comp (by rwa [add_sub_add_left_eq_sub]) ..).trans
    ((congrArg _ (Subring.mem_center_iff.1 x.2 y)).trans (W.act_comp (by rwa [add_sub_add_left_eq_sub]) ..).symm)

theorem flaw_coh_le_of_irreg_le {r a η} {𝔸 𝔸' : Axes 𝒜 r} [Same 𝔸' 𝔸] {E : 𝔸'.Mod R} (l : ∀ k < r + 2, irreg E (a + k • 𝔸.h) ≤ η) : koszulHomologyLength₃ 𝔸 (coh 0 E) a ≤ 2 ^ (r + 1) * (r + 2) * η := by
  grw [defect_coh_le_sum_irreg, sum_le_card_nsmul _ _ η fun k m => l k (mem_range.1 m), mul_assoc]; simp

theorem irreg_congr {B' S' : Type} [Ring B'] [SetLike S' B'] [AddSubgroupClass S' B'] {𝒜' : G → S'} [GradedRing 𝒜'] {r} {𝔸 : Axes 𝒜 r} {𝔸' : Axes 𝒜' r} {E : 𝔸.Mod R}
    {E' : 𝔸'.Mod R} {a b} (h : ∀ j, E.obj.hl a j = E'.obj.hl b j) : irreg E a = irreg E' b :=
  have e j : len ((coh j E).obj a) = len ((coh j E').obj b) := by simp only [Language.Thick.len_coh, h]
  congrArg₂ (· - ·) ((hasSum_row ..).unique (by simpa only [e] using hasSum_row E' b)) (e 0)

variable {r N : ℕ} {l : Stage r} {M : l.Mod} {a η : ℝ} {t : l.Cx → ℝ} {σ : l.Mod → ℝ}

theorem IsTestValue.mono {N'} (h : IsTestValue l N a t σ) (pos : 0 ≤ a) (one : 1 ≤ N) (le : N ≤ N') : IsTestValue l N' a t σ :=
  have sub := Icc_subset_Icc_right (a := 1) le; have first := left_mem_Icc.2 (one.trans le)
  have more {η} (p : 0 ≤ η) : a * (N * η) ≤ a * (N' * η) := by gcongr
  ⟨h.sum, fun f k => (h.near f (k · <| sub ·)).trans (more ((isoError_nonneg _).trans (k 1 first))),
    fun q k => (h.rows q (k · <| sub ·)).trans (more ((Frame.irreg_nonneg ..).trans (k 1 first))),
    fun f g z u v w k => (h.add f g z (u.mono le le_rfl) (v.mono le le_rfl) (w.mono le le_rfl) (k · <| sub ·)).trans (more (koszulHomologyLength_nonneg₂.trans (u.flaw 1 first)))⟩

theorem IsTestValue.abs_le (h : IsTestValue l N a t σ) (k : ∀ n ∈ Icc 1 N, len (M.obj (n • l.h)) ≤ η) : |σ M| ≤ a * (N * η) := by
  simpa [h.sum] using h.near (η := η) (biprod.inl (X := M) (Y := M)) fun n m => by rw [isoError_eq_sub, rank_of_mono, len_sum_obj]; linarith [k n m]

theorem IsTestValue.of_rows (h : IsTestValue l N a t σ) {Q} (q : l.κ.Has l.h Q) (e : coh 0 Q ≅ M) (k : ∀ n ∈ Icc 1 N, irreg Q (n • l.h) ≤ η) : |σ M - t Q| ≤ a * (N * η) := by
  have := h.near e.hom fun n _ => (isoError_eq_zero_iff.2 inferInstance).le
  rw [mul_zero, mul_zero, abs_nonpos_iff, sub_eq_zero] at this
  exact this ▸ h.rows q k

end

theorem abs_corners_le {ι : Type} [Fintype ι] [DecidableEq ι] {K K' T x y α β γ : ℝ} {u v : (ι → Bool) → ℝ} (pos : 0 < K) (e : K' = K) (p : |x - y| ≤ α)
    (q : |x - (T / K') ^ Fintype.card ι * ∑ s, (∏ i, bif s i then -1 else 1) * v s| ≤ β) (r : ∀ s, |u s - T ^ Fintype.card ι * v s| ≤ γ) :
    |K ^ Fintype.card ι * y - ∑ s, (∏ i, bif s i then -1 else 1) * u s| ≤ K ^ Fintype.card ι * (α + β) + 2 ^ Fintype.card ι * γ := by
  refine (abs_sub_le _ (K ^ Fintype.card ι * ((T / K') ^ Fintype.card ι * ∑ s, (∏ i, bif s i then -1 else 1) * v s)) _).trans (add_le_add ?_ ?_)
  · grw [← mul_sub, abs_mul, abs_sub_le y x, abs_sub_comm y, p, q, abs_of_pos (by positivity)]
  rw [← mul_assoc, ← mul_pow, e, mul_div_cancel₀ _ pos.ne', mul_sum, abs_sub_comm, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_card_nsmul _ _ γ fun s _ => ?_).trans (by simp))
  rw [mul_left_comm, ← mul_sub, abs_mul, abs_prod, prod_eq_one fun i _ => by cases s i <;> simp, one_mul]; exact r s

variable {P P' ι R : Type} [Divisors P] [Divisors P'] [Nonempty P] [Fintype ι] [DecidableEq ι] [Ring R] [Algebra ℚ R] [BigLength R] {d d' n n' : ℕ} {X : Summit.Model P d}
  {X' : Summit.Model P' d'} {f : Product ι X X'} {H : (convex P).Convex} {H' : (convex P').Convex} {Y : X'.Over} {Q : (Y.wide.axes H').Mod R} {m η : ℝ} {g : Deg H'}

namespace Levels
variable {L : Levels f.lines H H'} {z : Sizes d d' (Fintype.card ι)} {a : ℝ} {t : (X'.self.all.axes H').Mod R → ℝ} {σ : (L.stage R n).Mod → ℝ}

section
variable {Y : X.Over} {S : Shift f.lines Y} {U V W : WideMod Y H R} {M : ℕ}

theorem IsRegular.double (w : L.IsRegular S M W m η) : L.IsRegular S M W (m + m) (η + η) ∧ L.IsRegular S M (W ⊞ W) (m + m) (η + η) :=
  ⟨⟨w.exact.imp fun _ => .imp_right fun h a d => le_add_of_le_of_nonneg (h a d) w.nonneg.2, fun d => le_add_of_le_of_nonneg (w.len_le d) w.nonneg.1, w.thick, w.kill⟩,
    w.exact.imp fun _ => .imp_right fun h a d => defect_biprod.trans_le (add_le_add (h a d) (h a d)), fun d => (len_sum_obj ..).trans_le (add_le_add (w.len_le d) (w.len_le d)),
    fun p => (w.thick (half_pos p)).mono fun _ h a d => (isoError_sum_le ..).trans ((add_le_add (h a d) (h a d)).trans_eq (add_halves _)),
    fun y m a c => act_sum_zero (w.kill y m a c) (w.kill y m a c)⟩

theorem Late.second_le (l : L.Late z n) (k : IsTestValue (L.stage R n) z.N a t σ) (u : L.IsRegular S z.M U m η) (v : L.IsRegular S z.M V m η) (w : L.IsRegular S z.M W m η)
    (φ : U ⟶ V ⊞ V) (ψ : V ⊞ V ⟶ W) (zero : φ ≫ ψ = 0) {e} (pos : 0 ≤ e) (ex : ∀ j ∈ Icc 1 z.N, inexact (φ.app (j • L.fits.mid L.h)) (ψ.app (j • L.fits.mid L.h)) ≤ e) :
    |2 * σ (S.free L.fits (z.period n) V) - σ (S.free L.fits (z.period n) U) - σ (S.free L.fits (z.period n) W)| ≤ 2 * (a * (z.N * (z.error n (m + m) (η + η) + e))) := by
  have fair {W : WideMod Y H R} (w : L.IsRegular S z.M W (m + m) (η + η)) :=
    (l.freeModule_nearlyRegular w).mono (N := z.N) (le_add_right (Nat.le_mul_of_pos_left _ two_pos)) (le_add_of_nonneg_right pos)
  obtain ⟨m0, η0⟩ := u.nonneg
  have add {U V W : WideMod Y H R} (u v w) (φ : U ⟶ V) (ψ : V ⟶ W) (zero : φ ≫ ψ = 0) (ex : ∀ j ∈ Icc 1 z.N, inexact (φ.app (j • L.fits.mid L.h)) (ψ.app (j • L.fits.mid L.h)) ≤ e) :=
    k.add _ _ (S.freeMap_zero L.fits (T := z.period n) zero) (fair u) (fair v) (fair w) fun j mem =>
      have i := l.within_pol mem
      (S.inexact_free L.fits φ ψ i).trans_le (le_add_of_nonneg_of_le (by unfold Sizes.error; positivity)
        ((mul_le_mul_of_nonneg_left (by rw [map_nsmul, mid_pol]; exact ex j mem) i.share.1).trans (mul_le_of_le_one_left pos i.share.2)))
  have arith {u v w x b : ℝ} (p : |x - u - w| ≤ b) (q : |x - v - v| ≤ b) : |2 * v - u - w| ≤ 2 * b := by rw [abs_le] at p q ⊢; constructor <;> linarith only [p, q]
  exact arith (add u.double.1 v.double.2 w.double.1 φ ψ zero ex) (add v.double.1 v.double.2 v.double.1 biprod.inl biprod.snd biprod.inl_snd fun _ _ =>
    (inexact_sum ..).trans_le pos)

theorem abs_testExtension_free_le (k : IsTestValue (L.stage R n) z.N a t σ) (w : L.IsRegular S z.M W m η) (T) : |σ (S.free L.fits T W)| ≤ a * (z.N * m) :=
  k.abs_le fun _ mem => (S.len_free_le L.fits _).trans (w.len_le (dom_of_window (window_mono (by have := z.le; omega) (mem_window (l := L.stage R n) mem))))

end

theorem Holds.blind_testExtension {B σ} (h : L.Holds R n n' t B) (l : L.Late z n') (k : IsTestValue (L.stage R n') z.N (L.norm B n') t σ) :
    BlindSmallOnKilledModules (z.N + z.L - 1) (L.stage R n') (L.norm B n' * ((2 * z.N + 1) * z.L)) (1 / 2 ^ n) σ ((X'.self.all.cox H').form (((z.L : ℝ)⁻¹ * 4 ^ n') • L.fits.ends)) := by
  intro M η _ fair zero leak
  obtain ⟨⟨Q, q⟩, _, _⟩ := And.intro (z.bare (L.stage R n') M) z.pos
  obtain ⟨_, u, v, span⟩ := q.near
  have less := fair.mono (N := z.L) (by omega) le_rfl
  have has := q.has less.bounded.choose_spec rfl (l.isSmall z.pos.2 le_add_self) less.kill less.thick
  have near := k.span (η := z.L * η) has u v fun j m => (span _ (nsmul_mem (L.ample_pol n').nef j) (nef_sub (L.ample_pol n').nef (by have := mem_Icc.1 m; omega))).imp_right
    fun s => s η fun i _ => ⟨fair.flaw _ (mem_Icc.2 (by omega)), add_smul j i (L.stage R n').h ▸ fair.flaw _ (by rw [mem_Icc] at m ⊢; omega)⟩
  have kill := q.kill ((X'.self.all.cox H').form (((z.L : ℝ)⁻¹ * 4 ^ n') • L.fits.ends)) (((Dom.of_nef (A := X'.self.all.rich H') (h := L.pol n') (g := (4 ^ n' : ℝ) • L.fits.ends)
    (PointedCone.smul_mem _ (by simp) L.fits.convex_ends) (Set.mem_of_eq_of_mem (add_sub_cancel_right ..) L.ample.nef)).smul (x := (z.L : ℝ)⁻¹) (by simp)).congr rfl (smul_smul ..))
    fun _ _ => zero _
  have fac := form_le (X' := X') (a := ((z.L : ℝ)⁻¹ * 4 ^ n') • L.fits.ends) (b := (4 ^ n' : ℝ) • L.fits.ends) (smul_nonneg (a := (z.L : ℝ)⁻¹ * 4 ^ n') (by positivity) L.ends_nonneg)
    (smul_le_smul_of_nonneg_right (mul_le_of_le_one_left (pow_pos (four_pos (α := ℝ)) n').le z.L.cast_inv_le_one) L.ends_nonneg)
  have small := h.blind (has_iff.1 has) (Grand.GradedComplexes.Kills.of_dvd (Grand.GradedComplexes.kills_id.2 (congrArg (·.hom) kill)) (open scoped Grand.GradedComplexes in Dvd.intro_left _ fac))
  have a0 : 0 < L.norm B n' := div_pos h.pos (by simp)
  grw [show size (L.pol n') Q ≤ _ from q.size_ray fun j m => (le_div_iff₀' (by positivity)).2 (leak j (Icc_subset_Icc_right (by omega) m))] at small
  grw [← sub_add_cancel (σ M) (t Q), abs_add_le, near, small]; exact le_of_eq (by field_simp)

theorem dom_back {θ : ι → ℚ} (m : ∀ i, θ i ∈ Set.Icc 0 (4 ^ n / 2)) : Dom (X'.self.all.rich H') (L.wide n) (back L.fits θ) := by
  refine ((L.dom_offset (n := n) (c := fun e => bif e.2 then θ e.1 else 0) fun (i, b) => ?_).neg.mono (Set.mem_of_eq_of_mem (add_sub_cancel_left ..) (L.nef_up n))).congr rfl
    (by simp [back, Lines.Fits.offset, Fintype.sum_prod_type])
  cases b
  exacts [abs_zero.trans_le (by positivity), by simpa using (Rat.cast_le (K := ℝ)).2 ((abs_of_nonneg (m i).1).trans_le (m i).2)]

set_option maxHeartbeats 1000000 in
theorem IsWide.exists_square (h : L.IsWide z n Q m η) {g₁ g₂ g₃} (dom : ∀ g ∈ [g₁, g₂, g₃], Dom (X'.self.all.rich H') (L.wide n) g) {i} {c : ℚ} (p : 0 < c)
    (e : g₂ - g₁ = (c : ℝ) • L.fits.tip (i, true)) (e' : g₃ - g₂ = (c : ℝ) • L.fits.tip (i, true)) :
    ∃ (φ : rowsAt L.fits (coh 0 Q) g₁ ⟶ rowsAt L.fits (coh 0 Q) g₂ ⊞ rowsAt L.fits (coh 0 Q) g₂) (ψ : _ ⟶ rowsAt L.fits (coh 0 Q) g₃), φ ≫ ψ = 0 ∧
      ∀ j ∈ Icc 1 z.N, inexact (φ.app (j • L.fits.mid L.h)) (ψ.app (j • L.fits.mid L.h)) ≤ 5 * (4 * η) := by
  obtain ⟨φ, ψ, zero, k⟩ := exists_koszul (f.wideUp Y L.fits).deg _ (f.wideUp Y L.fits).alg_mem (coh 0 Q) (Y.wide.cen ((c : ℝ) • L.fits.tip (i, true)) 1)
    (Y.wide.cen ((c : ℝ) • L.fits.tip (i, true)) ⟨_, f.byTerms_central Y (Pi.single i c)⟩) (g₁ := g₁) (g₂ := g₂) (by rw [e]; exact of_mem ..) (by rw [e]; exact of_mem ..) g₃
  refine ⟨φ, ψ, zero, fun j l => ?_⟩
  have mem g m := mem_rows (z := z) (a := j • L.fits.mid L.h) ((Dom.of_abs L.nef_mid (x := j) (y := 2 * (z.M : ℕ))
    (by simpa using (Nat.cast_le (α := ℝ)).2 (show j ≤ 2 * (z.M : ℕ) by have := z.le; have := mem_Icc.1 l; omega))).congr rfl) (dom g m)
  generalize j • L.fits.mid L.h = a at mem
  simp only [List.forall_mem_cons] at mem
  obtain ⟨u, v, w, -⟩ := mem
  replace e := (add_sub_add_left_eq_sub _ _ ((f.wideUp Y L.fits).deg a)).trans e
  replace e' := (add_sub_add_left_eq_sub _ _ ((f.wideUp Y L.fits).deg a)).trans e'
  change (f.wideUp Y L.fits).deg a + _ ∈ _ at u v w
  refine k a (fun φ x y => (h.straight i).ker φ p u v e (by rw [by', e]; exact x) (by rw [by', e]; exact y)) (fun φ => ?_) ((h.straight i).len p u v w e e')
  have := (h.straight i).coker φ p v w e'
  rwa [by', by', e'] at this

theorem IsWide.chord_le (h : L.IsWide z n Q m η) (l : L.Late z n) (old : L.IsOld) (k : IsTestValue (L.stage R n) z.N a t σ) (pos : 0 ≤ a) (T) {θ : ι → ℚ}
    (mem : ∀ i, θ i ∈ Set.Icc 0 (4 ^ n / 2)) : letI φ θ := σ ((f.shift Y).free L.fits (z.period n) (rowsAt L.fits (coh 0 Q) (back L.fits θ))); letI η' := 2 ^ (d + 1) * (d + 2) * η
    |φ θ - chord (4 ^ n / 2) T φ ∅ θ| ≤ Fintype.card ι * (2 * (a * (z.N * (z.error n (m + m) (η' + η') + 5 * (4 * η))))) := by
  obtain ⟨m0, η0⟩ := h.nonneg
  refine abs_chord_le (φ := fun θ => σ ((f.shift Y).free L.fits (z.period n) (rowsAt L.fits (coh 0 Q) (back L.fits θ)))) (by positivity)
    (fun θ m => abs_testExtension_free_le k (h.regular old (dom_back m)) _) (fun θ m i x c p lo hi => ?_) mem
  obtain rfl | q := p.eq_or_lt
  · rw [add_zero, sub_zero, two_mul, add_sub_cancel_right, sub_self, abs_zero, Sizes.error]; positivity
  have dom y (k : y ∈ Set.Icc (x - c) (x + c)) := dom_back (L := L) (n := n) (θ := Function.update θ i y)
    ((Function.forall_update_iff θ fun _ x => x ∈ Set.Icc 0 (4 ^ n / 2)).2 ⟨⟨(sub_nonneg.2 lo).trans k.1, k.2.trans hi⟩, fun j _ => m j⟩)
  have sub y y' (e : y' - y = c) : back L.fits (Function.update θ i y) - back L.fits (Function.update θ i y') = (c : ℝ) • L.fits.tip (i, true) := by
    rw [back, back, neg_sub_neg, ← sum_sub_distrib, Fintype.sum_eq_single i fun j n => by simp [n], Function.update_self, Function.update_self, ← e]; module
  have u := dom (x + c) ⟨by linarith only [p], le_rfl⟩
  have v := dom x ⟨by linarith only [p], by linarith only [p]⟩
  have w := dom (x - c) ⟨le_rfl, by linarith only [p]⟩
  obtain ⟨φ, ψ, zero, ex⟩ := h.exists_square (List.forall_mem_cons.2 ⟨u, List.forall_mem_cons.2 ⟨v, List.forall_mem_singleton.2 w⟩⟩) q
    (sub _ _ (add_sub_cancel_left ..)) (sub _ _ (sub_sub_cancel ..))
  exact l.second_le k (h.regular old u) (h.regular old v) (h.regular old w) φ ψ zero (by positivity) ex

end Levels

variable (ι) in
set_option maxHeartbeats 1600000 in
theorem exists_identity (z : Sizes d d' (Fintype.card ι)) {ε : ℝ} (p : 0 < ε) : ∃ δ > (0 : ℝ), ∀ {P P' R : Type} [Divisors P] [Divisors P'] [Nonempty P]
    [Ring R] [Algebra ℚ R] [BigLength R] {n n'} {X : Summit.Model P d} {X' : Summit.Model P' d'} {f : Product ι X X'} {H H'} {Y : X'.Over} {L : Levels f.lines H H'}
    {Q : (Y.wide.axes H').Mod R} {m t B σ F}, L.IsOld → L.Late z n → 1 / 2 ^ n ≤ δ → n + d' < n' → L.IsWide z n' Q m (δ * m) →
    L.Holds R n n' t B → IsTestValue (L.stage R n) z.N (L.norm B n) t σ → Restricts (R := R) (H := H') ⟨.id _, (f.moving Y univ).ring, (f.moving Y univ).mem_all⟩ F →
    |(4 ^ n' / 2) ^ Fintype.card ι * t (F Q) - ∑ s : ι → Bool, (∏ i, bif s i then -1 else 1) * ((z.period n : ℕ) ^ Fintype.card ι *
      σ ((f.shift Y).free L.fits (z.period n) (rowsAt L.fits (coh 0 Q) (back L.fits (vertex (4 ^ n' / 2) s)))))| ≤ B * (ε * m) := by
  obtain ⟨γ, γ0, twist⟩ := exists_twist z.windows (A := (2 * z.N + 1) * z.L) (β := (z.L : ℝ)⁻¹) (by have := z.le; have _ := z.many; unfold reach at this; dsimp only; omega)
    (by positivity) ⟨inv_pos.2 (Nat.cast_pos.2 z.pos.2), z.L.cast_inv_le_one⟩ (half_pos p)
  obtain ⟨E, eq⟩ : ∃ E : ℝ, E = freeCostModuleDefectConstant d d' (Fintype.card ι) * (1 + 2 ^ (d + 1) * (d + 2)) := ⟨_, rfl⟩
  have small (C : ℝ) {x} (p : 0 < x) : ∀ᶠ δ in 𝓝[>] 0, C * δ ≤ x :=
    (((continuous_const_mul C).tendsto' 0 0 (mul_zero _)).mono_left nhdsWithin_le_nhds).eventually_le_const p
  obtain ⟨δ, ⟨δ0 : 0 < δ, zero⟩, one, two, three, four⟩ := ((eventually_mem_nhdsWithin.and (small (2 ^ (d' + 1) * (d' + 2)) γ0)).and ((small 4 γ0).and ((small E γ0).and
    ((small (4 * z.N * z.L * E + z.L + Fintype.card ι * 2 * z.N * (2 * E + 20)) γ0).and
      (small (z.N + 2 ^ Fintype.card ι * (z.gain * (z.N * (2 * z.L + 3 * z.stretch) * E))) (half_pos p)))))).exists
  refine ⟨δ, δ0, ?_⟩
  intro P P' R _ _ _ _ _ _ n n' X X' f H H' Y L Q m t B σ F old l late lt h holds k r
  have B0 := holds.pos
  have le := le_self_add.trans lt.le
  have l' := l.mono le
  obtain ⟨⟨σ', k'⟩, m0, -⟩ := And.intro (holds.exists_isTestExtension_of_admissible l' (.inr rfl)) h.nonneg
  replace late {j} (le : n ≤ j) : 1 / 2 ^ j ≤ δ := (one_div_pow_le_one_div_pow_of_le one_le_two le).trans late
  have error {j} (le : n ≤ j) : z.error j m (2 ^ (d + 1) * (d + 2) * (δ * m)) ≤ E * δ * m := by
    grw [Sizes.error, div_eq_mul_one_div, late le, eq]; exact le_of_eq (by ring)
  have a0 : 0 < L.norm B n' := div_pos B0 (by simp)
  have regular {j : ℕ} (l : j ≤ 63 * (z.M : ℕ)) : irreg (F Q) (j • L.pol n') ≤ δ * m := (irreg_congr (r.hl Q _)).trans_le <| h.irreg_le <|
    Dom.of_le (L.nef_wide n') (((Dom.of_nef (L.ample_pol n').nef (Set.mem_of_eq_of_mem (add_sub_cancel_left ..) (L.nef_up n'))).smul j.cast_nonneg).congr rfl
      (Nat.cast_smul_eq_nsmul ..)) (by simpa using (Nat.cast_le (α := ℝ)).2 l)
  have main := twist (L := l'.scale old) (h.isPlain l' old) (by grw [← mul_assoc, one]) (k'.mono a0.le z.pos.1 (by have := z.pos; dsimp only; omega)) a0 (holds.blind_testExtension l' k')
    ⟨by positivity, by grw [late le_rfl]; linarith only [mul_nonneg δ0.le m0]⟩ (fun j (o : j ∈ Icc 1 (z.N + z.L - 1)) => (koszulHomologyLength_eq_of_iso (r.rows 0 Q).some).ge.trans <|
      (flaw_coh_le_of_irreg_le (𝔸 := (L.ample_pol n').axes) (η := δ * m) fun i _ => (congrArg _ (add_smul j i (L.pol n'))).ge.trans
        (regular (by have := z.le; have _ := mem_Icc.1 o; unfold reach at this; omega))).trans (by grw [← mul_assoc, zero])) (fun i => ?_)
    (areSlopes_chord (K := 4 ^ n' / 2) (φ := fun θ => σ' ((f.shift Y).free L.fits (z.period n') (rowsAt L.fits (coh 0 Q) (back L.fits θ))))) fun θ mem => ?_
  rotate_left
  · change f.lines.breadth i (L.pol n') ≤ _
    have x : (2 : ℝ) ^ n' ≤ δ * 4 ^ n' := by grw [← late le, show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]; simp
    grw [Levels.pol, map_add, map_smul, L.fits.breadth_ends, smul_eq_mul, f.lines.breadth_eq, ← one]
    linarith only [l'.slope (i, true), l'.slope (i, false), x, l'.two_le]
  · have box i : θ i ∈ Set.Icc 0 (4 ^ n' / 2) := ⟨Rat.cast_nonneg.1 (mem i).1, (Rat.cast_le (K := ℝ)).1 (by push_cast; exact (mem i).2)⟩
    have w := h.regular old (Levels.dom_back box)
    have c : ∀ e : ι × Bool, |(bif e.2 then 0 else -θ e.1 : ℝ)| ≤ 4 ^ n' / 2
      | (i, true) => abs_zero.trans_le (by positivity)
      | (i, false) => (abs_neg _).trans_le ((abs_of_nonneg (mem i).1).trans_le (mem i).2)
    refine ⟨fun j m => (l'.corner_defect_le_error w c (mem_Ico.2 ⟨(mem_Icc.1 m).1, (mem_Icc.1 m).2.trans_lt (show z.N + z.L - 1 + _ < _ by have := z.many; have := z.pos; omega)⟩)).trans
      ((error le).trans (by grw [two])), (abs_sub_le ..).trans ((add_le_add (l'.offset_le w c k' (by positivity) (holds.steady c))
       (h.chord_le l' old k' a0.le _ box)).trans ?_)⟩
    grw [show ∀ η, z.error n' (m + m) (η + η) = 2 * z.error n' m η from fun _ => by unfold Sizes.error; ring, error le, late le_rfl, ← three]
    exact le_of_eq (by ring)
  have value := k'.of_rows (Levels.has_iff.2 (h.has r fun y m => old.ring m _)) (r.rows 0 Q).some fun j m => regular (by have := z.le; have := mem_Icc.1 m; omega)
  have down s := l.descent (h.regular old (Levels.dom_back (θ := vertex (4 ^ n' / 2) s) fun i => by unfold vertex; cases s i <;> simp <;> positivity)) lt k k'
  rw [chord_univ] at main
  refine (abs_corners_le (by positivity) (by push_cast; rfl) value main down).trans ?_
  have scale : (4 ^ n' / 2) ^ Fintype.card ι * L.norm B n' ≤ B := by grw [half_le_self (by simp), Levels.norm, mul_div_cancel₀ _ (by simp)]
  have g0 : 0 ≤ z.gain := by unfold Sizes.gain; positivity
  have s0 : 0 ≤ z.stretch := by rw [Sizes.stretch_def]; positivity
  grw [← mul_add, ← mul_assoc, scale, error le_rfl]
  linear_combination B * m * four

end FormsAsCovers.Summit.Far.Line
