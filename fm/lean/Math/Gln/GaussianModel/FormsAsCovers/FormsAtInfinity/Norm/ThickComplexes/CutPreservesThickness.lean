import Gln.GaussianModel.FormsAsCovers.SheafTests.Complexes.Main
import Gln.GaussianModel.Ramanujan.Descent.CutContinuity
import Gln.GaussianModel.Ramanujan.Descent.LineDescent

noncomputable section

namespace FormsAsCovers.Infinity.Thickness

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Grand.GradedComplexes FormsAsCovers.Tests FormsAsCovers.Tests.Mods
open RamanujanBound.Descent (cone toCone tri_cone ext_cone coneCongr coneMap ext_comp nine)
open Finset Filter Topology

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r : ℕ} {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {n₀ : ℕ} {M X Y W : 𝔸.Mod R} {ξ : ℝ → Form 𝒜}

def Thick (ξ : ℝ → Form 𝒜) (M : 𝔸.Mod R) : Prop := Tendsto (fun δ => ‖res (ξ δ) M‖) (𝓝[>] 0) (𝓝 0)

theorem ext_of (y : Form 𝒜) (t : IsExt X Y W) : IsExt (res y X) (res y Y) (res y W) := FinPart.isExt_iff.2 (ext_times _ (FinPart.isExt_iff.1 t))

theorem isTriClass_thick : IsTriClass (Thick (𝔸 := 𝔸) (R := R) ξ) where
  zero {M} z := squeeze_zero (fun _ => FinPart.norm_nonneg _) (fun δ => (FinPart.isNorm.le_add (ext_res (ξ δ) M).rot).trans (by
    simp [FinPart.isNorm.zero z, FinPart.isNorm.zero ((tw (ξ δ).g).map_isZero z)])) tendsto_const_nhds
  shift {M} n h := by
    have one (y : Form 𝒜) {X Y W : 𝔸.Mod R} (t : IsExt X Y W) (z : IsZero Y) : ‖res y W‖ = ‖res y X‖ := by
      have a := FinPart.isNorm.le_add (ext_of y t).rot
      have b := FinPart.isNorm.le_add (ext_of y t).inv
      have c := FinPart.isNorm.le_add (ext_res y Y).rot
      simp only [FinPart.isNorm.shift, FinPart.isNorm.zero z, FinPart.isNorm.zero ((tw y.g).map_isZero z)] at a b c
      linarith
    have step (y : Form 𝒜) {a b : ℤ} (e : a + 1 = b) : ‖res y (M⟦b⟧)‖ = ‖res y (M⟦a⟧)‖ :=
      (FinPart.isNorm.iso (Cox.resIso y ((shiftFunctorAdd' _ a 1 b e).app M))).trans (one y (IsExt.id_zero _ (isZero_zero _)).rot (isZero_zero _))
    induction n using Int.induction_on with
    | zero => exact Tendsto.congr (fun _ => FinPart.isNorm.iso (Cox.resIso _ ((shiftFunctorZero _ ℤ).app M).symm)) h
    | succ n ih => exact Tendsto.congr (fun _ => (step _ rfl).symm) ih
    | pred n ih => exact Tendsto.congr (fun _ => step _ (sub_add_cancel ..)) ih
  ext₂ t a c := squeeze_zero (fun _ => FinPart.norm_nonneg _) (fun _ => FinPart.isNorm.le_add (ext_of _ t)) (by simpa using Tendsto.add a c)

theorem norm_res_tw (y : Form 𝒜) (g) : ‖res y ((tw g).obj M)‖ = ‖(tw g).obj (res y M)‖ :=
  FinPart.isNorm.iso (ObjectProperty.isoMk _ (coneTwist y g M.obj))

theorem tendsto_diff {ι} {l : Filter ι} (n) (u : ℕ → ℕ → ι → ℝ) (c : ℝ) (step : ∀ k j, ∀ᶠ i in l, u (k + 1) j i = u k j i - u k (j + 1) i)
    (zero : ∀ j, Tendsto (u (n + 1) j) l (𝓝 0)) (le : ∀ j, ∀ᶠ i in l, |u 0 j i| ≤ c) (j) : Tendsto (u 1 j) l (𝓝 0) := by
  induction n generalizing u c j with
  | zero => exact zero j
  | succ n ih =>
    have two := ih (fun k => u (k + 1)) (c + c) (fun _ => step _) zero fun j => by
      filter_upwards [step 0 j, le j, le (j + 1)] with i e a b using e ▸ (abs_sub ..).trans (add_le_add a b)
    have k (L : ℕ) : Tendsto (fun i => u 1 (j + L) i - u 1 j i) l (𝓝 0) ∧ Tendsto (fun i => u 0 j i - u 0 (j + L) i - L * u 1 j i) l (𝓝 0) := by
      induction L with
      | zero => simpa using tendsto_const_nhds
      | succ L h =>
        exact ⟨(sub_self (0 : ℝ) ▸ h.1.sub (two (j + L))).congr' ((step 1 (j + L)).mono fun i e => by simp only [← add_assoc]; linarith),
          (add_zero (0 : ℝ) ▸ h.1.add h.2).congr' ((step 0 (j + L)).mono fun i e => by push_cast [← add_assoc]; linarith)⟩
    refine Metric.tendsto_nhds.2 fun ε e => ?_
    obtain ⟨L, big⟩ := exists_lt_nsmul e (c + c + 1)
    filter_upwards [le j, le (j + L), (k L).2.abs.eventually_le_const (u := 1) (by simp)] with i a b d
    rw [abs_le] at a b d
    rw [nsmul_eq_mul] at big
    rw [Real.dist_0_eq_abs, abs_lt]
    constructor <;> nlinarith [L.cast_nonneg (α := ℝ)]

section
variable [Module ℝ G] (A : Ample 𝔸)
include A

theorem exists_twist_le (g : G) : ∃ c ≥ (0 : ℝ), ∀ t : ℝ, |t| ≤ 1 → ∀ M : 𝔸.Mod R, ‖(tw (t • g)).obj M‖ ≤ c * ‖M‖ := by
  obtain ⟨⟨a, p⟩, b, q⟩ := And.intro (A.absorbs g) (A.absorbs (-g))
  obtain ⟨n, l⟩ := exists_nat_ge (max 1 (max a b))
  simp only [max_le_iff] at l
  have k (t : ℝ) (h : |t| ≤ 1) : n • 𝔸.h + t • g ∈ A.nef := by
    rw [abs_le] at h
    convert add_mem (A.nef.smul_mem (r := (1 - t) / 2) (by linarith) (A.mono p l.2.1)) (A.nef.smul_mem (r := (1 + t) / 2) (by linarith) (A.mono q l.2.2)) using 1
    module
  exact ⟨_, by positivity, fun t h M => norm_tw_le A (n := n) (mod_cast l.1) (k t h) (by simpa [sub_eq_add_neg] using k (-t) (by simpa)) (.refl _)⟩

theorem Thick.twist (h : Thick ξ M) (g) : Thick ξ ((tw g).obj M) :=
  let ⟨c, _, l⟩ := exists_twist_le (R := R) A g
  squeeze_zero (fun _ => FinPart.norm_nonneg _) (fun δ => by simpa only [norm_res_tw, one_smul] using l 1 (by simp) (res (ξ δ) M))
    (mul_zero c ▸ Tendsto.const_mul c h)

theorem tendsto_twist {e : G} (nef : e ∈ A.nef) {t : 𝔸.Mod R → ℝ} {c m} (add : TriAdditive t) (p : 0 ≤ c) (le : ∀ M, |t M| ≤ c * ‖M‖) {M : ℝ → 𝔸.Mod R}
    (bound : ∀ᶠ δ in 𝓝[>] 0, ‖M δ‖ ≤ m) : Tendsto (fun δ => t ((tw (δ • e)).obj (M δ)) - t (M δ)) (𝓝[>] 0) (𝓝 0) := by
  have zero {M} (z : IsZero M) : t M = 0 := by simpa [FinPart.isNorm.zero z] using le M
  have iso {M N} (i : M ≅ N) : t N = t M := by simpa [zero (isZero_zero _)] using add ((IsExt.id_zero M (isZero_zero _)).iso₂ i)
  choose N start kos using fun δ : ℝ => A.koszul (A.nef.smul_mem (abs_nonneg δ) nef) (M δ)
  obtain ⟨C, _, bd⟩ := exists_twist_le (R := R) A e
  have step (k) (j : ℕ) : ∀ᶠ δ : ℝ in 𝓝[>] 0, t ((tw (((1 - j) * δ) • e)).obj (N δ (k + 1))) =
      t ((tw (((1 - j) * δ) • e)).obj (N δ k)) - t ((tw (((1 - (j + 1 : ℕ)) * δ) • e)).obj (N δ k)) := eventually_nhdsWithin_of_forall fun δ pos => by
    rw [add (((kos δ).2 k).map (tw (((1 - j) * δ) • e))), ← iso (twAdd (c := ((1 - (j + 1 : ℕ)) * δ) • e) (N δ k) (by rw [abs_of_pos pos]; push_cast; module))]
    ring
  refine (tendsto_diff r (fun k j δ => t ((tw (((1 - j) * δ : ℝ) • e)).obj (N δ k))) (c * (C * m)) step
    (fun j => tendsto_const_nhds.congr fun δ => (zero ((tw _).map_isZero ((kos δ).1 _ le_rfl))).symm) (fun j => ?_) 0).congr' ((step 0 0).mono fun δ h => h.trans ?_)
  · filter_upwards [nhdsWithin_le_nhds ((tendsto_id.const_mul (1 - j : ℝ)).abs.eventually_le_const (u := 1) (by simp)), bound] with δ l b
    grw [le, start, bd ((1 - j) * δ) l, b]
  · rw [start, ← iso (twZero (a := ((1 - (0 + 1 : ℕ)) * δ : ℝ) • e) (M δ) (by simp)), show ((1 - (0 : ℕ)) * δ : ℝ) • e = δ • e by simp]

open Real in
omit A in
theorem cos_maximalWidth : 0 < cos (23 * π / 48) := cos_pos_of_mem_Ioo ⟨by angles, by angles⟩

open Real in
theorem mass_res_le {σ : Stability (𝔸.Mod R)} {θ} {y : Form 𝒜} (m : IsMild σ) (s : 𝔸.h - y.g ∈ A.nef) (s' : 𝔸.h - -y.g ∈ A.nef) (t : IsExt X M Y)
    (b : σ.below (θ + π / 2) X) (a : σ.above θ Y) : σ.mass (res y X) ≤ (σ.proj (θ + 7 * π / 48) (res y X) + 8 * σ.mass (res y M)) / cos (23 * π / 48) := by
  have hi : σ.above (θ - π) (res y Y) := (ext_res _ Y).rot.above₂ (A.lowers m s a).mono (a.shift 1)
  have lo : σ.below (θ + π / 2 + π / 8) (res y X) := (ext_res _ X).rot.below₂ ((m (A.below m s' b)).of_iso (twAdd X (by simp))) (b.shift 1)
  have u := σ.mass_lo_ext (ext_of y t).inv (a := θ) (b := θ - π / 3) (w := π / 3) ⟨by angles, by angles⟩
  rw [cos_pi_div_three, σ.isNorm.zero (Slicing.isZero_lo.2 (hi.shift (θ := θ) (-1)))] at u
  have v := σ.mass_mul_cos_le' (θ := θ + 7 * π / 48) (w := 23 * π / 48) (lo.between_hi (θ - π / 3)).mono (by angles) (by angles)
  rw [le_div_iff₀ cos_maximalWidth, ← σ.mass_lo_add_hi (θ - π / 3) (res y X)]
  linarith [σ.proj_additive (θ + 7 * π / 48) (σ.isExt (θ - π / 3) (res y X)), σ.mass_lo_le θ (res y M),
    (abs_le.1 ((σ.abs_proj_le (θ + 7 * π / 48) (σ.lo (θ - π / 3) (res y X))).trans (σ.norm_Z_le _))).1,
    mul_le_of_le_one_right (σ.mass_nonneg (σ.lo (θ - π / 3) (res y X))) (cos_le_one (23 * π / 48))]

variable {e : G} (deg : ∀ δ, (ξ δ).g = δ • e)
include deg

theorem tendsto_res {t : 𝔸.Mod R → ℝ} {c} (add : TriAdditive t) (p : 0 ≤ c) (le : ∀ M, |t M| ≤ c * ‖M‖) (M) :
    Tendsto (fun δ => t (res (ξ δ) M)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨a, h⟩ := A.absorbs e
  obtain ⟨C, -, bd⟩ := exists_twist_le (R := R) A (e - |a| • 𝔸.h)
  have k {g} (n : g ∈ A.nef) := tendsto_twist A n add p le (M := fun δ => (tw (δ • (e - |a| • 𝔸.h))).obj M)
    (mem_of_superset (Ioo_mem_nhdsGT one_pos) fun δ l => bd δ ((abs_of_pos l.1).trans_le l.2.le) M)
  refine (sub_self (0 : ℝ) ▸ (k (A.nef.smul_mem (abs_nonneg a) A.mem)).sub (k (A.mono h (le_abs_self a)))).congr fun δ => ?_
  rw [add.iso (twAdd (c := (ξ δ).g) M (by rw [deg]; module)), add.iso (twAdd M rfl ≪≫ twZero M (by module)), add (ext_res (ξ δ) M)]
  ring

open Real in
theorem Thick.sub {σ : Stability (𝔸.Mod R)} {θ c} (m : IsMild σ) (p : 0 ≤ c) (le : ∀ M, σ.mass M ≤ c * ‖M‖ ∧ ‖M‖ ≤ c * σ.mass M) (t : IsExt X M Y)
    (b : σ.below (θ + π / 2) X) (a : σ.above θ Y) (h : Thick ξ M) : Thick ξ X := by
  have small (g : G) : ∀ᶠ δ : ℝ in 𝓝[>] 0, 𝔸.h - δ • g ∈ A.nef := by
    obtain ⟨x, k⟩ := A.absorbs g
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds ((tendsto_id.mul_const x).eventually_le_const (u := 1) (by simp))] with δ p l
    simpa using A.mono (c := δ * x) (g := δ • g) (by simpa [smul_sub, mul_smul] using A.nef.smul_mem (le_of_lt p) k) l
  have lim := (((tendsto_res A deg (σ.proj_additive (θ + 7 * π / 48)) p (fun M => ((σ.abs_proj_le ..).trans (σ.norm_Z_le M)).trans (le M).1) X).add
    ((Tendsto.const_mul c h).const_mul 8)).div_const (cos (23 * π / 48))).const_mul c
  simp only [mul_zero, add_zero, zero_div] at lim
  refine squeeze_zero' (.of_forall fun _ => FinPart.norm_nonneg _) ?_ lim
  filter_upwards [small e, small (-e)] with δ s s'
  have := cos_maximalWidth
  grw [(le (res _ X)).2, mass_res_le A m (deg δ ▸ s) (by rwa [deg, ← smul_neg]) t b a, (le _).1]

theorem Thick.cuts {σ : Stability (𝔸.Mod R)} {θ c} (m : IsMild σ) (p : 0 ≤ c) (le : ∀ M, σ.mass M ≤ c * ‖M‖ ∧ ‖M‖ ≤ c * σ.mass M) (k : σ.Cuts θ X M Y)
    (h : Thick ξ M) : Thick ξ X := Thick.sub A deg m p le k.isExt k.below.mono k.above h

end

open Real

variable {σ : Stability (𝔸.Mod R)} {θ : ℝ} {K y z : Form 𝒜} {Z : Set (Form 𝒜)} {Q : 𝔸.Mod R → Prop}

structure Kept (σ : Stability (𝔸.Mod R)) (Q : 𝔸.Mod R → Prop) : Prop extends IsTriClass Q where
  twist {X : 𝔸.Mod R} (g : G) : Q X → Q ((tw g).obj X)
  cuts {θ : ℝ} {X Y W : 𝔸.Mod R} : σ.Cuts θ X Y W → Q Y → Q X

variable (h : Respects σ K Z) (kept : Kept σ Q)
include h kept

theorem step (x : Q X) (q : Within K Z X) (b : σ.Between θ (θ + π / 4) X) (a : σ.above θ ((tw y.g).obj X)) (sy : Slight σ K y.g) (sz : Slight σ K z.g)
    (k : Kills (y * z) (𝟙 X.obj)) : ∃ L I, Q L ∧ IsExt L X I ∧ (Within K Z L ∧ Kills y (𝟙 L.obj) ∧ σ.Between θ (θ + π / 2) L) ∧ Within K Z I ∧
      Kills z (𝟙 I.obj) ∧ σ.Between θ (θ + π / 4) I ∧ ∀ e, Slight σ K e → σ.above θ ((tw (y.g + e)).obj X) → σ.above θ ((tw e).obj I) := by
  let f : X ⟶ (tw y.g).obj X := ObjectProperty.homMk (X.obj.times y.cen y.g)
  obtain ⟨I, p, i, e, m, ti, _, tp⟩ := Slicing.exists_image (θ := θ - π / 2) (tri_cone f) b.below.mono a.mono
  obtain ⟨j, tk⟩ := tp.inv
  have lo := (σ.below_lo (θ - π / 2) (cone f)).shift (θ := θ + π / 2) (-1)
  have hi := σ.above_hi (θ - π / 2) (cone f)
  have T := (avoidsClass (𝔸 := 𝔸) (R := R) K).fin
  obtain ⟨vl, vh⟩ := h.avoids (σ.cuts (θ - π / 2) (cone f)) (T.ext₃ (ext_cone f) q.1 (q.1.twist _))
  have vi := T.ext₂ tp.isExt q.1 vl
  have ai : σ.above θ I := ti.isExt.above₁ a hi
  have bi : σ.below (θ + π / 4) I := tp.isExt.below₂ b.below (σ.below_lo ..).mono
  replace e : p.hom ≫ i.hom = X.obj.times y.cen y.g := congr(($e).hom)
  rw [kills_mul, Category.id_comp, ← e] at k
  refine ⟨_, I, kept.shift _ (kept.cuts (σ.cuts (θ - π / 2) (cone f)) (kept.ext₃ (ext_cone f) x (kept.twist _ x))), tk.isExt,
    ⟨⟨T.shift _ vl, fun w m => kills_sub tk lo (h.slight w m vi ai) (q.2 w m).tgt⟩, kills_sub tk lo (sy vi ai) ?_,
    tk.isExt.above₁ b.above ai, lo⟩, ⟨vi, fun w m => kills_quot tk lo (h.slight w m vi ai) (q.2 w m).src⟩,
    kills_sub ti bi (sz vh hi) (kills_quot (V := (tw y.g).obj X) tk lo (sz (q.1.twist _) a) k), ⟨ai, bi⟩,
    fun e s a => (ti.isExt.map (tw e)).above₁ (a.of_iso (twAdd X rfl).symm) (s vh hi)⟩
  rw [Kills, ← e, (FinPart.isTri_iff.1 tk).zero_assoc, zero_comp]

variable {y : ℕ → Form 𝒜} {d : ℕ → G} {k : ℕ} (e : ∀ i, (y i).g = d (i + 1) - d i) (s : ∀ i j, i ≤ j → j ≤ k → Slight σ K (d j - d i))

include e s in
theorem thin (x : Q X) (q : Within K Z X) (b : σ.Between θ (θ + π / 4) X) (a : ∀ j ≤ k, σ.above θ ((tw (d j - d 0)).obj X))
    (n : Kills (∏ i ∈ range k, y i) (𝟙 X.obj)) :
    Pieces σ.mass (fun N => (Q N ∧ Within K Z N) ∧ ∃ i < k, Kills (y i) (𝟙 N.obj)) (2 * σ.proj (θ + π / 4) X) X := by
  have le {L} (b : σ.Between θ (θ + π / 2) L) : σ.mass L ≤ 2 * σ.proj (θ + π / 4) L := by
    have := σ.mass_mul_cos_le' (θ := θ + π / 4) (w := π / 3) ⟨b.above.mono, b.below.mono⟩ (by angles) (by angles)
    rw [cos_pi_div_three] at this; linarith
  induction k generalizing X y d with
  | zero => exact .zero (FinPart.isZero_iff.2 ((avoids_one _).isZero (nil_of_kills n))) ((σ.mass_nonneg X).trans (le ⟨b.above, b.below.mono⟩))
  | succ k ih =>
    rw [prod_range_succ', mul_comm] at n
    obtain ⟨L, I, l, t, ⟨ql, kl, bl⟩, qi, ki, bi, ai⟩ := step h kept x q b (e 0 ▸ a 1 (by simp)) (e 0 ▸ s 0 1 (by simp) (by simp))
      (Respects.prod_g (d := fun i => d (i + 1)) (fun i => e (i + 1)) k ▸ s 1 (k + 1) (by simp) le_rfl) n
    have := ih (d := fun i => d (i + 1)) (fun i => e (i + 1)) (fun i j _ _ => s _ _ (by omega) (by omega)) (kept.ext₃ t l x) qi bi
      (fun j _ => ai _ (s _ _ (by omega) (by omega)) (by rw [e, sub_add_sub_cancel']; exact a _ (by omega))) ki
    exact .ext t (.of ⟨⟨l, ql⟩, 0, k.succ_pos, kl⟩ (le bl)) (this.imp fun N ⟨q, i, _, n⟩ => ⟨q, i + 1, by omega, n⟩) (by linarith [σ.proj_additive (θ + π / 4) t])

include e s in
theorem cut (X : 𝔸.Mod R) : Q X → Within K Z X → Kills (∏ i ∈ range k, y i) (𝟙 X.obj) →
    Pieces σ.mass (fun N => (Q N ∧ Within K Z N) ∧ ∃ i < k, Kills (y i) (𝟙 N.obj)) (2 * σ.mass X) X := by
  induction X using σ.thin_induction (w := π / 8) (by positivity) with
  | thin θ X b =>
    exact fun x q n => (thin h kept e s (θ := θ - π / 8) x q ⟨b.above.mono, b.below.mono⟩ (fun j l => s 0 j j.zero_le l q.1 b.above) n).mono
      (by grw [σ.proj_le, σ.norm_Z_le])
  | cut θ X Y W c a b =>
    intro x q n
    have n := h.kills c (Respects.prod_g e k ▸ s 0 k k.zero_le le_rfl) q.1 n
    have l := kept.cuts c x
    exact .ext c.isExt (a l (h.within c q).1 n.1) (b (kept.ext₃ c.isExt l x) (h.within c q).2 n.2) (by linarith [σ.mass_cuts c])

theorem layers (l : List (Form 𝒜)) (n : ∀ z ∈ l, z.g = K.g ∧ ∃ b : ℕ, z ^ b ∈ Z) (x : Q X) (q : Within K Z X) :
    Pieces σ.mass (fun N => Q N ∧ Within K (Z ∪ {z | z ∈ l}) N) (2 ^ l.length * σ.mass X) X := by
  induction l with
  | nil => exact .of ⟨x, by simpa⟩ (by simp)
  | cons z l ih =>
    obtain ⟨⟨e, b, m⟩, n⟩ := List.forall_mem_cons.1 n
    have h' : Respects σ K (Z ∪ {z | z ∈ l}) := ⟨h.avoids, fun z m => m.elim (h.slight z) fun m => by simpa [(n z m).1] using slight_nsmul (σ := σ) (K := K) 1⟩
    rw [List.length_cons, pow_succ', mul_assoc]
    refine (ih n).bind zero_le_two fun N ⟨x, q⟩ => (cut h' kept (y := fun _ => z) (d := (· • K.g)) (k := b) (fun i => by rw [e]; module)
      (fun i j l _ => by simpa [sub_nsmul _ l, sub_eq_add_neg] using slight_nsmul (σ := σ) (K := K) (j - i)) N x q (by simpa using q.2 _ (.inl m))).imp ?_
    rintro N ⟨⟨x, q⟩, -, -, k⟩
    exact ⟨x, q.1, by have := q.2; grind⟩

end FormsAsCovers.Infinity.Thickness
