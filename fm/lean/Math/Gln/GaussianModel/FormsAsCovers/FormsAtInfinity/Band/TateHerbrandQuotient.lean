import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Band.DoubleDivisorLifts

noncomputable section

namespace FormsAsCovers.Infinity.ExcessMassBand

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Grand.GradedComplexes Tests Tests.Mods Real
open RamanujanBound.Descent (cone toCone tri_cone ext_cone ext_comp)

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r : ℕ} {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {y z : Form 𝒜} {X L : 𝔸.Mod R} {σ : Stability (𝔸.Mod R)} {c K θ δ ε : ℝ}

variable (σ) in
structure Halves (K : ℝ) (y z : Form 𝒜) : Prop where
  left : Gentle σ K y.g
  right : Gentle σ K z.g
  both : Gentle σ K (y * z).g
  concave : LowersOn σ (y * z) (y * z).g 0

def tateCostHerbrandConst (K : ℝ) : ℝ := (2 * margin + 1) ^ 2 * (2 * (K + 1) * K)

theorem Halves.tate (h : Halves σ K y z) (l : Lifts σ (y * z) (θ + π / 4) c L) (x : σ.Between θ (θ + π / 4) L) (k : Kills (y * z) (𝟙 L.obj)) :
    ∃ A I T, IsExt A L I ∧ Kills y (𝟙 A.obj) ∧ Kills z (𝟙 I.obj) ∧ σ.mass A + σ.mass I ≤ 2 * σ.mass L ∧
      IsExt (res y I) (res z ((tw y.g).obj A)) T ∧ σ.mass T ≤ margin * (tateCostHerbrandConst K * c) := by
  have nL := nil_of_kills k
  obtain ⟨A, I, D, j, p, i, d, tj, ti, e, bA, aI, aD, kA, kI, -⟩ := exists_kernel (c := θ + π / 2) x nL (dvd_mul_right y z) h.left.lowers
    (fun _ _ _ a => h.left.lowers a) (fun _ _ _ a => h.right.lowers a) k (by angles) le_rfl (by angles) le_rfl
  have bI := tj.isExt.below₃ bA.below x.below
  have nA := nil_of_dvd (nil_of_kills kA) (dvd_mul_right y z)
  have nI := nil_of_dvd (nil_of_kills kI) (dvd_mul_left z y)
  have up {t} {N : 𝔸.Mod R} (a : σ.above t N) (n : Nil (y * z) N.obj := by assumption) : σ.above t ((tw z.g).obj ((tw y.g).obj N)) :=
    (h.concave n a).mono.of_iso (mulIso y z N).symm
  have down {t} {N : 𝔸.Mod R} (a : σ.below t N) : σ.below (t + π / 8) ((tw z.g).obj ((tw y.g).obj N)) := (h.both.raises a).of_iso (mulIso y z N).symm
  have t₁ := tj.map (tw y.g)
  have t₂ := t₁.map (tw z.g)
  have perp {t} {N : 𝔸.Mod R} (n : σ.below t N) (le : t ≤ θ + 7 * π / 8 := by angles) := n.perp ((up aI).shift (θ := θ + 7 * π / 8) (-1)) le
  obtain ⟨β, hβ⟩ := t₂.lift (mulBy z _) (by rw [← comp_mulBy, mulBy_eq_zero (kills_twist_obj.2 kI), comp_zero])
  obtain ⟨α, rfl⟩ := ti.desc β (t₂.cancel_left (perp bI) (by rw [Category.assoc, hβ, comp_mulBy, mulBy_eq_zero kI, zero_comp, zero_comp]))
  have top : θ + π / 4 + π / 8 = θ - 5 * π / 8 + π := by ring
  have l₁ := top ▸ l.twist h.left.nonneg h.left.raises h.left.mass
  have l₂ := top ▸ (l.twist h.left.nonneg h.both.raises h.both.mass).of_iso (mulIso y z L).symm
  have onto : Onto σ (θ - 5 * π / 8) ((2 * margin + 1) * (2 * (K + 1) * (K * c))) (d ≫ α) := by
    obtain ⟨q, v, t, eq, -⟩ := (tri_cone (d ≫ α)).exists_octahedron t₂ (tri_cone _)
    refine (excess_middle (a := θ + π / 2 + π / 8) (b := θ - 5 * π / 8) (c := 2 * (K + 1) * (K * c)) (by angles) (onto_of_below (tri_cone (d ≫ α)) (top ▸ h.left.raises x.below)) t (up aI).mono ?_).trans
      (by rw [σ.mass_hi_eq_zero.2 (down bA.below), mul_zero, add_zero])
    rw [eq, ← Category.assoc (σ.loι ..)]
    exact l₂.exact h.right (a := θ + π / 2 + π / 8) (h.concave (nil_tw (nil_tw nL _) _) (up x.above)).mono (σ.below_lo ..) (by angles)
      (f := σ.loι _ _ ≫ (tw z.g).map ((tw y.g).map j)) (g := toCone ((d ≫ α) ≫ (tw z.g).map ((tw y.g).map j)))
      (by rw [Category.assoc, comp_mulBy, mulBy_eq_zero (kills_twist_obj.2 (kills_twist_obj.2 kA)), zero_comp, comp_zero])
      (kills_left.2 ((congrArg (· ≫ _) hβ.symm).trans (tri_cone _).zero))
  obtain ⟨F, q, tq⟩ := IsTri.cocone α
  have small : σ.mass F ≤ margin * (tateCostHerbrandConst K * c) := by
    obtain ⟨N, s, ts⟩ := IsTri.cocone (d ≫ α)
    obtain ⟨u, v, t, -, eq⟩ := ti.octahedral_cocone tq ts
    have m := (mass_hi_le_excess σ (a := θ + π / 2) (by angles) N).trans (mul_le_mul_of_nonneg_left ((onto_iff' ts).1 onto) margin_pos.le)
    refine (mass_le_excess σ (b := θ - 5 * π / 8) (tq.isExt.above₁ aD (up bA.above)).mono).trans (mul_le_mul_of_nonneg_left ?_ margin_pos.le)
    refine (excess_middle (a := θ + π / 2) (c := 2 * (K + 1) * (K * c)) (by angles) (onto_of_below t bI.mono) tq (up bA.above).mono ?_).trans (by rw [tateCostHerbrandConst]; linarith)
    rw [eq, ← Category.assoc (σ.loι ..)]
    exact (mul_comm y z ▸ l₁).exact h.left (a := θ + π / 2) (mul_comm y z ▸ (h.concave (nil_tw nL _) (h.left.lowers x.above)).mono)
      (σ.below_lo ..) (by angles) (f := σ.loι _ _ ≫ s) (g := d) (by rw [← hβ, Category.assoc, ts.zero_assoc, zero_comp, comp_zero])
      (kills_left.2 (by rw [← e, Category.assoc, ti.zero, comp_zero]))
  obtain ⟨O, o, o', x₁, x₂⟩ := exists_cross t₁ ti
  have e₁ : i ≫ (tw y.g).map p = mulBy y I :=
    tj.cancel_right ((bA.below.shift (θ := θ - π / 2) 1).perp (h.left.lowers aI)) (by rw [reassoc_of% e, comp_mulBy])
  have e₂ : ((tw y.g).map j ≫ d) ≫ α = mulBy z _ := t₂.cancel_left (perp (h.left.raises bA.below)) (by rw [← comp_mulBy, ← hβ]; simp only [Category.assoc])
  obtain ⟨w, tw'⟩ := tq.rot
  obtain ⟨_, _, t, -⟩ := x₂.exists_octahedron tw' (s := (ObjectProperty.homMk (toCone _) : _ ⟶ res z ((tw y.g).obj A))) (by rw [e₂]; exact tri_res ..)
  refine ⟨A, I, _, tj.isExt, kA, kI, ?_, t.isExt.iso₁ ((e₁ ▸ x₁).cone_unique (tri_res y I)).choose, by rwa [σ.mass_shift]⟩
  have le {N} (b : σ.Between (θ + π / 5 - π / 3) (θ + π / 5 + π / 3) N) := cos_pi_div_three ▸ σ.mass_mul_cos_le b (by angles)
  linarith [le (N := A) bA.mono, le (N := I) ⟨aI.mono, bI.mono⟩, σ.proj_additive (θ + π / 5) tj.isExt, σ.proj_le (θ + π / 5) L, σ.norm_Z_le L]

theorem layers_le {v : Form 𝒜} {φ : 𝔸.Mod R → ℝ} {κ : ℝ} {n : ℕ} (add : TriAdditive φ) (bound : ∀ N, |φ N| ≤ σ.mass N)
    (concave : LowersOn σ v v.g 0) (s : Gentle σ K v.g)
    (flat : ∀ N, ‖σ.Z ((tw v.g).obj N) - σ.Z N‖ ≤ δ * σ.mass N) (e₀ : 0 ≤ ε) (k₀ : 0 ≤ κ) (d₀ : 0 ≤ δ) (d₁ : δ ≤ 2⁻¹)
    (le : ∀ c L, Lifts σ v (θ + π / 4) c L → σ.Between θ (θ + π / 4) L → Kills v (𝟙 L.obj) → |φ L| ≤ ε * σ.mass L + κ * c)
    (x : σ.Between θ (θ + δ) X) (k : Kills (v ^ n) (𝟙 X.obj)) :
    |φ X| ≤ (4 * ε + 24 * κ * δ) * σ.mass X + (1 + 4 * κ) * σ.mass (res v X) := by
  have d₂ : δ ≤ π / 4 := by linarith [two_le_pi]
  have raises := s.raises
  have pow (n : ℕ) : LowersOn σ v (v ^ n).g 0 := by
    induction n with
    | zero => exact fun _ N _ a => a.mono.of_iso (twZero N (by rw [pow_zero]; rfl)).symm
    | succ n ih => rw [pow_succ]; exact fun _ N q a => (concave (nil_tw q _) (ih q a)).mono.of_iso (mulIso (v ^ n) v N)
  have kernel {X n} (x : σ.Between θ (θ + π / 4) X) (k : Kills (v ^ (n + 1)) (𝟙 X.obj)) :=
    exists_kernel (c := θ + π / 4) x (nil_iff.2 ⟨_, k⟩) dvd_rfl s.lowers concave (pow n) (pow_succ' v n ▸ k) le_rfl (by angles) (by angles) (by angles)
  have plus {N} (b : σ.Between θ (θ + π / 4) N) := le_of_cos (σ.mass_nonneg N) (mass_le_proj (θ := θ + 3 * π / 8) b.mono)
  have pl t N := (σ.proj_le t N).trans (σ.norm_Z_le N)
  have key (n) {X L I D : 𝔸.Mod R} {j : L ⟶ X} {p : X ⟶ I} {i : I ⟶ (tw v.g).obj X} {d : _ ⟶ D} (tj : IsTri j p) (ti : IsTri i d) (e : p ≫ i = mulBy v X)
      (bL : σ.Between θ (θ + π / 4) L) (bI : σ.Between θ (θ + π / 4) I) (aD : σ.above (θ + π / 4 - π) D) (kL₀ : Kills v (𝟙 L.obj)) (k : Kills (v ^ n) (𝟙 I.obj)) :
      |φ I| ≤ 4 * (κ * (1 + 4 * δ) * σ.proj (θ + 3 * π / 8) X + ε * σ.proj (θ + 3 * π / 8) I - κ * σ.proj (θ - 3 * π / 8) I) := by
    induction n generalizing X L I D with
    | zero =>
      have z := σ.mass_zero (FinPart.isZero_iff.2 ((avoids_one _).isZero (nil_of_kills (pow_zero v ▸ k))))
      have o (t : ℝ) : σ.proj t I = 0 := abs_nonpos_iff.1 (z ▸ (σ.abs_proj_le t I).trans (σ.norm_Z_le I))
      have pos : 0 ≤ σ.proj (θ + 3 * π / 8) L := by linarith [plus bL, σ.mass_nonneg L]
      rw [σ.proj_additive _ tj.isExt]
      simp only [o, mul_zero, add_zero, sub_zero]
      exact (z ▸ bound I).trans (by positivity)
    | succ n ih =>
      obtain ⟨L₁, I₁, D₁, j₁, p₁, i₁, d₁, tj₁, ti₁, e₁, bL₁, aI₁, aD₁, kL, kI, -⟩ := kernel bI k
      have rest := ih tj₁ ti₁ e₁ bL₁ ⟨aI₁.mono, tj₁.isExt.below₃ bL₁.below bI.below⟩ aD₁ kL kI
      have m : i ≫ (tw v.g).map p = mulBy v I :=
        tj.cancel_right ((bL.below.shift (θ := θ - 0) 1).perp (concave (nil_iff.2 ⟨_, k⟩) bI.above)) (by rw [reassoc_of% e, comp_mulBy])
      obtain ⟨w, hw⟩ := (tj.map (tw v.g)).lift (j₁ ≫ i) (by rw [Category.assoc, m, ← e₁, tj₁.zero_assoc, zero_comp])
      obtain ⟨P, s, ts⟩ := IsTri.cocone (p ≫ p₁)
      obtain ⟨a, u, t, as, us⟩ := tj.octahedral_cocone tj₁ ts
      have first := le _ L₁ ⟨L, P, _, a, u, w, _, t, tri_cone w, (ts.map (tw v.g)).cancel_left
        ((t.isExt.below₂ bL.below bL₁.below).perp ((concave (nil_iff.2 ⟨_, kI⟩) aI₁).shift (θ := θ + π) (-1))) (by
          simp only [Category.assoc]; rw [← Functor.map_comp, as, hw, reassoc_of% us, e, comp_mulBy]), bL.below, le_rfl⟩ bL₁ kL
      obtain ⟨_, _, o, -⟩ := (tri_cone w).exists_octahedron (tj.map (tw v.g)) (s := toCone (j₁ ≫ i)) (by rw [hw]; exact tri_cone _)
      obtain ⟨_, _, o', -⟩ := tj₁.exists_octahedron ti (tri_cone _)
      have c := mass_coker (θ := θ) (ext_cone w) bL₁.below.mono ⟨(concave (nil_of_kills kL₀) bL.above).mono, (raises bL.below).mono⟩
        (o.isExt.above₁ (o'.isExt.above₂ aI₁.mono aD.mono) (concave (nil_iff.2 ⟨_, k⟩) bI.above))
      have f : σ.proj (θ + 3 * π / 8) ((tw v.g).obj L) - σ.proj (θ + 3 * π / 8) L ≤ δ * σ.mass L := by
        rw [σ.proj_eq_re, σ.proj_eq_re, ← Complex.sub_re, ← mul_sub]
        exact (Complex.re_le_norm _).trans (by rw [norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, one_mul]; exact flat L)
      have c : σ.mass (cone w) ≤ 4 * ((1 + 4 * δ) * σ.proj (θ + 3 * π / 8) L - σ.proj (θ - 3 * π / 8) L₁) := by
        linarith [mul_le_mul_of_nonneg_left (plus bL) d₀]
      rw [σ.proj_additive _ tj₁.isExt] at rest
      rw [add tj₁.isExt, σ.proj_additive _ tj.isExt, σ.proj_additive _ tj₁.isExt, σ.proj_additive _ tj₁.isExt]
      linarith [abs_add_le (φ L₁) (φ I₁), mul_le_mul_of_nonneg_left c k₀, mul_le_mul_of_nonneg_left (plus bL₁) e₀]
  obtain ⟨L, I, D, j, p, i, d, tj, ti, e, bL, aI, aD, kL, kI, m⟩ := kernel (n := n) x.mono (k.of_dvd (pow_dvd_pow v n.le_succ))
  have h := key n tj ti e bL ⟨aI.mono, tj.isExt.below₃ bL.below x.below.mono⟩ aD kL kI
  have narrow : σ.proj (θ + 3 * π / 8) X - σ.proj (θ - 3 * π / 8) X ≤ 2 * δ * σ.mass X := by
    have a := σ.mass_mul_cos_le (θ := θ + π / 2 - π) (w := δ + π / 2) x.mono (by angles)
    rw [cos_add_pi_div_two, σ.proj_sub_pi] at a
    rw [proj_sub]
    linarith [mul_le_mul_of_nonneg_left (sin_le d₀) (σ.mass_nonneg X), mul_le_mul_of_nonneg_right (sin_le_one (3 * π / 8)) (σ.proj_nonneg (θ := θ + π / 2) x.mono)]
  have a : σ.proj (θ + 3 * π / 8) I ≤ σ.mass X := by linarith [σ.proj_additive (θ + 3 * π / 8) tj.isExt, plus bL, σ.mass_nonneg L, pl (θ + 3 * π / 8) X]
  have b : (1 + 4 * δ) * σ.proj (θ + 3 * π / 8) X - σ.proj (θ - 3 * π / 8) I ≤ 6 * δ * σ.mass X + σ.mass (res v X) := by
    linarith [σ.proj_additive (θ - 3 * π / 8) tj.isExt, pl (θ - 3 * π / 8) L, mul_le_mul_of_nonneg_left (pl (θ + 3 * π / 8) X) d₀]
  rw [add tj.isExt]
  linarith [abs_add_le (φ L) (φ I), bound L, mul_le_mul_of_nonneg_left a e₀, mul_le_mul_of_nonneg_left b k₀]

theorem Halves.vanishing (K : ℝ) : ∃ C : ℝ, ∀ {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S}
    [GradedRing 𝒜] {r : ℕ} {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {σ : Stability (𝔸.Mod R)} {y z : Form 𝒜} {φ Δ : 𝔸.Mod R → ℝ} {δ ε : ℝ},
    Halves σ K y z → 0 ≤ ε → δ ∈ Set.Icc 0 2⁻¹ → (∀ N, ‖σ.Z ((tw (y * z).g).obj N) - σ.Z N‖ ≤ δ * σ.mass N) → TriAdditive φ → (∀ N, |φ N| ≤ σ.mass N) →
    (∀ P Q T : 𝔸.Mod R, IsExt P Q T → Nil y P.obj → Nil z P.obj → Nil y Q.obj → Nil z Q.obj → |Δ P - Δ Q| ≤ σ.mass T) →
    (∀ N : 𝔸.Mod R, Kills z (𝟙 N.obj) → |φ N - Δ (res y N)| ≤ ε * σ.mass N) →
    (∀ N : 𝔸.Mod R, Kills y (𝟙 N.obj) → |φ N + Δ (res z ((tw y.g).obj N))| ≤ ε * σ.mass N) →
    ∀ (X : 𝔸.Mod R) (θ : ℝ), Nil (y * z) X.obj → σ.Between θ (θ + δ) X → |φ X| ≤ (8 * ε + C * δ) * σ.mass X + C * σ.mass (res (y * z) X) := by
  refine ⟨1 + 24 * (margin * tateCostHerbrandConst K), ?_⟩
  rintro G B S _ _ _ _ _ 𝒜 _ r 𝔸 R _ _ σ y z φ Δ δ ε h e₀ ⟨d₀, d₁⟩ flat add bound edge outer inner X θ nil x
  have k₀ : 0 ≤ margin * tateCostHerbrandConst K := by have := margin_pos; have := h.left.nonneg; unfold tateCostHerbrandConst; positivity
  refine (layers_le (ε := 2 * ε) add bound h.concave h.both flat (by positivity) k₀ d₀ d₁ (fun c L l b k => ?_) x (nil_iff.1 nil).choose_spec).trans ?_
  · obtain ⟨A, I, T, t, kA, kI, m, t', s⟩ := h.tate l b k
    have a := inner A kA
    have i := outer I kI
    have d := edge _ _ _ t' (nil_cone ..) (nil_cone' (nil_of_kills kI) _) (nil_cone' (nil_of_kills (kills_twist_obj.2 kA)) _) (nil_cone ..)
    have := mul_le_mul_of_nonneg_left m e₀
    rw [add t]
    rw [abs_le] at a i d ⊢
    constructor <;> linarith [a.1, a.2, i.1, i.2, d.1, d.2]
  · linarith [mul_nonneg d₀ (σ.mass_nonneg X), mul_nonneg k₀ (σ.mass_nonneg (res (y * z) X))]

theorem halves_of_ample [Module ℝ G] (A : Ample 𝔸) (m : IsMild σ) (p : 0 ≤ c) (cmp : ∀ M, σ.mass M ≤ c * ‖M‖ ∧ ‖M‖ ≤ c * σ.mass M)
    (dom : ∀ u ∈ [y, z, y * z], 𝔸.h + u.g ∈ A.nef ∧ 𝔸.h - u.g ∈ A.nef) {k : Form 𝒜} (apart : 𝔸.NoZero {k.x, (y * z).x}) (concave : k.g - (y * z).g ∈ A.nef) :
    Halves σ (c * 2 ^ twistCostConstant r * c) y z := by
  have mass {g} (a : 𝔸.h + g ∈ A.nef) (b : 𝔸.h - g ∈ A.nef) (X : 𝔸.Mod R) : σ.mass ((tw g).obj X) ≤ c * 2 ^ twistCostConstant r * c * σ.mass X := by
    grw [(cmp _).1, norm_tw_le A le_rfl (by simpa using a) (by simpa using b) (.refl _), (cmp X).2]
    simp [mul_assoc]
  have gentle {g} (h : 𝔸.h + g ∈ A.nef ∧ 𝔸.h - g ∈ A.nef) : Gentle σ (c * 2 ^ twistCostConstant r * c) g := by
    refine ⟨by positivity, fun t N b => σ.below_iff.2 fun M a f => ?_, A.lowers m h.2, mass h.1 h.2, mass (by simpa [sub_eq_add_neg] using h.2) (by simpa using h.1)⟩
    exact (map_eq_zero (k := -g)).1 ((b.of_iso ((negIso g).app N).symm).perp (A.lowers m (g := -g) (by simpa using h.1) a) (by angles) _)
  refine ⟨gentle (dom y (by simp)), gentle (dom z (by simp)), gentle (dom _ (by simp)), fun t N n a => σ.above_iff.2 fun M b f => ?_⟩
  exact (map_eq_zero (k := k.g - (y * z).g)).1 ((A.below m concave b).perp
    (a.of_iso ((avoids_of_nil apart n).iso ≪≫ (twAdd N (add_sub_cancel ..)).symm)) (by angles) _)

end FormsAsCovers.Infinity.ExcessMassBand
