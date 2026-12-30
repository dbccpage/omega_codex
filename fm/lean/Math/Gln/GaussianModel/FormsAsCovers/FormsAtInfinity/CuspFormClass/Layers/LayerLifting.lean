import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Layers.Slices

namespace FormsAsCovers.Infinity.True.Layers

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Grand.GradedComplexes Tests Tests.Mods Real ExcessMassBand
open RamanujanBound.Descent (cone toCone tri_cone ext_cone ext_comp)
open Thickness (Kept ext_of)

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r : ℕ} {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {v : Form 𝒜} {X L : 𝔸.Mod R} {σ : Stability (𝔸.Mod R)} {a c θ δ : ℝ}
  {F : ℝ → ℝ → 𝔸.Mod R → Prop} {Q : 𝔸.Mod R → Prop}

theorem kept_res (kept : Kept σ Q) (x : Q X) (v : Form 𝒜) : Q (res v X) := kept.ext₃ (ext_res v X) x (kept.twist _ x)

theorem kept_kernel (kept : Kept σ Q) {I D : 𝔸.Mod R} {j : L ⟶ X} {p : X ⟶ I} {i : I ⟶ (tw v.g).obj X} {d : _ ⟶ D} (tj : IsTri j p) (ti : IsTri i d)
    (e : p ≫ i = mulBy v X) (l : σ.below a L) (h : σ.above (a - π) D) (x : Q X) : Q L := by
  obtain ⟨o, t⟩ := tj.rot
  obtain ⟨_, _, s, -⟩ := t.exists_octahedron ti (s := (ObjectProperty.homMk (toCone _) : _ ⟶ res v X)) (by rw [e]; exact tri_res ..)
  exact kept.ext₁ tj.isExt x (kept.ext₂ t.isExt x (kept.cuts ⟨s.isExt, l.shift 1, h⟩ (kept_res kept x v)))

open ZeroObject in
theorem lifts_self (k : Kills v (𝟙 L.obj)) : Lifts σ v a (σ.mass L) L := by
  have z := isZero_zero (𝔸.Mod R)
  obtain ⟨i, p, t⟩ := IsExt.zero_id z L
  refine ⟨0, L, _, i, p, 0, _, t, tri_cone _, by rw [mulBy_eq_zero k, zero_comp, comp_zero], .zero z, (σ.isNorm.le₃ (ext_cone _)).trans ?_⟩
  linarith [σ.mass_zero ((tw v.g).map_isZero z)]

theorem IsSum.layers (f : IsSum F) (kept : Kept σ Q) {n : ℕ} (concave : LowersOn σ v v.g 0) (s : Tiny v σ δ) (d₂ : δ ≤ π / 4)
    (le : ∀ c L, Lifts σ v (θ + π / 4) c L → σ.Between θ (θ + π / 4) L → Kills v (𝟙 L.obj) → Q L → F (σ.mass L) c L)
    (x : σ.Between θ (θ + δ) X) (k : Kills (v ^ n) (𝟙 X.obj)) (q : Q X) : F (4 * σ.mass X) (24 * δ * σ.mass X + 5 * σ.mass (res v X)) X := by
  have d₀ := s.nonneg
  have pow (n : ℕ) : LowersOn σ v (v ^ n).g 0 := by
    induction n with
    | zero => exact fun _ N _ a => a.mono.of_iso (twZero N (by rw [pow_zero]; rfl)).symm
    | succ n ih => rw [pow_succ]; exact fun _ N q a => (concave (nil_tw q _) (ih q a)).mono.of_iso (mulIso (v ^ n) v N)
  have kernel {X n} (x : σ.Between θ (θ + π / 4) X) (k : Kills (v ^ (n + 1)) (𝟙 X.obj)) :=
    exists_kernel (c := θ + π / 4) x (nil_iff.2 ⟨_, k⟩) dvd_rfl s.lowers concave (pow n) (pow_succ' v n ▸ k) le_rfl (by angles) (by angles) (by angles)
  have plus {N} (b : σ.Between θ (θ + π / 4) N) := le_of_cos (σ.mass_nonneg N) (mass_le_proj (θ := θ + 3 * π / 8) b.mono)
  have pl t N := (σ.proj_le t N).trans (σ.norm_Z_le N)
  have key (n) {X L I D : 𝔸.Mod R} {j : L ⟶ X} {p : X ⟶ I} {i : I ⟶ (tw v.g).obj X} {d : _ ⟶ D} (tj : IsTri j p) (ti : IsTri i d) (e : p ≫ i = mulBy v X)
      (bL : σ.Between θ (θ + π / 4) L) (bI : σ.Between θ (θ + π / 4) I) (aD : σ.above (θ + π / 4 - π) D) (kL₀ : Kills v (𝟙 L.obj)) (k : Kills (v ^ n) (𝟙 I.obj)) (q : Q I) :
      F (4 * σ.proj (θ + 3 * π / 8) I) (4 * ((1 + 4 * δ) * σ.proj (θ + 3 * π / 8) X - σ.proj (θ - 3 * π / 8) I)) I := by
    induction n generalizing X L I D with
    | zero =>
      have z := FinPart.isZero_iff.2 ((avoids_one _).isZero (nil_of_kills (pow_zero v ▸ k)))
      have o (t : ℝ) : σ.proj t I = 0 := (σ.proj_additive t).zero z
      have pos : 0 ≤ σ.proj (θ + 3 * π / 8) L := by linarith [plus bL, σ.mass_nonneg L]
      rw [σ.proj_additive _ tj.isExt]
      simp only [o, mul_zero, add_zero, sub_zero]
      exact f.zero z le_rfl (by positivity)
    | succ n ih =>
      obtain ⟨L₁, I₁, D₁, j₁, p₁, i₁, d₁, tj₁, ti₁, e₁, bL₁, aI₁, aD₁, kL, kI, -⟩ := kernel bI k
      have q₁ := kept_kernel kept tj₁ ti₁ e₁ bL₁.below aD₁ q
      have rest := ih tj₁ ti₁ e₁ bL₁ ⟨aI₁.mono, tj₁.isExt.below₃ bL₁.below bI.below⟩ aD₁ kL kI (kept.ext₃ tj₁.isExt q₁ q)
      have m : i ≫ (tw v.g).map p = mulBy v I :=
        tj.cancel_right ((bL.below.shift (θ := θ - 0) 1).perp (concave (nil_iff.2 ⟨_, k⟩) bI.above)) (by rw [reassoc_of% e, comp_mulBy])
      obtain ⟨w, hw⟩ := (tj.map (tw v.g)).lift (j₁ ≫ i) (by rw [Category.assoc, m, ← e₁, tj₁.zero_assoc, zero_comp])
      obtain ⟨P, b, ts⟩ := IsTri.cocone (p ≫ p₁)
      obtain ⟨a, u, t, as, us⟩ := tj.octahedral_cocone tj₁ ts
      have first := le _ L₁ ⟨L, P, _, a, u, w, _, t, tri_cone w, (ts.map (tw v.g)).cancel_left
        ((t.isExt.below₂ bL.below bL₁.below).perp ((concave (nil_iff.2 ⟨_, kI⟩) aI₁).shift (θ := θ + π) (-1))) (by
          simp only [Category.assoc]; rw [← Functor.map_comp, as, hw, reassoc_of% us, e, comp_mulBy]), bL.below, le_rfl⟩ bL₁ kL q₁
      obtain ⟨_, _, o, -⟩ := (tri_cone w).exists_octahedron (tj.map (tw v.g)) (s := toCone (j₁ ≫ i)) (by rw [hw]; exact tri_cone _)
      obtain ⟨_, _, o', -⟩ := tj₁.exists_octahedron ti (tri_cone _)
      have c := mass_coker (θ := θ) (ext_cone w) bL₁.below.mono ⟨(concave (nil_of_kills kL₀) bL.above).mono, (s.raises bL.below).mono⟩
        (o.isExt.above₁ (o'.isExt.above₂ aI₁.mono aD.mono) (concave (nil_iff.2 ⟨_, k⟩) bI.above))
      refine f.ext tj₁.isExt first rest (by linarith [plus bL₁, σ.proj_additive (θ + 3 * π / 8) tj₁.isExt]) ?_
      rw [σ.proj_additive _ tj.isExt]
      linarith [mul_le_mul_of_nonneg_left (plus bL) d₀, s.proj (θ + 3 * π / 8) L, σ.proj_additive (θ + 3 * π / 8) (ext_res v L),
        σ.proj_additive (θ - 3 * π / 8) tj₁.isExt]
  obtain ⟨L, I, D, j, p, i, d, tj, ti, e, bL, aI, aD, kL, kI, m⟩ := kernel (n := n) x.mono (k.of_dvd (pow_dvd_pow v n.le_succ))
  have q₁ := kept_kernel kept tj ti e bL.below aD q
  have h := key n tj ti e bL ⟨aI.mono, tj.isExt.below₃ bL.below x.below.mono⟩ aD kL kI (kept.ext₃ tj.isExt q₁ q)
  have narrow : σ.proj (θ + 3 * π / 8) X - σ.proj (θ - 3 * π / 8) X ≤ 2 * δ * σ.mass X := by
    have a := σ.mass_mul_cos_le (θ := θ + π / 2 - π) (w := δ + π / 2) x.mono (by angles)
    rw [cos_add_pi_div_two, σ.proj_sub_pi] at a
    rw [proj_sub]
    linarith [mul_le_mul_of_nonneg_left (sin_le d₀) (σ.mass_nonneg X), mul_le_mul_of_nonneg_right (sin_le_one (3 * π / 8)) (σ.proj_nonneg (θ := θ + π / 2) x.mono)]
  refine f.ext tj.isExt (le _ L (lifts_self kL) bL kL q₁) h (by linarith [σ.proj_additive (θ + 3 * π / 8) tj.isExt, plus bL, pl (θ + 3 * π / 8) X]) ?_
  linarith [σ.proj_additive (θ - 3 * π / 8) tj.isExt, pl (θ - 3 * π / 8) L, mul_le_mul_of_nonneg_left (pl (θ + 3 * π / 8) X) d₀]

end FormsAsCovers.Infinity.True.Layers
