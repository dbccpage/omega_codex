import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Band.LongFiltrations
import Gln.GaussianModel.FormsAsCovers.SheafTests.Complexes.CutPolynomialGrowth

noncomputable section

namespace FormsAsCovers.Infinity

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Grand.GradedComplexes Tests Tests.Mods Real
open RamanujanBound.Descent (cone toCone tri_cone)

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r : ℕ} {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {y z : Form 𝒜} {X Y : 𝔸.Mod R}

theorem exists_cone (u : X ⟶ Y) (k : Kills z (𝟙 Y.obj)) :
    ∃ (O : 𝔸.Mod R) (i : (tw (-z.g)).obj X ⟶ X) (p : X ⟶ O), IsTri i p ∧ i ≫ u = 0 ∧ Kills (z * z) (𝟙 O.obj) := by
  let e := 𝔸.twistAdd R (-z.g) z.g 0 (neg_add_cancel _) ≪≫ 𝔸.twistZero R
  let f := ((𝔸.twist R (-z.g)).obj X.obj).times z.cen z.g
  let i : (tw (-z.g)).obj X ⟶ X := ObjectProperty.homMk (f ≫ e.hom.app X.obj)
  obtain ⟨O, p, t⟩ := IsTri.cone i
  refine ⟨O, i, p, t, ObjectProperty.hom_ext _ ?_, ?_⟩
  · have a := e.hom.naturality u.hom
    have b : Kills z ((𝔸.twist R (-z.g)).map u.hom) := kills_twist.2 k.tgt
    rw [Kills, comp_times] at b
    change (f ≫ e.hom.app X.obj) ≫ (𝟭 _).map u.hom = 0
    rw [Category.assoc, ← a, ← Category.assoc]
    exact (congrArg (· ≫ e.hom.app Y.obj) b).trans zero_comp
  · have t' : IsTri f (e.hom.app X.obj ≫ p.hom) := (t.map (isFin _).ι).of_iso (.refl _) (e.app X.obj).symm (.refl _)
      (by change (f ≫ e.hom.app X.obj) ≫ e.inv.app X.obj = 𝟙 _ ≫ f; rw [Category.assoc, e.hom_inv_id_app]; simp)
      (by change p.hom ≫ 𝟙 _ = e.inv.app X.obj ≫ e.hom.app X.obj ≫ p.hom; rw [e.inv_hom_id_app_assoc]; simp)
    exact kills_iso ((tri_cone f).cone_unique t').choose (Mods.kills_cone ..)

variable [Module ℝ G] (A : Ample 𝔸) {x : ℕ}

variable (R y) in
def formDivisorPair (h : x • 𝔸.h + z.g ∈ A.nef) (h' : x • 𝔸.h - z.g ∈ A.nef) : DivisorPair (𝔸.Mod R) where
  μ M := ‖M‖
  norm := FinPart.isNorm
  Q M := Nil y M.obj
  left := (nilClass y).fin
  Z n M := Kills (z ^ n) (𝟙 M.obj)
  zero _ h := (FinPart.isZero_iff.1 h).eq_of_src ..
  shift h := kills_iso (FinPart.shiftIso ..).symm ((kills_shift 1).2 h)
  ext e a c := pow_add z .. ▸ Mods.kills_ext (FinPart.isExt_iff.1 e) a c
  K n := (2 * (n * x + 1 : ℕ)) ^ twistCostConstant r
  one_le n := one_le_pow₀ (by norm_cast; omega)
  factor {n X Y} u q k := by
    obtain ⟨O, i, p, t, e, o⟩ := exists_cone u k
    refine ⟨_, O, i, p, t, e, ?_, pow_add z .. ▸ o, norm_tw_le A (by omega) ?_ ?_ (.refl _)⟩
    · exact nil_iff.2 ((nil_iff.1 q).imp fun _ => kills_twist_obj.2)
    · convert add_mem A.mem (nsmul_mem h' n) using 1; simp; module
    · convert add_mem A.mem (nsmul_mem h n) using 1; simp; module

variable {A} {σ : Stability (𝔸.Mod R)} {c θ : ℝ}

theorem cuts_of_between (h : x • 𝔸.h + z.g ∈ A.nef) (h' : x • 𝔸.h - z.g ∈ A.nef) (m : IsMild σ) (p : 0 ≤ c) (le : ∀ M, ‖M‖ ≤ c * σ.mass M)
    (sy : 𝔸.h - y.g ∈ A.nef) (sz : 𝔸.h - z.g ∈ A.nef) (n : ℕ) (b : σ.Between θ (θ + n * (π / 8)) X) (k : Kills (y * z) (𝟙 X.obj)) :
    (formDivisorPair R y A h h').Cuts (3 * n) (2 * c * (3 * (formDivisorPair R y A h h').K 1) ^ n * σ.mass X) X := by
  have slight {g} (s : 𝔸.h - g ∈ A.nef) : Slight σ (1 : Form 𝒜) g := fun _ _ _ a => A.lowers m s a
  have res : Respects σ (1 : Form 𝒜) ∅ := ⟨fun _ _ => ⟨avoids_one _, avoids_one _⟩, nofun⟩
  induction n generalizing X θ with
  | zero =>
    have z := b.isZero (by simp)
    exact ⟨X, X, .id_zero X z, (formDivisorPair R y A h h').left.zero z, (formDivisorPair R y A h h').zero _ z, by
      change ‖X‖ + ‖X‖ ≤ _; linarith [le X]⟩
  | succ n ih =>
    have cut := σ.cuts (θ + π / 8) X
    obtain ⟨k₁, k₂⟩ := Kills.cuts (ε := π / 8 + π / 8) (fun _ _ a => ((A.lowers m sz (A.lowers m sy a)).of_iso (twAdd _ rfl)).mono) (by linarith [pi_pos]) cut k
    have b₁ := b.above.between_lo (θ + π / 8)
    obtain ⟨L, I, e, ⟨-, kL, bL⟩, -, kI, bI, -⟩ := res.step (θ := θ - π / 8) ⟨avoids_one _, nofun⟩ b₁.mono (A.lowers m sy b₁.above) (slight sy) (slight sz) k₁
    have first : (formDivisorPair R y A h h').Cuts 1 (2 * c * σ.mass (σ.lo (θ + π / 8) X)) (σ.lo (θ + π / 8) X) := by
      refine ⟨L, I, e, nil_of_kills kL, by simpa [formDivisorPair] using kI, ?_⟩
      have : σ.mass L + σ.mass I ≤ 2 * σ.mass (σ.lo (θ + π / 8) X) := by
        have le {L} (b : σ.Between (θ - π / 8) (θ - π / 8 + π / 2) L) : σ.mass L ≤ 2 * σ.proj (θ + π / 8) L := by
          have := σ.mass_mul_cos_le' (θ := θ + π / 8) (w := π / 3) ⟨b.above.mono, b.below.mono⟩ (by angles) (by angles)
          rw [cos_pi_div_three] at this; linarith
        have : σ.proj (θ + π / 8) (σ.lo (θ + π / 8) X) ≤ σ.mass (σ.lo (θ + π / 8) X) := by grw [σ.proj_le, σ.norm_Z_le]
        linarith [le bL, le (L := I) bI.mono, σ.proj_additive (θ + π / 8) e]
      change ‖L‖ + ‖I‖ ≤ _
      linarith [le L, le I, mul_le_mul_of_nonneg_left this p]
    refine (first.ext cut.isExt (ih (θ := θ + π / 8) ((b.below.between_hi _).mono le_rfl (by push_cast; linarith)) k₂)).mono (by omega) ?_
    have o : 1 ≤ (3 * (formDivisorPair R y A h h').K 1) ^ (n + 1) := one_le_pow₀ (by linarith [(formDivisorPair R y A h h').one_le 1])
    have := le_mul_of_one_le_left ((FinPart.norm_nonneg _).trans (le (σ.lo (θ + π / 8) X))) o
    rw [σ.mass_cuts cut]
    rw [pow_succ] at this ⊢
    linarith

end FormsAsCovers.Infinity
