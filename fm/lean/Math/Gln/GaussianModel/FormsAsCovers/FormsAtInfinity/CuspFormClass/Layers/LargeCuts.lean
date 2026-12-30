import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Layers.RoofSupport

noncomputable section

namespace FormsAsCovers.Infinity.True.Layers

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Grand.GradedComplexes Tests Tests.Mods Real ExcessMassBand
open RamanujanBound.Descent (cone toCone tri_cone ext_cone ext_comp)
open Thickness (Kept ext_of Thick isTriClass_thick)
open Filter

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r : ℕ} {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] [Module ℝ G] {A : Ample 𝔸} {p q y : Form 𝒜} {M : 𝔸.Mod R} {σ : Stability (𝔸.Mod R)} {Q Q' : 𝔸.Mod R → Prop} {ξ : ℝ → Form 𝒜} {γ : G}

def Concave (A : Ample 𝔸) (y : Form 𝒜) : Prop := ∃ (k : Form 𝒜) (n : ℕ), 𝔸.NoZero {k.x, y.x} ∧ k.g ∈ A.nef ∧ 𝔸.h - k.g ∈ A.nef ∧ n • k.g - y.g ∈ A.nef

theorem above_of_avoids {k : Form 𝒜} {n : ℕ} {g θ} (m : IsMild σ) (c : n • k.g - g ∈ A.nef) (v : Avoids k M.obj) (a : σ.above θ M) : σ.above θ ((tw g).obj M) :=
  σ.above_iff.2 fun _ b _ => (ExcessMassBand.map_eq_zero (k := n • k.g - g)).1 ((A.below m c b).perp (a.of_iso ((v.pow n).iso ≪≫ (twAdd M (by simp)).symm)) le_rfl _)

theorem Concave.lowers (h : Concave A y) (m : IsMild σ) : LowersOn σ y y.g 0 := fun _ _ n a =>
  let ⟨_, _, z, _, _, c⟩ := h; (above_of_avoids m c (avoids_of_nil z n) a).mono

theorem Concave.kept (h : Concave A y) (m : IsMild σ) (kept : Kept σ Q) : Kept σ fun M => Q M ∧ Nil y M.obj := by
  obtain ⟨k, n, z, nef, s, c⟩ := h
  have T := (nilClass (𝔸 := 𝔸) (R := R) y).fin
  refine ⟨⟨fun z => ⟨kept.zero z, T.zero z⟩, fun n x => ⟨kept.shift n x.1, T.shift n x.2⟩, fun t x y => ⟨kept.ext₂ t x.1 y.1, T.ext₂ t x.2 y.2⟩⟩,
    fun g x => ⟨kept.twist g x.1, nil_tw x.2 g⟩, fun t x => ⟨kept.cuts t x.1, nil_iff.2 ((nil_iff.1 x.2).imp fun b d => ?_)⟩⟩
  exact (Respects.kills (K := k) (Z := ∅) ⟨A.avoids_cuts m nef s, nofun⟩ t
    (fun _ _ v a => (above_of_avoids (A := A) (n := b * n) m (by simpa [mul_smul, smul_sub] using nsmul_mem c b) v a).mono) (avoids_of_nil z x.2) d).1

theorem Usual.kept {κ} (U : Usual A σ κ) (deg : ∀ δ, (ξ δ).g = δ • γ) : Kept σ (Thick ξ) :=
  ⟨isTriClass_thick, fun g h => h.twist A g, Thick.cuts A deg U.mild (zero_le_one.trans U.one_le) U.comp⟩

variable [NeZero r] [Algebra ℚ R] {n₀ : ℕ}

def largeCostCutConst (r n₀ : ℕ) [NeZero r] (n : ℝ) : ℝ := (r + 1) ^ 2 * (2 * (r + 1)) ^ twistCostConstant r * (4 * cutGrowthConstantCost r n₀ ^ 2) * ((r + 1) * (n + 2)) ^ growth r

theorem large (reg : RegularFrom 𝔸 n₀) (deg : ∀ δ, (ξ δ).g = δ • γ) (c : Concave A y) (x : Thick ξ M ∧ Nil y M.obj) {n k : ℕ} {Z : Set (Form 𝒜)}
    (s : ∀ z ∈ Z, IsKilledByForm (z ^ k) M ∧ ∀ j ≤ k, Small A (n + 1) (j • z.g)) (mp : p ∈ Z) (mq : q ∈ Z) :
    Pieces (‖·‖) (fun N => (Thick ξ N ∧ Nil y N.obj) ∧ IsKilledByForm p N ∧ IsKilledByForm q N ∧ ∀ z ∈ Z, IsKilledByForm (z ^ k) N) (largeCostCutConst r n₀ n * ‖M‖) M := by
  have h : Akin 𝔸 (veronese A n) := fun _ => ⟨n, 0, (pow_one _).symm⟩
  obtain ⟨F, _, _, M', ⟨i⟩, comm, ρ, κ⟩ := Thickness.exists_functors h M
  have down N : ‖F.obj N‖ ≤ (r + 1) * (2 * (r + 1)) ^ twistCostConstant r * ‖N‖ := by
    rw [mul_assoc]
    refine norm_le_rows _ fun j l => ?_
    have := norm_tw_le (M := N) (veroneseAmple A n) (n := r + 1) (by simp) (u := j • 𝔸.h) (add_mem (nsmul_mem (nsmul_mem A.mem _) _) (nsmul_mem A.mem _))
      (by change (r + 1) • (n + 1) • 𝔸.h - j • 𝔸.h ∈ A.nef; rw [smul_smul, sub_eq_add_neg, ← sub_nsmul _ (by nlinarith)]; exact nsmul_mem A.mem _) (.refl _)
    simpa [ρ] using (row_le_norm r.zero_le).trans this
  have up {M' M} (i : F.obj M' ≅ M) : ‖M'‖ ≤ (r + 1) * (((r + 1) * (n + 2)) ^ growth r * ‖M‖) := norm_le_rows _ fun j l => by
    rw [← ρ, row_iso i, show j • (veronese A n).h = ((j * (n + 1) : ℕ) : ℤ) • 𝔸.h by rw [natCast_zsmul, mul_smul]; rfl]
    refine (row_zsmul A M _).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ _) (by simp))
    norm_cast; nlinarith
  have thick : Thick ξ M' := squeeze_zero (fun _ => FinPart.norm_nonneg _) (fun δ => up ((comm ..).some.symm ≪≫ Cox.resIso (ξ δ) i))
    (by simpa using (Tendsto.const_mul (((r + 1) * (n + 2) : ℝ) ^ growth r) x.1).const_mul (r + 1 : ℝ))
  have c' : Concave (veroneseAmple A n) y := by
    obtain ⟨k, m, z, nef, s, c⟩ := c
    exact ⟨k, m, noZero_pow z n, nef, by change (n + 1) • 𝔸.h - k.g ∈ A.nef; convert add_mem (nsmul_mem A.mem n) s using 1; module, c⟩
  have key := Thickness.of_mild (M := M') (k := 4) (Q := fun N => (Thick ξ N ∧ Nil y N.obj) ∧ IsKilledByForm p N ∧ IsKilledByForm q N ∧ ∀ z ∈ Z, IsKilledByForm (z ^ k) N)
    (h.regular reg rfl) deg (veroneseAmple A n) (by simp) fun σ m kept => by
    have slight {z} (i : z ∈ Z) {j} (l : j ≤ k) : Slight σ 1 (j • z.g) := fun _ _ _ a => (veroneseAmple A n).lowers m (by
      change (n + 1) • 𝔸.h - _ ∈ A.nef; convert ((s z i).2 j l).2 using 2; module) a
    obtain rfl | pos := k.eq_zero_or_pos
    · exact .zero (IsKilledByForm.isZero ((κ _).1 (pow_zero p ▸ (s p mp).1))) (by simp)
    have cut {z} (i : z ∈ Z) {W : Set (Form 𝒜)} (w : ∀ z ∈ W, Slight σ 1 z.g) := Thickness.cut (σ := σ) (K := 1) (Z := W) ⟨fun _ _ => ⟨avoids_one _, avoids_one _⟩, w⟩
      (c'.kept m kept) (y := fun _ => z) (d := (· • z.g)) (k := k) (fun i => by module)
      (fun a b l _ => by simpa [sub_nsmul _ l, sub_eq_add_neg] using slight i (j := b - a) (by omega))
    simp only [Finset.prod_const, Finset.card_range] at cut
    have w : ∀ z ∈ (· ^ k) '' Z, Slight σ 1 z.g := Set.forall_mem_image.2 fun z i => by simpa using slight i le_rfl
    refine ((cut mp w M' ⟨thick, nil_iff.2 ((nil_iff.1 x.2).imp fun _ => (κ _).1)⟩ ⟨avoids_one _, Set.forall_mem_image.2 fun z i => (κ _).1 (s z i).1⟩
      ((κ _).1 (s p mp).1)).bind zero_le_two fun N ⟨⟨x, v⟩, _, _, d⟩ => ?_).mono (by linarith)
    exact (cut mq (Set.forall_mem_insert.2 ⟨by simpa using slight mp pos, w⟩) N x ⟨v.1, Set.forall_mem_insert.2 ⟨d, v.2⟩⟩ (v.2 _ ⟨q, mq, rfl⟩)).imp
      fun N ⟨⟨x, v⟩, _, _, d⟩ => ⟨x, v.2 _ (.inl rfl), d, fun z i => v.2 _ (.inr ⟨z, i, rfl⟩)⟩
  refine (key.map F (by positivity) fun N ⟨x, dp, dq, d⟩ =>
    .of ⟨⟨squeeze_zero (fun _ => FinPart.norm_nonneg _) (fun δ => (FinPart.isNorm.iso (comm (ξ δ) N).some).trans_le (down _))
      ((Tendsto.const_mul _ x.1).mono_right (by rw [mul_zero])), nil_iff.2 ((nil_iff.1 x.2).imp fun _ => (κ _).2 N)⟩,
        (κ _).2 N dp, (κ _).2 N dq, fun z i => (κ _).2 N (d z i)⟩ (down N)).mono ?_ i
  grw [up i, largeCostCutConst]; exact le_of_eq (by ring)

end FormsAsCovers.Infinity.True.Layers
