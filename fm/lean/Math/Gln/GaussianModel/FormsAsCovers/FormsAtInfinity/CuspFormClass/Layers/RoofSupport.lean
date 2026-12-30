import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Layers.LayerLifting

noncomputable section

namespace FormsAsCovers.Infinity.True.Layers

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Grand.GradedComplexes Tests Tests.Mods Real ExcessMassBand
open RamanujanBound.Descent (cone toCone tri_cone ext_cone ext_comp)
open Thickness (Kept ext_of Thick isTriClass_thick)

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r : ℕ} {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {p q : Form 𝒜} {X Y Z O E E' : 𝔸.Mod R} {σ : Stability (𝔸.Mod R)} {a b c d κ θ : ℝ} {Q : 𝔸.Mod R → Prop} {g g' : G}

abbrev IsKilledByForm (p : Form 𝒜) (X : 𝔸.Mod R) : Prop := Kills p (𝟙 X.obj)

namespace IsKilledByForm

theorem zero (z : IsZero X) : IsKilledByForm p X := (FinPart.isZero_iff.1 z).eq_of_src ..

theorem isZero (h : IsKilledByForm 1 X) : IsZero X := FinPart.isZero_iff.2 ((avoids_one _).isZero (nil_of_kills h))

theorem mono (h : IsKilledByForm p X) (d : p ∣ q) : IsKilledByForm q X := h.of_dvd d

theorem iso (h : IsKilledByForm p X) (e : X ≅ Y) : IsKilledByForm p Y := kills_iso ((isFin _).ι.mapIso e) h

theorem shift (h : IsKilledByForm p X) (n : ℤ) : IsKilledByForm p (X⟦n⟧) := kills_iso (FinPart.shiftIso ..).symm ((kills_shift n).2 h)

theorem twist (h : IsKilledByForm p X) (g : G) : IsKilledByForm p ((tw g).obj X) := kills_twist_obj.2 h

theorem ext₂ (t : IsExt X Y Z) (h : IsKilledByForm p X) (k : IsKilledByForm q Z) : IsKilledByForm (p * q) Y := Mods.kills_ext (FinPart.isExt_iff.1 t) h k

theorem ext₁ (t : IsExt X Y Z) (h : IsKilledByForm p Y) (k : IsKilledByForm q Z) : IsKilledByForm (p * q) X := mul_comm q p ▸ ext₂ t.inv (k.shift _) h

theorem ext₃ (t : IsExt X Y Z) (h : IsKilledByForm p X) (k : IsKilledByForm q Y) : IsKilledByForm (p * q) Z := mul_comm q p ▸ ext₂ t.rot k (h.shift _)

theorem cone (h : IsKilledByForm p X) (q : Form 𝒜) : IsKilledByForm (p ^ 2) (res q X) := sq p ▸ ext₃ (ext_res q X) h (h.twist _)

theorem self (p : Form 𝒜) (X : 𝔸.Mod R) : IsKilledByForm (p ^ 2) (res p X) := sq p ▸ Mods.kills_cone ..

theorem pow (h : IsKilledByForm p X) (n : ℕ) (z : n ≠ 0 := by omega) : IsKilledByForm (p ^ n) X := h.mono (dvd_pow_self _ z)

end IsKilledByForm

variable (σ Q c X Y) in
def Close : Prop := ∃ O E E', IsExt O X E ∧ IsExt O Y E' ∧ Q E ∧ Q E' ∧ σ.mass E + σ.mass E' ≤ c

theorem Close.of (kept : Kept σ Q) (t : IsExt X Y E) (q : Q E) (l : σ.mass E ≤ c) : Close X Y σ c Q :=
  have z := isZero_zero (𝔸.Mod R); ⟨X, _, E, .id_zero X z, t, kept.zero z, q, by simpa [σ.mass_zero z]⟩

theorem Close.symm : Close X Y σ c Q → Close Y X σ c Q := fun ⟨O, E, E', t, t', q, q', l⟩ => ⟨O, E', E, t', t, q', q, by linarith⟩

theorem Close.trans (kept : Kept σ Q) (h : Close X Y σ a Q) (k : Close Y Z σ b Q) (l : a + b ≤ c) : Close X Z σ c Q := by
  obtain ⟨O₁, E₁, F₁, t₁, ⟨_, _, s₁⟩, e₁, f₁, l₁⟩ := h
  obtain ⟨O₂, F₂, E₂, ⟨_, _, s₂⟩, t₂, f₂, e₂, l₂⟩ := k
  obtain ⟨O, _, _, x₂, x₁⟩ := exists_cross s₁ s₂
  obtain ⟨W₁, u₁, v₁⟩ := x₁.isExt.inv.assoc t₁
  obtain ⟨W₂, u₂, v₂⟩ := x₂.isExt.inv.assoc t₂
  exact ⟨_, W₁, W₂, u₁, u₂, kept.ext₂ v₁ f₂ e₁, kept.ext₂ v₂ f₁ e₂, by linarith [σ.isNorm.le_add v₁, σ.isNorm.le_add v₂]⟩

theorem exists_move (kept : Kept σ Q) (t : IsExt O X E) (t' : IsExt O Y E') (k : IsKilledByForm p X) (e : Q E) (e' : Q E') (s : Gentle σ κ p.g) :
    ∃ O₁ E₁ E₂, IsExt O₁ X E₁ ∧ IsExt O₁ Y E₂ ∧ Q E₁ ∧ Q E₂ ∧ σ.mass E₁ + σ.mass E₂ ≤ (2 * κ + 1) * (σ.mass E + σ.mass E') ∧
      IsKilledByForm (p ^ 2) E₁ ∧ ∀ q, IsKilledByForm q E → IsKilledByForm (q ^ 2) E₁ := by
  obtain ⟨f, g, t⟩ := t
  obtain ⟨i, ti⟩ := (tri_res p E).inv
  obtain ⟨g, rfl⟩ := ti.lift g (kills_iff.1 k.src)
  obtain ⟨O₁, j, tj⟩ := IsTri.cocone g
  obtain ⟨_, _, o, -⟩ := tj.octahedral_cocone ti.inv.choose_spec t
  obtain ⟨W, u, v⟩ := o.isExt.assoc t'
  refine ⟨O₁, _, W, tj.isExt, u, kept.shift _ (kept_res kept e p), kept.ext₂ v (kept.shift _ (kept.twist _ e)) e', ?_, (IsKilledByForm.self ..).shift _, fun q h => (h.cone p).shift _⟩
  have := σ.isNorm.le_add v
  rw [σ.mass_shift] at this ⊢
  linarith [σ.isNorm.le₃ (ext_res p E), s.mass E, mul_nonneg s.nonneg (σ.mass_nonneg E')]

theorem ext_slice (t : IsExt X E O) (x : σ.Between a b X) : IsExt X (σ.slice (a - π) b E) (σ.slice (a - π) b O) :=
  ((t.lo_of_below x.below).1.rot.hi_of_above (x.above.shift (θ := a - π) 1)).1.of_rot

theorem kept_slice (kept : Kept σ Q) (x : Q X) (a b : ℝ) : Q (σ.slice a b X) :=
  have l := kept.cuts (σ.cuts b X) x; kept.ext₃ (σ.isExt ..) (kept.cuts (σ.cuts ..) l) l

variable [Module ℝ G] {A : Ample 𝔸}

def Small (A : Ample 𝔸) (a : ℝ) (g : G) : Prop := a • 𝔸.h + g ∈ A.nef ∧ a • 𝔸.h - g ∈ A.nef

namespace Small

theorem smul (h : Small A a g) (l : |c| ≤ b) : Small A (b * a) (c • g) := by
  have k (c : ℝ) (l : |c| ≤ b) : (b * a) • 𝔸.h + c • g ∈ A.nef := by
    rw [abs_le] at l
    convert add_mem (A.nef.smul_mem (r := (b + c) / 2) (by linarith) h.1) (A.nef.smul_mem (r := (b - c) / 2) (by linarith) h.2) using 1
    module
  exact ⟨k c l, by simpa [sub_eq_add_neg] using k (-c) (by simpa)⟩

theorem mono (h : Small A a g) (l : a ≤ b := by norm_num) : Small A b g :=
  ⟨by simpa using A.mono (g := -g) (by simpa using h.1) l, A.mono h.2 l⟩

theorem neg (h : Small A a g) : Small A a (-g) := by simpa using h.smul (c := -1) (b := 1) (by simp)

theorem add (h : Small A a g) (k : Small A b g') (l : a + b ≤ c := by norm_num) : Small A c (g + g') :=
  mono ⟨by convert add_mem h.1 k.1 using 1; module, by convert add_mem h.2 k.2 using 1; module⟩ l

theorem sub (h : Small A a g) (k : Small A b g') (l : a + b ≤ c := by norm_num) : Small A c (g - g') := sub_eq_add_neg g g' ▸ h.add k.neg l

theorem mul (h : Small A a p.g) (k : Small A b q.g) (l : a + b ≤ c := by norm_num) : Small A c (p * q).g := h.add k l

theorem nsmul (h : Small A a g) (n : ℕ) (l : n * a ≤ c := by norm_num) : Small A c (n • g) :=
  Nat.cast_smul_eq_nsmul ℝ n g ▸ (h.smul (b := n) (by simp)).mono l

theorem pow (h : Small A a p.g) (n : ℕ) (l : n * a ≤ c := by norm_num) : Small A c (p ^ n).g := by simpa using h.nsmul n l

theorem nef (h : Small A 1 g) : 𝔸.h - g ∈ A.nef := by simpa using h.2

end Small

structure Usual (A : Ample 𝔸) (σ : Stability (𝔸.Mod R)) (κ : ℝ) : Prop where
  mild : IsMild σ
  one_le : 1 ≤ κ
  comp (M : 𝔸.Mod R) : σ.mass M ≤ κ * ‖M‖ ∧ ‖M‖ ≤ κ * σ.mass M
  gentle {g : G} : Small A 1 g → Gentle σ κ g

theorem exists_usual (r n₀ : ℕ) [NeZero r] : ∃ κ : ℝ, 1 ≤ κ ∧ ∀ {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B]
    {𝒜 : G → S} [GradedRing 𝒜] {𝔸 : Axes 𝒜 r} [Module ℝ G] (A : Ample 𝔸), RegularFrom 𝔸 n₀ → ∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R],
    ∃ σ : Stability (𝔸.Mod R), Usual A σ κ := by
  obtain ⟨c, pc, mild⟩ := exists_mild r n₀
  obtain ⟨κ, one, l₁, l₂⟩ : ∃ κ : ℝ, 1 ≤ κ ∧ c ≤ κ ∧ c * 2 ^ twistCostConstant r * c ≤ κ := ⟨max 1 (max c (c * 2 ^ twistCostConstant r * c)), by simp⟩
  refine ⟨κ, one, fun {G B S _ _ _ _ _ 𝒜 _ 𝔸 _} A reg R _ _ _ => ?_⟩
  obtain ⟨σ, m, cmp⟩ := mild reg R
  have mass {g} (h : Small A 1 g) (X : 𝔸.Mod R) : σ.mass ((tw g).obj X) ≤ κ * σ.mass X := by
    have := σ.mass_nonneg X
    grw [(cmp _).1, norm_tw_le A le_rfl (by simpa using h.1) (by simpa using h.2) (.refl _), (cmp X).2, ← l₂]
    simp [mul_assoc]
  refine ⟨σ, m, one, fun M => ⟨(cmp M).1.trans (mul_le_mul_of_nonneg_right l₁ (by simp)), (cmp M).2.trans (mul_le_mul_of_nonneg_right l₁ (by simp))⟩,
    fun {g} h => ⟨by positivity, fun t N b => σ.below_iff.2 fun M a f => ?_, A.lowers m h.nef, mass h, mass h.neg⟩⟩
  exact (ExcessMassBand.map_eq_zero (k := -g)).1 ((b.of_iso ((negIso g).app N).symm).perp (A.lowers m h.neg.nef a) (by angles) _)

theorem Usual.slight (U : Usual A σ κ) (h : Small A 1 g) : Slight σ p g := fun _ _ _ a => (U.gentle h).lowers a

theorem Usual.cuts (U : Usual A σ κ) (h : Small A 1 p.g) (t : σ.Cuts θ X Y Z) (k : IsKilledByForm p Y) : IsKilledByForm p X ∧ IsKilledByForm p Z :=
  Kills.cuts (U.gentle h).lowers (by angles) t k

theorem Usual.mass_res (U : Usual A σ κ) (h : Small A 1 p.g) (X : 𝔸.Mod R) : σ.mass (res p X) ≤ 2 * κ * σ.mass X := by
  linarith [σ.isNorm.le₃ (ext_res p X), (U.gentle h).mass X, le_mul_of_one_le_left (σ.mass_nonneg X) U.one_le]

theorem Close.exists (h : Close X Y σ c Q) (U : Usual A σ κ) (kept : Kept σ Q) (sp : Small A 6⁻¹ p.g) (sq : Small A 6⁻¹ q.g)
    (x : IsKilledByForm p X ∧ IsKilledByForm q X ∧ σ.Between a b X) (y : IsKilledByForm p Y ∧ IsKilledByForm q Y ∧ σ.Between a b Y) :
    ∃ O E E', IsExt X E O ∧ IsExt Y E' O ∧ σ.mass E + σ.mass E' ≤ (2 * κ + 1) ^ 2 * c ∧
      (Q E ∧ IsKilledByForm (p ^ 6) E ∧ IsKilledByForm (q ^ 6) E ∧ σ.Between (a - π) b E) ∧ Q E' ∧ IsKilledByForm (p ^ 6) E' ∧ IsKilledByForm (q ^ 6) E' ∧ σ.Between (a - π) b E' := by
  have := U.one_le
  obtain ⟨O, E, E', t, t', e, e', l⟩ := h
  obtain ⟨O, E₁, E₁', t, t', e, e', l₁, kp, -⟩ := exists_move kept t t' x.1 e e' (U.gentle sp.mono)
  obtain ⟨O, E₂, E₂', t, t', e, e', l₂, kq, keep⟩ := exists_move kept t t' x.2.1 e e' (U.gentle sq.mono)
  have both {p : Form 𝒜} (s : Small A 6⁻¹ p.g) (x : IsKilledByForm p X) (y : IsKilledByForm p Y) (k : IsKilledByForm ((p ^ 2) ^ 2) E₂) :
      IsKilledByForm (p ^ 6) (σ.slice (a - π) b E₂) ∧ IsKilledByForm (p ^ 6) (σ.slice (a - π) b E₂') := by
    constructor <;> refine (U.cuts (s.pow 6) (σ.cuts ..) (U.cuts (s.pow 6) (σ.cuts ..) ?_).1).2
    · exact k.mono (pow_mul p .. ▸ pow_dvd_pow _ (by simp))
    · exact ((x.ext₁ t k).ext₃ t' y).mono (by rw [← pow_mul, ← pow_succ', ← pow_succ])
  have hp := both sp x.1 y.1 (keep _ kp)
  have hq := both sq x.2.1 y.2.1 (kq.pow 2)
  refine ⟨_, _, _, ext_slice t.rot x.2.2, ext_slice t'.rot y.2.2, ?_, ⟨kept_slice kept e .., hp.1, hq.1, σ.between_slice ..⟩, kept_slice kept e' .., hp.2, hq.2, σ.between_slice ..⟩
  grw [σ.mass_slice_le, σ.mass_slice_le, l₂, l₁, l]; apply le_of_eq; ring

end FormsAsCovers.Infinity.True.Layers
