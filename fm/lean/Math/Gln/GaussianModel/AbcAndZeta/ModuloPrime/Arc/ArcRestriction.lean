import Gln.GaussianModel.AbcAndZeta.ModuloPrime.Family.Steps
import Gln.GaussianModel.AbcAndZeta.ModuloPrime.Saturation.PencilFibre
later_mathlib

open Set Discrete CatZeroCone EuclideanCone ParabolicBundle MetricLattice
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace ModP.Indicator

open CenteredFamily IsSelfAbsorbing

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {G : GaussianModel K}
  [G.IsModP p] {Γ Δ : Type} [Fintype Γ] [Fintype Δ] [AddCommGroup Γ] [AddCommGroup Δ]
  {r s s' t t' : ℝ}

local notation:max "p^" s:max => (p : ℝ≥0) ^ (s : ℝ)

theorem rpow_le_rpow (le : s ≤ t) : p^s ≤ p^t :=
  NNReal.rpow_le_rpow_of_exponent_le (mod_cast NeZero.one_le) le

theorem rpow_add_one : p^(s + 1) = p * p^s := by
  rw [NNReal.rpow_add_one (NeZero.ne _), mul_comm]

variable (p s t) in
def keepArc (Y : Indicator G.M.Filtration Γ) : Indicator G.M.Filtration Γ :=
  (leastSaturating p (p^(t - 1) • Y.family)).step p^s

local notation "T" => keepArc p

variable {Y Z : Indicator G.M.Filtration Γ}

theorem leastSaturating_rpow_le : leastSaturating p (p^(t - 1) • Y.family) ≤ p^t • Y.family := by
  grw [leastSaturating_le, smul_smul, ← rpow_add_one, sub_add_cancel]

theorem keepArc_le : T s t Y ≤ Y :=
  step_le_of_le_smul leastSaturating_rpow_le (NNReal.rpow_pos (NeZero.pos _))

theorem keepArc_eq_self (long : s + 1 ≤ t) : T s t Y = Y :=
  keepArc_le.antisymm <| le_step_iff.2 <| by
    grw [← le_leastSaturating, rpow_le_rpow (le_sub_iff_add_le.2 long)]

theorem keepArc_eq_bot (lt : t < s) : T s t Y = ⊥ :=
  step_eq_bot (by grw [leastSaturating_rpow_le, Y.le_one])
    (NNReal.rpow_lt_rpow_of_exponent_lt (mod_cast (Fact.out : p.Prime).one_lt) lt)

theorem restrict_keepArc_le {φ : Δ →+ Γ} {Y' : Indicator G.M.Filtration Δ} (le : Y.restrict φ ≤ Y')
    (left : s' ≤ s) (right : t ≤ t') : (T s t Y).restrict φ ≤ T s' t' Y' := by
  have weights : LeAlong φ (p^(t - 1) • Y.family) (p^(t' - 1) • Y'.family) :=
    .of_le_left (by grw [rpow_le_rpow (sub_le_sub_right right 1)]) ((restrict_le_iff.1 le).smul _)
  exact (weights.leastSaturating.step _).trans (step_le_step le_self (rpow_le_rpow left))

@[gcongr] theorem keepArc_le_keepArc (left : s' ≤ s) (right : t ≤ t') (le : Y ≤ Z) :
    T s t Y ≤ T s' t' Z := by
  simpa using restrict_keepArc_le (φ := .id Γ) (by simpa using le) left right

theorem exists_le_keepArc_add (r) (kept : Y ≤ T s t Y) :
    ∃ Z : Indicator G.M.Filtration Γ, val Z = val Y ∧ Z ≤ T (s + r) (t + r) Z := by
  let a := p^r
  have ne : a ≠ 0 := (NNReal.rpow_pos (NeZero.pos _)).ne'
  let ρ (x : CenteredFamily G.M.Filtration Γ) := a⁻¹ • x.dilate a
  have mono {x y} (le : x ≤ y) : ρ x ≤ ρ y := (le.dilate a).smul _
  have isometry (x y) : ⟪ρ x, ρ y⟫ = ⟪x, y⟫ := by
    simp [ρ, inner_smul_smul, inner_dilate, sq, mul_assoc, mul_left_comm _ (a : ℝ), ne]
  have one : ρ 1 = 1 := by simp [ρ, dilate_one, ne]
  have mass : ⟪1, ρ Y.family⟫ = ⟪1, Y.family⟫ := by rw [← isometry 1 Y.family, one]
  let Z : Indicator G.M.Filtration Γ :=
    { family := ρ Y.family
      le_self := mono le_self
      le_one := one ▸ mono Y.le_one
      inner_one := by rw [mass, ← inner_self, isometry, inner_self, Y.inner_one] }
  have scale (s) : p^(s + r) • Z.family = (p^s • Y.family).dilate a := by
    simp [Z, ρ, dilate_smul, NNReal.rpow_add, NeZero.ne, mul_smul, ne, a]
  refine ⟨Z, mass, le_step_iff.2 ?_⟩
  simpa only [add_sub_right_comm, scale] using
    CenteredFamily.le_trans ((le_step_iff.1 kept).dilate a) (dilate_leastSaturating_le ne)

local notation "pY" => Y.restrict (nsmulAddMonoidHom p)
local notation "η" t:max => pencilFibre p (p^(t - 1) • Y.family)
local notation "L" t:max s:max => step (η t) p^s
local notation "im " U:max => restrict U (AddMonoidHom.inl Γ Γ)
local notation "ker " U:max =>
  restrict (U ⊓ preimage ⊥ (AddMonoidHom.inl Γ Γ)) (AddMonoidHom.inr Γ Γ)

theorem step_pencil_mono (right : t ≤ t') (left : s' ≤ s) : L t s ≤ L t' s' :=
  step_le_step (pencilFibre_mono (by grw [rpow_le_rpow (sub_le_sub_right right 1)]))
    (rpow_le_rpow left)

theorem restrict_step_pencil_le : (L (t + 1) (s + 1)).restrict (shearHom (.id _)) ≤ L t s := by
  have frobenius : LeAlong (shearHom (.id _)) (η (t + 1)) ((p : ℝ≥0) • η t) := by
    simpa only [add_sub_right_comm, rpow_add_one, mul_smul] using pencilFibre_smul_leAlong
  grw [frobenius.step, rpow_add_one, step_smul (NeZero.ne _)]

theorem keepArc_le_restrict_step_pencil : T s t Y ≤ im (L t (s + 1)) := by
  grw [← step_restrict (NNReal.rpow_pos (NeZero.pos _)), ← smul_leastSaturating_le_restrict,
    rpow_add_one, step_smul (NeZero.ne _), keepArc]

theorem restrict_step_pencil_inf_le : ker (L t s) ≤ T s t Y ⊔ pY := by
  have pos : 0 < p^s := NNReal.rpow_pos (NeZero.pos _)
  let k := (η t).meetAlong 0 (.inl Γ Γ)
  let bound := leastSaturating p (p^(t - 1) • Y.family) ∔ (p * (p * p^(t - 1))) • family pY
  have kernel : LeAlong (AddMonoidHom.inr Γ Γ) k bound := by
    simpa [k, bound, restrict, smul_joinAlong, mul_smul] using
      meetAlong_pencilFibre_leAlong (p := p) (f := p^(t - 1) • Y.family)
  calc ker (L t s)
    _ = (k.step p^s).restrict (.inr Γ Γ) := by
      rw [step_meetAlong, step_eq_bot (CenteredFamily.zero_le _) pos]
    _ ≤ bound.step p^s := kernel.step _
    _ ≤ T s t Y ⊔ pY := step_coneAdd_smul_le pos

theorem keepArc_inf_keepArc_le_sup (left : s' ∈ Icc s (s + 1)) (right : t' ∈ Icc t (t + 1)) :
    T s t Y ⊓ T s' t' Y ≤ T s' t Y ⊔ T (s + 1) t' Y ⊔ pY := by
  have frobenius : (L t' (s' + 1)).restrict (shearHom (.id _)) ≤ L t s' :=
    (restrict_mono (step_pencil_mono right.2 le_rfl)).trans restrict_step_pencil_le
  calc T s t Y ⊓ T s' t' Y
    _ ≤ im (L t (s + 1)) ⊓ im (L t' (s' + 1)) :=
      inf_le_inf keepArc_le_restrict_step_pencil keepArc_le_restrict_step_pencil
    _ ≤ ker (L t s') ⊔ ker (L t' (s + 1)) :=
      restrict_inl_inf_restrict_inl_le (step_pencil_mono le_rfl left.2)
        (step_pencil_mono right.1 le_rfl) frobenius (step_pencil_mono le_rfl (by grw [left.1]))
    _ ≤ (T s' t Y ⊔ pY) ⊔ (T (s + 1) t' Y ⊔ pY) :=
      sup_le_sup restrict_step_pencil_inf_le restrict_step_pencil_inf_le
    _ = _ := (sup_sup_distrib_right ..).symm

theorem keepArc_le_sup (s) (short : t ≤ r + 1) : T r t Y ≤ T r s Y ⊔ T s t Y ⊔ pY := by
  obtain outside | left := le_total s r
  · grw [← le_sup_left, ← le_sup_right, outside]
  obtain outside | right := le_total t s
  · grw [← le_sup_left, ← le_sup_left, outside]
  have meet : T (s - 1) s Y ⊓ T r t Y ≤ T r s Y ⊔ T (s - 1 + 1) t Y ⊔ pY :=
    keepArc_inf_keepArc_le_sup (by grind) (by grind)
  simpa [keepArc_eq_self, keepArc_le] using meet

theorem keepArc_inf_keepArc_le (left : t < s') (right : t' < s + 1) : T s t Y ⊓ T s' t' Y ≤ pY := by
  by_cases empty : t < s ∨ t' < s'
  · cases empty <;> simp [keepArc_eq_bot, *]
  grw [keepArc_inf_keepArc_le_sup (by grind) (by grind), keepArc_eq_bot left, keepArc_eq_bot right,
    sup_idem, bot_sup_eq]

end ModP.Indicator
