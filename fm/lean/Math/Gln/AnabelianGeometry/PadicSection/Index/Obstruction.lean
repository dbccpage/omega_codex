import Gln.AnabelianGeometry.PadicSection.Index.Action
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MattuckTheorem.Main

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Index.GaloisModel
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.CurvePicardCorrespondences
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (Dv deg)

variable {p : ℕ} [Fact p.Prime] {Y : Cv (PadicAlgCl p)} (M : GaloisModel Y)
  {D : Dv (PadicAlgCl p) Y.F} {x : J Y}

theorem sum_act_mem (H : Subgroup M.Γ) [Fintype (M.Γ ⧸ H)] (hD : ∀ γ ∈ H, M.act γ D = D) :
    ∑ q : M.Γ ⧸ H, M.act q.out D ∈ M.rationalDivisors := fun γ => by
  rw [map_sum]
  refine Fintype.sum_equiv (MulAction.toPerm γ) _ _ fun q => ?_
  obtain ⟨δ, hδ⟩ := QuotientGroup.mk_out_eq_mul H (γ • q.out)
  rw [MulAction.Quotient.mk_smul_out] at hδ
  rw [MulAction.toPerm_apply, hδ, smul_eq_mul, act_mul, act_mul, hD δ δ.2]

theorem exists_norm {H hle hH} (hD : D ∈ (M.restrict H hle hH).rationalDivisors) :
    ∃ E ∈ M.rationalDivisors, deg E = H.relIndex M.Γ * deg D := by
  have := Subgroup.quotient_finite_of_isOpen (H.subgroupOf M.Γ) (hH.preimage continuous_subtype_val)
  let := Fintype.ofFinite (M.Γ ⧸ H.subgroupOf M.Γ)
  refine ⟨_, M.sum_act_mem (H.subgroupOf M.Γ) (D := D) fun γ hγ => hD ⟨γ.1, hγ⟩, ?_⟩
  refine (map_sum (AddMonoidHom.mk' (deg (k := PadicAlgCl p) (F := Y.F)) AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.deg_add)
    _ _).trans ?_
  simp [Subgroup.relIndex, Subgroup.index]

theorem exists_isUnobstructed_nsmul (hx : x ∈ M.points) :
    ∃ m : ℕ, m ≠ 0 ∧ M.IsUnobstructed (m • x) := by
  obtain ⟨D, hD⟩ := exists_divisorClass_rep x
  let H : Subgroup M.Γ :=
    { carrier := {γ | M.act γ D = D}
      one_mem' := M.act_one D
      mul_mem' := fun {γ δ} (hγ : _ = _) (hδ : _ = _) => (M.act_mul γ δ D).trans (by rw [hδ, hγ])
      inv_mem' := fun {γ} (hγ : _ = _) =>
        (congrArg (M.act γ⁻¹) hγ.symm).trans (by rw [← act_mul, inv_mul_cancel, act_one]) }
  have := Subgroup.quotient_finite_of_isOpen H ((M.isLocallyConstant_act D).isOpen_fiber D)
  let := Fintype.ofFinite (M.Γ ⧸ H)
  refine ⟨Fintype.card (M.Γ ⧸ H), Fintype.card_ne_zero, _, M.sum_act_mem H fun _ h => h, ?_⟩
  rw [← Finset.card_univ, ← Finset.sum_const]
  exact AbsoluteGrothendieck.CurvePlaceCharts.rep_finset_sum _ _ _ fun q _ => hx q.out ▸ M.rep_act q.out hD

def IsUnobstructedMod (N : ℕ) : Prop :=
  ∀ x ∈ M.points, ∃ y ∈ M.points, M.IsUnobstructed (x - N • y)

private theorem isUnobstructedMod_of_coprime {n : ℕ} (hn : n.Prime) (r : ℕ)
    (h : ∀ x ∈ M.points, ∃ m, ¬ n ∣ m ∧ ∃ y ∈ M.points, M.IsUnobstructed (m • x - n ^ r • y)) :
    M.IsUnobstructedMod (n ^ r) := fun x hx => by
  obtain ⟨m, hm, y, hy, D, hD, hrep⟩ := h x hx
  obtain ⟨a, b, hab⟩ := ((hn.coprime_iff_not_dvd.2 hm).pow_left r).isCoprime
  refine ⟨a • x + b • y, add_mem (zsmul_mem hx a) (zsmul_mem hy b), b • D, zsmul_mem hD b, ?_⟩
  convert rep_zsmul hrep b using 1
  push_cast at hab
  linear_combination (norm := module) -hab • x

theorem isUnobstructedMod_of_saturated {n : ℕ} (hn : n.Prime) (r : ℕ)
    (h : ∀ x ∈ M.points, M.IsUnobstructed (n • x) → M.IsUnobstructed x) :
    M.IsUnobstructedMod (n ^ r) := by
  refine M.isUnobstructedMod_of_coprime hn r fun x hx => ?_
  obtain ⟨m, hm, hmx⟩ := M.exists_isUnobstructed_nsmul hx
  obtain ⟨a, m, hnm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm n hn.ne_one
  refine ⟨m, hnm, 0, zero_mem _, ?_⟩
  clear hm
  induction a with
  | zero => simpa using hmx
  | succ a ih => exact ih (h _ (nsmul_mem hx _) (by rwa [smul_smul, ← mul_assoc, ← pow_succ']))

theorem isUnobstructedMod_of_torsion {l : ℕ} (hl : l.Prime) (hp : l ≠ p) (r : ℕ)
    (h : ∀ x ∈ M.points, IsOfFinAddOrder x → M.IsUnobstructed x) : M.IsUnobstructedMod (l ^ r) := by
  refine M.isUnobstructedMod_of_coprime hl r fun x hx => ?_
  obtain ⟨U, hU, hdiv, S, hS⟩ := AbsoluteGrothendieck.CurvePlaceCharts.mattuck_theorem_padicClosure p (PadicAlgCl p) l hl hp M.Γ Y M.ρ M.isModel
  have hpow (a : ℕ) : ∀ u ∈ U, ∃ y ∈ U, l ^ a • y = u := by
    induction a with
    | zero => exact fun u hu => ⟨u, hu, by simp⟩
    | succ a ih =>
      intro u hu
      obtain ⟨v, hv, rfl⟩ := ih u hu
      obtain ⟨y, hy, rfl⟩ := hdiv v hv
      exact ⟨y, hy, by rw [pow_succ, mul_smul]⟩
  obtain ⟨m, hm, hmx⟩ : ∃ m : ℕ, m ≠ 0 ∧ m • x ∈ U := by
    choose s hs hxs using fun i : ℕ => hS (i • x) (nsmul_mem hx i)
    obtain ⟨i, j, hij, e⟩ := S.finite_toSet.exists_lt_map_eq_of_forall_mem hs
    refine ⟨j - i, by omega, ?_⟩
    have := sub_mem (hxs j) (hxs i)
    rwa [e, sub_sub_sub_cancel_right, sub_eq_add_neg, ← sub_nsmul x hij.le] at this
  obtain ⟨a, m, hlm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm l hl.ne_one
  obtain ⟨y, hy, e⟩ := hpow (a + r) _ hmx
  have hy' : y ∈ M.points := hU y hy
  refine ⟨m, hlm, y, hy', h _ (sub_mem (nsmul_mem hx _) (nsmul_mem hy' _)) ?_⟩
  exact isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨l ^ a, pow_pos hl.pos a, by
    rw [smul_sub, smul_smul, smul_smul, ← pow_add, e, sub_self]⟩

end MainClauses.AnabelianReciprocity.PadicSection.Index.GaloisModel
