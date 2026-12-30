import Gln.AnabelianGeometry.ProPReciprocityLaw.Index.Discriminant.Sublattices
import Gln.AnabelianGeometry.ProPReciprocityLaw.Index.Discriminant.Margulis

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Index.Discriminant
open Set Real
open LinearMap (BilinForm)

theorem isAlmostSuperharmonic_const_mul {L δ R c : ℝ} {u : ℂ → ℝ} {z : ℂ}
    (h : IsAlmostSuperharmonic L δ u z R) (hu : ∀ w, 0 < u w) (hc : 0 < c) :
    IsAlmostSuperharmonic L δ (fun w => c * u w) z R where
  abs_log_sub_le w hw := by simpa [log_mul hc.ne' (hu _).ne'] using h.1 w hw
  circleAverage_le := by
    rw [circleAverage_const_mul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left h.2 hc.le

variable {D : ℕ} {Γ X E : Type} [Group Γ] [TopologicalSpace X] [MulAction Γ X] [AddCommGroup E]
  [Module ℝ E]

structure MetricFamily (W : Covering D Γ X) (Λ : Submodule ℤ E) (ε L : ℝ) where
  form : X → BilinForm ℝ E
  act : Γ → E →ₗ[ℝ] E
  isIntegralLattice : IsIntegralLattice Λ
  isEuclidean : ∀ x, IsEuclidean (form x)
  act_mem : ∀ γ, ∀ a ∈ Λ, act γ a ∈ Λ
  form_act : ∀ γ x a b, form (γ • x) (act γ a) (act γ b) = form x a b
  superharmonic : ∀ (r : ℕ) (v : Fin r → E), LinearIndependent ℝ v → ∀ z R s, W.IsDisc z R s →
    IsAlmostSuperharmonic L 0 (fun w => gramDet (form (s w)) v ^ (-ε)) z R

namespace MetricFamily
variable {W : Covering D Γ X} {Λ : Submodule ℤ E} {ε L A : ℝ} (F : MetricFamily W Λ ε L)

theorem gramDet_pos (v : Sublattice Λ) (x : X) : 0 < gramDet (F.form x) v.basis :=
  (F.isEuclidean x).gramDet_pos v.independent

theorem gramDet_act (γ : Γ) (v : Sublattice Λ) (x : X) :
    gramDet (F.form (γ • x)) (F.act γ ∘ v.basis) = gramDet (F.form x) v.basis :=
  congrArg Matrix.det (Matrix.ext fun _ _ => F.form_act γ x _ _)

def translate (γ : Γ) (v : Sublattice Λ) : Sublattice Λ :=
  ⟨v.Label, F.act γ ∘ v.basis, fun i => F.act_mem γ _ (v.mem i),
    W.connectedSpace.toNonempty.elim fun x =>
      linearIndependent_of_gramDet_ne_zero ((F.gramDet_act γ v x).trans_ne (F.gramDet_pos v x).ne')⟩

theorem subspace_translate (γ : Γ) (v : Sublattice Λ) :
    (F.translate γ v).subspace = v.subspace.map (F.act γ) := by
  rw [Sublattice.subspace, Sublattice.subspace, Submodule.map_span, ← range_comp]
  rfl

variable [FiniteDimensional ℝ E]

def margulisSystem (hε : 0 < ε) (hA : 1 ≤ A) :
    MargulisSystem W L A (Module.finrank ℝ E + 1) (Sublattice Λ) (Submodule ℝ E) where
  rank v := v.rank
  subspace v := v.subspace
  act := F.translate
  value v x := A ^ v.rank ^ 2 * gramDet (F.form x) v.basis ^ (-ε)
  rank_lt v := Nat.lt_succ_of_le v.rank_le
  rank_act _ _ := rfl
  value_act γ v x := congrArg (A ^ v.rank ^ 2 * · ^ (-ε)) (F.gramDet_act γ v x)
  pos v x := mul_pos (by positivity) (rpow_pos_of_pos (F.gramDet_pos v x) _)
  bddAbove x := by
    obtain ⟨c, hc, h⟩ := Sublattice.exists_le_gramDet F.isIntegralLattice (F.isEuclidean x)
    exact ⟨A ^ Module.finrank ℝ E ^ 2 * c ^ (-ε), forall_mem_range.2 fun v =>
      mul_le_mul (pow_le_pow_right₀ hA (Nat.pow_le_pow_left v.rank_le 2))
        (rpow_le_rpow_of_nonpos hc (h v) (by linarith)) (rpow_nonneg (F.gramDet_pos v x).le _)
        (by positivity)⟩
  superharmonic v z R s hs := by
    refine isAlmostSuperharmonic_const_mul ?_ (fun w => rpow_pos_of_pos (F.gramDet_pos v _) _)
      (by positivity)
    simpa only [gramDet_comp_equiv] using
      F.superharmonic _ _ (v.independent.comp _ (Fintype.equivFin v.Label).symm.injective) z R s hs
  proportional v w h := by
    obtain ⟨c, hc, e⟩ := v.exists_proportional w h
    refine ⟨c ^ (-ε), fun x => ?_⟩
    rw [e, mul_rpow hc (F.gramDet_pos w x).le, ← v.finrank_subspace, h, w.finrank_subspace]
    ring
  supermodular v w hr hne x := by
    obtain ⟨l, k, h₁, h₂⟩ := v.exists_submodular w F.isIntegralLattice (F.isEuclidean x) hr hne
    have h (v : Sublattice Λ) := F.gramDet_pos v x
    have := mul_le_mul (pow_le_pow_right₀ hA h₁)
      (rpow_le_rpow_of_nonpos (mul_pos (h l) (h k)) h₂ (neg_nonpos.2 hε.le))
      (rpow_nonneg (mul_pos (h v) (h w)).le _) (by positivity)
    rw [mul_rpow (h v).le (h w).le, mul_rpow (h l).le (h k).le] at this
    exact ⟨l, k, by linear_combination this⟩

end MetricFamily

variable (E) in
theorem exists_stable_sublattice [FiniteDimensional ℝ E] (hT : ThickPartConnected)
    (hH : HarnackInequality) {ε : ℝ} (hε : 0 < ε) (L μ : ℝ) :
    ∃ C : ℕ, ∀ {D : ℕ} {Γ X : Type} [Group Γ] [TopologicalSpace X] [MulAction Γ X]
      {W : Covering D Γ X} {Λ : Submodule ℤ E} (F : MetricFamily W Λ ε L), 2 ≤ D →
      ∀ x ∈ W.thick, ∀ e ∈ Λ, F.form x e e ≤ μ → ∃ v : Sublattice Λ, (∀ γ, F.act γ e ∈ v.subspace) ∧
        ∀ k : Sublattice Λ, gramDet (F.form x) v.basis ≤ (D : ℝ) ^ C * gramDet (F.form x) k.basis := by
  obtain ⟨C₀, hC₀⟩ := exists_subspace_act_eq hT hH L (Module.finrank ℝ E + 1)
  obtain ⟨C₁, hC₁⟩ := exists_forall_lt_pow (2 * μ ^ ε)
  set m := (C₀ + C₁) * Module.finrank ℝ E ^ 2 + 1
  refine ⟨⌈m / ε⌉₊, fun {D Γ X _ _ _ W Λ} F hD x hx e he hμ => ?_⟩
  have hD₂ : (2 : ℝ) ≤ D := mod_cast hD
  have hD₁ : (1 : ℝ) ≤ D := by linarith
  set A := (D : ℝ) ^ (C₀ + C₁)
  have hA : 1 ≤ A := one_le_pow₀ hD₁
  let M := F.margulisSystem hε hA
  obtain ⟨v, hv⟩ : ∃ v, ∀ k, M.value k x ≤ 2 * M.value v x := by
    have h := le_ciSup (M.bddAbove x)
    obtain ⟨v, hv⟩ := exists_lt_of_lt_ciSup
      (half_lt_self ((M.pos (Classical.arbitrary _) x).trans_le (h _)))
    exact ⟨v, fun k => by linarith [h k]⟩
  have hpos (k : Sublattice Λ) := F.gramDet_pos k x
  have hv' (k : Sublattice Λ) : A ^ k.rank ^ 2 * gramDet (F.form x) v.basis ^ ε ≤
      2 * A ^ v.rank ^ 2 * gramDet (F.form x) k.basis ^ ε := by
    rw [← div_le_div_iff₀ (rpow_pos_of_pos (hpos k) _) (rpow_pos_of_pos (hpos v) _), div_eq_mul_inv,
      div_eq_mul_inv, ← rpow_neg (hpos k).le, ← rpow_neg (hpos v).le, mul_assoc]
    exact hv k
  have hv₀ := hpos v
  have hev : e ∈ v.subspace := by
    by_contra hne
    obtain ⟨k, hr, hk⟩ := v.exists_insert (F.isEuclidean x) he hne
    have hk₀ := (hpos k).le
    have hμA : 2 * μ ^ ε < A := (hC₁ D hD).trans_le (pow_le_pow_right₀ hD₁ (by omega))
    replace hk := hk.trans (mul_le_mul_of_nonneg_right hμ hv₀.le)
    refine (hv' k).not_gt ?_
    calc _ ≤ 2 * A ^ v.rank ^ 2 * (μ * gramDet (F.form x) v.basis) ^ ε := by gcongr
      _ = A ^ v.rank ^ 2 * (2 * μ ^ ε) * gramDet (F.form x) v.basis ^ ε := by
        rw [mul_rpow (((F.isEuclidean x).nonneg e).trans hμ) hv₀.le]
        ring
      _ < A ^ v.rank ^ 2 * A * gramDet (F.form x) v.basis ^ ε := by gcongr
      _ ≤ _ := by
        rw [← pow_succ]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ hA (Nat.pow_lt_pow_left (by omega) two_ne_zero)) (by positivity)
  refine ⟨v, fun γ => ?_, fun k => ?_⟩
  · have : (F.translate γ v).subspace = v.subspace :=
      hC₀ M hD (pow_le_pow_right₀ hD₁ (by omega)) x hx v hv γ
    rw [← this, F.subspace_translate]
    exact Submodule.mem_map_of_mem hev
  have hk₀ := (hpos k).le
  rw [← rpow_le_rpow_iff hv₀.le (by positivity) hε, mul_rpow (by positivity) hk₀]
  refine (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hA)).trans
    ((hv' k).trans (mul_le_mul_of_nonneg_right ?_ (by positivity)))
  calc _ ≤ D * A ^ Module.finrank ℝ E ^ 2 :=
        mul_le_mul hD₂ (pow_le_pow_right₀ hA (Nat.pow_le_pow_left v.rank_le 2)) (by positivity)
          (by positivity)
    _ = (D : ℝ) ^ (m : ℝ) := by rw [rpow_natCast, ← pow_mul, ← pow_succ']
    _ ≤ _ := by
      rw [← rpow_natCast_mul (by positivity)]
      exact rpow_le_rpow_of_exponent_le hD₁ ((div_le_iff₀ hε).1 (Nat.le_ceil _))

end MainClauses.AnabelianReciprocity.ProP.Index.Discriminant
