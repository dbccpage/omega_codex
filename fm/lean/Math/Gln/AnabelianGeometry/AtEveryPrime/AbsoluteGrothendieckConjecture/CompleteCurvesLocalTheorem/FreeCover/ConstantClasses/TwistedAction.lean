import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.FreeCover.ConstantClasses.TwistedAction
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.FreeCover.ConstantClasses.StatementNotation

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.ConstantClassPlane.Grp
open AbsoluteGrothendieck.ClosedSurfaceClasses.Up.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenSplittingMarkedGroup Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} {z : PtAtEveryPrime M} (s : SrcAtEveryPrime z)

def gr_nu_atEveryPrime (σ : s.Γ) (y : s.G.CC) : s.G.CC := s.ck σ * σ • y

theorem base_cyclotomic_mul_atEveryPrime (σ τ : s.Γ) : s.ck (σ * τ) = s.ck σ * s.ck τ := by
  simp only [SrcAtEveryPrime.ck, map_mul, Units.val_mul]

theorem base_cyclotomic_one_atEveryPrime : s.ck 1 = 1 := by
  simp only [SrcAtEveryPrime.ck, map_one, Units.val_one]

theorem continuous_base_cyclotomic_atEveryPrime : Continuous fun σ : s.Γ => s.ck σ :=
  s.G.zp_cont.comp s.S.chi_cont
variable {s}
variable {H : Subgroup s.Γ} (b : s.IsPlaneBase H)
include b

theorem smul_base_cyclotomic_atEveryPrime (σ τ : s.Γ) : σ • s.ck τ = s.ck τ := b.padicIntFixed σ _

theorem base_cyclotomic_eq_one_of_mem_delta_atEveryPrime {δ : s.Γ} (hδ : δ ∈ s.S.De) : s.ck δ = 1 := by
  simp only [SrcAtEveryPrime.ck, (b.Chi_act_trivial_on_De δ hδ).1, Units.val_one, map_one]

theorem gr_nu_mul_atEveryPrime (σ τ : s.Γ) (y : s.G.CC) : gr_nu_atEveryPrime s (σ * τ) y = gr_nu_atEveryPrime s σ (gr_nu_atEveryPrime s τ y) := by
  simp only [gr_nu_atEveryPrime, smul_mul', smul_base_cyclotomic_atEveryPrime b, mul_smul, base_cyclotomic_mul_atEveryPrime]
  ring

theorem gr_nu_one_atEveryPrime (y : s.G.CC) : gr_nu_atEveryPrime s 1 y = y := by
  simp only [gr_nu_atEveryPrime, base_cyclotomic_one_atEveryPrime, one_smul, one_mul]

theorem gr_nu_inv_atEveryPrime (σ : s.Γ) (y : s.G.CC) : gr_nu_atEveryPrime s σ⁻¹ (gr_nu_atEveryPrime s σ y) = y := by
  rw [← gr_nu_mul_atEveryPrime b, inv_mul_cancel, gr_nu_one_atEveryPrime b]

theorem gr_nu_add_atEveryPrime (σ : s.Γ) (y y' : s.G.CC) : gr_nu_atEveryPrime s σ (y + y') = gr_nu_atEveryPrime s σ y + gr_nu_atEveryPrime s σ y' := by
  simp only [gr_nu_atEveryPrime, smul_add, mul_add]

theorem gr_nu_sub_atEveryPrime (σ : s.Γ) (y y' : s.G.CC) : gr_nu_atEveryPrime s σ (y - y') = gr_nu_atEveryPrime s σ y - gr_nu_atEveryPrime s σ y' := by
  simp only [gr_nu_atEveryPrime, smul_sub, mul_sub]

theorem gr_nu_β_atEveryPrime (σ : s.Γ) (a : M.B) : gr_nu_atEveryPrime s σ (s.β a) = s.β (s.actB σ a) := (b.β_act σ a).symm

theorem twisted_action_eq_smul_of_mem_delta_atEveryPrime {δ : s.Γ} (hδ : δ ∈ s.S.De) (y : s.G.CC) : gr_nu_atEveryPrime s δ y = δ • y := by
  simp only [gr_nu_atEveryPrime, base_cyclotomic_eq_one_of_mem_delta_atEveryPrime b hδ, one_mul]

theorem gr_nu_cont_atEveryPrime (y : s.G.CC) : Continuous fun σ : s.Γ => gr_nu_atEveryPrime s σ y :=
  (continuous_base_cyclotomic_atEveryPrime s).mul (s.S.orbit_cont y)

theorem gr_β_add_atEveryPrime (a a' : M.B) : s.β (a + a') = s.β a + s.β a' := by
  rw [b.β_lin (a + a'), b.β_lin a, b.β_lin a', ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply, map_add, add_mul]

theorem gr_β_neg_atEveryPrime (a : M.B) : s.β (-a) = -s.β a := by
  rw [b.β_lin (-a), b.β_lin a, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.neg_apply, map_neg, neg_mul]

theorem gr_β_sub_atEveryPrime (a a' : M.B) : s.β (a - a') = s.β a - s.β a' := by
  rw [sub_eq_add_neg, gr_β_add_atEveryPrime b, gr_β_neg_atEveryPrime b, ← sub_eq_add_neg]

theorem gr_β_zero_atEveryPrime : s.β 0 = 0 := by
  have h := gr_β_add_atEveryPrime b 0 0
  rw [add_zero] at h
  simpa using h

theorem gr_β_inj_atEveryPrime {a a' : M.B} (h : s.β a = s.β a') : a = a' := by
  obtain ⟨c, hc, hl⟩ := b.β_low
  have h1 := hl (a - a')
  rw [gr_β_sub_atEveryPrime b, h, sub_self, norm_zero] at h1
  have h2 : ‖a - a'‖ = 0 := le_antisymm (by nlinarith [norm_nonneg (a - a')]) (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp h2)

theorem gr_β_closed_atEveryPrime : IsClosed (Set.range s.β) := by
  have hc : Continuous s.β := by
    have he : s.β = fun a => ∑ i, s.G.io (GaussFieldAbelConverse.zc p (a i)) * s.β (Pi.single i 1) := funext b.β_lin
    rw [he]
    exact continuous_finsetSum _ fun i _ => (s.G.zp_cont.comp (continuous_apply i)).mul continuous_const
  exact (isCompact_range hc).isClosed

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.ConstantClassPlane.Grp

end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.ConstantClassPlane.Grp
open AbsoluteGrothendieck.ClosedSurfaceClasses.Up.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.ConstantClassPlane

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} {z : PtAtEveryPrime M} {s : SrcAtEveryPrime z} {H0 : Subgroup s.Γ}

def gr_stab_atEveryPrime (b : s.IsPlaneBase H0) (y : s.G.CC) : Subgroup s.Γ where
  carrier := {σ | gr_nu_atEveryPrime s σ y - y ∈ Set.range s.β}
  one_mem' := ⟨0, by rw [gr_β_zero_atEveryPrime b, gr_nu_one_atEveryPrime b, sub_self]⟩
  mul_mem' := by
    rintro σ τ ⟨a, ha⟩ ⟨a', ha'⟩
    refine ⟨a + s.actB σ a', ?_⟩
    have h1 : gr_nu_atEveryPrime s τ y = y + s.β a' := by rw [ha']; ring
    show s.β (a + s.actB σ a') = gr_nu_atEveryPrime s (σ * τ) y - y
    rw [gr_nu_mul_atEveryPrime b, h1, gr_nu_add_atEveryPrime b, gr_nu_β_atEveryPrime b, gr_β_add_atEveryPrime b]
    linear_combination ha
  inv_mem' := by
    rintro σ ⟨a, ha⟩
    refine ⟨-(s.actB σ⁻¹ a), ?_⟩
    have h1 : gr_nu_atEveryPrime s σ y = y + s.β a := by rw [ha]; ring
    have h2 := gr_nu_inv_atEveryPrime b σ y
    rw [h1, gr_nu_add_atEveryPrime b, gr_nu_β_atEveryPrime b] at h2
    show s.β (-(s.actB σ⁻¹ a)) = gr_nu_atEveryPrime s σ⁻¹ y - y
    rw [gr_β_neg_atEveryPrime b]
    linear_combination (-1 : s.G.CC) * h2

theorem gr_stab_closed_atEveryPrime (b : s.IsPlaneBase H0) (y : s.G.CC) : IsClosed ((gr_stab_atEveryPrime b y : Subgroup s.Γ) : Set s.Γ) :=
  (gr_β_closed_atEveryPrime b).preimage ((gr_nu_cont_atEveryPrime b y).sub continuous_const)

theorem commutator_mem_delta_atEveryPrime {σ δ : s.Γ} (hδ : δ ∈ s.S.De) : σ⁻¹ * (δ⁻¹ * σ * δ) ∈ s.S.De := by
  show ∀ y ∈ s.S.F', (σ⁻¹ * (δ⁻¹ * σ * δ)) • y = y
  intro y hy
  have h1 : σ • y ∈ s.S.F' := s.S.F'_stable σ y hy
  have h2 : δ⁻¹ • (σ • y) = σ • y := (s.S.De.inv_mem hδ) _ h1
  simp only [mul_smul, hδ y hy, h2, inv_smul_smul]

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.ConstantClassPlane.Grp

end
