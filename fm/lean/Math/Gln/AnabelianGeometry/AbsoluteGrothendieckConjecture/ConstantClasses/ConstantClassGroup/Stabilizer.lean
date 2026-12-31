import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.ConstantClassGroup.TwistedAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.ConstantClassGroup.ClosedSubgroupOpen

namespace AbsoluteGrothendieck.ConstantClassPlane.Grp
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.ConstantClassPlane
noncomputable section

variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {M : Mod X} {z : Pt M} {s : Src z} {H0 : Subgroup s.Γ}

def gr_stab (b : s.BaseProperties₂ H0) (y : s.G.CC) : Subgroup s.Γ where
  carrier := {σ | gr_nu s σ y - y ∈ Set.range s.β}
  one_mem' := ⟨0, by rw [gr_β_zero b, gr_nu_one b, sub_self]⟩
  mul_mem' := by
    rintro σ τ ⟨a, ha⟩ ⟨a', ha'⟩
    refine ⟨a + s.actB σ a', ?_⟩
    have h1 : gr_nu s τ y = y + s.β a' := by rw [ha']; ring
    show s.β (a + s.actB σ a') = gr_nu s (σ * τ) y - y
    rw [gr_nu_mul b, h1, gr_nu_add b, gr_nu_β b, gr_β_add b]
    linear_combination ha
  inv_mem' := by
    rintro σ ⟨a, ha⟩
    refine ⟨-(s.actB σ⁻¹ a), ?_⟩
    have h1 : gr_nu s σ y = y + s.β a := by rw [ha]; ring
    have h2 := gr_nu_inv b σ y
    rw [h1, gr_nu_add b, gr_nu_β b] at h2
    show s.β (-(s.actB σ⁻¹ a)) = gr_nu s σ⁻¹ y - y
    rw [gr_β_neg b]
    linear_combination (-1 : s.G.CC) * h2

theorem gr_stab_closed (b : s.BaseProperties₂ H0) (y : s.G.CC) : IsClosed ((gr_stab b y : Subgroup s.Γ) : Set s.Γ) :=
  (gr_β_closed b).preimage ((gr_nu_cont b y).sub continuous_const)

theorem commutator_mem_delta₂ {σ δ : s.Γ} (hδ : δ ∈ s.S.De) : σ⁻¹ * (δ⁻¹ * σ * δ) ∈ s.S.De := by
  show ∀ y ∈ s.S.F', (σ⁻¹ * (δ⁻¹ * σ * δ)) • y = y
  intro y hy
  have h1 : σ • y ∈ s.S.F' := s.S.F'_stable σ y hy
  have h2 : δ⁻¹ • (σ • y) = σ • y := (s.S.De.inv_mem hδ) _ h1
  simp only [mul_smul, hδ y hy, h2, inv_smul_smul]

end
end AbsoluteGrothendieck.ConstantClassPlane.Grp
