import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.ConstantClassGroup.Stabilizer
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.ConstantClassGroup.TwistedAction

namespace AbsoluteGrothendieck.ConstantClassPlane.Grp
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.ConstantClassPlane

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} {z : PtAtEveryPrime M} {s : SrcAtEveryPrime z} {H0 : Subgroup s.Γ}

def gr_stab_atEveryPrime (b : s.BaseProperties₂ H0) (y : s.G.CC) : Subgroup s.Γ where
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

theorem gr_stab_closed_atEveryPrime (b : s.BaseProperties₂ H0) (y : s.G.CC) : IsClosed ((gr_stab_atEveryPrime b y : Subgroup s.Γ) : Set s.Γ) :=
  (gr_β_closed_atEveryPrime b).preimage ((gr_nu_cont_atEveryPrime b y).sub continuous_const)

theorem commutator_mem_delta₂_atEveryPrime {σ δ : s.Γ} (hδ : δ ∈ s.S.De) : σ⁻¹ * (δ⁻¹ * σ * δ) ∈ s.S.De := by
  show ∀ y ∈ s.S.F', (σ⁻¹ * (δ⁻¹ * σ * δ)) • y = y
  intro y hy
  have h1 : σ • y ∈ s.S.F' := s.S.F'_stable σ y hy
  have h2 : δ⁻¹ • (σ • y) = σ • y := (s.S.De.inv_mem hδ) _ h1
  simp only [mul_smul, hδ y hy, h2, inv_smul_smul]

end

end AbsoluteGrothendieck.ConstantClassPlane.Grp
