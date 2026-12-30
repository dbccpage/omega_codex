import Gln.AnabelianGeometry.Foundations.Ordinarity.TraceFormula.Statements

universe u

namespace PadicSections
namespace O
open PadicSections.B

private lemma formIn_mul {k F : Type u} [Field k] [Field F] [Algebra k F] (b : F) (B E : HDiv k F)
    (hB : IsDivOf k F b B) (ω : KaehlerDifferential k F) (hω : FormIn E ω) :
    FormIn (E - B) (b • ω) := by
  intro V t ht
  obtain ⟨h, rfl, hv⟩ := hω V t ht
  refine ⟨b * h, by rw [mul_smul], ?_⟩
  have h0 := Voc_unif_ne_zero V ht
  calc V.1.valuation (b * h) = V.1.valuation t ^ (B V) * V.1.valuation h := by
        rw [map_mul, hB V t ht]
    _ ≤ V.1.valuation t ^ (B V) * V.1.valuation t ^ (-(E V)) := by gcongr
    _ = V.1.valuation t ^ (-((E - B) V)) := by
        rw [← zpow_add₀ h0]; congr 1; simp only [Finsupp.sub_apply]; ring

theorem cartierInjectiveClassInvariant_holds (q : ℕ) : CartierInjectiveClassInvariant.{u} q := by
  intro k F _ _ _ _ _ hq _ hFF g _ _ _ m hCart C hC D₁ D₂ hP hinj ω hω hCω
  have hSpan := hCart.2.1 k F hq hFF
  obtain ⟨u, hu, hdiv⟩ := hP
  have hdiv' : IsDivOf k F (u⁻¹ ^ q) ((q : ℤ) • (D₂ - D₁)) := by
    intro V t ht
    rw [map_pow, map_inv₀, hdiv V t ht, ← zpow_neg, ← zpow_natCast, ← zpow_mul]
    congr 1
    simp only [Finsupp.smul_apply, Finsupp.sub_apply, smul_eq_mul]
    ring
  have hE : (q : ℤ) • D₂ - (q : ℤ) • (D₂ - D₁) = (q : ℤ) • D₁ := by
    rw [smul_sub]; abel
  have h1 : u⁻¹ ^ q • ω ∈ BoundedPoleForms k F ((q : ℤ) • D₁) := by
    rw [hSpan, ← hE]
    exact formIn_mul _ _ _ hdiv' ω ((hSpan _ _).1 hω)
  have h2 : C (u⁻¹ ^ q • ω) = 0 := by rw [hC.semi, hCω, smul_zero]
  have h3 := hinj _ h1 h2
  have hne : u⁻¹ ^ q ≠ 0 := pow_ne_zero _ (inv_ne_zero hu)
  have h4 := congrArg (fun x => (u⁻¹ ^ q)⁻¹ • x) h3
  simp only [smul_smul, inv_mul_cancel₀ hne, one_smul, smul_zero] at h4
  exact h4

end O
end PadicSections
