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

private lemma formIn_push {k F : Type u} [Field k] [Field F] [Algebra k F] (σ : ConstantPreservingAut₃ k F)
    (P : KaehlerDifferential k F →+ KaehlerDifferential k F) (hP : IsAutActionOnForms σ P) (E : HDiv k F)
    (ω : KaehlerDifferential k F) (hω : FormIn E ω) : FormIn (HDiv.push σ E) (P ω) := by
  intro W t ht
  obtain ⟨V, rfl⟩ : ∃ V, HPlace.push σ V = W := ⟨_, HPlace.push_inv σ W⟩
  have ht' := IsUnif.of_push σ V ht
  obtain ⟨h, rfl, hv⟩ := hω V _ ht'
  refine ⟨σ.σ h, ?_, ?_⟩
  · rw [hP.smul, hP.d, RingEquiv.apply_symm_apply]
  · rw [HDiv.push_apply, ← map_zpow₀, HPlace.push_le_iff]
    simpa only [RingEquiv.symm_apply_apply, map_zpow₀] using hv

private lemma pi_inv_id {k F : Type u} [Field k] [Field F] [Algebra k F] (σ : ConstantPreservingAut₃ k F)
    (P P' : KaehlerDifferential k F →+ KaehlerDifferential k F) (hP : IsAutActionOnForms σ P)
    (hP' : IsAutActionOnForms σ.inv P') (ω : KaehlerDifferential k F) : P (P' ω) = ω := by
  have hmem : ω ∈ Submodule.span F (Set.range (KaehlerDifferential.D k F)) := by
    rw [KaehlerDifferential.span_range_derivation]; trivial
  induction hmem using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g, rfl⟩ := hx
    show P (P' (dd (k := k) g)) = dd (k := k) g
    rw [hP'.d, hP.d]
    simp [ConstantPreservingAut₃.inv]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | smul f x _ hx =>
    rw [hP'.smul, hP.smul, hx]
    simp [ConstantPreservingAut₃.inv]

private lemma divOf_inv {k F : Type u} [Field k] [Field F] [Algebra k F] (a : F) (X : HDiv k F)
    (h : IsDivOf k F a X) : IsDivOf k F a⁻¹ (-X) := by
  intro V t ht
  rw [map_inv₀, h V t ht, Finsupp.neg_apply, zpow_neg]

theorem twistedActionSurjective_holds (q : ℕ) : TwistedActionSurjective.{u} q := by
  intro k F _ _ _ _ _ hq _ hFF g _ _ _ m hCart P P' hP hP' D a ha hdiv η hη
  have hSpan := hCart.2.1 k F hq hFF
  refine ⟨a⁻¹ • P' η, ?_, ?_⟩
  · rw [hSpan]
    have h1 := formIn_push m.pi.inv P' hP' _ η ((hSpan _ _).1 hη)
    have h2 := formIn_mul _ _ _ (divOf_inv a _ hdiv) _ h1
    have hE : HDiv.push m.pi.inv ((m.Q : ℤ) • D) - -(D - m.Q • HDiv.push m.pi.inv D) = D := by
      rw [map_zsmul, natCast_zsmul]; abel
    rwa [hE] at h2
  · rw [smul_smul, mul_inv_cancel₀ ha, one_smul]
    exact pi_inv_id m.pi P P' hP hP' η

end O
end PadicSections
