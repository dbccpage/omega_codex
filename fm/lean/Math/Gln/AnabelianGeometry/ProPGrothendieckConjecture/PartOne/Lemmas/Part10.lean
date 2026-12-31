import Gln.AnabelianGeometry.ProPGrothendieckConjecture.PartOne.Lemmas.Part11

noncomputable section
namespace ProPGrothendieck.PlaceModelReduction.L
open PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels ProPGrothendieck.AbsoluteGenusZero.N
open PadicSections.G.ArtinSchreierPicard (OnK Val IsPrincipalDivisorOf Fx)
open scoped Classical
theorem rc_holds : SizesExistAndReciprocity := by
  intro l _ Ω κ F _ _ _ _ b M
  obtain ⟨k, τ, hAc⟩ := ProPGrothendieck.AbsoluteGenusZero.N.Pf.hA0 l Ω κ F b M.ff.1
  have hΩ : IsAlgClosed Ω := hAc.ff.1
  have hF : IsFunField Ω F := M.ff.1
  obtain ⟨-, hU, -, -, -, hD1, -⟩ := PadicSections.V.CBaseT_base Ω F hF
  choose J1 h1 using values_differ_by_fixed_pow hF
  refine ⟨fun Q => ⟨J1 Q, fun s g n f hg _ hs n0 _ kk => ?_⟩, fun h E hE => ?_⟩
  · obtain ⟨⟨u, c, c0, su, hv⟩, uq⟩ := h1 Q s g n f hg hs n0 kk
    refine ⟨‖b.j c‖, ⟨u, c, c0, su, hv, rfl⟩, ?_⟩
    rintro y ⟨u', c', c0', su', hv', rfl⟩
    obtain ⟨d, d0, gd, e⟩ := uq u c u' c' c0 c0' su su' hv hv'
    refine ⟨d, d0, gd, ?_⟩
    rw [e, map_mul, norm_mul, map_pow, norm_pow, mul_div_cancel_left₀ _ (norm_ne_zero_iff.2 ((map_ne_zero _).2 c0))]
  · obtain ⟨J2, h2⟩ := reciprocity_value_divisor_eq_pow hF h E hE
    refine ⟨J2 ∪ E.support.biUnion J1, fun s g n f hg _ hs n0 sf kk x hx => ?_⟩
    obtain ⟨u, d, su, v1, d0, gd, e⟩ := h2 s g n f hg (fun z m => hs z (Finset.mem_union_left _ m)) n0 sf kk
    have ex : ∀ Q, ∃ δ : Ω, δ ≠ 0 ∧ g δ = δ ∧ (Q ∈ E.support → x Q = ‖b.j (PadicSections.V.UnitValueAtPlace Q (f * u ^ n) * δ ^ n)‖) := fun Q => by
      by_cases m : Q ∈ E.support
      · obtain ⟨u', c', c0', su', hv', ex⟩ := hx Q m
        obtain ⟨δ, δ0, gδ, e'⟩ := (h1 Q s g n f hg (fun z o => hs z (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨Q, m, o⟩))) n0 kk).2 u _ u' c' (PadicSections.V.unitValueAtPlace_ne_zero Q _) c0' su su'
          (PadicSections.V.isValue_unitValueAtPlace Q (hD1 Q) (v1 Q m)) hv'
        exact ⟨δ, δ0, gδ, fun _ => by rw [ex, e']⟩
      · exact ⟨1, one_ne_zero, map_one g, fun o => (m o).elim⟩
    choose δ δ0 gδ ex using ex
    refine ⟨d * E.prod fun Q m => δ Q ^ m, mul_ne_zero d0 (Finset.prod_ne_zero_iff.2 fun Q _ => zpow_ne_zero _ (δ0 Q)), ?_, ?_⟩
    · rw [map_mul, gd, Finsupp.prod, map_prod]
      congr 1
      exact Finset.prod_congr rfl fun Q _ => by rw [map_zpow₀, gδ]
    · rw [Finsupp.prod_congr fun Q m => by rw [ex Q m], ← norm_pow, ← map_pow, mul_pow, ← e]
      simp only [PadicSections.V.ValueProdOnDivisor, Finsupp.prod, map_mul, map_prod, map_pow, map_zpow₀, norm_mul, norm_prod, norm_pow, norm_zpow, mul_zpow, Finset.prod_mul_distrib, ← Finset.prod_pow]
      congr 1
      exact Finset.prod_congr rfl fun Q _ => by rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
end ProPGrothendieck.PlaceModelReduction.L
