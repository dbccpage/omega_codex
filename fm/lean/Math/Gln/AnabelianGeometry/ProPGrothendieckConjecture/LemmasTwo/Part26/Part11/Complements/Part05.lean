import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Complements.Basic
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Lemmas.Part31

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.K.M
open Filter Topology Multiplicative AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.MarkedGraphOfGroups ProPGrothendieck.CuspidalExtension ProPGrothendieck.SO ProPGrothendieck.SO.M ProPGrothendieck.SO.C ProPGrothendieck.SO.U ProPGrothendieck.SO.FiniteOrbits₃
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
theorem apply_eq_zero_of_cyclotomic_conj (sh : ShrinkingClaim) (pu : NoWeightTwoQuotient) {p : ℕ} [Fact p.Prime] {g n : ℕ} {K Ω P E : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] [Group P] [TopologicalSpace P] [Pf P] [Group E] [TopologicalSpace E] [Pf E]
    (X : Mx (cy p K Ω) g n P E) (p2 : p ≠ 2) (lx : LayerCohomologyFromCurves p X.j.toMonoidHom X.π.toMonoidHom) (z : Multiplicative ℤ_[p] →ₜ* P) (O : OpenSubgroup P) (y : O) (hy : y = z (ofAdd 1))
    (hz : ∀ᶠ e in 𝓝 1, ∃ q, e * X.j y * e⁻¹ = X.j (q * z (ofAdd (cy p K Ω (X.π e) : ℤ_[p])) * q⁻¹)) (l) (hl : l ∈ AbsoluteGenusZero.PadicComplexHoms p (∅ : Set O)) : l y = 0 := by
  have : Algebra.IsAlgebraic K Ω := IsAlgClosure.isAlgebraic
  obtain ⟨Δ, F, _, _, _, _, _, _, f, r, C, σ, a, ρ, S, cf, of, rS, m1, m2⟩ := lx O
  have zO : ∀ t, z (ofAdd t) ∈ O := fun t => PadicInt.denseRange_natCast.induction_on t (O.isClosed.preimage (z.continuous.comp continuous_ofAdd)) fun k => by
    show z (ofAdd (k : ℤ_[p])) ∈ O
    rw [← nsmul_one, ofAdd_nsmul, map_pow, ← hy]
    exact pow_mem y.2 k
  obtain ⟨v, rfl⟩ := rS.ge hl
  refine LinearMap.congr_fun (pu p K Ω F Δ r C (X.π.toMonoidHom.comp f) σ a ρ (.proj y ∘ₗ S) p2 (X.π.continuous.comp cf) (m_op ⟨X.j.continuous, X.inj, X.π.continuous, X.surj, Subgroup.ext X.ex⟩ of) m1 (fun e => (m2 e).1) ?_) v
  filter_upwards [(cf.tendsto' 1 1 f.map_one).eventually (eventually_conjugator_mem_layer X sh z O (by simpa only [hy] using hz))] with e ⟨q, mq, k⟩ v
  obtain ⟨y', u, w⟩ := (m2 e).2 y
  have m := rS.le ⟨ρ e v, rfl⟩
  have lin := additive_map_linear_on_one_parameter_group (z.toMonoidHom.codRestrict O.toSubgroup fun t => zO (toAdd t)) (z.continuous.subtype_mk _) m.1 m.2.1 (cy p K Ω (X.π (f e)) : ℤ_[p])
  rw [show z.toMonoidHom.codRestrict O.toSubgroup (fun t => zO (toAdd t)) (ofAdd 1) = y from Subtype.ext hy.symm] at lin
  exact lin.symm.trans ((conj_invariant_of_hasTopPowerWeightCofinally m ⟨q, mq⟩ _).symm.trans ((congrArg _ (Subtype.ext (X.inj (k.symm.trans (hy ▸ u.symm))))).trans (w v)))
theorem noFiniteOrbit_of_not_isOfFinOrder_cyclotomic (sh : ShrinkingClaim) (pu : NoWeightTwoQuotient) (s1 : FiniteOrbits₃.S1) (gf : FiniteOrbits₃.GraphOfOrthogonalFamily) (ch : ∀ (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω], p ≠ 2 → ∃ s, ¬ IsOfFinOrder (cy p K Ω s)) : NoFiniteOrbit₂ := by
  rintro p _ g _ K Ω P E _ _ _ _ _ _ _ _ _ _ _ X p2 hg rfl lx z fo
  let Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p := { Q := P, g := g, a := X.S.a, b := X.S.b, odd := p2, pro := X.S.pro, sf := ⟨by omega, by simpa [CuspidalExtension.rel, ProPGrothendieck.rel] using X.S.one, fun D _ _ d u v e => by
    simpa [funext_iff] using X.S.univ D d u v 1 (by simpa [CuspidalExtension.rel, ProPGrothendieck.rel] using e)⟩ }
  obtain ⟨α, hα, c⟩ := k_act (j := X.j.toMonoidHom) (π := X.π.toMonoidHom) ⟨X.j.continuous, X.inj, X.π.continuous, X.surj, Subgroup.ext X.ex⟩
  replace hα : ∀ e q, X.j (α e q) = e * X.j q * e⁻¹ := hα
  replace fo : FiniteOrbits₃.HasFiniteCyclicOrbit α z := fo.mono fun e ⟨q, w⟩ => ⟨q, (Subgroup.mem_map_iff_mem (f := X.j.toMonoidHom) X.inj).1 (by rw [← hα] at w; exact w)⟩
  by_contra z1
  have i : MulAut.conj.range ≤ α.range := by rintro _ ⟨q, rfl⟩; exact ⟨X.j q, MulEquiv.ext fun y => X.inj (by simp [hα])⟩
  have hm : ∀ e, HasMultiplier₂ (Y := Y) (α e) (cy p K Ω (X.π e)) := fun e => ⟨c.comp (Continuous.prodMk_right e), fun l m a b => (X.mark e _ (hα e)).2 ⟨l, a⟩ ⟨m, b⟩ (·.elim0) (·.elim0)⟩
  obtain h | h := s1 p Y E α c i
  · obtain ⟨s, hs⟩ := ch p K Ω Y.odd
    obtain ⟨e, rfl⟩ := X.surj s
    obtain ⟨n, t, n0⟩ := (((mapClusterPt_one_atTop_pow e).frequently h).and_eventually (eventually_gt_atTop 0)).exists
    obtain ⟨l, l', cl, cl', o⟩ := ProPGrothendieck.FinitelyGeneratedFields.et_ex_one (p := p) Y.sf
    exact hs (isOfFinOrder_iff_pow_eq_one.2 ⟨n, n0, Units.ext (by simpa [o] using ((hm _).2 l l' cl cl').symm.trans (t.2 l l' cl cl'))⟩)
  obtain ⟨k, G, k0, -, -, -, g2, g3⟩ := gf p Y {z} ⟨z, rfl⟩ (Ne.symm z1) (by rintro _ rfl _ rfl; exact h _ _ fo fo)
  replace g3 := g3 E α c i fun j => let ⟨m, a, u, f, w⟩ := g2 j; (eventually_conjCyc_of_finiteOrbit c m (by simpa [show a = z from u] using z1) w ((finiteOrbit_conj_iff c i f).2 (u ▸ fo))).mono fun e ⟨q, o⟩ => ⟨q, o.le (self_mem_cyc₆ _)⟩
  obtain ⟨-, ε, cε, e1, -⟩ := exists_padicPower (proP_surfaceGroup Y) (G.c ⟨0, k0⟩) 1
  obtain ⟨g, n⟩ := exists_not_commute_conj (g2 ⟨0, k0⟩).1.1
  obtain ⟨V, oV, aV, -, l, l', h1, h2, n⟩ := exists_open_subgroup_independent_forms_of_not_commute n
  obtain ⟨l, h1, n⟩ : ∃ l : Y.Q → ℤ_[p], IsZeroExtendedHom V l ∧ l (G.c ⟨0, k0⟩) ≠ 0 := by_contra fun q => n (by simp only [not_exists, not_and, not_not] at q; rw [q l h1, q l' h2, zero_mul, mul_zero])
  refine n (Subtype.ext ((algebraMap ℚ_[p] ℂ_[p]).injective ((apply_eq_zero_of_cyclotomic_conj sh pu X Y.odd lx ⟨ε, cε⟩ ⟨V, oV⟩ ⟨_, aV⟩ e1.symm (g3.mono fun e t => ?_) (fun y => algebraMap ℚ_[p] ℂ_[p] (l y))
    ⟨(continuous_algebraMap _ _).comp (continuous_subtype_val.comp (h1.1.comp continuous_subtype_val)), fun x y => by simp [h1.2.2 _ x.2 _ y.2], nofun⟩).trans (map_zero _).symm)))
  · obtain ⟨I, r, f, -, q⟩ := t _ (hm e)
    obtain ⟨d, -, q⟩ := q (.inl (⟨0, k0⟩, true))
    rw [r] at q
    obtain ⟨g, q⟩ : ∃ g, g⁻¹ * α e (G.c ⟨0, k0⟩) * g = ε (ofAdd (cy p K Ω (X.π e) : ℤ_[p])) := ⟨_, padicPower_unique q ⟨ε, cε, e1, rfl⟩⟩
    exact ⟨g, (hα e _).symm.trans (congrArg _ (by simp [show (⟨ε, cε⟩ : _ →ₜ* _) _ = _ from q.symm, mul_assoc]))⟩
end ProPGrothendieck.MotivicMarkedExtensions.T1.K.M
