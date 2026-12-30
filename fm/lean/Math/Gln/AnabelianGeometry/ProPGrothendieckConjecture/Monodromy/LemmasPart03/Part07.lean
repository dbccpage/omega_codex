import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart03.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Lemmas.Part31
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Combination
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.AffineModels.Part03

noncomputable section
namespace ProPGrothendieck.MonodromyTensorLemmas.E
open ProPGrothendieck.MotivicMarkedExtensions ProPGrothendieck.MotivicMarkedExtensions.T1 ProPGrothendieck.MotivicMarkedExtensions.T1.K
open Filter Topology Multiplicative AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.MarkedGraphOfGroups ProPGrothendieck.CuspidalExtension ProPGrothendieck.SO ProPGrothendieck.SO.M ProPGrothendieck.SO.C ProPGrothendieck.SO.U ProPGrothendieck.SO.FiniteOrbits₃
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
theorem eq_zero_of_hasTopPowerWeightCofinally (sh : MotivicMarkedExtensions.ShrinkingClaim) {p : ℕ} [Fact p.Prime] {g n : ℕ} {K Ω P E : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] [Group P] [TopologicalSpace P] [Pf P] [Group E] [TopologicalSpace E] [Pf E]
    (X : Mx (cy p K Ω) g n P E) (sp : IsProPSurfaceGroup₃ p P) (lx : AuxiliaryRootCondition p X.j.toMonoidHom X.π.toMonoidHom) (z : Multiplicative ℤ_[p] →ₜ* P) (O : OpenSubgroup P) (y : O) (hy : y = z (ofAdd 1))
    (hz : ∀ᶠ e in 𝓝 1, ∃ q, e * X.j y * e⁻¹ = X.j (q * z (ofAdd (cy p K Ω (X.π e) : ℤ_[p])) * q⁻¹)) (l) (hl : l ∈ AbsoluteGenusZero.PadicComplexHoms p (∅ : Set O)) : l y = 0 := by
  have : Algebra.IsAlgebraic K Ω := IsAlgClosure.isAlgebraic
  have := IsAlgClosure.isAlgClosed K (K := Ω)
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have : Algebra.IsAlgebraic ℚ Ω := .trans ℚ K Ω
  obtain ⟨U, η, u, -, ac, -⟩ := fd_ac (p := p) (j := X.j.toMonoidHom) (π := X.π.toMonoidHom) ⟨X.j.continuous, X.inj, X.π.continuous, X.surj, Subgroup.ext X.ex⟩ O (eventually_conjugator_mem_layer X sh z O (by simpa only [hy] using hz))
  obtain ⟨c, pz⟩ := lx O {1} U U.mem_nhds_one
  obtain ⟨s, hs, ci⟩ := ((Nat.frequently_atTop_iff_infinite.2 Nat.infinite_setOfPred_prime).and_eventually (c.eventually_all.2 fun z _ => eventually_norm_le_one_of_isAlgebraic (isAlgebraic_int_of_algebraic_closure K z))).exists
  have := Fact.mk hs
  let ι := (IsAlgClosed.lift : Ω →ₐ[ℚ] PadicAlgCl s).toRingHom
  obtain ⟨γ, q, q1, -, n, pz⟩ := pz ((CurveTowers.G.abvValuationSubring (NormedField.toAbsoluteValue (PadicAlgCl s)) fun a b => IsUltrametricDist.norm_add_le_max a b).comap ι) (fun o => (show ‖ι (s : Ω)⁻¹‖ ≤ 1 from o.ge trivial).not_gt (by
    rw [map_inv₀, map_natCast, ← map_natCast (algebraMap ℚ_[s] _), norm_inv, norm_algebraMap', Padic.norm_p, inv_inv]; exact_mod_cast hs.one_lt)) fun z m => ci z m this ι
  obtain ⟨e, me, t, pz⟩ := pz 1 (by simp)
  obtain ⟨d, md, k⟩ := u me
  rw [show (cy p K Ω (X.π e) : ℤ_[p]) = q from (congrArg (fun s => (cyclotomicCharacter Ω p s : ℤ_[p])) t).trans n, ← nsmul_one, ofAdd_nsmul, map_pow, ← hy] at k
  have := fd_fin (.inr sp) O
  have q0 : (q : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  by_contra l0
  obtain ⟨β, b, w⟩ := pz (q : ℂ_[p])⁻¹ (aux_of_isLayerAction (ac ⟨e, me⟩) fun o => by
    obtain ⟨m, o⟩ := LinearMap.injective_iff_surjective.1 (LinearMap.ker_eq_bot.1 (Module.End.eigenspace_def.symm.trans o)) ⟨l, hl⟩
    have := (ac ⟨e, me⟩).2 m y (⟨d, md⟩ * y ^ q * ⟨d, md⟩⁻¹) k.symm
    rw [conj_invariant_of_hasTopPowerWeightCofinally (η _ m).2, show (η _ m).1 (y ^ q) = q • (η _ m).1 y from map_pow (MonoidHom.mk' (fun u => ofAdd ((η _ m).1 u)) (η _ m).2.2.1) y q] at this
    exact l0 ((congrArg (·.1 y) o).symm.trans (by simp [← this, q0])))
  obtain rfl : (q : PadicAlgCl p)⁻¹ = β := (algebraMap _ ℂ_[p]).injective (by rw [map_inv₀, map_natCast]; exact b)
  obtain ⟨ι⟩ := MarkedExtensions₂.M.nonempty_Qb_ringEquiv_complex p
  have := w ι
  rw [map_inv₀, map_natCast, norm_inv, Complex.norm_natCast, sq, inv_mul_cancel_right₀ (by positivity), inv_eq_one, Nat.cast_eq_one] at this
  omega
theorem noInvariantClass_of_cyclotomic_infinite_order (sh : MotivicMarkedExtensions.ShrinkingClaim) (s1 : FiniteOrbits₃.S1) (gf : FiniteOrbits₃.GraphOfOrthogonalFamily) (ch : ∀ (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω], p ≠ 2 → ∃ s, ¬ IsOfFinOrder (cy p K Ω s)) : E.NoInvariantClass := by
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
  refine n (Subtype.ext ((algebraMap ℚ_[p] ℂ_[p]).injective ((eq_zero_of_hasTopPowerWeightCofinally sh X ⟨Y.pro, _, _, _, Y.sf⟩ lx ⟨ε, cε⟩ ⟨V, oV⟩ ⟨_, aV⟩ e1.symm (g3.mono fun e t => ?_) (fun y => algebraMap ℚ_[p] ℂ_[p] (l y))
    ⟨(continuous_algebraMap _ _).comp (continuous_subtype_val.comp (h1.1.comp continuous_subtype_val)), fun x y => by simp [h1.2.2 _ x.2 _ y.2], nofun⟩).trans (map_zero _).symm)))
  · obtain ⟨I, r, f, -, q⟩ := t _ (hm e)
    obtain ⟨d, -, q⟩ := q (.inl (⟨0, k0⟩, true))
    rw [r] at q
    obtain ⟨g, q⟩ : ∃ g, g⁻¹ * α e (G.c ⟨0, k0⟩) * g = ε (ofAdd (cy p K Ω (X.π e) : ℤ_[p])) := ⟨_, padicPower_unique q ⟨ε, cε, e1, rfl⟩⟩
    exact ⟨g, (hα e _).symm.trans (congrArg _ (by simp [show (⟨ε, cε⟩ : _ →ₜ* _) _ = _ from q.symm, mul_assoc]))⟩
end ProPGrothendieck.MonodromyTensorLemmas.E
