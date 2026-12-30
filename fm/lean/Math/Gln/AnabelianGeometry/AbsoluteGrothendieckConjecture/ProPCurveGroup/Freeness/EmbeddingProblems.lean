import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Freeness.CappingQuotient

namespace AbsoluteGrothendieck.CurveSurfaceGroup
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem fr_cont {G K L : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Field K] [Field L]
    [Algebra K L] (f : G →* (L ≃ₐ[K] L)) (h : ∀ x : L, {g : G | f g x = x} ∈ 𝓝 (1 : G)) : Continuous f := by
  refine continuous_of_continuousAt_one f fun s hs => ?_
  rw [map_one, krullTopology_mem_nhds_one_iff] at hs
  obtain ⟨E, hE, hs⟩ := hs
  let b := Module.finBasis K E
  have h1 : (⋂ i, {g : G | f g (b i) = b i}) ∈ 𝓝 (1 : G) := Filter.iInter_mem.2 fun i => h _
  refine Filter.mem_map.2 (Filter.mem_of_superset h1 fun g hg => hs ?_)
  refine (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => ?_
  have h2 : x = ∑ i, b.repr ⟨x, hx⟩ i • (b i : L) := by
    have := congrArg E.val (b.sum_repr ⟨x, hx⟩)
    rw [map_sum] at this
    exact this.symm.trans (Finset.sum_congr rfl fun i _ => map_smul E.val _ _)
  rw [h2, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, Set.mem_iInter.1 hg i]

theorem stabilizer_mem_nhds_one {K L : Type} [Field K] [Field L] [Algebra K L] [Algebra.IsIntegral K L] (x : L) :
    {g : L ≃ₐ[K] L | g x = x} ∈ 𝓝 (1 : L ≃ₐ[K] L) :=
  (stabilizer_isOpen_of_isIntegral (K := K) x).mem_nhds (Subgroup.one_mem _)

theorem continuous_autCongr₂ {K L L' : Type} [Field K] [Field L] [Field L'] [Algebra K L] [Algebra K L']
    [Algebra.IsIntegral K L] (e : L ≃ₐ[K] L') : Continuous (AlgEquiv.autCongr e) :=
  fr_cont (AlgEquiv.autCongr e).toMonoidHom fun x =>
    Filter.mem_of_superset (stabilizer_mem_nhds_one (K := K) (e.symm x)) fun g hg => by
      change e (g (e.symm x)) = x
      rw [hg, e.apply_symm_apply]

theorem fr_proj_gal (hL : PuncturedLineInertia.LiftingStatement p) (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (M : Type) [Field M]
    [Algebra (RatFunc k) M] [FiniteDimensional (RatFunc k) M] (Ω : Type) [Field Ω] [Algebra M Ω]
    [IsAlgClosure M Ω] : PuncturedLineInertia.Proj p (Ω ≃ₐ[M] Ω) := by
  intro P Q _ _ q hq t ht
  haveI : Algebra.IsAlgebraic M Ω := IsAlgClosure.isAlgebraic
  let e : Ω ≃ₐ[M] AlgebraicClosure M := IsAlgClosure.equiv M Ω (AlgebraicClosure M)
  have h1 : Continuous (AlgEquiv.autCongr e) := continuous_autCongr₂ e
  have h2 : Continuous (AlgEquiv.autCongr e).symm := by
    rw [AlgEquiv.autCongr_symm]; exact continuous_autCongr₂ e.symm
  obtain ⟨s, hs, hqs⟩ := hL k M P Q q hq (t.comp (AlgEquiv.autCongr e).symm.toMonoidHom)
    (ht.comp_continuous h2)
  refine ⟨s.comp (AlgEquiv.autCongr e).toMonoidHom, hs.comp_continuous h1, fun y => ?_⟩
  rw [MonoidHom.comp_apply, hqs]
  show t ((AlgEquiv.autCongr e).symm ((AlgEquiv.autCongr e) y)) = t y
  rw [MulEquiv.symm_apply_apply]

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {M : Type} [Field M] [Algebra (RatFunc k) M]
  [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M]
  {Ω : Type} [Field Ω] [Algebra M Ω] [IsAlgClosure M Ω]

theorem fr_nu_eq (hP : Pow_Cut p) {ε : ℕ → k} (hε : Eps p ε) {V : Place k M} {O O' : ValuationSubring Ω}
    {ν ν' : Ω ≃ₐ[M] Ω} (hν : NuO p ε V O ν) (hν' : NuO p ε V O' ν') {P : Type} [Group P] [Finite P]
    (hPp : IsPGroup p P) (φ : (Ω ≃ₐ[M] Ω) →* P) (hφ : IsLocallyConstant φ) :
    ∃ g : Ω ≃ₐ[M] Ω, φ ν' = φ g * φ ν * (φ g)⁻¹ := by
  haveI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed (R := M)
  obtain ⟨-, hconj, hpow⟩ := hP k M Ω ε V hε
  obtain ⟨g, hg⟩ := hconj O O' hν.1.1 hν'.1.1
  obtain ⟨e, he⟩ := IsPGroup.iff_card.1 hPp
  obtain ⟨w, hw⟩ := AbsoluteGrothendieck.ClassGroupPTorsion.C.cutex_exists_isUnif V
  have hpe : 0 < p ^ e := pow_pos (Fact.out : p.Prime).pos e
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap M Ω w) hpe
  have hI : Ine V O' (g * ν * g⁻¹) := ⟨hν'.1.1, fun z => by
    obtain ⟨z, rfl⟩ := g.surjective z
    show _ ↔ g (ν (g.symm (g z))) ∈ O'
    rw [g.symm_apply_apply, ← hg, ← hg]
    exact hν.1.2 z⟩
  have hact : (g * ν * g⁻¹) r = algebraMap M Ω (algebraMap k M (ε e)) ^ 1 * r := by
    obtain ⟨r, rfl⟩ := g.surjective r
    have h1 : r ^ p ^ e = algebraMap M Ω w := by
      apply g.injective; rw [map_pow, hr, AlgEquiv.commutes]
    show g (ν (g.symm (g r))) = _
    rw [g.symm_apply_apply, hν.2 w e r hw h1, map_mul, AlgEquiv.commutes, pow_one]
  have h := hpow O' ν' (g * ν * g⁻¹) w e 1 r P φ hν' hI hw (dvd_of_eq he) hφ hr hact
  refine ⟨g, ?_⟩
  rw [pow_one] at h
  rw [← h, map_mul, map_mul, map_inv]

theorem fr_inr (hP : Pow_Cut p) {ε : ℕ → k} (hε : Eps p ε) {V : Place k M}
    (hν : ∀ O : ValuationSubring Ω, O.comap (algebraMap M Ω) = V.1 → ∃ ν : Ω ≃ₐ[M] Ω, NuO p ε V O ν)
    {P : Type} [Group P] [Finite P] (hPp : IsPGroup p P) (φ : (Ω ≃ₐ[M] Ω) →* P) (hφ : IsLocallyConstant φ)
    (h1 : ∀ (O : ValuationSubring Ω) (ν : Ω ≃ₐ[M] Ω), NuO p ε V O ν → φ ν = 1)
    {O : ValuationSubring Ω} {δ : Ω ≃ₐ[M] Ω} (hδ : Ine V O δ) : φ δ = 1 := by
  haveI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed (R := M)
  obtain ⟨ν, hν'⟩ := hν O hδ.1
  obtain ⟨e, he⟩ := IsPGroup.iff_card.1 hPp
  obtain ⟨w, hw⟩ := AbsoluteGrothendieck.ClassGroupPTorsion.C.cutex_exists_isUnif V
  have hpe : 0 < p ^ e := pow_pos (Fact.out : p.Prime).pos e
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap M Ω w) hpe
  obtain ⟨m, hm⟩ := exists_apply_root_eq_pow_mul (ε e) (p ^ e) hpe (hε e).1 δ r w hr hw.1
  rw [(hP k M Ω ε V hε).2.2 O ν δ w e m r P φ hν' hδ hw (dvd_of_eq he) hφ hr hm, h1 O ν hν', one_pow]

end
end AbsoluteGrothendieck.CurveSurfaceGroup
