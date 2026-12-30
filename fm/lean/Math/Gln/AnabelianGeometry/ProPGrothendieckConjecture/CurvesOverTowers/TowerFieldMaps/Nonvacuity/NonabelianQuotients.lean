import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.Statements.LyingOver
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.PadicCurves.Nonemptiness

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res IntermediateField ProPGrothendieck.CurvesBelowTowersStatements ProPGrothendieck.HyperbolicCurves
theorem existsUnique_open_hom_trivial_on_inertia {k M Ω : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field M] [Algebra k M] [Field Ω] [Algebra M Ω]
    [IsAlgClosed Ω] [Algebra.IsAlgebraic M Ω] {p : ℕ} [Fact p.Prime] (ι : k →+* PadicAlgCl p) {n : ℕ} (hn : IsFunctionFieldOfGenus k M n) (S : Finset (Place k M)) (ne : S.Nonempty) :
    ∃ (I : Type) (z : I → Ω ≃ₐ[M] Ω), ∀ (T : Type) [Group T] [Finite T] (a : I → T), ∃! t : (Ω ≃ₐ[M] Ω) →* T,
      (IsOpen (t.ker : Set (Ω ≃ₐ[M] Ω)) ∧ ∀ (V : Place k M) O δ, V ∉ S → CurveSurfaceGroup.Ine V O δ → t δ = 1) ∧ t ∘ z = a := by
  classical
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_one_of_ne_zero ne.card_pos.ne'
  let q := (S.equivFinOfCardEq hm).symm
  let b : Fin (m + 1) → Place k M := fun i => q i
  have hb : CurveGroupType.Lists b S := ⟨Subtype.val_injective.comp q.injective, fun V => ⟨fun h => ⟨q.symm ⟨_, h⟩, by simp [b]⟩, fun ⟨i, e⟩ => e ▸ (q i).2⟩⟩
  obtain ⟨_, _, _, rfl⟩ := hn
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap k M).injective
  have : IsAlgClosure M Ω := ⟨inferInstance, inferInstance⟩
  obtain ⟨_, _⟩ := isGalois_and_compactSpace_of_isAlgClosed M Ω
  obtain ⟨E, _, _, _, _, _, _, ρ, hc, hs, hk⟩ := CurveFundamentalGroupGenerators.fundamentalGroupExists_holds k M (AlgebraicClosure M) S
  have hcard : Cardinal.mk k ≤ Cardinal.continuum := CurveFundamentalGroupGenerators.padicAlgClCardContinuum_holds p ▸ Cardinal.mk_le_of_injective ι.injective
  obtain ⟨α, β, x, -, hE, -, -⟩ := CurveGroupType.curveGroup_typeTheorem_holds k M E _ b S ρ hcard hb ⟨hc, hs, hk⟩
  have hF := ((CurveGroupType.curveGroupType_Bas E _ _ α β x).1 hE).2
  let e := IsAlgClosure.equiv M Ω (AlgebraicClosure M)
  let π := ρ.comp (AlgEquiv.autCongr e).toMonoidHom
  have p1 : Continuous π := hc.comp (CurveSurfaceGroup.continuous_autCongr₂ e)
  have p2 : Function.Surjective π := hs.comp (AlgEquiv.autCongr e).surjective
  choose z z1 using fun i => p2 (CurveGroupType.bs α β x i)
  refine ⟨_, z, fun T _ _ a => ?_⟩
  obtain ⟨t, ⟨t1, t2⟩, tu⟩ := hF T a
  refine ⟨t.comp π, ⟨⟨(t1.comp_continuous p1).isOpen_fiber 1, fun V O δ hV hδ => ?_⟩, funext fun i => by simpa [← z1] using t2 i (Finset.mem_univ _)⟩, fun s ⟨⟨s1, s2⟩, s3⟩ => ?_⟩
  · rw [MonoidHom.comp_apply, show π δ = 1 from (hk _).2 fun N _ _ h4 => h4 V _ _ hV (ine_autCongr e hδ), map_one]
  let : TopologicalSpace T := ⊥
  have : DiscreteTopology T := ⟨rfl⟩
  obtain ⟨r, r1, r2⟩ := CurveSurfaceGroup.as_lift π s p1 p2 (continuous_of_continuousAt_one s (by
    rw [ContinuousAt, map_one, nhds_discrete T, Filter.tendsto_pure]; exact s1.mem_nhds s.ker.one_mem)) fun δ h => by
    have h2 := (hk _).1 h (s.ker.comap (AlgEquiv.autCongr e.symm).toMonoidHom) inferInstance (s1.preimage (CurveSurfaceGroup.continuous_autCongr₂ e.symm))
      fun V O δ hV hδ => s2 V _ _ hV (ine_autCongr e.symm hδ)
    rw [← AlgEquiv.autCongr_symm] at h2
    exact (AlgEquiv.autCongr e).symm_apply_apply δ ▸ h2
  rw [← tu r ⟨(IsLocallyConstant.iff_continuous _).2 r1, fun i _ => by simp [← z1, r2, ← s3]⟩]
  exact MonoidHom.ext fun δ => (r2 δ).symm
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {L : IntermediateField K Ω} {C : Set (ValuationSubring L)} [Algebra.IsAlgebraic L Ω] [CharZero K] [IsAlgClosed Ω]
theorem affineCurveGroup_free_on_finite_quotients (f : L.FG) (d : Algebra.trdeg K L = 1) (c : C.Finite) {p : ℕ} [Fact p.Prime] (ι : AlgebraicClosure K →+* PadicAlgCl p) {W : ValuationSubring Ω} (w : IsPlaceTrivialOnConstants K W) (m : W.comap (algebraMap L Ω) ∈ C) :
    ∃ (I : Type) (z : I → ProPGrothendieck.Ge L), ∀ (T : Type) [Group T] [Finite T] (a : I → T), ∃! t : ProPGrothendieck.Ge L →* T, openKernelUnramifiedOutside L C t ∧ t ∘ z = a := by
  classical
  have : CharZero (algebraicClosure K Ω) := algebraRat.charZero _
  have : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  obtain ⟨n, hn, fin⟩ := exists_genus_and_finite_places_above L d f
  obtain ⟨S, hS⟩ : ∃ S : Finset (Place (algebraicClosure K Ω) (GeometricFunctionField L)), ∀ P, P ∈ S ↔ P.1.comap (geometricFunctionFieldInclusion L) ∈ C := ⟨_, fun _ => (fin C c).mem_toFinset⟩
  have := isAlgebraic_constant_extension (L := L)
  have : CharZero (GeometricFunctionField L) := algebraRat.charZero _
  obtain ⟨_, _⟩ := isGalois_and_compactSpace_of_isAlgClosed (GeometricFunctionField L) Ω
  have hin : ∀ V, IsPlaceTrivialOnConstants K V → ∀ s : Ge L, (∀ z, z ∈ V ↔ s.1 z ∈ V) ↔ CurveFamilyReduction.Ine s.1 V := fun V v s =>
    mem_iff_map_mem_iff_valuation_sub_lt_one (k := algebraicClosure K Ω) V s.1.toRingEquiv (geometricGroup_fixes_algebraicClosure L s) (isRationalPlace_algebraicClosure L d v).hr
  let ψ := geometricGroupEquiv L
  have hc : Continuous ψ := continuous_induced_rng.2 (continuous_galois_monoidHom_of_apply_eq ((Ge L).subtype.comp ψ.toMonoidHom) fun _ _ => rfl)
  have hc' : Continuous ψ.symm := (hc.homeoOfEquivCompactToT2 (f := ψ.toEquiv)).symm.continuous
  obtain ⟨I, z, z2⟩ := existsUnique_open_hom_trivial_on_inertia (Ω := Ω) (ι.comp (IsAlgClosed.lift : _ →ₐ[K] AlgebraicClosure K).toRingHom) hn S ⟨_, (hS (placeBelowValuationSubring L w)).2 m⟩
  refine ⟨I, ψ ∘ z, fun T _ _ a => ?_⟩
  obtain ⟨t, ⟨⟨t1, t2⟩, t3⟩, tu⟩ := z2 T a
  refine ⟨t.comp ψ.symm.toMonoidHom, ⟨⟨t1.preimage hc', fun V v c s i => t2 (placeBelowValuationSubring L v) V _ (fun h => c ((hS _).1 h)) ⟨rfl, (hin V v s).2 i⟩⟩, t3⟩, fun s ⟨⟨s1, s2⟩, s3⟩ => ?_⟩
  rw [← tu (s.comp ψ.toMonoidHom) ⟨⟨s1.preimage hc, fun P V δ h i => s2 V (pl_of_comap_eq_place i.1) (fun c => h ?_) _ ((hin V (pl_of_comap_eq_place i.1) _).1 i.2)⟩, s3⟩]
  · rfl
  rw [hS, ← i.1]
  exact c
theorem exists_finite_poles_of_transcendental (f : L.FG) (d : Algebra.trdeg K L = 1) {x : Ω} (m : x ∈ L) (n : Transcendental K x) :
    ∃ C : Set (ValuationSubring L), C.Finite ∧ (∃ V, IsPlaceTrivialOnConstants K V ∧ x ∉ V) ∧ ∀ V, IsPlaceTrivialOnConstants K V → (V.comap (algebraMap L Ω) ∈ C ↔ x ∉ V) := by
  have : CharZero (algebraicClosure K Ω) := algebraRat.charZero _
  have : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  obtain ⟨_, ⟨_, _, _, -⟩, -⟩ := exists_genus_and_finite_places_above L d f
  refine ⟨_, (FunctionFieldAdelesRiemannRoch.finite_setOf_poles₂ (k := algebraicClosure K Ω) (geometricFunctionFieldInclusion L ⟨x, m⟩)).image fun P => P.1.comap (geometricFunctionFieldInclusion L), ?_, fun V v => ⟨fun ⟨P, a, b⟩ o => a (b.ge (show (⟨x, m⟩ : L) ∈ _ from o)), fun o => ⟨placeBelowValuationSubring L v, o, rfl⟩⟩⟩
  obtain ⟨-, ⟨b, b', -⟩, -⟩ := existsUnique_places_zero_one_infty n.algebraicClosure
  obtain ⟨O, rfl⟩ := ProfiniteSurfaceGroupLocal.CompactGroupGalois.exists_valuationSubring_comap_algebraMap_eq₄ (KK := Ω) b
  have o : x ∉ O := fun o => b'.2 (by rw [inv_inv]; exact o)
  exact ⟨O, ⟨fun e => o (e ▸ trivial), fun z hz => b'.1 ⟨z, mem_algebraicClosure_iff.2 hz⟩⟩, o⟩
omit [Algebra.IsAlgebraic L Ω] [CharZero K] [IsAlgClosed Ω] in
theorem exists_commutator_not_mem_NuS {I : Type} {z : I → ProPGrothendieck.Ge L} (hz : ∀ (T : Type) [Group T] [Finite T] (a : I → T), ∃! t : ProPGrothendieck.Ge L →* T, openKernelUnramifiedOutside L C t ∧ t ∘ z = a)
    {χ χ' : ProPGrothendieck.Ge L →* ℤˣ} (a : openKernelUnramifiedOutside L C χ) (a' : openKernelUnramifiedOutside L C χ') (b : χ ≠ 1) (b' : χ' ≠ 1) (c : χ ≠ χ') (p : ℕ) (hp : p.Prime) : ∃ x y : Ge L, x * y * x⁻¹ * y⁻¹ ∉ NuS L C {p} := by
  classical
  have u : ∀ {s t : ProPGrothendieck.Ge L →* ℤˣ}, openKernelUnramifiedOutside L C s → openKernelUnramifiedOutside L C t → s ≠ t → ∃ i, s (z i) ≠ t (z i) := fun g h n => by
    by_contra! o
    exact n ((hz ℤˣ _).unique ⟨g, funext o⟩ ⟨h, rfl⟩)
  have o : openKernelUnramifiedOutside L C (1 : ProPGrothendieck.Ge L →* ℤˣ) := ⟨by rw [MonoidHom.ker_one]; exact isOpen_univ, fun _ _ _ _ _ => rfl⟩
  obtain ⟨i, j, ij⟩ : ∃ i j : I, i ≠ j := by
    by_contra! e
    obtain ⟨i, h1⟩ := u a o b
    obtain ⟨j, h2⟩ := u a' o b'
    obtain ⟨k, h3⟩ := u a a' c
    obtain rfl := e i j
    obtain rfl := e i k
    exact h3 (((Int.units_eq_one_or _).resolve_left h1).trans ((Int.units_eq_one_or _).resolve_left h2).symm)
  have := Fact.mk hp
  obtain ⟨P, _, _, hP, x, y, n⟩ := HigherDimensionalSources.exists_noncommutative_pGroup p
  obtain ⟨f, ⟨⟨f1, f2⟩, f3⟩, -⟩ := hz P fun k => if k = i then x else y
  obtain ⟨e, he⟩ := IsPGroup.iff_card.1 hP
  refine ⟨z i, z j, fun m => n ?_⟩
  have := Subgroup.mem_sInf.1 m f.ker ⟨inferInstance, f1, fun q hq d => (Nat.prime_dvd_prime_iff_eq hq hp).1 (hq.dvd_of_dvd_pow (n := e) (by
    rw [Subgroup.index_ker] at d
    exact he ▸ d.trans (Subgroup.card_subgroup_dvd_card _))), f2⟩
  rw [MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv, show f (z i) = x from (congrFun f3 i).trans (if_pos rfl), show f (z j) = y from (congrFun f3 j).trans (if_neg ij.symm)] at this
  rwa [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at this
end ProPGrothendieck.CurvesOverTowers
