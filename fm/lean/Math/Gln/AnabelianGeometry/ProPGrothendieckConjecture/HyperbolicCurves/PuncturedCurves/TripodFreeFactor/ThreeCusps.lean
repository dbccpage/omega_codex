import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.PuncturedCurves.TripodFreeFactor.Defs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.SubPadicFields.Tripod.Places
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.PuncturedLineGroup

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res IntermediateField ProPGrothendieck.CurvesBelowTowersStatements
theorem existsUnique_hom_unramified_outside {k M Ω : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field M] [Algebra k M] [Field Ω] [Algebra M Ω]
    [IsAlgClosed Ω] [Algebra.IsAlgebraic M Ω] {p : ℕ} [Fact p.Prime] (ι : k →+* PadicAlgCl p) {n m : ℕ} (hn : IsFunctionFieldOfGenus k M n)
    (S : Finset (Place k M)) (b : Fin (m + 2) → Place k M) (hb : CurveGroupType.Lists b S) (O : ValuationSubring Ω) (o : O.comap (algebraMap M Ω) = (b 0).1) :
    ∃ z : Fin (2 * n + m + 1) → Ω ≃ₐ[M] Ω, (∀ y, y ∈ O ↔ z 0 y ∈ O) ∧ ∀ (T : Type) [Group T] [Finite T] (a : Fin (2 * n + m + 1) → T), ∃! t : (Ω ≃ₐ[M] Ω) →* T,
      (IsOpen (t.ker : Set (Ω ≃ₐ[M] Ω)) ∧ ∀ (V : Place k M) O δ, V ∉ S → CurveSurfaceGroup.Ine V O δ → t δ = 1) ∧ t ∘ z = a := by
  classical
  obtain ⟨_, _, _, rfl⟩ := hn
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap k M).injective
  have : IsAlgClosure M Ω := ⟨inferInstance, inferInstance⟩
  obtain ⟨_, _⟩ := isGalois_and_compactSpace_of_isAlgClosed M Ω
  obtain ⟨E, _, _, _, _, _, _, ρ, hc, hs, hk⟩ := CurveFundamentalGroupGenerators.fundamentalGroupExists_holds k M (AlgebraicClosure M) S
  have hcard : Cardinal.mk k ≤ Cardinal.continuum := CurveFundamentalGroupGenerators.padicAlgClCardContinuum_holds p ▸ Cardinal.mk_le_of_injective ι.injective
  obtain ⟨α, β, x, -, hE, hI, -⟩ := CurveGroupType.curveGroup_typeTheorem_holds k M E _ b S ρ hcard hb ⟨hc, hs, hk⟩
  have hF := ((CurveGroupType.curveGroupType_Bas E _ _ α β x).1 hE).2
  obtain ⟨O', o', hI⟩ := hI 0
  obtain ⟨γ, g1, g2⟩ := (hI (x 0)).2 (Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _))
  obtain ⟨e, he⟩ : ∃ e : Ω ≃ₐ[M] AlgebraicClosure M, ∀ y, e y ∈ O' ↔ y ∈ O := by
    let e := IsAlgClosure.equiv M Ω (AlgebraicClosure M)
    obtain ⟨g, hg⟩ := FinitelyGeneratedFields.exists_algEquiv_conj_valuationSubring_of_comap_eq₂ (F := M) O (O'.comap (e : Ω →+* _)) (by rw [o, ← o']; ext y; simp [ValuationSubring.mem_comap])
    exact ⟨g.trans e, hg⟩
  obtain ⟨q, hq⟩ : ∃ q : Fin (2 * FunctionFieldAdelesRiemannRoch.gen k M + m + 1) ≃ Fin (FunctionFieldAdelesRiemannRoch.gen k M) ⊕ Fin (FunctionFieldAdelesRiemannRoch.gen k M) ⊕ Fin (m + 1), q 0 = .inr (.inr 0) :=
    let q := (Fintype.equivFinOfCardEq (α := Fin (FunctionFieldAdelesRiemannRoch.gen k M) ⊕ Fin (FunctionFieldAdelesRiemannRoch.gen k M) ⊕ Fin (m + 1)) (n := 2 * FunctionFieldAdelesRiemannRoch.gen k M + m + 1) (by simp; ring)).symm
    ⟨q.trans (Equiv.swap (q 0) (.inr (.inr 0))), by simp⟩
  let π := ρ.comp (AlgEquiv.autCongr e).toMonoidHom
  have p1 : Continuous π := hc.comp (CurveSurfaceGroup.continuous_autCongr₂ e)
  have p2 : Function.Surjective π := hs.comp (AlgEquiv.autCongr e).surjective
  have hz : ∀ i, ∃ z, π z = CurveGroupType.bs α β x (q i) ∧ (i = 0 → ∀ y, y ∈ O ↔ z y ∈ O) := fun i => by
    by_cases h : i = 0
    · refine ⟨(AlgEquiv.autCongr e).symm γ, ?_, fun _ y => ?_⟩
      · rw [h, hq]; exact (congrArg ρ (e.autCongr.apply_symm_apply γ)).trans g2
      · rw [← he, ← he, g1.2]; simp [AlgEquiv.autCongr_symm]
    · exact (p2 _).imp fun z u => ⟨u, fun v => absurd v h⟩
  choose z z1 z2 using hz
  refine ⟨z, z2 0 rfl, fun T _ _ a => ?_⟩
  obtain ⟨t, ⟨t1, t2⟩, tu⟩ := hF T (a ∘ q.symm)
  refine ⟨t.comp π, ⟨⟨(t1.comp_continuous p1).isOpen_fiber 1, fun V O δ hV hδ => ?_⟩, funext fun i => by simpa [← z1] using t2 (q i) (Finset.mem_univ _)⟩, fun s ⟨⟨s1, s2⟩, s3⟩ => ?_⟩
  · rw [MonoidHom.comp_apply, show π δ = 1 from (hk _).2 fun N _ _ h4 => h4 V _ _ hV (ine_autCongr e hδ), map_one]
  let : TopologicalSpace T := ⊥
  have : DiscreteTopology T := ⟨rfl⟩
  obtain ⟨r, r1, r2⟩ := CurveSurfaceGroup.as_lift π s p1 p2 (continuous_of_continuousAt_one s (by
    rw [ContinuousAt, map_one, nhds_discrete T, Filter.tendsto_pure]; exact s1.mem_nhds s.ker.one_mem)) fun δ h => by
    have h2 := (hk _).1 h (s.ker.comap (AlgEquiv.autCongr e.symm).toMonoidHom) inferInstance (s1.preimage (CurveSurfaceGroup.continuous_autCongr₂ e.symm))
      fun V O δ hV hδ => s2 V _ _ hV (ine_autCongr e.symm hδ)
    rw [← AlgEquiv.autCongr_symm] at h2
    exact (AlgEquiv.autCongr e).symm_apply_apply δ ▸ h2
  rw [← tu r ⟨(IsLocallyConstant.iff_continuous _).2 r1, fun i _ => by obtain ⟨i, rfl⟩ := q.surjective i; simp [← z1, r2, ← s3]⟩]
  exact MonoidHom.ext fun δ => (r2 δ).symm
theorem exists_three_places_of_t_mul_one_sub {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {t : Ω} (n : Transcendental k t) {M : IntermediateField k Ω} (e : M = k⟮t⟯) :
    ∃ b : Fin 3 → Place k M, Function.Injective b ∧ ∀ V, IsPlaceTrivialOnConstants k V → ((∃ i, (b i).1 = V.comap (algebraMap M Ω)) ↔ ¬ V.valuation (t * (1 - t)) = 1) := by
  subst e
  obtain ⟨⟨a, a', a1⟩, ⟨b, b', b1⟩, c, c', c1⟩ := existsUnique_places_zero_one_infty n
  have ab : a ≠ b := by
    rintro rfl
    exact (ValuationSubring.mem_or_inv_mem _ _).elim a'.2 b'.2
  have ac : a ≠ c := by
    rintro rfl
    simpa using Valuation.map_add_lt _ ((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ ..).2 (.inr a'.2)) ((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ ..).2 (.inr c'.2))
  have bc : b ≠ c := by
    rintro rfl
    have := sub_mem (one_mem _) ((ValuationSubring.mem_or_inv_mem _ _).resolve_right c'.2)
    rw [sub_sub_cancel] at this
    exact b'.2 (by rwa [inv_inv])
  refine ⟨![⟨a, a'.1, fun o => a'.2 (o.ge trivial)⟩, ⟨b, b'.1, fun o => b'.2 (o.ge trivial)⟩, ⟨c, c'.1, fun o => c'.2 (o.ge trivial)⟩], fun i j h => ?_, fun V v => ⟨fun ⟨i, h⟩ o => ?_, fun o => ?_⟩⟩
  · have h := congrArg Subtype.val h
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h ‹_› | exact absurd h.symm ‹_›
  · have m : t ∈ V := by_contra fun u => by
      rw [← V.valuation_le_one_iff, not_le] at u
      rw [map_mul, V.valuation.map_sub_eq_of_lt_right (by rwa [map_one])] at o
      exact (one_lt_mul_of_lt_of_le u u.le).ne' o
    have w := (mem_and_inv_mem_of_valuation_eq_one₂ o).2
    have z : t ≠ 0 ∧ 1 - t ≠ 0 := mul_ne_zero_iff.1 fun u => by simp [u] at o
    fin_cases i
    · exact a'.2 (h.ge (show t⁻¹ ∈ V by simpa [z] using mul_mem (sub_mem (one_mem _) m) w))
    · exact b'.2 (h.ge (show t⁻¹⁻¹ ∈ V by simpa using m))
    · exact c'.2 (h.ge (show (1 - t)⁻¹ ∈ V by simpa [z] using mul_mem w m))
  obtain ⟨u, h | h | h⟩ := not_not.1 (mt (valuation_mul_one_sub_eq_one_of_notMem_tripodPlaces n v) o)
  exacts [⟨0, (a1 _ ⟨u, h⟩).symm⟩, ⟨1, (b1 _ ⟨u, h⟩).symm⟩, ⟨2, (c1 _ ⟨u, h⟩).symm⟩]
end ProPGrothendieck.HyperbolicCurves
