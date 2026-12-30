import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part23.Part16

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.W
open Multiplicative Filter Topology ProPGrothendieck.CuspidalExtension ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.SurfaceActionLimitTower ProPGrothendieck.AbsoluteGenusZero ProPGrothendieck.MarkedSurfaceGroups ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.CurvesBelowTowersStatements AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open AbsoluteGrothendieck.CurveSurfaceGroup (Grp IsCuspGeneratorFamily NuO Ine Eps FixesMaxProPUnramifiedExtension)
open AbsoluteGrothendieck.L0 (Qb)
set_option maxHeartbeats 1000000 in
theorem weightZeroKillsMarks_holds : WeightZeroKillsMarks := by
  rintro p _ Q E _ _ _ _ _ _ j κ r ⟨hp, pro, -, -, rc, ro, -⟩ 𝓙 ψ ⟨-, U, k, _, Ω, _, _, _, M, D, θ, h, H, R⟩ ⟨⟨ψc, -, ψa⟩, ψw⟩ y ⟨J, hJ, hy⟩
  rw [H.2.2.2.2.2] at hJ
  obtain ⟨W, pl, rfl⟩ := hJ
  obtain ⟨s₀, hs₀, rfl⟩ := hy
  have cv := H.1
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  let K := algebraicClosure k Ω
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k _).injective
  have : IsAlgClosed K := (algebraicClosure.isAlgClosure k Ω).isAlgClosed
  obtain ⟨⟨g, _, _, _, -⟩, _, fx, hin, φ, S, c1, c2, φ1, mS, nu⟩ := geometricGroup_comparison p k Ω M D cv
  have := cv.2.2.2.1
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap k _).injective
  have := (isGalois_and_compactSpace_of_isAlgClosed M Ω).1
  have al : ∀ (γ : Ω ≃ₐ[M] Ω) z, IsAlgebraic k z → IsAlgebraic k (γ z) := fun γ z a => a.algHom (γ.restrictScalars k).toAlgHom
  let _ : Algebra M (GeometricFunctionField M) := (geometricFunctionFieldInclusion M).toAlgebra
  have : IsScalarTower M (GeometricFunctionField M) Ω := .of_algebraMap_eq fun _ => rfl
  have : Normal M (GeometricFunctionField M) := by
    let N : IntermediateField M Ω := (GeometricFunctionField M).toSubfield.toIntermediateField fun x => (geometricFunctionFieldInclusion M x).2
    have : Normal M N := IntermediateField.normal_iff_forall_map_le'.2 fun σ => by
      rintro _ ⟨x, m, rfl⟩
      refine (fx _).2 fun s => ?_
      have := (fx x).1 m ⟨σ⁻¹ * s.1 * σ, (mem_Ge_iff_fixes_algebraic _ _).2 fun z a => by simp [(mem_Ge_iff_fixes_algebraic _ _).1 s.2 _ (al σ z a)]⟩
      simpa using congrArg σ this
    exact this
  let C : FunctionFieldGaloisData := curveDataOfFields K (GeometricFunctionField M) Ω M fun γ c => ⟨⟨γ c, mem_algebraicClosure_iff.2 (al γ _ (mem_algebraicClosure_iff.1 c.2))⟩, rfl⟩
  have pk : ∀ W : ValuationSubring Ω, IsPlaceTrivialOnConstants k W ↔ ∃ V : Place K (GeometricFunctionField M), W.comap (algebraMap (GeometricFunctionField M) Ω) = V.1 :=
    @pl_iff_exists_place_comap_eq k _ C ‹Algebra k Ω› fun z => ⟨fun a => ⟨⟨z, mem_algebraicClosure_iff.2 a⟩, rfl⟩, fun ⟨c, e⟩ => (show c.1 = z from e) ▸ mem_algebraicClosure_iff.1 c.2⟩
  obtain ⟨V, hV⟩ := (pk W).1 pl
  let π : C.H →* Q := h.comp φ.toMonoidHom
  have hπ : Grp p S π := ⟨H.2.1.comp c1, H.2.2.1.comp φ.surjective, fun γ => by
    rw [← nu, ← proSigmaKernel_singleton_eq_maxProPUnramifiedKernel _ _ Fact.out, ← H.2.2.2.1]; rfl⟩
  have hI : Ine V W (φ.symm s₀) := ⟨hV, fun z => by rw [← φ1, φ.apply_symm_apply]; exact (hin W pl s₀).2 hs₀ z⟩
  have st : ∀ γ V V', carriesPlace₅ (C := C) γ V V' → V ∈ S → V' ∈ S := fun γ V V' t m => (mS _).2 (by
    convert (mS _).1 m using 1
    exact ValuationSubring.ext _ _ fun y => (t (geometricFunctionFieldInclusion M y) (geometricFunctionFieldInclusion M y) (γ.commutes y)).symm)
  let f : Q →* Multiplicative ℂ_[p] := .mk' (fun u => ofAdd (ψ u)) fun u v => congrArg ofAdd (ψa u trivial v trivial)
  have fc : Continuous f := continuous_ofAdd.comp ψc
  have e₀ : π (φ.symm s₀) = h s₀ := congrArg h (φ.apply_symm_apply s₀)
  rcases inertia_generator_cyclotomic_power (C := C) (Pp_of_proP pro) hπ st hI with o | ⟨c, μ, t, o, c1', ev⟩
  · rw [← e₀, o]
    exact congrArg toAdd (map_one f)
  have z := (isometry_zC (p := p)).continuous
  have lin : ∀ t, ψ (c t) = zC p (toAdd t) * ψ (c (ofAdd 1)) := fun t =>
    congrArg toAdd (DFunLike.congr_fun (continuous_hom_padicInt_ext_one (f.comp c.toMonoidHom) (.mk' (fun t => ofAdd (zC p (toAdd t) * toAdd (f (c (ofAdd 1))))) fun u v => by
      simp [ofAdd_add, add_mul]) (fc.comp c.continuous) (continuous_ofAdd.comp (by fun_prop)) (by simp)) t)
  rw [← e₀, o, lin, tate_eq_zero_of_smul_eq_cyclotomic_mul₂ hp r rc ro (ψ (c (ofAdd 1))) ?_, mul_zero]
  filter_upwards [ψw, U.isOpen.mem_nhds U.one_mem, (rc.tendsto' 1 1 (map_one r)).eventually (eventually_exists_lift_padicAbsGaloisGroup cv θ ev)] with e w eU ⟨s, hs, s1⟩
  obtain ⟨q, hq⟩ := R s (AlgEquiv.ofRingEquiv (f := (r e).toRingEquiv) fun y => θ.injective ((s1 _).trans (by
    rw [θ.commutes]; exact (s.commutes (algebraMap k M y)).trans (θ.commutes y).symm))) _ s1 ⟨e, eU, rfl, rfl⟩
  have n : s * (φ μ).1 * s⁻¹ ∈ Ge M := (Ge_normal₃ M).conj_mem _ (φ μ).2 s
  have cj := hs (φ.symm ⟨_, n⟩) (AlgEquiv.ext fun x => by
    show φ.symm ⟨_, n⟩ x = s (μ (s⁻¹ x))
    rw [← φ1, φ.apply_symm_apply, ← φ1]; rfl)
  have e1 : π (φ.symm ⟨_, n⟩) = q * κ e (c (ofAdd 1)) * q⁻¹ := by
    rw [c1']
    exact (congrArg h (φ.apply_symm_apply _)).trans (hq (φ μ) ⟨_, n⟩ rfl)
  have e2 : ψ (π (φ.symm ⟨_, n⟩)) = ψ (κ e (c (ofAdd 1))) := by
    rw [e1]
    exact congrArg toAdd (show f (q * _ * q⁻¹) = f _ by rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm])
  have e3 : ψ (c (ofAdd (cy p C.L C.Ω s : ℤ_[p]))) = ψ (π (φ.symm ⟨_, n⟩)) := congrArg toAdd (isConj_iff_eq.1 (f.map_isConj cj))
  have e4 := w (c (ofAdd 1))
  rw [pow_zero, one_mul, ← e2, ← e3, lin, toAdd_ofAdd, ← padicCyclotomicChar_eq_of_compatible p θ.toRingHom s (r e) fun c => (s1 c).symm] at e4
  exact e4.symm
end ProPGrothendieck.MotivicMarkedExtensions.W
