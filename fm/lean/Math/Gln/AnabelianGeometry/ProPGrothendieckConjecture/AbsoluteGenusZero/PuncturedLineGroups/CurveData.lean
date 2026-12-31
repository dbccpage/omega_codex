import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.PuncturedLineGroups.AddingCusp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.GenusZeroRational
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part02

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open Multiplicative ProPGrothendieck.CuspidalExtension ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.SurfaceActionLimitTower AbsoluteGrothendieck.ResiduesAndForms.C.Res ProPGrothendieck.CurvesBelowTowersStatements
open AbsoluteGrothendieck.CurveSurfaceGroup (Grp IsCuspGeneratorFamily NuO Ine Eps FixesMaxProPUnramifiedExtension)
theorem genus_zero_of_marked_curve {p : ℕ} [Fact p.Prime] {r : ℕ} {P K F : Type} [Group P] [TopologicalSpace P] [Pf P] (S : CuspidalExtension.ProPSurfaceGroup p 0 r P) [Field K] [CharZero K] [Field F] [Algebra K F] [IsAlgClosed F]
    [CharZero (algebraicClosure K F)] [IsAlgClosed (algebraicClosure K F)] {M : IntermediateField K F} {C} {h : Ge M →* P} (m : IsHyperbolicCurveProGroup p {p} (CuspidalInertiaGroups S) M C h)
    (e : Nonempty (algebraicClosure K F →+* PadicAlgCl p)) : ProPGrothendieck.IsFunctionFieldOfGenus (algebraicClosure K F) (GeometricFunctionField M) 0 := by
  obtain ⟨⟨g, hg⟩, -⟩ := geometricGroup_comparison p K F M C m.1
  obtain ⟨E, _, _, _, ρ, α, β, hc, hs, hE, -, hI⟩ := ProSigmaSurfaceGroups.exists_surface_presentation_geometric {p} m.1 (p := p) e hg
  obtain ⟨t, ⟨h1, h2, -⟩, -⟩ := hE.2 (Multiplicative (ZMod p)) (fun _ _ _ => trivial) (fun _ => ofAdd 1) 1 (by simp [ProPGrothendieck.rel])
  have h3 := g0_unr S m AbsoluteGrothendieck.CurveSurfaceGroup.as_zmodp (t.comp ρ) (h1.comp_continuous hc) fun V hV s hs => by
    rw [MonoidHom.comp_apply, hI V hV s hs, map_one]
  obtain rfl : g = 0 := by
    by_contra hne
    obtain ⟨γ, hγ⟩ := hs (α ⟨0, Nat.pos_of_ne_zero hne⟩)
    have h4 : t (ρ γ) = 1 := DFunLike.congr_fun h3 γ
    rw [hγ] at h4
    exact one_ne_zero (ofAdd_eq_one.1 ((congrFun h2 _).symm.trans h4))
  exact hg
abbrev curveDataOfFields (k M Ω L : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field M] [Algebra (RatFunc k) M] [FiniteDimensional (RatFunc k) M]
    [Algebra k M] [IsScalarTower k (RatFunc k) M] [Field Ω] [Algebra M Ω] [a : IsAlgClosed Ω] [b : Algebra.IsAlgebraic M Ω] [Field L]
    [Algebra L M] [Algebra L Ω] [IsScalarTower L M Ω] [IsGalois L Ω] [Normal L M]
    (kp : ∀ (γ : Ω ≃ₐ[L] Ω) (c : k), ∃ c', γ (algebraMap M Ω (algebraMap k M c)) = algebraMap M Ω (algebraMap k M c')) : FunctionFieldGaloisData :=
  { k := k, M := M, Ω := Ω, L := L, i11 := ⟨a, b⟩, kp := kp }
theorem exists_valuationSubring_comap_eq_place {p : ℕ} [Fact p.Prime] {C : FunctionFieldGaloisData} {ε : ℕ → C.k} (hε : Eps p ε) (V : Place C.k C.M) : ∃ W : ValuationSubring C.Ω, W.comap (algebraMap C.M C.Ω) = V.1 :=
  (AbsoluteGrothendieck.CurveSurfaceGroup.inertia_image_finite_pGroup_holds p C.k C.M C.Ω ε V hε).1
set_option maxHeartbeats 600000 in
theorem curveLessPoint_holds : CurveLessPointStatement := by
  intro p _ n k κ P E _ _ _ _ _ _ _ _ _ X d _ ⟨ac, _, ⟨ι⟩, _⟩ sec ⟨F, _, _, _, M, θ, h, i, ⟨⟨D, mc⟩, ic, hj, hθ⟩, O, pl, iv, ds, rt⟩
  replace hθ : ∀ s y, θ (X.π (i s) y) = s (θ y) := hθ
  have : CharZero κ := ι.charZero
  have : CharZero k := (algebraMap k κ).charZero
  have : IsAlgClosed κ := ac.1
  have : Pf (κ ≃ₐ[k] κ) := {}
  let K := algebraicClosure k F
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k _).injective
  have : IsAlgClosed K := (algebraicClosure.isAlgClosure k F).isAlgClosed
  obtain ⟨_, _, _, hg⟩ := genus_zero_of_marked_curve X.S mc ⟨ι.comp (IsAlgClosed.lift : K →ₐ[k] κ).toRingHom⟩
  have cv := mc.1
  have cv' : Cv M (insert (O.comap (algebraMap M F)) D) := ⟨cv.1, cv.2.1, cv.2.2.1, cv.2.2.2.1, cv.2.2.2.2.insert _⟩
  obtain ⟨-, _, fx, hin, ψ, S, c1, c2, ψ1, mS, nu⟩ := geometricGroup_comparison p k F M D cv
  obtain ⟨-, -, -, -, ψ', S', -, -, ψ2, mS', nu'⟩ := geometricGroup_comparison p k F M _ cv'
  obtain rfl : ψ = ψ' := MulEquiv.ext fun γ => Subtype.ext (AlgEquiv.ext fun x => (ψ1 γ x).trans (ψ2 γ x).symm)
  have := cv.2.2.2.1
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap k _).injective
  have := (isGalois_and_compactSpace_of_isAlgClosed M F).1
  have al : ∀ (γ : F ≃ₐ[M] F) z, IsAlgebraic k z → IsAlgebraic k (γ z) := fun γ z a => a.algHom (γ.restrictScalars k).toAlgHom
  let _ : Algebra M (GeometricFunctionField M) := (geometricFunctionFieldInclusion M).toAlgebra
  have : IsScalarTower M (GeometricFunctionField M) F := .of_algebraMap_eq fun _ => rfl
  have : Normal M (GeometricFunctionField M) := by
    let N : IntermediateField M F := (GeometricFunctionField M).toSubfield.toIntermediateField fun x => (geometricFunctionFieldInclusion M x).2
    have : Normal M N := IntermediateField.normal_iff_forall_map_le'.2 fun σ => by
      rintro _ ⟨x, m, rfl⟩
      refine (fx _).2 fun s => ?_
      have := (fx x).1 m ⟨σ⁻¹ * s.1 * σ, (mem_Ge_iff_fixes_algebraic _ _).2 fun z a => by simp [(mem_Ge_iff_fixes_algebraic _ _).1 s.2 _ (al σ z a)]⟩
      simpa using congrArg σ this
    exact this
  let C : FunctionFieldGaloisData := curveDataOfFields K (GeometricFunctionField M) F M fun γ c => ⟨⟨γ c, mem_algebraicClosure_iff.2 (al γ _ (mem_algebraicClosure_iff.1 c.2))⟩, rfl⟩
  have pk : ∀ W : ValuationSubring F, IsPlaceTrivialOnConstants k W ↔ ∃ V : Place K (GeometricFunctionField M), W.comap (algebraMap (GeometricFunctionField M) F) = V.1 :=
    @pl_iff_exists_place_comap_eq k _ C ‹Algebra k F› fun z => ⟨fun a => ⟨⟨z, mem_algebraicClosure_iff.2 a⟩, rfl⟩, fun ⟨c, e⟩ => (show c.1 = z from e) ▸ mem_algebraicClosure_iff.1 c.2⟩
  have im : ∀ {Q : Type} (f : Ge M → Q) (W : ValuationSubring F) (V : Place K (GeometricFunctionField M)), W.comap (algebraMap (GeometricFunctionField M) F) = V.1 →
      f '' {s | ∀ x ∈ W, W.valuation (s.1 x - x) < 1} = (fun δ => f (ψ δ)) '' {δ | Ine V W δ} := fun f W V e => by
    rw [← Set.image_preimage_eq {s : Ge M | ∀ x ∈ W, W.valuation (s.1 x - x) < 1} ψ.surjective, Set.image_image]
    refine congrArg _ (Set.ext fun δ => ((hin W ((pk W).2 ⟨V, e⟩) (ψ δ)).symm.trans ?_).trans (and_iff_right e).symm)
    simp only [ψ1]
  have ii : ∀ {Q : Type} [Group Q] (f : Ge M →* Q), {H | ∃ W, IsPlaceTrivialOnConstants k W ∧ H = f '' {s | ∀ x ∈ W, W.valuation (s.1 x - x) < 1}} = placeInertiaImages (C := C) (f.comp ψ.toMonoidHom) := fun f =>
    Set.ext fun H => ⟨fun ⟨W, a, b⟩ => let ⟨V, e⟩ := (pk W).1 a; ⟨V, W, e, b.trans (im f W V e)⟩, fun ⟨V, W, e, b⟩ => ⟨W, (pk W).2 ⟨V, e⟩, b.trans (im f W V e).symm⟩⟩
  let π : C.H →* P := h.comp ψ.toMonoidHom
  have hπ : Grp p S π := ⟨mc.2.1.comp c1, mc.2.2.1.comp ψ.surjective, fun γ => by
    rw [← nu, ← proSigmaKernel_singleton_eq_maxProPUnramifiedKernel _ _ Fact.out, ← mc.2.2.2.1]; rfl⟩
  obtain ⟨ε, b, hε, hb⟩ := exists_cus_of_inertia_groups_eq (C := C) X.S (by omega) hg hπ (mc.2.2.2.2.2.trans (ii h))
  have rs : ∀ δ : C.H, δ.restrictScalars M = (ψ δ).1 := fun δ => AlgEquiv.ext fun x => (ψ1 δ x).symm
  have k1 : ∀ γ : C.G, X.π (i γ) = 1 ↔ ∃ δ : C.H, δ.restrictScalars C.L = γ := fun γ => ⟨fun e => by
    refine ⟨ψ.symm ⟨γ, (mem_Ge_iff_fixes_algebraic _ _).2 fun z a => ?_⟩, (rs _).trans (by rw [ψ.apply_symm_apply])⟩
    let _ : Algebra κ F := θ.toRingHom.toAlgebra
    have : IsScalarTower k κ F := .of_algebraMap_eq fun c => (θ.commutes c).symm
    obtain ⟨y, rfl⟩ := minpoly.mem_range_of_degree_eq_one κ z (IsAlgClosed.degree_eq_one_of_irreducible κ (minpoly.irreducible (a.tower_top κ).isIntegral))
    exact (hθ γ y).symm.trans (by rw [e]; rfl), fun ⟨δ, e⟩ => (X.ex _).2 ⟨_, (hj _).trans (congrArg i ((rs δ).symm.trans e))⟩⟩
  obtain ⟨η, hO⟩ := (pk O).1 pl
  have dg : ∀ x, ∃ γ : C.G, i γ = d x ∧ ∀ z, z ∈ O ↔ γ z ∈ O := fun x => by
    obtain ⟨s, a, e⟩ := rt x
    obtain rfl : X.π (i s) = x := AlgEquiv.ext fun y => θ.injective ((hθ s y).trans (e y).symm)
    exact ⟨s, (ds s a).symm, fun z => (a z).symm⟩
  have tη := curveData_t (C := C) k1 sec hO dg
  obtain ⟨P', E', _, _, _, _, _, _, A, i', b', π', is, ⟨d1, d2, d3, d4⟩, m1⟩ := exists_extension_add_rational_cusp (C := C) (S' := S') k1 sec hO dg
    ⟨ic, hg, fun γ => mc_chi θ.toRingHom γ _ (hθ γ), hε, hπ, hb, fun δ => (congrArg i (rs δ)).trans (hj _).symm⟩ (fun m => by
      obtain ⟨a, rfl⟩ := (hb.2.1 _).1 m
      obtain ⟨q, e⟩ := exists_inertia_image_eq_range_conj_cusp (C := C) hπ hε hb hO
      exact range_conj_cusp_ne_singleton_one X.S (by omega) a q (e.symm.trans ((im h O _ hO).symm.trans iv)))
    (fun V => by
      refine (mS' V).trans (or_comm.trans (or_congr (mS V).symm ⟨fun e => ?_, fun e => by rw [e, ← hO]; rfl⟩))
      obtain ⟨W, w⟩ := exists_valuationSubring_comap_eq_place (C := C) hε V
      obtain ⟨g, hg⟩ := FinitelyGeneratedFields.exists_algEquiv_conj_valuationSubring_of_comap_eq₂ (F := M) O W (by rw [← e, ← w]; rfl)
      refine puncturedCurve_Tr_unique (C := C) (γ := g) (fun z z' f => ?_) (tη g)
      rw [← hO, ← w]
      exact (hg _).symm.trans (Iff.of_eq (congrArg (· ∈ W) f)))
    fun γ V V' t m => (mS' _).2 (by
      convert (mS' _).1 m using 1
      exact ValuationSubring.ext _ _ fun z => (t _ _ (γ.commutes z)).symm)
  have hπ' := d4.2.1
  let h' : Ge M →* P' := π'.comp ψ.symm.toMonoidHom
  have e' : h'.comp ψ.toMonoidHom = π' := MonoidHom.ext fun δ => congrArg π' (ψ.symm_apply_apply δ)
  refine ⟨P', E', _, _, ‹_›, _, _, ‹_›, A, ⟨F, _, _, ‹_›, M, θ, h', i', ⟨_, cv', hπ'.1.comp c2, hπ'.2.1.comp ψ.symm.surjective, SetLike.ext fun s => ?_, ?_, ?_⟩, d1, fun s => ?_, fun s y => ?_⟩,
    C, i', ⟨d1, d2, d3, S', b', ε, π', d4⟩, by simpa [MonoidHom.range_eq_top] using is⟩
  · rw [proSigmaKernel_singleton_eq_maxProPUnramifiedKernel _ _ Fact.out, ← ψ.apply_symm_apply s, nu', ψ.apply_symm_apply]
    exact hπ'.2.2 _
  · obtain ⟨x, y, m⟩ := mc.2.2.2.2.1
    refine ⟨x, y, fun o => m ?_⟩
    rw [proSigmaKernel_singleton_eq_maxProPUnramifiedKernel _ _ Fact.out] at o ⊢
    exact Subgroup.mem_sInf.2 fun U u => Subgroup.mem_sInf.1 o U ⟨u.1, u.2.1, u.2.2.1, fun W a c => u.2.2.2 W a fun e => c (.inr e)⟩
  · rw [ii h', e']
    exact inertia_groups_eq_of_cus hπ' hε d4.2.2.1
  · exact (d4.2.2.2 _).symm.trans (congrArg i' ((rs _).trans (congrArg Subtype.val (ψ.apply_symm_apply s))))
  · exact (congrArg (fun σ : κ ≃ₐ[k] κ => θ (σ y)) (m1 s)).trans (hθ s y)
end ProPGrothendieck.AbsoluteGenusZero
