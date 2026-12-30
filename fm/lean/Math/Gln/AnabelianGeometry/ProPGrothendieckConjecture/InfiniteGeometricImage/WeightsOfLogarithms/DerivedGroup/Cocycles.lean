import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.DerivedGroup.CocyclesOverFlat
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.DerivedGroup.SquareZeroAction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.Cocycles.Part01

noncomputable section
namespace ProPGrothendieck.SO.F
open Matrix MvPowerSeries ProPGrothendieck.IR ProPGrothendieck.VirtuallySolubleAction MvPowerSeries.WithPiTopology Multiplicative
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.SO.U (proP_surfaceGroup₂ u_as)
theorem t0_of (jz : DerivedLengthBounded) : T0 := by
  intro p _ Y D U B oU st ⟨_, E, _, _, _, _, κ, cκ, eκ⟩ so hD ψ cψ kψ k₀ hk k' hk'
  classical
  by_cases o : ψ = 1
  · intro c m
    obtain ⟨-, -, N, n, g, -⟩ := hD k₀ (Subgroup.commutator_le.2 (fun a s b t => mul_mem (mul_mem (mul_mem s t) (inv_mem s)) (inv_mem t)) hk)
    obtain ⟨l, l1, l2⟩ := IR.exists_extension_of_continuous_additive₂ oU (mem_Zc_iff_continuous_cocycle.1 m).1 (by simpa [o] using (mem_Zc_iff_continuous_cocycle.1 m).2)
    refine ⟨n, ?_⟩
    rw [show c = l ∘ Subtype.val from funext fun y => (l2 y).symm, ← Function.Semiconj.iterate_right (f := fun d : Y.Q → ℂ_[p] => d ∘ (Subtype.val : U → Y.Q)) (ga := fun d => d ∘ k₀ - d)
      (fun d => funext fun y => by simp [hk']) n l, tr_lin, show _ = _ from g l l1]
    rfl
  obtain ⟨h, x, χ, u⟩ := u_as universalStatement_holds Y U oU
  have ub := ub_of_uv proP_surfaceGroup₂ u
  have := ub.1
  obtain ⟨n, π, cπ, sπ, kπ⟩ := t0_pi st u
  obtain ⟨Φ, rfl⟩ : ∃ Φ : Pt p _, ψ = Φ.comp π := ⟨(QuotientGroup.lift _ ψ (kπ.ge.trans kψ)).comp (QuotientGroup.quotientKerEquivOfSurjective π sπ).symm.toMonoidHom,
    MonoidHom.ext fun y => congrArg (QuotientGroup.lift _ ψ (kπ.ge.trans kψ)) ((QuotientGroup.quotientKerEquivOfSurjective π sπ).symm_apply_apply y).symm⟩
  have cΦ : Continuous Φ := (cπ.isClosedMap.isQuotientMap cπ sπ).continuous_iff.2 cψ
  rcases n with _ | n
  · exact (o (MonoidHom.ext fun y => (congrArg Φ (Subsingleton.elim _ _)).trans (map_one Φ))).elim
  obtain ⟨f, uz⟩ := SO.U.monicFamily_exists_ub (p := p)
  obtain ⟨ϑ, uv⟩ := exists_isUniversalCharacterBasis_pi uz (Fin (n + 1))
  have cϑ := uv.2.2.2.1
  have c0 : ∀ y, constantCoeff (ϑ y) = 1 := mem_closed_subgroup_of_generators_mem₄ uv ((constantCoeff.toMonoidHom.comp ϑ).eqLocus 1) (isClosed_eq ((continuous_constantCoeff _).comp cϑ) continuous_const)
    fun i => show constantCoeff (ϑ _) = 1 by rw [uv.2.2.2.2.1 i]; simp
  obtain ⟨σ, cσ, eσ⟩ : ∃ v : SurfacePowerSeriesRing p h →+* MvPowerSeries (Unit × Fin (n + 1)) ℤ_[p], Continuous v ∧ ∀ y, v (χ y) = ϑ (π y) := (exists_continuous_eval_mvPowerSeries (fun i => ϑ (π (x i)) - 1) fun i => by simp [c0]).imp fun v w =>
    ⟨w.1, mem_closed_subgroup_of_generators_mem₄ ub ((v.toMonoidHom.comp χ).eqLocus (ϑ.comp π)) (isClosed_eq (w.1.comp u.2.2.1) (cϑ.comp cπ)) fun i => show v (χ _) = ϑ _ by simp [u.2.2.2, w.2]⟩
  obtain ⟨l, b⟩ := C.exists_dual_basis_of_isProPSurfaceGroup Y oU u.2.1
  let N := (D.comap κ).topologicalClosure
  have : CompactSpace N := isCompact_iff_compactSpace.1 (Subgroup.isClosed_topologicalClosure _).isCompact
  have cl : ∀ S : Set E, IsClosed S → (∀ e, κ e ∈ D → e ∈ S) → ∀ e : N, e.1 ∈ S := fun S c w e => closure_minimal (fun _ => w _) c e.2
  have ce : ∀ y, Continuous (κ · y) := fun y => cκ.comp (.prodMk_left y)
  have kU : ∀ y ∈ U, ∀ e : N, κ e y ∈ U := fun y m => cl _ ((U.isClosed_of_isOpen oU).preimage (ce y)) fun e w => ((hD _ w).2.1.2 y).1.2 m
  have cB : IsClosed (B : Set Y.Q) := by
    rw [show (B : Set Y.Q) = (U : Set Y.Q) ∩ ⋂ l : Y.Q → ℂ_[p], ⋂ _ : IsZeroExtendedHom U l, ⋂ _ : ∀ b ∈ B, l b = 0, {y | l y = 0} from Set.ext fun y => (st y).trans (by simp)]
    exact (U.isClosed_of_isOpen oU).inter (isClosed_iInter fun l => isClosed_iInter fun w => isClosed_iInter fun _ => isClosed_eq w.1 continuous_const)
  have kB : ∀ y ∈ U, ∀ e : N, κ e y * y⁻¹ ∈ B := fun y m => cl _ (cB.preimage ((ce y).mul continuous_const)) fun e w => ((hD _ w).2.1.2 y).2 m
  have kN : ∀ e : N, (C.mx l (Subtype.val ∘ x) (κ e) - 1) ^ (Fintype.card (Fin h ⊕ Fin h) + 1) = 0 := cl _ (isClosed_eq (f := fun e => (C.mx l (Subtype.val ∘ x) (κ e) - 1) ^ _)
    (((continuous_matrix fun i j => (b.1 i).1.1.comp (ce _)).sub continuous_const).pow _) continuous_const) fun e w => t0_nil b (hD _ w).1.1 ⟨oU, fun y => ((hD _ w).2.1.2 y).1⟩ (hD _ w).2.2.choose_spec
  obtain ⟨g, cg, eg⟩ : ∃ g : N →* Monoid.End U, (Continuous fun z : N × U => g z.1 z.2) ∧ ∀ e y, (g e y : Y.Q) = κ e y :=
    ⟨⟨⟨fun e => ((κ e).toMonoidHom.comp U.subtype).codRestrict U fun y => kU y y.2 e, MonoidHom.ext fun y => Subtype.ext (show κ 1 y = y by simp)⟩,
      fun e f => MonoidHom.ext fun y => Subtype.ext (show κ (e.1 * f.1) y = κ e (κ f y) by simp)⟩, (cκ.comp (continuous_subtype_val.prodMap continuous_subtype_val)).subtype_mk _, fun _ _ => rfl⟩
  have gχ : ∀ n y, σ (χ (g n y)) = σ (χ y) := fun n y => by
    rw [eσ, eσ, show π (g n y) = π y by simpa [mul_inv_eq_one] using kπ.le (show g n y * y⁻¹ ∈ B.subgroupOf U from show (g n y).1 * y.1⁻¹ ∈ B from eg n y ▸ kB y y.2 n)]
  obtain ⟨e₀, hn, rfl⟩ : k₀ ∈ (commutator N).map (κ.comp N.subtype) := by
    have le : D ≤ (⊤ : Subgroup N).map (κ.comp N.subtype) := fun k m => by
      obtain ⟨e, rfl⟩ := eκ.le (Subgroup.mem_sup_left m)
      exact ⟨⟨e, Subgroup.le_topologicalClosure _ m⟩, trivial, rfl⟩
    rw [commutator_def, Subgroup.map_commutator]
    exact Subgroup.commutator_mono le le hk
  obtain rfl : k' = g e₀ := funext fun y => Subtype.ext ((hk' y).trans (eg e₀ y).symm)
  choose α f1 f2 using exists_foxVector Y.odd proP_surfaceGroup₂ u
  have c1 := r1_c1 (exists_foxVector Y.odd proP_surfaceGroup₂ u)
  have cc : constantCoeff.comp σ = constantCoeff := ringHom_ext_of_character ub ((continuous_constantCoeff _).comp cσ) (continuous_constantCoeff _) fun y => ((congrArg constantCoeff (eσ y)).trans (c0 _)).trans (c1 y).symm
  have al : ∀ y j, constantCoeff (σ (α y j)) = l j y := fun y j => by
    have := f1 y _ constantCoeff (continuous_constantCoeff _) (l j ∘ Subtype.val) (mem_Zc_iff_continuous_cocycle.2 ⟨(b.1 j).1.1.comp continuous_subtype_val, fun s t => by simpa [c1] using (b.1 j).1.2.2 _ s.2 _ t.2⟩)
    simp only [Function.comp_apply, show ∀ i, l j (x i) = _ from (b.1 j).2.2] at this
    exact (DFunLike.congr_fun cc _).trans (by simpa [-Fintype.sum_sum_type] using this.symm)
  have : IsDomain (MvPowerSeries (Unit × Fin (n + 1)) ℚ_[p]) := NoZeroDivisors.to_isDomain _
  obtain ⟨r, ρ, d, a, d0, ha, ca, nl⟩ := t0_rep (FractionRing (MvPowerSeries (Unit × Fin (n + 1)) ℚ_[p])) x (ContinuousTwistedCocycles (σ.toMonoidHom.comp χ)) (fun c m => (mem_Zc_iff_continuous_cocycle.1 m).1) g cg
    (fun n c => IR.comp_mem_continuousTwistedCocycles₂ (cg.comp (.prodMk_right n)) (map_mul (g n)) (gχ n)) (fun y i => σ (α y i)) (fun c m y => f1 y _ σ cσ c m) (Nat.succ_ne_zero _) ((), 0) fun e => by
      have := congrArg transpose (kN e)
      rw [transpose_pow, transpose_sub, transpose_one] at this
      simp only [al, eg]
      exact this
  obtain ⟨j, jz⟩ := jz (Fintype.card (Fin h ⊕ Fin h))
  replace jz := u_as jz Y N (κ.comp N.subtype) (cκ.comp (continuous_subtype_val.prodMap continuous_id)) fun e => small_of_mem_sup_inner (fun k m => (hD k m).1) (eκ.ge ⟨e, rfl⟩)
  obtain ⟨t, ht⟩ := tr_alg _ auxMarkingOrReciprocity_holds Y.odd d0 ha ca (τ := (1 : N →* Matrix (Fin 0) (Fin 0) ℤ_[p])) continuous_const j (by
    rintro _ ⟨w, m, rfl⟩
    refine ⟨_, (nl _ 2).2 fun c z => funext fun y => MvPowerSeries.ext fun i => norm_eq_zero.1 ((SenTheoryCharts.norm_zC₂ _).symm.trans (norm_eq_zero.2 ?_))⟩
    refine .trans (by simp) (seriesVanishingAtTorsionPoints_holds p _ Unit (fun _ => (fun d => d ∘ g w - d)^[2] c y) 1 (fun e ce ⟨q, hq⟩ => ?_) i)
    have z' : e ∘ c ∈ ContinuousTwistedCocycles ((e.comp σ).toMonoidHom.comp χ) := mem_Zc_iff_continuous_cocycle.2 ⟨ce.comp (mem_Zc_iff_continuous_cocycle.1 z).1, fun s t => by simp [(mem_Zc_iff_continuous_cocycle.1 z).2]⟩
    have pw : ∀ v, e (ϑ v) ^ p ^ q = 1 := mem_closed_subgroup_of_generators_mem₄ uv (((powMonoidHom (p ^ q)).comp (e.toMonoidHom.comp ϑ)).eqLocus 1) (isClosed_eq ((ce.comp cϑ).pow _) continuous_const)
      fun i => show e (ϑ _) ^ p ^ q = 1 by rw [uv.2.2.2.2.1 i, map_add, map_one, hq]
    have := t0_tor (G := D ⊔ In Y) (by rintro _ ⟨e, rfl⟩; exact eκ.ge ⟨e, rfl⟩) so jz oU (t0_op ((ce.comp cσ).comp u.2.2.1) (pow_pos (Fact.out : p.Prime).pos q) fun y => (congrArg (e · ^ p ^ q) (eσ y)).trans (pw _)) x
      (fun b n o => funext fun y => by rw [f1 y _ _ (ce.comp cσ) b n]; simp [show ∀ i, b (x i) = 0 from congrFun o]) (by
        rintro _ ⟨v, rfl⟩
        exact ⟨cκ.comp (.prodMk_right v.1), g v, fun y => ⟨eg v y, congrArg e (gχ v y)⟩⟩)
      ⟨_, map_derivedSeries_le_derivedSeries ((κ.comp N.subtype).rangeRestrict.comp (Subgroup.subtype _)) j ⟨w, m, rfl⟩, rfl⟩ (eg w) z'
    rw [← comp_iterate_comp_sub] at this
    simpa using congrFun this y) e₀ hn
  obtain ⟨F, hF⟩ := exists_evaluation_universalCharacter uv
  obtain ⟨ce, e1⟩ := hF Φ cΦ
  have e2 : ((F Φ).comp σ).toMonoidHom.comp χ = Φ.comp π := MonoidHom.ext fun y => (congrArg (F Φ) (eσ y)).trans (e1 _)
  rw [← e2, (cocycles_eq_g3Z_and_finrank Y.odd proP_surfaceGroup₂ u (ce.comp cσ) (e2 ▸ o)).1]
  refine fun c m => ⟨t, (tr_lin _ _ _).trans ((Submodule.span_le (p := LinearMap.ker _)).2 ?_ m)⟩
  rintro _ ⟨c, m, rfl⟩
  refine (tr_lin _ _ _).symm.trans ((comp_iterate_comp_sub (F Φ) _ t (σ ∘ c)).symm.trans ?_)
  rw [(nl e₀ t).1 ht _ (mem_Zc_iff_continuous_cocycle.2 ⟨cσ.comp (mem_Zc_iff_continuous_cocycle.1 m).1, fun s t => by simp [(mem_Zc_iff_continuous_cocycle.1 m).2]⟩)]
  exact funext fun _ => map_zero (F Φ)
end ProPGrothendieck.SO.F
