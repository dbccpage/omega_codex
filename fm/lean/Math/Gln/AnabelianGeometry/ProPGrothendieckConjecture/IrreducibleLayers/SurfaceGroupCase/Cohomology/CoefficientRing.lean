import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.DirectSummand
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Layers.GoodLayers

noncomputable section
namespace ProPGrothendieck.IR
open Matrix Module MvPowerSeries
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
open scoped MvPowerSeries.WithPiTopology
theorem dualNumber_sq_eq_zero_of_fst_eq_zero {K : Type} [CommRing K] {a : DualNumber K} (h : a.fst = 0) : a ^ 2 = 0 := by
  rw [sq]; ext <;> simp [h]
theorem span_range_eq_top_of_prod_geom_sum_sq_eq_zero {K R I : Type} [Field K] [CharZero K] [CommRing R] [Algebra K R] [Fintype I] {m : ℕ} (n : m ≠ 0) {u ξ : I → R} (e : ∀ i, u i - 1 = ξ i)
    (z : (∏ i, ∑ k ∈ Finset.range m, u i ^ k) ^ 2 = 0) : Ideal.span (Set.range ξ) = ⊤ := by
  have q : ∀ i, Ideal.Quotient.mk (Ideal.span (Set.range ξ)) (u i) = 1 := fun i => Ideal.Quotient.eq.2 (e i ▸ Ideal.subset_span ⟨i, rfl⟩)
  refine Ideal.eq_top_of_isUnit_mem _ (Ideal.Quotient.eq_zero_iff_mem.1 ?_) ((((IsUnit.mk0 _ (Nat.cast_ne_zero.2 n)).map (algebraMap K R)).pow (Fintype.card I)).pow 2)
  simpa only [map_pow, map_prod, map_sum, q, one_pow, Finset.sum_const, Finset.prod_const, Finset.card_range, nsmul_one, map_natCast, map_zero, Finset.card_univ] using congrArg (Ideal.Quotient.mk (Ideal.span (Set.range ξ))) z
theorem exists_continuous_algHom_action {K R E V : Type} [Field K] [CommRing R] [Algebra K R] [TopologicalSpace R] [ContinuousAdd R] [ContinuousConstSMul K R] [Monoid E] [TopologicalSpace E] {χ : V → R} (sp : Submodule.span K (Set.range χ) = ⊤)
    (r : E → V → V) (r1 : ∀ y, r 1 y = y) (r2 : ∀ u v y, r (u * v) y = r u (r v y)) (c : ∀ y, Continuous fun e => χ (r e y)) (τ : E → R →ₐ[K] R) (hτ : ∀ e y, τ e (χ y) = χ (r e y)) :
    ∃ σ : E →* (R →ₐ[K] R), (∀ a, Continuous (σ · a)) ∧ ∀ e y, σ e (χ y) = χ (r e y) := by
  have ex : ∀ u v : R →ₐ[K] R, (∀ y, u (χ y) = v (χ y)) → u = v := fun u v k => AlgHom.toLinearMap_injective (LinearMap.ext_on_range sp k)
  refine ⟨⟨⟨τ, ex _ _ fun y => by rw [hτ, r1]; rfl⟩, fun u v => ex _ _ fun y => by rw [AlgHom.mul_apply, hτ, hτ, hτ, r2]⟩, fun v => ?_, hτ⟩
  show Continuous (τ · v)
  induction sp.ge (Submodule.mem_top (x := v)) using Submodule.span_induction with
  | mem _ m =>
    obtain ⟨y, rfl⟩ := m
    simp only [hτ]
    exact c y
  | zero => simp only [map_zero]; exact continuous_const
  | add _ _ _ _ a b => simp only [map_add]; exact a.add b
  | smul c _ _ a => simp only [map_smul]; exact a.const_smul c
set_option maxHeartbeats 600000 in
theorem exists_coefficientRing_universal_dualNumber {p : ℕ} [Fact p.Prime] {X : SurfaceGroupOuterActions.Fr p} {O : Subgroup X.Q} (n : ℕ) (cr : MarkedSurfaceGroups.IsOpenCharacteristicSubgroup O) {h : ℕ} {x : Fin h ⊕ Fin h → O} {χu : O →* SurfacePowerSeriesRing p h} (hu : IsUniversalSurfaceCharacter x χu)
    (f1 : ∀ y, ∃ α, IsSurfaceFoxVector x χu y α ∧ ∑ i, α i * MvPowerSeries.X i = χu y - 1) (f3 : ∀ ψ : O →* DualNumber ℂ_[p], Continuous ψ → ∃ ev : SurfacePowerSeriesRing p h →+* _, Continuous ev ∧ ev.toMonoidHom.comp χu = ψ) :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra ℚ_[p] R) (_ : Module.Finite ℚ_[p] R) (_ : TopologicalSpace R) (_ : IsModuleTopology ℚ_[p] R) (_ : IsTopologicalRing R) (_ : T2Space R)
      (e1 : SurfacePowerSeriesRing p h →+* R) (χ : O →* R) (σ : X.E →* (R →ₐ[ℚ_[p]] R)), Continuous e1 ∧ e1.toMonoidHom.comp χu = χ ∧ (∀ a, Continuous (σ · a)) ∧ (∀ e (y z : O), z = X.κ e y → σ e (χ y) = χ z) ∧
      Submodule.span ℚ_[p] (Set.range χ) = ⊤ ∧ Ideal.span (Set.range (e1 ∘ MvPowerSeries.X)) = ⊤ ∧
      ∀ ψ : O →* DualNumber ℂ_[p], Continuous ψ → (∃ y, (ψ y).fst ≠ 1) → (∀ y, (ψ y).fst ^ p ^ n = 1) → ∃ f : R →ₐ[ℚ_[p]] DualNumber ℂ_[p], Continuous f ∧ ∀ y, f (χ y) = ψ y := by
  let S := {ψ : O →* DualNumber ℂ_[p] // Continuous ψ ∧ (∃ y, (ψ y).fst ≠ 1) ∧ ∀ y, (ψ y).fst ^ p ^ n = 1}
  choose ev ce he using fun ψ : S => f3 ψ.1 ψ.2.1
  replace he : ∀ ψ y, ev ψ (χu y) = ψ.1 y := fun ψ => DFunLike.congr_fun (he ψ)
  let e0 : SurfacePowerSeriesRing p h →+* (S → DualNumber ℂ_[p]) := RingHom.pi ev
  let R := Algebra.adjoin ℚ_[p] (Set.range fun i => e0 (χu (x i)))
  have pn : p ^ n ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have : Module.Finite ℚ_[p] R := Algebra.finite_adjoin_of_finite_of_isIntegral (Set.finite_range _) (by
    rintro _ ⟨i, rfl⟩
    refine ⟨_, (Polynomial.monic_X_pow_sub_C 1 pn).pow 2, funext fun ψ => ?_⟩
    simp only [Polynomial.eval₂_pow, Polynomial.eval₂_sub, Polynomial.eval₂_X, map_one, Polynomial.eval₂_one, Pi.pow_apply, Pi.zero_apply]
    exact dualNumber_sq_eq_zero_of_fst_eq_zero (by simp [e0, he, ψ.2.2.2]))
  have c0 : Continuous e0 := continuous_pi ce
  have : FiniteDimensional ℚ_[p] (Subalgebra.toSubmodule R) := this
  have cl : IsClosed (R.toSubring : Set (S → DualNumber ℂ_[p])) := (Subalgebra.toSubmodule R).closed_of_finiteDimensional
  have mm : ∀ a, e0 a ∈ R := eval_mem_closed_subring_of_X_mem e0 c0 R.toSubring cl fun i => by
    have := sub_mem (Algebra.subset_adjoin ⟨i, rfl⟩ : e0 (χu (x i)) ∈ R) R.one_mem
    rwa [hu.2.2.2, map_add, map_one, add_sub_cancel_left] at this
  let e1 : SurfacePowerSeriesRing p h →+* R := e0.codRestrict R mm
  have c1 : Continuous e1 := c0.subtype_mk _
  let χ : O →* R := e1.toMonoidHom.comp χu
  have cχ : Continuous χ := c1.comp hu.2.2.1
  have hχ : ∀ y ψ, (χ y).1 ψ = ψ.1 y := fun y ψ => he ψ y
  have hx : ∀ i, χ (x i) - 1 = e1 (MvPowerSeries.X i) := fun i => by simp [χ, hu.2.2.2]
  have sp : Submodule.span ℚ_[p] (Set.range χ) = ⊤ := by
    rw [← MonoidHom.coe_mrange, ← Submonoid.closure_eq (MonoidHom.mrange χ), ← Algebra.adjoin_eq_span, Algebra.toSubmodule_eq_top, eq_top_iff, ← Algebra.adjoin_adjoin_coe_preimage]
    exact Algebra.adjoin_mono fun a ⟨i, e⟩ => ⟨x i, Subtype.ext e⟩
  have un : Ideal.span (Set.range (e1 ∘ MvPowerSeries.X)) = ⊤ := by
    have z : (∏ i, ∑ k ∈ Finset.range (p ^ n), χ (x i) ^ k) ^ 2 = 0 := Subtype.ext (funext fun ψ => by
      obtain ⟨i, m⟩ : ∃ i, (ψ.1 (x i)).fst ≠ 1 := by
        by_contra! k
        obtain ⟨y, m⟩ := ψ.2.2.1
        obtain ⟨α, -, a⟩ := f1 y
        have k' : ∀ i, (ev ψ (MvPowerSeries.X i)).fst = 0 := fun i => by simpa [← he, hu.2.2.2] using k i
        have := congrArg (fun t => (ev ψ t).fst) a
        simp [TrivSqZeroExt.fst_sum, k', he] at this
        exact m (sub_eq_zero.1 this.symm)
      let g := (TrivSqZeroExt.fstHom ℚ_[p] ℂ_[p] ℂ_[p]).comp ((Pi.evalAlgHom ℚ_[p] _ ψ).comp R.val)
      refine (map_pow ((Pi.evalAlgHom ℚ_[p] _ ψ).comp R.val) _ 2).trans (dualNumber_sq_eq_zero_of_fst_eq_zero ?_)
      change g _ = 0
      rw [map_prod]
      refine Finset.prod_eq_zero (Finset.mem_univ i) ((mul_eq_zero_iff_right (sub_ne_zero.2 m)).1 ?_)
      simp only [map_sum, map_pow, show g (χ (x i)) = (ψ.1 (x i)).fst from congrArg TrivSqZeroExt.fst (hχ (x i) ψ), geom_sum_mul, ψ.2.2.2, sub_self])
    exact span_range_eq_top_of_prod_geom_sum_sq_eq_zero (K := ℚ_[p]) pn hx z
  let r : X.E → O →* O := fun e => ((X.κ e).toMonoidHom.comp O.subtype).codRestrict O fun y => cr.2 _ (continuous_frame_action e) _ y.2
  let a : X.E → S → S := fun e ψ => ⟨ψ.1.comp (r e), ψ.2.1.comp (((continuous_frame_action e).comp continuous_subtype_val).subtype_mk _),
    ψ.2.2.1.elim fun y m => ⟨r e⁻¹ y, by rwa [MonoidHom.comp_apply, show r e (r e⁻¹ y) = y from Subtype.ext (by simp [r])]⟩, fun _ => ψ.2.2.2 _⟩
  let t : X.E → (S → DualNumber ℂ_[p]) →ₐ[ℚ_[p]] (S → DualNumber ℂ_[p]) := fun e => AlgHom.pi fun ψ => Pi.evalAlgHom ℚ_[p] _ (a e ψ)
  have ht : ∀ e y, t e (χ y) = χ (r e y) := fun e y => funext fun ψ => (hχ y _).trans (hχ _ ψ).symm
  have le : ∀ e, R ≤ R.comap (t e) := fun e => Algebra.adjoin_le (Set.range_subset_iff.2 fun i => (Subalgebra.mem_comap _ _ _).2 (Set.mem_of_eq_of_mem (s := (R : Set _)) (ht e (x i)) (χ (r e (x i))).2))
  let τ : X.E → R →ₐ[ℚ_[p]] R := fun e => ((t e).comp R.val).codRestrict R fun v => le e v.2
  have h0 : ∀ e y, τ e (χ y) = χ (r e y) := fun e y => Subtype.ext (ht e y)
  have r1 : ∀ y, r 1 y = y := fun y => Subtype.ext (by simp [r])
  have r2 : ∀ u v y, r (u * v) y = r u (r v y) := fun u v y => Subtype.ext (by simp [r])
  have cr' : ∀ y : O, Continuous (r · y) := fun y => (X.con.2.2.comp (Continuous.prodMk_left y.1)).subtype_mk _
  obtain ⟨σ, s1, hτ⟩ := exists_continuous_algHom_action sp (r · ·) r1 r2 (fun y => cχ.comp (cr' y)) τ h0
  have : IsTopologicalRing R := inferInstanceAs (IsTopologicalRing R.toSubring)
  have : ContinuousSMul ℚ_[p] R := inferInstanceAs (ContinuousSMul ℚ_[p] (Subalgebra.toSubmodule R))
  exact ⟨R, inferInstance, inferInstance, inferInstance, inferInstance, isModuleTopologyOfFiniteDimensional, inferInstance, inferInstance, e1, χ, σ, c1, rfl, s1,
    fun e y z k => (hτ e y).trans (congrArg χ (Subtype.ext k.symm)), sp, un, fun ψ u v w => ⟨(Pi.evalAlgHom ℚ_[p] _ (⟨ψ, u, v, w⟩ : S)).comp R.val, (continuous_apply (⟨ψ, u, v, w⟩ : S)).comp continuous_subtype_val, fun y => hχ y ⟨ψ, u, v, w⟩⟩⟩
theorem firstJetsAtFiniteOrderCharacters_of (uv : UV) (fx : FX) (_ : SurfaceCohomologyMatrixStatement) : FirstJetsAtFiniteOrderCharacters := by
  intro p _ X O n cr
  obtain ⟨h, x, χu, hu⟩ := exists_Uv_of_UV_of_isOpen uv O cr.1
  obtain ⟨f1, f2, f3, -⟩ := layer_statement_at_inner_group fx cr hu
  have io : ∀ (A : Type) [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [T2Space A] (e : SurfacePowerSeriesRing p h →+* A) ψ b, Continuous e → e.toMonoidHom.comp χu = ψ → mu (e ∘ MvPowerSeries.X) b = 1 →
      ∃ (ι : TwistedFirstCohomology ψ →ₗ[A] _ → A) (ρ : (_ → A) →ₗ[A] TwistedFirstCohomology ψ), (∀ v, ρ (ι v) = v) ∧ (∀ w, ι (ρ w) = w + mu b w • e ∘ MvPowerSeries.X - mu (e ∘ MvPowerSeries.X) w • b) ∧
        ∀ z : ContinuousTwistedCocycles ψ, ι (Submodule.Quotient.mk z) = z.1 ∘ x + mu b (z.1 ∘ x) • e ∘ MvPowerSeries.X := by
    rintro A _ _ _ _ e _ b c rfl u
    refine cohomology_directSummand_generator_values (c.comp hu.2.2.1) u (fun i => by simp [hu.2.2.2]) (fun z m q => funext fun y => ?_) (f2 A e c)
    obtain ⟨α, a, -⟩ := f1 y
    rw [a A e c z m]
    exact Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ (congrFun q i)
  obtain ⟨R, _, _, _, _, _, _, _, e1, χ, σ, c1, he, s1, s2, sp, un, ef⟩ := exists_coefficientRing_universal_dualNumber n cr hu f1 f3
  obtain ⟨b, hb⟩ := exists_symplecticForm_eq_one un
  obtain ⟨ι, ρ, i1, i2, i3⟩ := io R e1 χ b c1 he hb
  obtain ⟨E⟩ := nonempty_linearEquiv_prod_of_retraction hb i1 i2
  have := IsArtinianRing.of_finite ℚ_[p] R
  obtain ⟨fr, fi⟩ := free_of_stablyFree_of_semilocal E
  refine ⟨R, _, _, ‹_›, _, ‹_›, χ, (AlgEquiv.algHomUnitsEquiv _ _).toMonoidHom.comp σ.toHomUnits, he ▸ c1.comp hu.2.2.1, s1, s2, sp, top_le_iff.1 (un.ge.trans (Ideal.span_mono ?_)), fr, fi, fun ψ u v w => ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact ⟨x i, by simp [← he, hu.2.2.2]⟩
  obtain ⟨f, cf, hf⟩ := ef ψ u v w
  obtain ⟨ι', ρ', j1, j2, j3⟩ := io _ (f.toRingHom.comp e1) ψ (f ∘ b) (cf.comp c1) (MonoidHom.ext fun y => by rw [← hf, ← he]; rfl) ((symplecticForm_map_ringHom f.toRingHom _ b).trans ((congrArg f hb).trans (map_one f)))
  have m1 : ∀ w, mu (f ∘ b) (f ∘ w) = f (mu b w) := symplecticForm_map_ringHom f.toRingHom b
  have m2 : ∀ w, mu (f.toRingHom.comp e1 ∘ MvPowerSeries.X) (f ∘ w) = f (mu (e1 ∘ MvPowerSeries.X) w) := symplecticForm_map_ringHom f.toRingHom _
  have key : ∀ (z : ContinuousTwistedCocycles χ) (z' : ContinuousTwistedCocycles ψ), z'.1 = f ∘ z.1 → ι' (Submodule.Quotient.mk z') = f ∘ ι (Submodule.Quotient.mk z) := fun z z' k => by
    rw [j3, i3, k, Function.comp_assoc, m1]; funext i; simp
  obtain ⟨k1, k2⟩ := trace_det_map_of_direct_summand f.toRingHom i1 j1 fun w => (j2 (f ∘ w)).trans (by rw [m1, m2, i2]; funext i; simp)
  refine ⟨f, hf, k1, fun k A B oa ob _ _ => k2 A B fun v => ?_⟩
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  obtain ⟨y, y1, y2⟩ := oa z
  obtain ⟨y', y3, y4⟩ := ob ⟨_, ringHom_comp_mem_Zc f.toRingHom cf hf _ z.2⟩
  exact ⟨_, key _ _ rfl, by rw [y2, y4]; exact key _ _ (by rw [y3, y1]; rfl)⟩
end ProPGrothendieck.IR
