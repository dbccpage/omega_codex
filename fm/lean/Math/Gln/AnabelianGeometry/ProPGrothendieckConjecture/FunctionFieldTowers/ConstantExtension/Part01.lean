import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.ConstantExtension.Defs

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField
variable (p : ℕ) [Fact p.Prime] (k k' Q : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field k'] [CharZero k'] [IsAlgClosed k']
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
  {g : ℕ} (a b : Fin g → (⊤ : Subgroup Q))

omit [CharZero k] [IsAlgClosed k] [T2Space Q] [TotallyDisconnectedSpace Q] in
theorem finite_orbit_of_linear_action (K : Type) [Field K] [Algebra k K] (af : Q →* RingAut K) (h : ProfiniteSurfaceGroupLocal.Lin k af) (z : K) :
    (Set.range fun d => af d z).Finite := by
  refine IsLocallyConstant.range_finite ((IsLocallyConstant.iff_eventually_eq _).2 fun d => ?_)
  have hc : Continuous fun e : Q => d⁻¹ * e := by fun_prop
  filter_upwards [((h.2 z).preimage hc).mem_nhds (show af (d⁻¹ * d) z = z by simp)] with e he
  have he' : af (d⁻¹ * e) z = z := he
  calc af e z = af (d * (d⁻¹ * e)) z := by simp
    _ = af d z := by rw [map_mul, RingAut.mul_apply, he']

omit [CharZero k] [IsAlgClosed k] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] in
theorem mem_fixedField_iff_of_linear_action (K : Type) [Field K] [Algebra k K] (af : Q →* RingAut K) (h : ProfiniteSurfaceGroupLocal.Lin k af) (V : Subgroup Q) (z : K) :
    z ∈ fx k af V ↔ ∀ d ∈ V, af d z = z := by
  refine ⟨fun hz d hd => ?_, fun hz => subset_adjoin _ _ hz⟩
  induction hz using adjoin_induction with
  | mem x hx => exact hx d hd
  | algebraMap c => exact h.1 d c
  | add x y _ _ hx hy => rw [map_add, hx, hy]
  | inv x _ hx => rw [map_inv₀, hx]
  | mul x y _ _ hx hy => rw [map_mul, hx, hy]

omit [CharZero k] [IsAlgClosed k] [T2Space Q] [TotallyDisconnectedSpace Q] in
theorem isIntegral_fixedField_of_linear_action (K : Type) [Field K] [Algebra k K] (af : Q →* RingAut K) (h : ProfiniteSurfaceGroupLocal.Lin k af) (z : K) :
    IsIntegral (fx k af ⊤) z := by
  classical
  set s := (finite_orbit_of_linear_action k Q K af h z).toFinset with hs
  let f : Polynomial K := ∏ w ∈ s, (Polynomial.X - Polynomial.C w)
  have hm : f.Monic := Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _
  have hf : ∀ d, f.map (af d : K →+* K) = f := fun d => by
    simp only [f, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    refine Finset.prod_bij (fun w _ => af d w) ?_ ?_ ?_ ?_
    · intro w hw
      obtain ⟨e, rfl⟩ := by simpa [hs] using hw
      simp only [hs, Set.Finite.mem_toFinset]
      exact ⟨d * e, by simp⟩
    · intro u _ w _ huw
      exact (af d).injective huw
    · intro w hw
      obtain ⟨e, rfl⟩ := by simpa [hs] using hw
      refine ⟨af (d⁻¹ * e) z, ?_, ?_⟩
      · simp only [hs, Set.Finite.mem_toFinset]
        exact ⟨_, rfl⟩
      · rw [← RingAut.mul_apply, ← map_mul]; simp
    · intro w _; rfl
  have hl : f ∈ Polynomial.lifts (algebraMap (fx k af ⊤) K) := (Polynomial.lifts_iff_coeff_lifts _).2 fun n =>
    ⟨⟨f.coeff n, (mem_fixedField_iff_of_linear_action k Q K af h _ _).2 fun d _ => by
      have := congrArg (·.coeff n) (hf d); simpa using this⟩, rfl⟩
  obtain ⟨q, hq, -, hq'⟩ := Polynomial.lifts_and_degree_eq_and_monic hl hm
  refine ⟨q, hq', ?_⟩
  rw [Polynomial.eval₂_eq_eval_map, hq, Polynomial.eval_prod]
  refine Finset.prod_eq_zero (i := z) ?_ (by simp)
  simp only [hs, Set.Finite.mem_toFinset]
  exact ⟨1, by simp⟩

omit [T2Space Q] [TotallyDisconnectedSpace Q] in
theorem finiteOrbitsTranscendenceOne_holds : FiniteOrbitsTranscendenceOne k Q := by
  intro K _ _ af h
  refine ⟨finite_orbit_of_linear_action k Q K af h, mem_fixedField_iff_of_linear_action k Q K af h, ?_⟩
  rintro n ⟨i1, i2, i3, -⟩
  let M := fx k af ⊤
  let : Algebra (RatFunc k) K := ((algebraMap M K).comp (algebraMap (RatFunc k) M)).toAlgebra
  have : IsScalarTower (RatFunc k) M K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower k (RatFunc k) K := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply (RatFunc k) M K, ← IsScalarTower.algebraMap_apply k (RatFunc k) M]; rfl
  have : Algebra.IsIntegral M K := ⟨isIntegral_fixedField_of_linear_action k Q K af h⟩
  have : Algebra.IsIntegral (RatFunc k) K := Algebra.IsIntegral.trans M
  let φ := IsScalarTower.toAlgHom k (RatFunc k) K
  refine ⟨φ RatFunc.X, (algebraMap (RatFunc k) M RatFunc.X).2,
    (transcendental_algebraMap_iff (algebraMap (RatFunc k) K).injective).2 RatFunc.transcendental_X, ⟨fun z => ?_⟩⟩
  have hr : ∀ r, φ r ∈ k⟮φ RatFunc.X⟯ := fun r => by
    have : r ∈ (⊤ : IntermediateField k (RatFunc k)) := trivial
    rw [← RatFunc.adjoin_X] at this
    have h2 : φ r ∈ (k⟮(RatFunc.X : RatFunc k)⟯).map φ := ⟨r, this, rfl⟩
    rwa [adjoin_map, Set.image_singleton] at h2
  let : Algebra (RatFunc k) k⟮φ RatFunc.X⟯ := ((φ : RatFunc k →+* K).codRestrict k⟮φ RatFunc.X⟯.toSubfield hr).toAlgebra
  have : IsScalarTower (RatFunc k) k⟮φ RatFunc.X⟯ K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact (IsIntegral.tower_top (R := RatFunc k) (Algebra.IsIntegral.isIntegral z)).isAlgebraic
end ProPGrothendieck
