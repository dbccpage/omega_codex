import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.Nodes
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusZero.DiscPoints
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusZero.RationalPointBaseChange

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K.E
open ProPGrothendieck.MarkedLine PowerSeries LaurentSeries PadicInt
theorem exists_stabilizer_cocycle_ne_coboundary (p : ℕ) [Fact p.Prime] (p2 : p ≠ 2) : MarkedLine.ForallCurvesOverPadicFields p fun _ Ω _ _ _ F D _ => ∀ W, ProPGrothendieck.LiesOverRationalPointOutside F D W → ∀ (I : Type) [Countable I] (c : I → (Ω ≃ₐ[F] Ω) → ℤ_[p]),
    (∀ i, MarkedLine.IsCyclotomicCocycle p (c i) ∧ MarkedLine.IsUnramifiedOutside₃ p D (c i) ∧ ∃ s ∈ ProPGrothendieck.Ge F, c i s ≠ 0) → ∃ V, SurfaceActionLimitTower.LiesOverPointOutsideDivisor D V ∧ ∀ i a, ∃ s : Ω ≃ₐ[F] Ω, (∀ y, s y ∈ V ↔ y ∈ V) ∧ c i s ≠ (ProPGrothendieck.ck p s - 1) * a := by
  intro K Ω _ _ _ _ _ _ F D O cv hO W w I _ c h
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have := cv.2.2.2.1
  have : Algebra.EssFiniteType K F := IntermediateField.essFiniteType_iff.2 cv.1
  obtain ⟨fin, -, ok⟩ := powerDivisibleElementsFinite_holds p K
  obtain ⟨_, _, hev, zf⟩ := ok O hO
  obtain ⟨ε, ch, cd⟩ := exists_chart_at_rational_point (O := O) cv.2.1 cv.2.2.2.2 ((place_comap_and_hasValueAtPlace_comap_iff F W).1 w.1) w.2.1 fun f m => (w.2.2 f f.2 m).imp fun c => ((place_comap_and_hasValueAtPlace_comap_iff F W).2 f c).2
  replace cd : DiscMissesPlaces O ε D := fun U u => cd _ ((place_comap_and_hasValueAtPlace_comap_iff F U).1 u)
  choose V v val using exists_place_of_disc_point ch cd
  obtain ⟨⟨ζ, ep⟩, ru⟩ := rootsOfUnity_holds p Ω
  obtain ⟨-, r1, -, -, r2⟩ := ru ζ ep
  have vl : ∀ ev (f : F) (e : K) a, e ≠ 0 → ε f = algebraMap K _ e * io O a → HasValueAtPlace₄ (V ev) f (e * ev a) := fun m f e a e0 o => by
    have := (hasValueAtPlace_algebraMap_const e).mul (v m).1 (val m (f / algebraMap K F e) a (by rw [map_div₀, o, ε.commutes, mul_div_cancel_left₀ _ (by simpa using e0)]))
    rwa [show algebraMap K Ω e * (f / algebraMap K F e :) = f from mul_div_cancel₀ _ (by simpa using e0)] at this
  have u0 : ∀ (ev : O⟦X⟧ →ₐ[O] O) (a : O⟦X⟧), constantCoeff a = 1 → (ev a : K) ≠ 0 := fun m a o => by simpa using ((isUnit_iff_constantCoeff.2 (o ▸ isUnit_one)).map m).ne_zero
  have bad : ∀ i, {ev | ∃ a, ∀ s : Ω ≃ₐ[F] Ω, (∀ y, s y ∈ V ev ↔ y ∈ V ev) → c i s = (ProPGrothendieck.ck p s - 1) * a}.Finite := fun i => by
    obtain ⟨cc, ur, s, m, n⟩ := h i
    obtain ⟨r, u, un, km⟩ := markedLineKummerOrder_of rootsOfUnity_holds powerDivisibleElementsFinite_holds rationalPointDecomposition_holds p K Ω F D O cv hO ε ζ (c i) ch cd ep cc ur
    have u1 : u ≠ 1 := fun o => n ((hy_holds₂ p p2 K Ω F D O cv hO ε ζ _ r u ch ep ur un fun s _ => km s).2 o s m)
    choose f e w f1 e0 w1 f2 using un.2
    refine Set.Finite.subset (s := {ev | ∀ k, ∃ d, d ^ p ^ k = e k * ev u}) ?_ fun ev ⟨a, o⟩ k => ?_
    · refine by_contra fun x => (Set.Infinite.nonempty x).elim fun e₀ z => x ?_
      refine (((fin.image (· * (e₀ u).1)).preimage (f := O.subtype) O.subtype_injective.injOn).biUnion fun γ _ => zf (u - C γ) fun o => u1 ?_).subset fun ev o =>
        Set.mem_biUnion (x := ev u) ⟨ev u / e₀ u, fun k => ?_, div_mul_cancel₀ _ (u0 _ _ un.1)⟩ (by simp [show ev (C (ev u)) = ev u from ev.commutes _])
      · have := un.1
        rw [sub_eq_zero.1 o] at this ⊢
        simp_all
      obtain ⟨d, d1⟩ := z k
      obtain ⟨q, q1⟩ := o k
      exact ⟨q / d, by rw [div_pow, d1, q1, mul_div_mul_left _ _ (e0 k)]⟩
    obtain ⟨d, o⟩ := exists_pow_eq_of_hasValueAtPlace_pow_of_fixed rationalPointDecomposition_holds cv (v ev) (w := r k / ζ k ^ (toZModPow k a).val) (e := e k * ev (u * w k ^ p ^ k)) (NeZero.ne (p ^ k))
      (by rw [div_pow, f1, ← pow_mul, mul_comm, pow_mul, (ep k).1.pow_eq_one, one_pow, div_one]; exact vl _ _ _ _ (e0 k) (f2 k)) fun s σ q => by
        rw [map_div₀, km, map_pow, r2, ← (r1 ..).2, o s q.1, show ProPGrothendieck.ck p s * a = (ProPGrothendieck.ck p s - 1) * a + a by ring, (r1 ..).1,
          mul_div_mul_left _ _ (pow_ne_zero _ ((ep k).1.ne_zero (NeZero.ne _)))]
    have := u0 ev _ (w1 k)
    exact ⟨d / ev (w k), by rw [div_pow, o]; simp; field_simp⟩
  obtain ⟨π, i⟩ := IsDiscreteValuationRing.exists_irreducible O
  choose ev e using fun n : O => (hev (n * π) (_root_.mt isUnit_of_mul_isUnit_right i.1)).exists
  have : Uncountable ℚ_[p] := Cardinal.aleph0_lt_mk_iff.1 (Cardinal.aleph0_lt_continuum.trans_le (continuum_le_cardinal_of_nontriviallyNormedField _))
  have := (algebraMap ℚ_[p] K).injective.uncountable
  have : Uncountable O := ⟨fun _ => not_countable (Function.Surjective.countable (f := fun x : O × O => (x.1 / x.2 : K)) fun x =>
    let ⟨a, b, _, q⟩ := IsFractionRing.div_surjective (A := O) x; ⟨(a, b), q⟩)⟩
  have := Function.Injective.uncountable (f := ev) fun a b q => mul_right_cancel₀ i.ne_zero (by rw [← e, ← e, q])
  obtain ⟨x, o⟩ := not_forall.1 fun q => Set.not_countable_univ ((Set.countable_iUnion fun i => (bad i).countable).mono fun x _ => q x)
  exact ⟨V x, ⟨(v x).1, (v x).2.1⟩, fun i a => by_contra fun n => o (Set.mem_iUnion.2 ⟨i, a, fun s q => by_contra fun z => n ⟨s, q, z⟩⟩)⟩
theorem nonSplitPoint_holds : NonSplitPoint := by
  intro p _ p2 K Ω _ _ _ _ _ _ F D _ cv _ U I _ c h
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have := cv.2.2.2.1
  obtain ⟨B, _, _, _, _, _, L, D₀, cl, hD, le, hs⟩ := TowerLevels₃.exists_curve_fixedField_of_isOpen cv U.toSubgroup U.isOpen
  have := cl.2.2.2.1
  have : CharZero B := charZero_of_injective_algebraMap (algebraMap K B).injective
  let θ : (Ω ≃ₐ[L] Ω) →* (Ω ≃ₐ[F] Ω) := .mk' (fun s => .ofRingEquiv (f := s.toRingEquiv) fun x => s.commutes ⟨x, le _ x.2⟩) fun _ _ => rfl
  have cθ : Continuous θ := continuous_of_continuousAt_one _ fun U hU => by
    rw [map_one, mem_nhds_one_galois_iff_exists_finset] at hU
    exact hU.elim fun S hS => (mem_nhds_one_galois_iff_exists_finset _).2 ⟨S, fun s h => hS _ h⟩
  obtain ⟨A, _, _, _, _, _, M, D₁, ι, cm, of, ct, e, ge, W, w⟩ := exists_rational_point_after_finite_extension cl
  replace of : ∀ U, ProPGrothendieck.IsPlaceTrivialOnConstants A U ∧ U.comap (algebraMap M Ω) ∉ D₁ → SurfaceActionLimitTower.LiesOverPointOutsideDivisor D U := fun U u => ((of U).1 u).imp (.imp_right fun z x i => z x (i.tower_top B)) (hD U).not.1
  let τ : (Ω ≃ₐ[M] Ω) →* U := (θ.comp ι).codRestrict U fun s => (hs _).2 fun x m => (ι s).commutes ⟨x, m⟩
  let _ : Algebra ℚ_[p] B := ((algebraMap K B).comp (algebraMap ℚ_[p] K)).toAlgebra
  have : IsScalarTower ℚ_[p] K B := .of_algebraMap_eq fun _ => rfl
  have : FiniteDimensional ℚ_[p] B := Module.Finite.trans K B
  let _ : Algebra ℚ_[p] A := ((algebraMap B A).comp (algebraMap ℚ_[p] B)).toAlgebra
  have : IsScalarTower ℚ_[p] B A := .of_algebraMap_eq fun _ => rfl
  have : FiniteDimensional ℚ_[p] A := Module.Finite.trans B A
  let _ := spectralNorm.normedField ℚ_[p] A
  let _ := spectralNorm.normedAlgebra ℚ_[p] A
  obtain ⟨O, hO⟩ := (powerDivisibleElementsFinite_holds p A).2.1
  have k : ∀ s, ProPGrothendieck.ck p (τ s).1 = ProPGrothendieck.ck p s := fun s => by rw [ProPGrothendieck.ck, ProPGrothendieck.ck, ← e]; rfl
  have y : ∀ s x, (τ s).1 x = s x := fun s => DFunLike.congr_fun (e s)
  choose cc fd co ur s₀ m n using h
  choose l hl using fun i => Module.Projective.exists_dual_ne_zero ℚ_[p] (n i)
  have cf : ∀ i, Continuous fun s => l i (c i s) := fun i => ((l i).domRestrict (Submodule.span ℚ_[p] (Set.range (c i)))).continuous_of_finiteDimensional.comp
    ((cc i).subtype_mk fun s => Submodule.subset_span (Set.mem_range_self s))
  obtain ⟨V, v, o⟩ := exists_stabilizer_cocycle_ne_coboundary p p2 A Ω M D₁ O cm hO W w {x : I × ℕ // ∀ s, ‖(p : ℚ_[p]) ^ x.2 * l x.1 (c x.1 s)‖ ≤ 1} (fun x s => ⟨_, x.2 (τ s)⟩) fun ⟨⟨i, N⟩, b⟩ => by
    obtain ⟨t, m', q⟩ := ge (.ofRingEquiv (f := (s₀ i).1.toRingEquiv) fun x => (hs _).1 (s₀ i).2 x x.2) ((hs_mem _).2 fun c j => (hs_mem _).1 (m i) c (j.restrictScalars K))
    refine ⟨⟨(continuous_const.mul ((cf i).comp ((cθ.comp ct).subtype_mk _))).subtype_mk _, fun s t => Subtype.ext ?_⟩,
      fun V u d s q => Subtype.ext (by simp [ur i V (of V ⟨u, d⟩) (τ s) (by simpa only [y] using q)]), t, m', fun z => hl i ?_⟩
    · show (_ * _ : ℚ_[p]) = _ * _ + _ * (_ * _)
      simp [co, k]; ring
    · simpa [show τ t = s₀ i from Subtype.ext (congrArg θ q), NeZero.ne] using congrArg Subtype.val z
  refine ⟨V, of V v, fun i a => ?_⟩
  have := hs_gal F
  have : CompactSpace U := isCompact_iff_compactSpace.1 U.isClosed.isCompact
  obtain ⟨C, C0, hC⟩ := ((isCompact_range (cf i)).insert (l i a)).isBounded.exists_pos_norm_le
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (inv_pos.2 C0) (Padic.norm_p_lt_one (p := p))
  have b : ∀ x ∈ _, ‖(p : ℚ_[p]) ^ N * x‖ ≤ 1 := fun x m => by
    rw [norm_mul, norm_pow, ← inv_mul_cancel₀ C0.ne']
    exact mul_le_mul hN.le (hC x m) (norm_nonneg _) (inv_pos.2 C0).le
  obtain ⟨s, q, z⟩ := o ⟨(i, N), fun s => b _ (.inr ⟨s, rfl⟩)⟩ ⟨_, b _ (.inl rfl)⟩
  exact ⟨τ s, by simpa only [y] using q, fun u => z (Subtype.ext (show (_ * _ : ℚ_[p]) = (_ - 1) * (_ * _) by simp [u, k]; ring))⟩
end ProPGrothendieck.SurfaceGroupOuterActions.K.E
