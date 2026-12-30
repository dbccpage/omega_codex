import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.MovedGeneratorStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusZero.DiscPoints
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusZero.RationalPointBaseChange

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open ProPGrothendieck.MarkedLine PowerSeries LaurentSeries PadicInt
theorem exists_valuationSubring_not_coboundary (p : ℕ) [Fact p.Prime] (p2 : p ≠ 2) : MarkedLine.ForallCurvesOverPadicFields p fun _ Ω _ _ _ F D _ => ∀ W, ProPGrothendieck.LiesOverRationalPointOutside F D W → ∀ (I : Type) [Finite I] (c : I → (Ω ≃ₐ[F] Ω) → ℤ_[p]),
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
  choose ev e using fun n : ℕ => (hev (n * π) (mt isUnit_of_mul_isUnit_right i.1)).exists
  have := Infinite.of_injective ev fun a b q => Nat.cast_injective (R := O) (mul_right_cancel₀ i.ne_zero (by rw [← e, ← e, q]))
  obtain ⟨x, o⟩ := (Set.finite_iUnion bad).exists_notMem
  exact ⟨V x, ⟨(v x).1, (v x).2.1⟩, fun i a => by_contra fun n => o (Set.mem_iUnion.2 ⟨i, a, fun s q => by_contra fun z => n ⟨s, q, z⟩⟩)⟩
theorem genusZero_KV_holds : NonsplittingPointExists := by
  intro p _ p2 K Ω _ _ _ _ _ _ F D _ cv _ I _ c h
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  obtain ⟨A, _, _, _, _, _, M, D₁, ι, cm, of, ct, e, ge, W, w⟩ := exists_rational_point_after_finite_extension cv
  let _ : Algebra ℚ_[p] A := ((algebraMap K A).comp (algebraMap ℚ_[p] K)).toAlgebra
  have : IsScalarTower ℚ_[p] K A := .of_algebraMap_eq fun _ => rfl
  have : FiniteDimensional ℚ_[p] A := Module.Finite.trans K A
  let _ := spectralNorm.normedField ℚ_[p] A
  let _ := spectralNorm.normedAlgebra ℚ_[p] A
  obtain ⟨O, hO⟩ := (powerDivisibleElementsFinite_holds p A).2.1
  have k : ∀ s, ProPGrothendieck.ck p (ι s) = ProPGrothendieck.ck p s := fun s => by rw [ProPGrothendieck.ck, ProPGrothendieck.ck, e]
  have y : ∀ s x, ι s x = s x := fun s => DFunLike.congr_fun (e s)
  obtain ⟨V, v, o⟩ := exists_valuationSubring_not_coboundary p p2 A Ω M D₁ O cm hO W w I (fun i => c i ∘ ι) fun i => by
    obtain ⟨cc, ur, s, m, n⟩ := h i
    obtain ⟨t, m', rfl⟩ := ge s m
    exact ⟨⟨cc.1.comp ct, fun s t => by simp [cc.2, k]⟩, fun U u d s q => ur U ((of U).1 ⟨u, d⟩).1 ((of U).1 ⟨u, d⟩).2 _ (by simpa only [y] using q), t, m', n⟩
  exact ⟨V, (of V).1 v, fun i a => let ⟨s, q, n⟩ := o i a; ⟨ι s, by simpa only [y] using q, k s ▸ n⟩⟩
end ProPGrothendieck.SurfaceGroupOuterActions.K
