import Gln.AnabelianGeometry.ReciprocityLaw.SurfaceGroupCuts.IntermediateStatements
import Gln.AnabelianGeometry.ReciprocityLaw.LocalToGlobal
import Gln.AnabelianGeometry.ReciprocityLaw.Prym.Words
import Gln.AnabelianGeometry.ReciprocityLaw.Schemes.Statements
import Gln.AnabelianGeometry.ReciprocityLaw.Statement
import Gln.AnabelianGeometry.ReciprocityLaw.StrongStatement
import Gln.AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.FillingDefs

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Strong
open NumberField Filter Matrix Weights

def CurveOfNondegenerate : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (K : Type) [Field K] [NumberField K] (X : Extension K), X.IsHyperbolic →
    (∀ᶠ v in cofinite, X.WeightsAt v) → X.Nondegenerate ℓ → X.IsCurve

section lemmas
variable {K : Type} [Field K] [NumberField K]

theorem eventually_mem_placesOver (L : Type) [Field L] [NumberField L] [Algebra K L]
    {S : Set (Place K)} (h : ∀ᶠ v in cofinite, v ∈ S) : ∀ᶠ w in cofinite, w ∈ placesOver L S := by
  have finite (v : Place K) : {w : Place L | w.asIdeal.LiesOver v.asIdeal}.Finite :=
    (Ideal.finite_factors (Ideal.map_ne_bot_of_ne_bot (S := 𝓞 L) v.ne_bot)).subset
      fun w hw => Ideal.dvd_iff_le.2 (Ideal.map_le_iff_le_comap.2 hw.over.le)
  refine ((eventually_cofinite.1 h).biUnion fun v _ => finite v).subset fun w hw => ?_
  exact Set.mem_biUnion (x := w.under (𝓞 K)) (fun hv => hw ⟨_, hv, ⟨rfl⟩⟩) ⟨rfl⟩

theorem infinite_place (K : Type) [Field K] [NumberField K] : Infinite (Place K) := by
  have (p : Nat.Primes) : ∃ v : Place K, (p.1 : 𝓞 K) ∈ v.asIdeal := by
    have : Fact p.1.Prime := ⟨p.2⟩
    obtain ⟨P, hP, h⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K)
      (Ideal.span {(p.1 : ℤ)})
    have hp : (p.1 : 𝓞 K) ∈ P := by simpa using h.over.le (Ideal.mem_span_singleton_self _)
    exact ⟨⟨P, hP.isPrime, fun h => by simp [h, p.2.ne_zero] at hp⟩, hp⟩
  choose v hv using this
  refine .of_injective v fun p q h => Subtype.ext (by_contra fun hpq => ?_)
  obtain ⟨a, b, hab⟩ := ((Nat.coprime_primes p.2 q.2).2 hpq).cast (R := 𝓞 K)
  exact (v q).isPrime.one_notMem
    (hab ▸ add_mem (Ideal.mul_mem_left _ a (h ▸ hv p)) (Ideal.mul_mem_left _ b (hv q)))

omit [NumberField K] in
theorem hasFiniteConstituent_of_hasCoinvariants {ℓ N : ℕ} [Fact ℓ.Prime]
    {ρ : GaloisGroup K →ₜ* GL (Fin N) ℚ_[ℓ]} (h : HasCoinvariants ρ) : HasFiniteConstituent ρ := by
  obtain ⟨f, hf, h⟩ := h
  let f' := algebraMap ℚ_[ℓ] (PadicAlgCl ℓ) ∘ f
  have invariant (σ x) : f' ⬝ᵥ matrixOver ρ _ σ *ᵥ x = f' ⬝ᵥ x := by
    rw [dotProduct_mulVec]
    congr 1
    ext i
    exact (RingHom.map_vecMul _ _ _ _).symm.trans (congrArg _ (congrFun (h σ) i))
  refine ⟨LinearMap.ker (dotProductBilin (PadicAlgCl ℓ) (PadicAlgCl ℓ) f'), ⊤, ⊤,
    lt_top_iff_ne_top.2 fun top => hf (funext fun i => ?_), inferInstance, ?_, by simp, ?_⟩
  · simpa [f'] using top.ge (Submodule.mem_top (x := Pi.single i 1))
  · simp [invariant]
  · simp [invariant]

theorem exists_not_commute {G : Type} [Group G] [TopologicalSpace G] {g n : ℕ} {a b : Fin g → G}
    {c : Fin n → G} (h : IsSurfacePresentation a b c) (hgn : 2 < 2 * g + n) :
    ∃ x y : G, x * y ≠ y * x := by
  obtain ⟨x, y, hxy⟩ : ∃ x y : Equiv.Perm (Fin 3), x * y ≠ y * x := by decide
  suffices ∃ (f : G →* Equiv.Perm (Fin 3)) (s t : G), f s = x ∧ f t = y by
    obtain ⟨f, s, t, rfl, rfl⟩ := this
    exact ⟨s, t, fun h => hxy (by simpa using congrArg f h)⟩
  obtain ⟨g, rfl⟩ | ⟨rfl, n, rfl⟩ | ⟨rfl, n, rfl⟩ :
      (∃ k, g = k + 2) ∨ (g = 1 ∧ ∃ k, n = k + 1) ∨ g = 0 ∧ ∃ k, n = k + 3 := by
    simp only [← le_iff_exists_add']
    omega
  · obtain ⟨f, ⟨-, ha, hb, -⟩, -⟩ := h.2 _ (vecCons x (vecCons y fun _ => 1))
      (vecCons y (vecCons x fun _ => 1)) (fun _ => 1) (by simp [surfaceWord, mul_assoc])
    exact ⟨f, _, _, congrFun ha 0, congrFun hb 0⟩
  · obtain ⟨f, ⟨-, ha, hb, -⟩, -⟩ := h.2 _ ![x] ![y] (vecCons (y * x * y⁻¹ * x⁻¹) fun _ => 1)
      (by simp [surfaceWord, mul_assoc])
    exact ⟨f, _, _, congrFun ha 0, congrFun hb 0⟩
  · obtain ⟨f, ⟨-, -, -, hc⟩, -⟩ := h.2 _ ![] ![] (vecCons x (vecCons y (vecCons (x * y)⁻¹ fun _ => 1)))
      (by simp [surfaceWord])
    exact ⟨f, _, _, congrFun hc 0, congrFun hc 1⟩

end lemmas

theorem curveOfNondegenerate_of (model : Step.CurveOverIffModel) (curve : Step.CurveIffCurveOver)
    (layers : Step.LayersExist) (density : Step.Density) (localToGlobal : LocalToGlobal)
    (fillings : CurveOfFillings) (inherit : FillingsInherit) (finite : Prym.FiniteRamification)
    (filling : ∀ (K : Type) [Field K] [NumberField K] (X : Extension K) (ℓ : ℕ) [Fact ℓ.Prime]
      (Y : X.Level) (X' : Extension Y.L), X.IsHyperbolic → Y.Filling X' → X.Nondegenerate ℓ →
      X'.Nondegenerate ℓ)
    (good : ∀ (K : Type) [Field K] [NumberField K] (X : Extension K) (ℓ : ℕ) [Fact ℓ.Prime],
      X.IsClosedSurface → (∀ᶠ v in cofinite, X.WeightsAt v) → X.Nondegenerate ℓ → X.HasGoodPlaces)
    (unit : ∀ (K : Type) [Field K] [NumberField K] (X : Extension K) (ℓ : ℕ) [Fact ℓ.Prime],
      X.IsClosedSurface → (∀ᶠ v in cofinite, X.WeightsAt v) → ℓ ≠ 2 → X.HasUnitClass ℓ) :
    CurveOfNondegenerate := by
  intro ℓ _ K _ _ X hX hW hN
  refine (curve K X).2 ((model K K X).2 (fillings K X hX fun Y X' F hX' => ?_))
  have hW' := (eventually_mem_placesOver Y.L hW).mono (inherit K X hX Y X' F).weights
  have hG := good _ X' ℓ hX' hW' (filling K X ℓ Y X' hX F hN)
  obtain ⟨p, _, hp⟩ := finite _ X' hX'.isHyperbolic hX'.cuspGroups hG fun p _ => unit _ X' p hX' hW'
  obtain ⟨level, layer⟩ := layers _ X' hX'.isHyperbolic
  obtain ⟨Z, -⟩ := level ⊤
  refine localToGlobal _ X' p hX'.isHyperbolic
    (density.natural _ _ _ _ (hG Z (layer Z 2).some) (.of_forall ?_)) hp
  rintro w ⟨v, hv, h⟩
  obtain rfl : v = w := IsDedekindDomain.HeightOneSpectrum.ext h.over
  exact hv.1

def WeightsOfCurvePlaces : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Extension K), X.IsHyperbolic →
    (∀ᶠ v in cofinite, v ∈ X.curvePlaces) → X.IsHodgeTate ∧ ∀ᶠ v in cofinite, X.WeightsAt v

variable (law : ReciprocityLaw) (model : Step.CurveOverIffModel) (curve : CurveOfNondegenerate)
include model curve

include law in
theorem lawWithoutRamification_of (weights : WeightsOfCurvePlaces)
    (place : Cuts.NondegenerateOfCurvePlace) (coinvariants : Cuts.NondegenerateOfCoinvariants) :
    LawWithoutRamification := by
  intro K _ _ X hX
  have R := law K X hX
  tfae_have 1 → 2 := fun h => .of_forall fun v => (R.everyPlace h v).1
  tfae_have 1 → 3 := fun h => ⟨.of_forall fun v => (R.everyPlace h v).2, 2, inferInstance,
    fun Y V => mt hasFiniteConstituent_of_hasCoinvariants ((R.everyPrime h 2).2 Y V)⟩
  tfae_have 3 → 1 := fun ⟨hW, ℓ, _, h⟩ => curve ℓ K X hX hW (coinvariants K X ℓ hX hW h)
  tfae_have 2 → 1 := fun h => by
    have := infinite_place K
    have h : ∀ᶠ v in cofinite, v ∈ X.curvePlaces := h.mono fun _ => (model K _ X).1
    obtain ⟨hT, hW⟩ := weights K X hX h
    obtain ⟨v, hv, odd⟩ := (h.and (eventually_natCast_notMem K 2)).exists
    exact curve 2 K X hX hW (place K X 2 hX hT hW v hv odd)
  tfae_finish

theorem smoothOrNodal_of (ground : Step.CurveIffCurveOver) (nodal : Cuts.NodalOfDegenerate)
    (orbits : Cuts.FiniteOrbits)
    (weights : ∀ (K : Type) [Field K] [NumberField K] (X : Extension K) (p : ℕ) [Fact p.Prime],
      X.IsHyperbolic → X.IsHodgeTate → p ≠ 2 → X.HodgeTateAt p → X.HasWeightOneAt p →
      ∀ᶠ v in cofinite, X.WeightsAt v) : SmoothOrNodal := by
  intro K _ _ X p _ hX hT odd hp one
  have hW := weights K X p hX hT odd hp one
  have := curve 2 K X hX hW
  have := nodal 2 (curve 2) K X hX hT hW
  have := (orbits K X hX).1
  have (h : X.IsCurve) := (orbits K X hX).2 ((model K K X).1 ((ground K X).1 h)).some
  tauto

include law in
theorem onePlaceCriterion_of (ground : Step.CurveIffCurveOver) (riemann : TypeOfModel)
    (weights : WeightsOfCurvePlaces) (nodal : Cuts.NodalOfDegenerate)
    (notNodal : Cuts.NodalIsNotCurveAt)
    (kept : ∀ (K : Type) [Field K] [NumberField K] (X : Extension K), X.IsCurve →
      ∀ e : X.E, ∀ x ∈ X.cuspidal, e * x * e⁻¹ ∈ X.cuspidal)
    (onePlace : ∀ (K : Type) [Field K] [NumberField K] (X : Extension K) (v : Place K),
      (∃ g n, 2 < 2 * g + n ∧ X.HasType g n) → X.IsHodgeTate → X.HasModelNear v →
      X.IsHyperbolic ∧ ∀ᶠ v in cofinite, X.WeightsAt v) : OnePlaceCriterion := by
  intro K _ _ X g n a b c hgn hp
  have type C k [Field k] [Algebra K k] (h : (X.withCusps C).IsCurveOver k) :=
    riemann K k _ ((model K k _).1 h).some (exists_not_commute hp hgn)
  constructor
  · rintro ⟨C, h⟩
    have hX : (X.withCusps C).IsHyperbolic := ⟨type C K ((ground K _).1 h), kept K _ h⟩
    have every v := ((law K _ hX).everyPlace h v).1
    obtain ⟨v⟩ := (infinite_place K).nonempty
    exact ⟨(weights K _ hX (.of_forall fun v => (model K _ _).1 (every v))).1,
      C, v, _, _, _, Algebra.id _, inferInstance, inferInstance, every v⟩
  · rintro ⟨hT, C, v, k, _, _, _, tower, finite, h⟩
    have near : (X.withCusps C).HasModelNear v := ⟨k, _, _, _, tower, finite, (model K k _).1 h⟩
    obtain ⟨hX, hW⟩ := onePlace K _ v (type C k h) hT near
    exact ⟨C, curve 2 K _ hX hW (by_contra fun h =>
      notNodal K _ v hX near (nodal 2 (curve 2) K _ hX hT hW h))⟩

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Strong
