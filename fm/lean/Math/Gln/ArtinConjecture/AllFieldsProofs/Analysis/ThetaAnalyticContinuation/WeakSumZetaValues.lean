import Gln.ArtinConjecture.AllFieldsProofs.Analysis.ThetaAnalyticContinuation.WeakSumMeasureLinearity
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Polynomial
namespace ThetaMeasures.MeasureCoefficientBound.WeakSum
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.An ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology ArtinAllFields.Cx.Lc
open ArtinSoluble.C.Rec (Pole)
open _root_.ArtinAllFields.EF.Op (mu HasAdicSumModPowers)
open Vec.CoefficientExtension₂
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [NeZero N] {F : Model 𝔈 K}
  {G Λ : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} {S : Vec.Site K E}
  [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (IsLocalRing.maximalIdeal Λ) Λ] [PComplete p Λ] [Algebra (Z2 p) Λ]
  [HasQuad K] [Algebra (NormalClosureIntegers K)[X] Λ] [IsScalarTower (Z2 p) (NormalClosureIntegers K)[X] Λ] [IsAddTorsionFree Λ]
  {B : Type} [Ring B] [Algebra (NormalClosureIntegers K)[X] B] {P : Par N} {ρ : GL (Fin N) K → B} {Z : (G → Pole p (F.Idx N) → B) →ₗ[(NormalClosureIntegers K)[X]] Λ}
set_option linter.unusedSectionVars false

open IsLocalRing
open ArtinSoluble.L.Fam.LaurentCoefficients (cf)

section B
variable (hρ : P.IsSub ρ)
include hρ

theorem free_of (e : ℕ) (b : B) (h : (p : B) ^ e * b = 0) : b = 0 := by
  have := hρ.free
  have h' : (p ^ e) • b = (p ^ e) • (0 : B) := by rw [nsmul_eq_mul, Nat.cast_pow, h, smul_zero]
  exact nsmul_right_injective (M := B) (pow_ne_zero e (Fact.out : p.Prime).ne_zero) h'

omit hρ in
theorem mem_iff_dvd (x : B) (m : ℕ) :
    x ∈ (Ideal.span {(p : (NormalClosureIntegers K)[X])} ^ m • ⊤ : Submodule (NormalClosureIntegers K)[X] B) ↔ (p : B) ^ m ∣ x := by
  rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨b, -, rfl⟩
    exact ⟨b, by rw [Algebra.smul_def, map_pow, map_natCast]⟩
  · rintro ⟨b, rfl⟩
    exact ⟨b, Submodule.mem_top, by rw [Algebra.smul_def, map_pow, map_natCast]⟩

theorem complete_of (s : ℕ → B) (hs : ∀ m n, m ≤ n → (p : B) ^ m ∣ s m - s n) : ∃ L, ∀ n, (p : B) ^ n ∣ s n - L := by
  have := hρ.complete
  obtain ⟨L, hL⟩ := IsPrecomplete.prec (I := Ideal.span {(p : (NormalClosureIntegers K)[X])}) inferInstance (f := s)
    fun {m n} h => SModEq.sub_mem.2 ((mem_iff_dvd _ _).2 (hs m n h))
  exact ⟨L, fun n => (mem_iff_dvd _ _).1 (SModEq.sub_mem.1 (hL n))⟩

theorem t_approx (approx : ∀ e : ℕ, ∃ g : GL (Fin N) K → B, IsCc g ∧ ∀ x, (p : B) ^ e ∣ P.hk ρ 1 x - g x)
    (ℓ₀ : E.𝔸 (Z2 p) →ₗ[Z2 p] Z2 p) (c : G) (α : Pole p (F.Idx N)) {k : ℕ} {g : GL (Fin N) K → B} (hg : IsCc g)
    (hd : ∀ x, (p : B) ^ k ∣ P.hk ρ 1 x - g x) :
    (p : B) ^ k ∣ padicIntegral p (fun U => integersToAlgebraHom K B (ℓ₀ ((E.univ (Z2 p) c : E.𝔸 (Z2 p)) * EF.Op.meas F P.s S (Z2 p) α U))) (P.hk ρ 1) -
      ∑ v ∈ (IsCc.isSch_univ_of_isCc hg).finite.toFinset, integersToAlgebraHom K B (ℓ₀ ((E.univ (Z2 p) c : E.𝔸 (Z2 p)) * EF.Op.meas F P.s S (Z2 p) α (g ⁻¹' {v}))) * v := by
  set μ : Set (GL (Fin N) K) → Z2 p := fun U => ℓ₀ ((E.univ (Z2 p) c : E.𝔸 (Z2 p)) * EF.Op.meas F P.s S (Z2 p) α U)
  have d : ArtinAllFields.Kron.IsDist Set.univ μ := fun U U' t t' dj => by
    simp only [μ]
    rw [(EF.Op.isMeas F P.s N S (Z2 p)).dist α U U' t t' dj, mul_add, map_add]
  have h := pow_dvd_padicIntegral_sub_finsum (j := integersToAlgebraHom K B) μ d (free_of hρ) (complete_of hρ) approx k hg hd
  let _ : Module (Z2 p) B := Module.compHom B (integersToAlgebraHom K B)
  rw [sum_eq_integ, IsSch.integ_eq (IsCc.isSch_univ_of_isCc hg) d.empty] at h
  exact h
end B

omit [HasQuad K] [Algebra (NormalClosureIntegers K)[X] Λ] [IsScalarTower (Z2 p) (NormalClosureIntegers K)[X] Λ] [IsAddTorsionFree Λ] in
theorem spec_of (g : G) : E.spec (algebraMap (Z2 p) Λ) (algebraMap _ _ (Iwasawa.of (Z2 p) g)) =
    algebraMap (Iwasawa Λ G) (E.𝔸 Λ) (Iwasawa.of Λ g) := by
  show Edge.map _ _ _ = _
  rw [Edge.map_algebraMap, Iwasawa.mapCoeff_of, Iwasawa.push_of]
  rfl

omit [HasQuad K] [Algebra (NormalClosureIntegers K)[X] Λ] [IsScalarTower (Z2 p) (NormalClosureIntegers K)[X] Λ] [IsAddTorsionFree Λ] in
theorem cf_measure_riemannSum_mem_maximalIdeal_pow (i : ArtinSoluble.L.Fam.LaurentCoefficients.Idx G) (y₀ : E.𝔸 (Z2 p)) (k : ℕ) : ∀ᶠ U : OpenSubgroup G in atBot,
    ∀ [Fintype (G ⧸ U.toSubgroup)] (r : Iwasawa Λ G),
    cf Λ E i (algebraMap _ _ r * E.spec (algebraMap (Z2 p) Λ) y₀) -
      ∑ q : G ⧸ U.toSubgroup, (Iwasawa.proj U r).coeff q *
        algebraMap (Z2 p) Λ (cf (Z2 p) E i (algebraMap _ _ (Iwasawa.of (Z2 p) q.out) * y₀)) ∈ maximalIdeal Λ ^ k := by
  filter_upwards [ArtinSoluble.L.Fam.LaurentCoefficients.cf_sub_riemannSum_mem Λ E i (E.spec (algebraMap (Z2 p) Λ) y₀) k] with U hU inst r
  have e : ∀ q : G ⧸ U.toSubgroup, cf Λ E i (algebraMap _ (E.𝔸 Λ) (Iwasawa.of Λ q.out) * E.spec (algebraMap (Z2 p) Λ) y₀) =
      algebraMap (Z2 p) Λ (cf (Z2 p) E i (algebraMap _ _ (Iwasawa.of (Z2 p) q.out) * y₀)) := fun q => by
    rw [← spec_of, ← map_mul, ArtinSoluble.L.Fam.LaurentCoefficients.laurentCoeff_specialisation E i (algebraMap (Z2 p) Λ)]
  simpa only [e] using @hU inst r

variable (Z) in
theorem zetaFunctional_const_mul (a : Z2 p) (u : G → Pole p (F.Idx N) → B) :
    Z (fun c β => integersToAlgebraHom K B a * u c β) = algebraMap (Z2 p) Λ a * Z u := by
  have e : (fun c β => integersToAlgebraHom K B a * u c β) = (Polynomial.C (algebraMap (Z2 p) (NormalClosureIntegers K) a)) • u := by
    funext c β
    rw [Pi.smul_apply, Pi.smul_apply, Algebra.smul_def]
    rfl
  rw [e, map_smul, Algebra.smul_def, IsScalarTower.algebraMap_apply (Z2 p) (NormalClosureIntegers K)[X] Λ, Polynomial.algebraMap_apply]

variable (Z) in
theorem Z_dvd {k : ℕ} {u : G → Pole p (F.Idx N) → B} (h : ∀ c β, (p : B) ^ k ∣ u c β) : (p : Λ) ^ k ∣ Z u := by
  choose w hw using h
  have e : u = ((p : (NormalClosureIntegers K)[X]) ^ k) • fun c β => w c β := by
    funext c β
    rw [Pi.smul_apply, Pi.smul_apply, Algebra.smul_def, map_pow, map_natCast]
    exact hw c β
  rw [e, map_smul, Algebra.smul_def, map_pow, map_natCast]
  exact dvd_mul_right _ _

end ThetaMeasures.MeasureCoefficientBound.WeakSum
