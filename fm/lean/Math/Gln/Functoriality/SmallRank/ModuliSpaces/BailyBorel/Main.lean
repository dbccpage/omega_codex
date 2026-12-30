import Gln.Functoriality.SmallRank.ModuliSpaces.BailyBorel.UniformisedVarieties
import Gln.Functoriality.SmallRank.ModuliSpaces.BailyBorel.Koecher
import Gln.Functoriality.SmallRank.ModuliSpaces.BailyBorel.ZariskiMainChart
import Gln.Functoriality.SmallRank.ModuliSpaces.BailyBorel.HolomorphicSections
import Gln.Functoriality.SmallRank.ModuliSpaces.BailyBorel.PolynomialDivisibility
import Gln.Functoriality.SmallRank.ModuliSpaces.BailyBorel.ReversedPolynomial
import Gln.Functoriality.SmallRank.ModuliSpaces.BailyBorel.EisensteinExtension
import Gln.Functoriality.SmallRank.Analysis.SeveralComplexVariables.Osgood
import Gln.Functoriality.SmallRank.Schemes.GeometricFibreCompactification.SpreadingOut
import Gln.Functoriality.SmallRank.AutomorphicForms.HermitianDomainU22.MonodromySquareZero
import Gln.Functoriality.SmallRank.Analysis.SeveralComplexVariables.SchwarzPick
import Gln.Functoriality.SmallRank.AutomorphicForms.HermitianDomainU22.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.HermitianDomainU22.InteriorSummability
import Gln.Functoriality.SmallRank.AutomorphicForms.HermitianDomainU22.AdelicMatrices
import Gln.Functoriality.SmallRank.Schemes.GeometricFibreCompactification.QuasiAffineCharts
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryUniformisation.AdaptedLatticeBasis
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraVarieties.ChartDifferential
import Gln.Functoriality.SmallRank.Lattices.Minkowski.CovolumeNoShortVectors
section
open Filter Topology MvPolynomial
noncomputable section
namespace UniformisedCompactification
namespace MinimalPrimeReduction

open Classical in
def ChartInt : Prop := IntegralOfBoundedOnLines → FiniteMapsAreProper → TNoeth → ∀ (B : Type) [CommRing B] [Algebra ℂ B] [Algebra.FiniteType ℂ B]
  (G : Finset B), (∀ p ∈ minimalPrimes B, ∃ g ∈ G, g ∉ p) → ∃ (N : Type) (_ : Finite N) (ν : N → BlowupChartEtaleData B G),
  ∀ (B' : Type) [CommRing B'] [Algebra ℂ B'] [IsReduced B'] (φ : B →ₐ[ℂ] B') (b z : B'), φ.toRingHom.Finite →
    (∀ q ∈ minimalPrimes B', q.comap φ ∈ minimalPrimes B) → (∀ i, (ν i).Dec φ b z) →
    ∀ (q : Ideal B') [q.IsPrime], q ∈ minimalPrimes B' → ∀ g ∈ G, φ g ∉ q → ∃ m : ℕ,
      IsIntegral (Algebra.adjoin (B' ⧸ q) ((fun x => algebraMap (B' ⧸ q) (FractionRing (B' ⧸ q)) x /
          algebraMap (B' ⧸ q) (FractionRing (B' ⧸ q)) (Ideal.Quotient.mk q (φ g))) ''
          ((G.image fun x => Ideal.Quotient.mk q (φ x) : Finset (B' ⧸ q)) : Set (B' ⧸ q))))
        (algebraMap (B' ⧸ q) (FractionRing (B' ⧸ q)) (Ideal.Quotient.mk q b ^ m * Ideal.Quotient.mk q z) /
          algebraMap (B' ⧸ q) (FractionRing (B' ⧸ q)) (Ideal.Quotient.mk q (φ g)) ^ 2)

open Classical in
theorem domStep (hV : IdealIntegralDependenceProperties) {B D : Type} [CommRing B] [CommRing D] [IsDomain D] (ψ : B →+* D) (G : Finset B)
    (a b : D) (hne : ∃ g ∈ G, ψ g ≠ 0)
    (h : ∀ g ∈ G, ψ g ≠ 0 → ∃ m : ℕ, IsIntegral (Algebra.adjoin D ((fun x => algebraMap D (FractionRing D) x /
      algebraMap D (FractionRing D) (ψ g)) '' ((G.image ψ : Finset D) : Set D)))
      (algebraMap D (FractionRing D) (b ^ m * a) / algebraMap D (FractionRing D) (ψ g) ^ 2)) :
    ∃ m : ℕ, EtaleDuality.IsIntegralOverIdealPow ((Ideal.span (G : Set B)).map ψ) 2 (b ^ m * a) := by
  classical
  let mf : B → ℕ := fun g => if hg : g ∈ G ∧ ψ g ≠ 0 then Classical.choose (h g hg.1 hg.2) else 0
  refine ⟨G.sup mf, ?_⟩
  rw [Ideal.map_span, ← Finset.coe_image]
  refine hV.2.2.2 D (FractionRing D) (G.image ψ) 2 _ ?_ ?_
  · obtain ⟨g, hg, h0⟩ := hne
    exact ⟨ψ g, Finset.mem_image_of_mem ψ hg, h0⟩
  · intro y hy hy0
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hy
    have hm : mf g = Classical.choose (h g hg hy0) := dif_pos ⟨hg, hy0⟩
    have hi := Classical.choose_spec (h g hg hy0)
    rw [← hm] at hi
    have hle : mf g ≤ G.sup mf := Finset.le_sup hg
    have e : b ^ G.sup mf * a = b ^ (G.sup mf - mf g) * (b ^ mf g * a) := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
    rw [e, map_mul, mul_div_assoc]
    refine IsIntegral.mul ?_ hi
    exact (isIntegral_algebraMap (R := D) (A := FractionRing D)).tower_top

end MinimalPrimeReduction

open Classical in
theorem ringTheoreticFiniteness_of_chartInt (hC : MinimalPrimeReduction.ChartInt) : RingTheoreticFiniteness := by
  intro hA hV hP hN B _ _ _ G hG
  obtain ⟨N, hNf, ν, hν⟩ := hC hA hP hN B G hG
  refine ⟨N, hNf, ν, ?_⟩
  intro B' _ _ _ φ b z hφ hmin hdec
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing ℂ B
  let : Algebra B B' := φ.toRingHom.toAlgebra
  have : IsScalarTower ℂ B B' := IsScalarTower.of_algebraMap_eq (fun x => (φ.commutes x).symm)
  have : Module.Finite B B' := hφ
  have : Algebra.FiniteType ℂ B' := Algebra.FiniteType.trans (S := B) inferInstance inferInstance
  have : IsNoetherianRing B' := Algebra.FiniteType.isNoetherianRing ℂ B'
  have key : ∀ q ∈ minimalPrimes B', ∃ m : ℕ, EtaleDuality.IsIntegralOverIdealPow (((Ideal.span (G : Set B)).map φ).map
      (Ideal.Quotient.mk q)) 2 (Ideal.Quotient.mk q (b ^ m * z)) := by
    intro q hq
    have : q.IsPrime := hq.1.1
    have hne : ∃ g ∈ G, ((Ideal.Quotient.mk q).comp (φ : B →+* B')) g ≠ 0 := by
      obtain ⟨g, hg, hgp⟩ := hG _ (hmin q hq)
      exact ⟨g, hg, fun h0 => hgp (Ideal.mem_comap.2 (Ideal.Quotient.eq_zero_iff_mem.1 h0))⟩
    obtain ⟨m, hm⟩ := MinimalPrimeReduction.domStep hV ((Ideal.Quotient.mk q).comp (φ : B →+* B')) G (Ideal.Quotient.mk q z)
      (Ideal.Quotient.mk q b) hne (fun g hg hg0 => by
        have hgq : φ g ∉ q := fun h0 => hg0 (Ideal.Quotient.eq_zero_iff_mem.2 h0)
        exact hν B' φ b z hφ hmin hdec q hq g hg hgq)
    refine ⟨m, ?_⟩
    show EtaleDuality.IsIntegralOverIdealPow (((Ideal.span (G : Set B)).map (φ : B →+* B')).map (Ideal.Quotient.mk q)) 2 _
    rw [Ideal.map_map]
    simpa [map_mul, map_pow] using hm
  choose! mq hmq using key
  have hfin : (minimalPrimes B').Finite := minimalPrimes.finite_of_isNoetherianRing B'
  let M : ℕ := hfin.toFinset.sup mq
  refine ⟨M, hV.2.2.1 B' _ 2 _ (fun q hq => ?_)⟩
  have hle : mq q ≤ M := Finset.le_sup (hfin.mem_toFinset.2 hq)
  have h2 := hV.2.1 (B' ⧸ q) _ 2 _ (Ideal.Quotient.mk q (b ^ (M - mq q))) (hmq q hq)
  have e : b ^ M * z = b ^ (M - mq q) * (b ^ mq q * z) := by
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
  rw [e, map_mul]
  exact h2

end UniformisedCompactification
end
end
section
open Filter Topology MvPolynomial
noncomputable section
namespace UniformisedCompactification
namespace MinimalPrimeReduction

open Classical in
def ratioSet {D : Type} [CommRing D] [IsDomain D] (G : Finset D) (g : D) : Set (FractionRing D) :=
  (fun x => algebraMap D (FractionRing D) x / algebraMap D (FractionRing D) g) '' (G : Set D)

abbrev chartR {D : Type} [CommRing D] [IsDomain D] (G : Finset D) (g : D) : Subalgebra D (FractionRing D) :=
  Algebra.adjoin D (ratioSet G g)


section mk
variable {B R : Type} [CommRing B] [Algebra ℂ B] [CommRing R] [Algebra ℂ R] {e : ℕ}
  (P : MvPolynomial (Fin (e + 1)) ℂ →ₐ[ℂ] R) (η : MvPolynomial (Fin (e + 1)) ℂ)

theorem lift_eq_awayMap (hη : IsUnit (((IsScalarTower.toAlgHom ℂ R (Localization.Away (P η))).comp P) η)) :
    IsLocalization.Away.lift (S := Localization.Away η) η
      (g := ((IsScalarTower.toAlgHom ℂ R (Localization.Away (P η))).comp P).toRingHom) hη =
      Localization.awayMap P.toRingHom η := by
  apply IsLocalization.ringHom_ext (Submonoid.powers η)
  rw [IsLocalization.Away.lift_comp]
  simp only [Localization.awayMap, IsLocalization.Away.map]
  refine RingHom.ext fun x => ?_
  rw [RingHom.comp_apply, IsLocalization.map_eq]
  rfl

theorem isUnit_Pη : IsUnit (((IsScalarTower.toAlgHom ℂ R (Localization.Away (P η))).comp P) η) :=
  IsLocalization.Away.algebraMap_isUnit (P η)

end mk

section mk2
variable {B R : Type} [CommRing B] [Algebra ℂ B] [CommRing R] [Algebra ℂ R]

def mkNData (G : Finset B) (lam : B →ₐ[ℂ] R) (g : B) (hg : g ∈ G) (e D : ℕ)
    (P : MvPolynomial (Fin (e + 1)) ℂ →ₐ[ℂ] R) (η : MvPolynomial (Fin (e + 1)) ℂ)
    (hfin : P.toRingHom.Finite) (hmon : (finSuccEquiv ℂ e η).Monic) (hdvd : lam g ∣ P η)
    (het : (Localization.awayMap P.toRingHom η).Etale)
    (hcard : ∀ c : Fin (e + 1) → ℂ, {χ : R →ₐ[ℂ] ℂ | ∀ i, χ (P (X i)) = c i}.Finite ∧
      {χ : R →ₐ[ℂ] ℂ | ∀ i, χ (P (X i)) = c i}.ncard ≤ D) : BlowupChartEtaleData B G where
  e := e
  D := D
  K := 2 * (finSuccEquiv ℂ e η).natDegree
  T := Localization.Away (P η)
  lam := (IsScalarTower.toAlgHom ℂ R (Localization.Away (P η))).comp lam
  g := g
  gm := hg
  gu := by
    obtain ⟨c, hc⟩ := hdvd
    have h1 : IsUnit (algebraMap R (Localization.Away (P η)) (P η)) :=
      IsLocalization.Away.algebraMap_isUnit (P η)
    have h2 : algebraMap R (Localization.Away (P η)) (P η) =
        algebraMap R (Localization.Away (P η)) (lam g) * algebraMap R (Localization.Away (P η)) c := by
      rw [← map_mul, ← hc]
    rw [h2] at h1
    exact isUnit_of_mul_isUnit_left h1
  P := (IsScalarTower.toAlgHom ℂ R (Localization.Away (P η))).comp P
  η := η
  mon := hmon
  hη := isUnit_Pη P η
  fin := by
    rw [lift_eq_awayMap]
    exact RingHom.localization_away_map_finite _ _ _ _ P.toRingHom η hfin
  et := by
    rw [lift_eq_awayMap]
    exact het
  card := by
    intro c
    refine le_trans (Set.ncard_le_ncard_of_injOn
      (fun χ => χ.comp (IsScalarTower.toAlgHom ℂ R (Localization.Away (P η)))) ?_ ?_ (hcard c).1) (hcard c).2
    · intro χ hχ i
      exact hχ i
    · intro χ₁ _ χ₂ _ h
      apply AlgHom.coe_ringHom_injective
      apply IsLocalization.ringHom_ext (Submonoid.powers (P η))
      exact congrArg (fun ψ : R →ₐ[ℂ] ℂ => (ψ : R →+* ℂ)) h

end mk2

def Core : Prop := IntegralOfBoundedOnLines → FiniteMapsAreProper → ∀ (A D : Type) [CommRing A] [IsDomain A] [Algebra ℂ A] [CommRing D] [IsDomain D]
  [Algebra ℂ D] (ι : A →ₐ[ℂ] D) (e : ℕ) (P : MvPolynomial (Fin (e + 1)) ℂ →ₐ[ℂ] A)
  (η : MvPolynomial (Fin (e + 1)) ℂ) (γ c₀ : A) (b z : D),
  Function.Injective (ι.comp P) → (ι.comp P).toRingHom.Finite → (finSuccEquiv ℂ e η).Monic → P η = γ * c₀ →
  (∀ (x : ℕ → (D →ₐ[ℂ] ℂ)) (χ : D →ₐ[ℂ] ℂ) (c : Fin (e + 1) → ℂ) (s : ℕ → ℂ), (∀ n, x n (ι (P η)) ≠ 0) →
    (∀ n i, x n (ι (P (X i))) = (c + Pi.single 0 (s n) : Fin (e + 1) → ℂ) i) → (∀ n, s n ≠ 0) →
    Tendsto s atTop (𝓝 0) → (∀ y, Tendsto (fun n => x n y) atTop (𝓝 (χ y))) → χ (ι γ) = 0 → χ b ≠ 0 →
    ∃ (C : ℝ) (ψ : ℕ → ℕ), StrictMono ψ ∧
      ∀ n, ‖x (ψ n) z‖ ≤ C * ‖s (ψ n)‖ ^ (2 * (finSuccEquiv ℂ e η).natDegree)) →
  ∃ (m d : ℕ) (a : ℕ → MvPolynomial (Fin (e + 1)) ℂ), (b ^ m * z * ι c₀ ^ 2) ^ d +
    ∑ i ∈ Finset.range d, ι (P (a i * η ^ (2 * (d - i)))) * (b ^ m * z * ι c₀ ^ 2) ^ i = 0

theorem intOfEq {R K : Type} [CommRing R] [Field K] [Algebra R K] (w G0 : R) (hw : algebraMap R K w ≠ 0)
    (d : ℕ) (a : ℕ → R) (h : G0 ^ d + ∑ i ∈ Finset.range d, a i * w ^ (2 * (d - i)) * G0 ^ i = 0) :
    IsIntegral R (algebraMap R K G0 / algebraMap R K w ^ 2) := by
  set W := algebraMap R K w ^ 2 with hW
  set y := algebraMap R K G0 / W with hy
  have hW0 : W ≠ 0 := pow_ne_zero 2 hw
  have hWy : W * y = algebraMap R K G0 := by rw [hy]; field_simp
  refine ⟨Polynomial.X ^ d + ∑ i : Fin d, Polynomial.C (a i) * Polynomial.X ^ (i : ℕ),
    Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _), ?_⟩
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finset_sum, Polynomial.eval₂_mul,
    Polynomial.eval₂_C]
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => algebraMap R K (a i) * y ^ i) d]
  have key : W ^ d * (y ^ d + ∑ i ∈ Finset.range d, algebraMap R K (a i) * y ^ i) = 0 := by
    have h' := congrArg (algebraMap R K) h
    rw [map_zero, map_add, map_sum, map_pow] at h'
    rw [← h', mul_add, Finset.mul_sum, ← mul_pow, hWy]
    refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun i hi => ?_)
    have hi' : i ≤ d := (Finset.mem_range.1 hi).le
    have e1 : W ^ d = W ^ (d - i) * W ^ i := by rw [← pow_add, Nat.sub_add_cancel hi']
    rw [e1, map_mul, map_mul, map_pow, map_pow, hW, ← pow_mul, ← hWy, hW]
    ring
  exact (mul_eq_zero.1 key).resolve_left (pow_ne_zero d hW0)

theorem finiteType_chartRing_complex {D : Type} [CommRing D] [IsDomain D] [Algebra ℂ D] [Algebra.FiniteType ℂ D] (G : Finset D) (g : D) :
    Algebra.FiniteType ℂ (chartR G g) := by
  classical
  have h1 : (chartR G g).FG := by
    have e : ratioSet G g = ((G.image fun x => algebraMap D (FractionRing D) x /
        algebraMap D (FractionRing D) g : Finset (FractionRing D)) : Set (FractionRing D)) := by
      rw [Finset.coe_image]; rfl
    rw [chartR, e]
    exact Subalgebra.fg_adjoin_finset _
  have h2 : Algebra.FiniteType D (chartR G g) := (Subalgebra.fg_iff_finiteType _).1 h1
  exact Algebra.FiniteType.trans (S := D) inferInstance h2

section map
variable {D₁ D₂ : Type} [CommRing D₁] [IsDomain D₁] [Algebra ℂ D₁] [CommRing D₂] [IsDomain D₂] [Algebra ℂ D₂]
  (f : D₁ →ₐ[ℂ] D₂) (hf : Function.Injective f)

def fracMap : FractionRing D₁ →+* FractionRing D₂ :=
  IsFractionRing.lift (A := D₁) (K := FractionRing D₁) (L := FractionRing D₂)
    (g := (algebraMap D₂ (FractionRing D₂)).comp (f : D₁ →+* D₂))
    ((IsFractionRing.injective D₂ (FractionRing D₂)).comp hf)

theorem fracMap_alg (x : D₁) : fracMap f hf (algebraMap D₁ (FractionRing D₁) x) =
    algebraMap D₂ (FractionRing D₂) (f x) :=
  IsFractionRing.lift_algebraMap _ x

open Classical in
theorem fracMap_mem (G : Finset D₁) (g : D₁) (x : FractionRing D₁) (hx : x ∈ chartR G g) :
    fracMap f hf x ∈ chartR (G.image f) (f g) := by
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨a, ha, rfl⟩ := hy
    apply Algebra.subset_adjoin
    refine ⟨f a, Finset.mem_coe.2 (Finset.mem_image_of_mem f ha), ?_⟩
    simp only [map_div₀, fracMap_alg]
  | algebraMap r =>
    rw [fracMap_alg]
    exact Subalgebra.algebraMap_mem _ _
  | add y w _ _ hy hw => rw [map_add]; exact Subalgebra.add_mem _ hy hw
  | mul y w _ _ hy hw => rw [map_mul]; exact Subalgebra.mul_mem _ hy hw

open Classical in
def chartMap (G : Finset D₁) (g : D₁) : chartR G g →ₐ[ℂ] chartR (G.image f) (f g) where
  toFun x := ⟨fracMap f hf x.1, fracMap_mem f hf G g x.1 x.2⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' x y := Subtype.ext (map_mul _ _ _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' x y := Subtype.ext (map_add _ _ _)
  commutes' c := by
    apply Subtype.ext
    change fracMap f hf (algebraMap ℂ (FractionRing D₁) c) = algebraMap ℂ (FractionRing D₂) c
    rw [IsScalarTower.algebraMap_apply ℂ D₁ (FractionRing D₁), fracMap_alg, AlgHom.commutes,
      ← IsScalarTower.algebraMap_apply]

open Classical in
theorem chartMap_val (G : Finset D₁) (g : D₁) (x : chartR G g) :
    (chartMap f hf G g x).1 = fracMap f hf x.1 := rfl

open Classical in
theorem chartMap_injective (G : Finset D₁) (g : D₁) : Function.Injective (chartMap f hf G g) := by
  intro x y h
  apply Subtype.ext
  exact (fracMap f hf).injective (congrArg Subtype.val h)

open Classical in
theorem chartMap_finite [Algebra.FiniteType ℂ D₂] (hfin : f.toRingHom.Finite) (G : Finset D₁) (g : D₁) :
    (chartMap f hf G g).toRingHom.Finite := by
  let _ : Algebra (chartR G g) (chartR (G.image f) (f g)) := (chartMap f hf G g).toRingHom.toAlgebra
  have _ : IsScalarTower ℂ (chartR G g) (chartR (G.image f) (f g)) :=
    IsScalarTower.of_algebraMap_eq (fun c => ((chartMap f hf G g).commutes c).symm)
  let _ : Algebra D₁ D₂ := f.toRingHom.toAlgebra
  have _ : Module.Finite D₁ D₂ := hfin
  have hint : Algebra.IsIntegral (chartR G g) (chartR (G.image f) (f g)) := by
    constructor
    rintro ⟨y, hy⟩
    induction hy using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨a, ha, hya⟩ := hy
      obtain ⟨a', ha', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 ha)
      have hm : algebraMap D₁ (FractionRing D₁) a' / algebraMap D₁ (FractionRing D₁) g ∈ chartR G g :=
        Algebra.subset_adjoin ⟨a', ha', rfl⟩
      convert (isIntegral_algebraMap (R := chartR G g) (A := chartR (G.image f) (f g)) (x := ⟨_, hm⟩)) using 1
      apply Subtype.ext
      change y = fracMap f hf _
      rw [← hya]
      simp only [map_div₀, fracMap_alg]
    | algebraMap r =>
      have h1 : IsIntegral D₁ r := Algebra.IsIntegral.isIntegral r
      have h2 := IsIntegral.map_of_comp_eq (algebraMap D₁ (chartR G g)) (algebraMap D₂ (chartR (G.image f) (f g)))
        (by
          apply RingHom.ext
          intro x
          apply Subtype.ext
          change fracMap f hf (algebraMap D₁ (FractionRing D₁) x) = algebraMap D₂ (FractionRing D₂) (f x)
          exact fracMap_alg f hf x) h1
      exact h2
    | add y w hy hw ihy ihw =>
      exact IsIntegral.add ihy ihw
    | mul y w hy hw ihy ihw =>
      exact IsIntegral.mul ihy ihw
  have _ : Algebra.FiniteType ℂ (chartR (G.image f) (f g)) := finiteType_chartRing_complex _ _
  have _ : Algebra.FiniteType (chartR G g) (chartR (G.image f) (f g)) :=
    Algebra.FiniteType.of_restrictScalars_finiteType ℂ _ _
  exact Algebra.IsIntegral.finite

end map

end MinimalPrimeReduction
end UniformisedCompactification
end
end
section
open Filter Topology MvPolynomial
noncomputable section
namespace UniformisedCompactification
namespace MinimalPrimeReduction

section ch
variable {B : Type} [CommRing B] [Algebra ℂ B] (G : Finset B) (p : Ideal B) [p.IsPrime]

open Classical in
abbrev chartB (g : B) : Subalgebra (B ⧸ p) (FractionRing (B ⧸ p)) :=
  chartR (G.image (Ideal.Quotient.mk p)) (Ideal.Quotient.mk p g)

def toBlowupChart (g : B) : B →ₐ[ℂ] chartB G p g :=
  (IsScalarTower.toAlgHom ℂ (B ⧸ p) (chartB G p g)).comp (Ideal.Quotient.mkₐ ℂ p)

theorem toBlowupChart_val (g x : B) : (toBlowupChart G p g x).1 = algebraMap (B ⧸ p) (FractionRing (B ⧸ p)) (Ideal.Quotient.mk p x) :=
  rfl

end ch

theorem extChar {R : Type} [CommRing R] [Algebra ℂ R] (w : R) (χ : R →ₐ[ℂ] ℂ) (hχ : χ w ≠ 0) :
    ∃ χ' : Localization.Away w →ₐ[ℂ] ℂ, χ'.comp (IsScalarTower.toAlgHom ℂ R (Localization.Away w)) = χ := by
  let l : Localization.Away w →+* ℂ := IsLocalization.Away.lift w (g := (χ : R →+* ℂ)) (Ne.isUnit hχ)
  have hl : ∀ r : R, l (algebraMap R _ r) = χ r := fun r => IsLocalization.Away.lift_eq w _ r
  refine ⟨{ l with commutes' := fun c => ?_ }, ?_⟩
  · change l (algebraMap ℂ (Localization.Away w) c) = algebraMap ℂ ℂ c
    rw [IsScalarTower.algebraMap_apply ℂ R (Localization.Away w), hl, AlgHom.commutes]
  · ext r
    exact hl r

section st
variable {B B' : Type} [CommRing B] [Algebra ℂ B] [CommRing B'] [Algebra ℂ B'] (G : Finset B)
  (φ : B →ₐ[ℂ] B') (q : Ideal B') [q.IsPrime]

abbrev quotMapQ : B ⧸ q.comap φ →ₐ[ℂ] B' ⧸ q := Ideal.quotientMapₐ q φ le_rfl

theorem quotMapQ_inj : Function.Injective (quotMapQ φ q) :=
  Ideal.quotientMap_injective (f := (φ : B →+* B'))

theorem quotMapQ_finite (hφ : φ.toRingHom.Finite) : (quotMapQ φ q).toRingHom.Finite := by
  apply RingHom.Finite.of_comp_finite (f := Ideal.Quotient.mk (q.comap φ))
  have e : (quotMapQ φ q).toRingHom.comp (Ideal.Quotient.mk (q.comap φ)) =
      (Ideal.Quotient.mk q).comp φ.toRingHom := RingHom.ext fun x => rfl
  rw [e]
  exact RingHom.Finite.comp (RingHom.Finite.of_surjective _ Ideal.Quotient.mk_surjective) hφ

open Classical in
theorem imgEq : (G.image (Ideal.Quotient.mk (q.comap φ))).image (quotMapQ φ q) =
    G.image (fun x => Ideal.Quotient.mk q (φ x)) := by
  rw [Finset.image_image]; rfl

end st

theorem decay_blowupChartEtaleData_unfold {B R B' : Type} [CommRing B] [Algebra ℂ B] [CommRing R] [Algebra ℂ R] [CommRing B'] [Algebra ℂ B']
    (G : Finset B) (lam : B →ₐ[ℂ] R) (g : B) (hg : g ∈ G) (e D : ℕ)
    (P : MvPolynomial (Fin (e + 1)) ℂ →ₐ[ℂ] R) (η : MvPolynomial (Fin (e + 1)) ℂ)
    (hfin : P.toRingHom.Finite) (hmon : (finSuccEquiv ℂ e η).Monic) (hdvd : lam g ∣ P η)
    (het : (Localization.awayMap P.toRingHom η).Etale)
    (hcard : ∀ c : Fin (e + 1) → ℂ, {χ : R →ₐ[ℂ] ℂ | ∀ i, χ (P (X i)) = c i}.Finite ∧
      {χ : R →ₐ[ℂ] ℂ | ∀ i, χ (P (X i)) = c i}.ncard ≤ D) (φ : B →ₐ[ℂ] B') (b z : B')
    (hdec : (mkNData G lam g hg e D P η hfin hmon hdvd het hcard).Dec φ b z)
    (x' : ℕ → (B' →ₐ[ℂ] ℂ)) (x : ℕ → (Localization.Away (P η) →ₐ[ℂ] ℂ)) (χ : B' →ₐ[ℂ] ℂ)
    (c : Fin (e + 1) → ℂ) (s : ℕ → ℂ)
    (h1 : ∀ n, (x n).comp ((IsScalarTower.toAlgHom ℂ R (Localization.Away (P η))).comp lam) = (x' n).comp φ)
    (h2 : ∀ n i, x n (algebraMap R (Localization.Away (P η)) (P (X i))) = (c + Pi.single 0 (s n) : Fin (e + 1) → ℂ) i)
    (h3 : ∀ n, s n ≠ 0) (h4 : Tendsto s atTop (𝓝 0)) (h5 : ∀ y, Tendsto (fun n => x' n y) atTop (𝓝 (χ y)))
    (h6 : ∀ g ∈ G, χ (φ g) = 0) (h7 : χ b ≠ 0) :
    ∃ (C : ℝ) (ψ : ℕ → ℕ), StrictMono ψ ∧
      ∀ n, ‖x' (ψ n) z‖ ≤ C * ‖s (ψ n)‖ ^ (2 * (finSuccEquiv ℂ e η).natDegree) :=
  hdec x' x χ c s h1 h2 h3 h4 h5 h6 h7

end MinimalPrimeReduction
end UniformisedCompactification
end
end
section
open Filter Topology MvPolynomial
noncomputable section
namespace UniformisedCompactification
namespace MinimalPrimeReduction

variable {B B' : Type} [CommRing B] [Algebra ℂ B] [CommRing B'] [Algebra ℂ B'] (G : Finset B)
  (φ : B →ₐ[ℂ] B') (q : Ideal B') [q.IsPrime]

set_option maxHeartbeats 1000000 in
open Classical in
theorem chartStep (hCore : Core) (hA : IntegralOfBoundedOnLines) (hP : FiniteMapsAreProper) [Algebra.FiniteType ℂ B'] (hφ : φ.toRingHom.Finite)
    (b z : B') (g : B) (hgG : g ∈ G) (hgq : φ g ∉ q) (e D : ℕ)
    (P : MvPolynomial (Fin (e + 1)) ℂ →ₐ[ℂ] chartB G (q.comap φ) g) (η : MvPolynomial (Fin (e + 1)) ℂ)
    (hinj : Function.Injective P) (hfin : P.toRingHom.Finite) (hmon : (finSuccEquiv ℂ e η).Monic)
    (hdvd : toBlowupChart G (q.comap φ) g g ∣ P η) (het : (Localization.awayMap P.toRingHom η).Etale)
    (hcard : ∀ c : Fin (e + 1) → ℂ, {χ : chartB G (q.comap φ) g →ₐ[ℂ] ℂ | ∀ i, χ (P (X i)) = c i}.Finite ∧
      {χ : chartB G (q.comap φ) g →ₐ[ℂ] ℂ | ∀ i, χ (P (X i)) = c i}.ncard ≤ D)
    (hdec : (mkNData G (toBlowupChart G (q.comap φ) g) g hgG e D P η hfin hmon hdvd (by exact het) hcard).Dec φ b z) :
    ∃ m : ℕ, IsIntegral (Algebra.adjoin (B' ⧸ q) ((fun x => algebraMap (B' ⧸ q) (FractionRing (B' ⧸ q)) x /
          algebraMap (B' ⧸ q) (FractionRing (B' ⧸ q)) (Ideal.Quotient.mk q (φ g))) ''
          ((G.image fun x => Ideal.Quotient.mk q (φ x) : Finset (B' ⧸ q)) : Set (B' ⧸ q))))
        (algebraMap (B' ⧸ q) (FractionRing (B' ⧸ q)) (Ideal.Quotient.mk q b ^ m * Ideal.Quotient.mk q z) /
          algebraMap (B' ⧸ q) (FractionRing (B' ⧸ q)) (Ideal.Quotient.mk q (φ g)) ^ 2) := by
  rw [← imgEq G φ q]
  set G1 := G.image (Ideal.Quotient.mk (q.comap φ)) with hG1
  set g1 := Ideal.Quotient.mk (q.comap φ) g with hg1
  change ∃ m : ℕ, IsIntegral (chartR (G1.image (quotMapQ φ q)) (quotMapQ φ q g1))
    (algebraMap (B' ⧸ q) (FractionRing (B' ⧸ q)) (Ideal.Quotient.mk q b ^ m * Ideal.Quotient.mk q z) /
      algebraMap (B' ⧸ q) (FractionRing (B' ⧸ q)) (quotMapQ φ q g1) ^ 2)
  have _ : Algebra.FiniteType ℂ (B' ⧸ q) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℂ q) (Ideal.Quotient.mkₐ_surjective ℂ q)
  set ι := chartMap (quotMapQ φ q) (quotMapQ_inj φ q) G1 g1 with hι
  have hιinj : Function.Injective ι := chartMap_injective _ _ _ _
  have hιfin : ι.toRingHom.Finite := chartMap_finite _ _ (quotMapQ_finite φ q hφ) _ _
  obtain ⟨c₀, hc₀⟩ := hdvd
  have hgq' : algebraMap (B' ⧸ q) (FractionRing (B' ⧸ q)) (quotMapQ φ q g1) ≠ 0 := by
    rw [Ne, IsFractionRing.to_map_eq_zero_iff]
    exact fun h0 => hgq (Ideal.Quotient.eq_zero_iff_mem.1 h0)
  have hιγ : (ι (toBlowupChart G (q.comap φ) g g)).1 = algebraMap (B' ⧸ q) (FractionRing (B' ⧸ q)) (quotMapQ φ q g1) :=
    fracMap_alg _ _ _
  have hη0 : η ≠ 0 := by
    rintro rfl
    exact hmon.ne_zero (map_zero _)
  have hw : (ι (P η)).1 ≠ 0 := by
    intro h0
    have : ι (P η) = 0 := Subtype.ext h0
    exact hη0 ((hιinj.comp hinj) (by simpa using this))
  obtain ⟨m, d, a, heq⟩ := hCore hA hP (chartB G (q.comap φ) g) (chartR (G1.image (quotMapQ φ q)) (quotMapQ φ q g1)) ι e P η
    (toBlowupChart G (q.comap φ) g g) c₀ (algebraMap (B' ⧸ q) _ (Ideal.Quotient.mk q b))
    (algebraMap (B' ⧸ q) _ (Ideal.Quotient.mk q z)) (hιinj.comp hinj) (RingHom.Finite.comp hιfin hfin) hmon hc₀
    (by
      intro x χ c s hx0 hxc hs0 hs hconv hγ hb
      have hext : ∀ n, ∃ χ' : Localization.Away (P η) →ₐ[ℂ] ℂ,
          χ'.comp (IsScalarTower.toAlgHom ℂ _ (Localization.Away (P η))) = (x n).comp ι :=
        fun n => extChar (P η) ((x n).comp ι) (hx0 n)
      choose xT hxT using hext
      exact decay_blowupChartEtaleData_unfold G _ g hgG e D P η hfin hmon _ _ hcard φ b z hdec (fun n => ((x n).comp (IsScalarTower.toAlgHom ℂ (B' ⧸ q) _)).comp (Ideal.Quotient.mkₐ ℂ q)) xT
        ((χ.comp (IsScalarTower.toAlgHom ℂ (B' ⧸ q) _)).comp (Ideal.Quotient.mkₐ ℂ q)) c s
        (fun n => by
          rw [← AlgHom.comp_assoc, hxT n]
          ext y
          simp only [AlgHom.comp_apply]
          congr 1
          exact Subtype.ext (fracMap_alg _ _ _))
        (fun n i => by
          exact (DFunLike.congr_fun (hxT n) (P (X i))).trans (hxc n i))
        hs0 hs (fun y => hconv _)
        (fun g' hg' => by
          have hr : algebraMap (B' ⧸ q) (FractionRing (B' ⧸ q)) (quotMapQ φ q (Ideal.Quotient.mk _ g')) /
              algebraMap (B' ⧸ q) (FractionRing (B' ⧸ q)) (quotMapQ φ q g1) ∈ chartR (G1.image (quotMapQ φ q)) (quotMapQ φ q g1) :=
            Algebra.subset_adjoin ⟨_, Finset.mem_coe.2 (Finset.mem_image_of_mem _
              (Finset.mem_image_of_mem _ hg')), rfl⟩
          have e1 : algebraMap (B' ⧸ q) (chartR (G1.image (quotMapQ φ q)) (quotMapQ φ q g1)) (Ideal.Quotient.mk q (φ g')) =
              ι (toBlowupChart G (q.comap φ) g g) * ⟨_, hr⟩ := by
            apply Subtype.ext
            change algebraMap (B' ⧸ q) (FractionRing (B' ⧸ q)) (Ideal.Quotient.mk q (φ g')) =
              (ι (toBlowupChart G (q.comap φ) g g)).1 * (algebraMap (B' ⧸ q) (FractionRing (B' ⧸ q))
                (quotMapQ φ q (Ideal.Quotient.mk _ g')) / algebraMap (B' ⧸ q) (FractionRing (B' ⧸ q)) (quotMapQ φ q g1))
            rw [hιγ, mul_div_cancel₀ _ hgq']
            rfl
          change χ (algebraMap (B' ⧸ q) _ (Ideal.Quotient.mk q (φ g'))) = 0
          rw [e1, map_mul, hγ, zero_mul])
        hb)
  refine ⟨m, ?_⟩
  have key := intOfEq (K := FractionRing (B' ⧸ q)) (ι (P η))
    (algebraMap (B' ⧸ q) _ (Ideal.Quotient.mk q b) ^ m * algebraMap (B' ⧸ q) _ (Ideal.Quotient.mk q z) * ι c₀ ^ 2)
    hw d (fun i => ι (P (a i))) (by simpa only [map_mul, map_pow, mul_assoc] using heq)
  have hw' : algebraMap (chartR (G1.image (quotMapQ φ q)) (quotMapQ φ q g1)) (FractionRing (B' ⧸ q)) (ι (P η)) ≠ 0 := hw
  have hιγ' : algebraMap (chartR (G1.image (quotMapQ φ q)) (quotMapQ φ q g1)) (FractionRing (B' ⧸ q))
      (ι (toBlowupChart G (q.comap φ) g g)) = algebraMap (B' ⧸ q) (FractionRing (B' ⧸ q)) (quotMapQ φ q g1) := hιγ
  have hbz : ∀ y, algebraMap (chartR (G1.image (quotMapQ φ q)) (quotMapQ φ q g1)) (FractionRing (B' ⧸ q))
      (algebraMap (B' ⧸ q) (chartR (G1.image (quotMapQ φ q)) (quotMapQ φ q g1)) y) =
      algebraMap (B' ⧸ q) (FractionRing (B' ⧸ q)) y := fun y => (IsScalarTower.algebraMap_apply _ _ _ y).symm
  have hPη : algebraMap (chartR (G1.image (quotMapQ φ q)) (quotMapQ φ q g1)) (FractionRing (B' ⧸ q)) (ι (P η)) =
      algebraMap (B' ⧸ q) (FractionRing (B' ⧸ q)) (quotMapQ φ q g1) *
        algebraMap (chartR (G1.image (quotMapQ φ q)) (quotMapQ φ q g1)) (FractionRing (B' ⧸ q)) (ι c₀) := by
    rw [← hιγ', ← map_mul, ← map_mul, ← hc₀]
  have hc0 : algebraMap (chartR (G1.image (quotMapQ φ q)) (quotMapQ φ q g1)) (FractionRing (B' ⧸ q)) (ι c₀) ≠ 0 := by
    intro h0
    apply hw'
    rw [hPη, h0, mul_zero]
  have e : algebraMap (B' ⧸ q) (FractionRing (B' ⧸ q)) (Ideal.Quotient.mk q b ^ m * Ideal.Quotient.mk q z) /
      algebraMap (B' ⧸ q) (FractionRing (B' ⧸ q)) (quotMapQ φ q g1) ^ 2 =
      algebraMap (chartR (G1.image (quotMapQ φ q)) (quotMapQ φ q g1)) (FractionRing (B' ⧸ q))
        (algebraMap (B' ⧸ q) _ (Ideal.Quotient.mk q b) ^ m * algebraMap (B' ⧸ q) _ (Ideal.Quotient.mk q z) *
          ι c₀ ^ 2) /
      algebraMap (chartR (G1.image (quotMapQ φ q)) (quotMapQ φ q g1)) (FractionRing (B' ⧸ q)) (ι (P η)) ^ 2 := by
    rw [hPη]
    simp only [map_mul, map_pow, hbz]
    field_simp
  rw [e]
  exact key

end MinimalPrimeReduction
end UniformisedCompactification
end
end
section
open Filter Topology MvPolynomial
noncomputable section
namespace UniformisedCompactification
namespace MinimalPrimeReduction

section unit
variable {B B' : Type} [CommRing B] [Algebra ℂ B] [CommRing B'] [Algebra ℂ B'] (G : Finset B)
  (φ : B →ₐ[ℂ] B') (q : Ideal B') [q.IsPrime]

open Classical in
theorem unitStep (b z : B') (g : B) (hu : IsUnit (toBlowupChart G (q.comap φ) g g)) :
    ∃ m : ℕ, IsIntegral (Algebra.adjoin (B' ⧸ q) ((fun x => algebraMap (B' ⧸ q) (FractionRing (B' ⧸ q)) x /
          algebraMap (B' ⧸ q) (FractionRing (B' ⧸ q)) (Ideal.Quotient.mk q (φ g))) ''
          ((G.image fun x => Ideal.Quotient.mk q (φ x) : Finset (B' ⧸ q)) : Set (B' ⧸ q))))
        (algebraMap (B' ⧸ q) (FractionRing (B' ⧸ q)) (Ideal.Quotient.mk q b ^ m * Ideal.Quotient.mk q z) /
          algebraMap (B' ⧸ q) (FractionRing (B' ⧸ q)) (Ideal.Quotient.mk q (φ g)) ^ 2) := by
  rw [← imgEq G φ q]
  set G1 := G.image (Ideal.Quotient.mk (q.comap φ)) with hG1
  set g1 := Ideal.Quotient.mk (q.comap φ) g with hg1
  change ∃ m : ℕ, IsIntegral (chartR (G1.image (quotMapQ φ q)) (quotMapQ φ q g1))
    (algebraMap (B' ⧸ q) (FractionRing (B' ⧸ q)) (Ideal.Quotient.mk q b ^ m * Ideal.Quotient.mk q z) /
      algebraMap (B' ⧸ q) (FractionRing (B' ⧸ q)) (quotMapQ φ q g1) ^ 2)
  set ι := chartMap (quotMapQ φ q) (quotMapQ_inj φ q) G1 g1 with hι
  obtain ⟨u, hu⟩ := hu.exists_right_inv
  have hιγ : algebraMap (chartR (G1.image (quotMapQ φ q)) (quotMapQ φ q g1)) (FractionRing (B' ⧸ q))
      (ι (toBlowupChart G (q.comap φ) g g)) = algebraMap (B' ⧸ q) (FractionRing (B' ⧸ q)) (quotMapQ φ q g1) :=
    fracMap_alg _ (quotMapQ_inj φ q) _
  have h1 : algebraMap (B' ⧸ q) (FractionRing (B' ⧸ q)) (quotMapQ φ q g1) *
      algebraMap (chartR (G1.image (quotMapQ φ q)) (quotMapQ φ q g1)) (FractionRing (B' ⧸ q)) (ι u) = 1 := by
    rw [← hιγ, ← map_mul, ← map_mul, hu, map_one, map_one]
  have hbz : ∀ y, algebraMap (chartR (G1.image (quotMapQ φ q)) (quotMapQ φ q g1)) (FractionRing (B' ⧸ q))
      (algebraMap (B' ⧸ q) (chartR (G1.image (quotMapQ φ q)) (quotMapQ φ q g1)) y) =
      algebraMap (B' ⧸ q) (FractionRing (B' ⧸ q)) y := fun y => (IsScalarTower.algebraMap_apply _ _ _ y).symm
  refine ⟨0, ?_⟩
  have e : algebraMap (B' ⧸ q) (FractionRing (B' ⧸ q)) (Ideal.Quotient.mk q b ^ 0 * Ideal.Quotient.mk q z) /
      algebraMap (B' ⧸ q) (FractionRing (B' ⧸ q)) (quotMapQ φ q g1) ^ 2 =
      algebraMap (chartR (G1.image (quotMapQ φ q)) (quotMapQ φ q g1)) (FractionRing (B' ⧸ q))
        (algebraMap (B' ⧸ q) _ (Ideal.Quotient.mk q z) * ι u ^ 2) := by
    rw [pow_zero, one_mul, map_mul, map_pow, hbz, eq_inv_of_mul_eq_one_right h1, div_eq_mul_inv, inv_pow]
  rw [e]
  exact isIntegral_algebraMap

end unit

section idx
variable {B : Type} [CommRing B] [Algebra ℂ B]

def MinimalPrimeEquationIndex (G : Finset B) : Type := {x : Ideal B × B // x.1 ∈ minimalPrimes B ∧ x.2 ∈ G ∧ x.2 ∉ x.1}

instance idxPrime {G : Finset B} (x : MinimalPrimeEquationIndex G) : x.1.1.IsPrime := x.2.1.1.1

theorem idx_finite [IsNoetherianRing B] (G : Finset B) : Finite (MinimalPrimeEquationIndex G) := by
  have : Finite (minimalPrimes B) := (minimalPrimes.finite_of_isNoetherianRing B).to_subtype
  refine Finite.of_injective (fun x : MinimalPrimeEquationIndex G => ((⟨x.1.1, x.2.1⟩ : minimalPrimes B), (⟨x.1.2, x.2.2.1⟩ : G))) ?_
  intro x y h
  simp only [Prod.mk.injEq, Subtype.mk.injEq] at h
  exact Subtype.ext (Prod.ext h.1 h.2)

theorem toBlowupChart_ne_zero {G : Finset B} (x : MinimalPrimeEquationIndex G) : toBlowupChart G x.1.1 x.1.2 x.1.2 ≠ 0 := by
  intro h0
  have h1 : (toBlowupChart G x.1.1 x.1.2 x.1.2).1 = 0 := by rw [h0]; rfl
  rw [toBlowupChart_val, IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem] at h1
  exact x.2.2.2 h1

end idx

def NoethD (A : Type) [CommRing A] [Algebra ℂ A] (g : A) : Prop :=
  ∃ (e D : ℕ) (P : MvPolynomial (Fin (e + 1)) ℂ →ₐ[ℂ] A) (η : MvPolynomial (Fin (e + 1)) ℂ),
    Function.Injective P ∧ P.toRingHom.Finite ∧ (finSuccEquiv ℂ e η).Monic ∧ g ∣ P η ∧
    (Localization.awayMap P.toRingHom η).Etale ∧
    ∀ c : Fin (e + 1) → ℂ, {χ : A →ₐ[ℂ] ℂ | ∀ i, χ (P (X i)) = c i}.Finite ∧
      {χ : A →ₐ[ℂ] ℂ | ∀ i, χ (P (X i)) = c i}.ncard ≤ D

set_option maxHeartbeats 1000000 in
theorem chartInt_of (hCore : Core) : ChartInt := by
  intro hA hP hN B _ _ _ G hG
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing ℂ B
  have hfI := idx_finite G
  have hH : ∀ x : {x : MinimalPrimeEquationIndex G // ¬ IsUnit (toBlowupChart G x.1.1 x.1.2 x.1.2)},
      NoethD (chartB G x.1.1.1 x.1.1.2) (toBlowupChart G x.1.1.1 x.1.1.2 x.1.1.2) := by
    intro x
    have : Algebra.FiniteType ℂ (B ⧸ x.1.1.1) :=
      Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℂ x.1.1.1) (Ideal.Quotient.mkₐ_surjective ℂ _)
    have : Algebra.FiniteType ℂ (chartB G x.1.1.1 x.1.1.2) := finiteType_chartRing_complex _ _
    exact (hN (chartB G x.1.1.1 x.1.1.2) (toBlowupChart G x.1.1.1 x.1.1.2 x.1.1.2) (toBlowupChart_ne_zero x.1)).resolve_left x.2
  choose e D P η hinj hfin hmon hdvd het hcard using hH
  refine ⟨{x : MinimalPrimeEquationIndex G // ¬ IsUnit (toBlowupChart G x.1.1 x.1.2 x.1.2)}, inferInstance, fun x => mkNData G (toBlowupChart G x.1.1.1 x.1.1.2)
    x.1.1.2 x.1.2.2.1 (e x) (D x) (P x) (η x) (hfin x) (hmon x) (hdvd x) (het x) (hcard x), ?_⟩
  intro B' _ _ _ φ b z hφ hmin hdec q _ hq g hg hgq
  let _ : Algebra B B' := φ.toRingHom.toAlgebra
  have _ : IsScalarTower ℂ B B' := IsScalarTower.of_algebraMap_eq (fun x => (φ.commutes x).symm)
  have _ : Module.Finite B B' := hφ
  have _ : Algebra.FiniteType ℂ B' := Algebra.FiniteType.trans (S := B) inferInstance inferInstance
  have hgq' : g ∉ q.comap φ := fun h => hgq (Ideal.mem_comap.1 h)
  let x₀ : MinimalPrimeEquationIndex G := ⟨(q.comap φ, g), hmin q hq, hg, hgq'⟩
  by_cases hu : IsUnit (toBlowupChart G (q.comap φ) g g)
  · exact unitStep G φ q b z g hu
  · let x : {x : MinimalPrimeEquationIndex G // ¬ IsUnit (toBlowupChart G x.1.1 x.1.2 x.1.2)} := ⟨x₀, hu⟩
    exact chartStep G φ q hCore hA hP hφ b z g hg hgq (e x) (D x) (P x) (η x) (hinj x) (hfin x) (hmon x)
      (hdvd x) (het x) (hcard x) (hdec x)

theorem ringTheoreticFiniteness_of_core (hCore : Core) : RingTheoreticFiniteness := ringTheoreticFiniteness_of_chartInt (chartInt_of hCore)

end MinimalPrimeReduction
end UniformisedCompactification
end
end
section
open Filter Topology MvPolynomial
noncomputable section
namespace UniformisedCompactification
namespace MinimalPrimeReduction

theorem polyLow {e : ℕ} (η : MvPolynomial (Fin (e + 1)) ℂ) (hmon : (finSuccEquiv ℂ e η).Monic)
    (c : Fin (e + 1) → ℂ) : ∃ κ > 0, ∃ δ > 0, ∀ s : ℂ, ‖s‖ < δ →
      κ * ‖s‖ ^ (finSuccEquiv ℂ e η).natDegree ≤ ‖eval (c + Pi.single 0 s) η‖ := by
  set h : Polynomial ℂ := (finSuccEquiv ℂ e η).map (eval (Fin.tail c)) with hh
  have hev : ∀ s : ℂ, eval (c + Pi.single 0 s) η = h.eval (c 0 + s) := by
    intro s
    have e1 : c + Pi.single 0 s = (Fin.cons (c 0 + s) (Fin.tail c) : Fin (e + 1) → ℂ) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · simp [Fin.tail]
    rw [e1, eval_eq_eval_mv_eval']
  have hmon' : h.Monic := hmon.map _
  have hdeg : h.natDegree = (finSuccEquiv ℂ e η).natDegree := hmon.natDegree_map _
  have hne : h ≠ 0 := hmon'.ne_zero
  obtain ⟨r, hr, hndvd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd h hne (c 0)
  set k := Polynomial.rootMultiplicity (c 0) h
  have hr0 : r.eval (c 0) ≠ 0 := by
    intro h0
    exact hndvd (Polynomial.dvd_iff_isRoot.2 h0)
  have hrne : r ≠ 0 := by rintro rfl; exact hr0 (by simp)
  have hk : k ≤ (finSuccEquiv ℂ e η).natDegree := by
    rw [← hdeg, hr, Polynomial.natDegree_mul (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)) hrne,
      Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C]
    omega
  have hpos : 0 < ‖r.eval (c 0)‖ / 2 := by positivity
  obtain ⟨δ₁, hδ₁, hδ⟩ := Metric.continuous_iff.1 r.continuous (c 0) _ hpos
  refine ⟨‖r.eval (c 0)‖ / 2, hpos, min δ₁ 1, lt_min hδ₁ one_pos, fun s hs => ?_⟩
  have hs1 : ‖s‖ < δ₁ := lt_of_lt_of_le hs (min_le_left _ _)
  have hs2 : ‖s‖ ≤ 1 := (lt_of_lt_of_le hs (min_le_right _ _)).le
  have hrs : ‖r.eval (c 0)‖ / 2 ≤ ‖r.eval (c 0 + s)‖ := by
    have := hδ (c 0 + s) (by simpa [dist_eq_norm] using hs1)
    rw [dist_eq_norm] at this
    have h3 := norm_sub_norm_le (r.eval (c 0)) (r.eval (c 0 + s))
    rw [norm_sub_rev] at this
    linarith
  rw [hev, hr, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, add_sub_cancel_left, norm_mul, norm_pow]
  calc ‖r.eval (c 0)‖ / 2 * ‖s‖ ^ (finSuccEquiv ℂ e η).natDegree
      ≤ ‖r.eval (c 0)‖ / 2 * ‖s‖ ^ k :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (norm_nonneg _) hs2 hk) hpos.le
    _ ≤ ‖s‖ ^ k * ‖r.eval (c 0 + s)‖ := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left hrs (by positivity)

theorem charEval {D : Type} [CommRing D] [Algebra ℂ D] {σ : Type} (P : MvPolynomial σ ℂ →ₐ[ℂ] D)
    (χ : D →ₐ[ℂ] ℂ) (p : MvPolynomial σ ℂ) : χ (P p) = eval (fun i => χ (P (X i))) p := by
  have h := congrArg (fun f : MvPolynomial σ ℂ →ₐ[ℂ] ℂ => f p) (aeval_unique (χ.comp P))
  simp only [AlgHom.comp_apply] at h
  rw [h]
  rfl

theorem finishLem (a g : ℕ → ℝ) (N : ℕ → ℕ) (hN : ∀ n, n ≤ N n) (ha : ∀ n, 0 < a n)
    (hg : ∀ n, (N n : ℝ) * a n < g n) (C : ℝ) (r : ℕ → ℕ) (hr : StrictMono r)
    (hev : ∀ᶠ n in atTop, g (r n) ≤ C * a (r n)) : False := by
  obtain ⟨n, h1, h2⟩ := (hev.and (eventually_ge_atTop (⌈C⌉₊ + 1))).exists
  have h3 : (N (r n) : ℝ) < C := by
    have := lt_of_lt_of_le (hg (r n)) h1
    exact lt_of_mul_lt_mul_right this (ha (r n)).le
  have h4 : (⌈C⌉₊ + 1 : ℝ) ≤ N (r n) := by
    have : ⌈C⌉₊ + 1 ≤ N (r n) := le_trans h2 (le_trans (hr.id_le n) (hN (r n)))
    exact_mod_cast this
  have h5 := Nat.le_ceil C
  linarith

theorem evBound {D : Type} [CommRing D] [Algebra ℂ D] (w : ℕ → (D →ₐ[ℂ] ℂ)) (χ : D →ₐ[ℂ] ℂ) (y : D)
    (h : Tendsto (fun n => w n y) atTop (𝓝 (χ y))) : ∀ᶠ n in atTop, ‖w n y‖ ≤ ‖χ y‖ + 1 :=
  (h.norm.eventually_lt_const (lt_add_one ‖χ y‖)).mono fun _ h => h.le

end MinimalPrimeReduction
end UniformisedCompactification
end
end
section
open Filter Topology MvPolynomial
noncomputable section
namespace UniformisedCompactification
namespace MinimalPrimeReduction

section cases
variable {D : Type} [CommRing D] [Algebra ℂ D] {e : ℕ} (P' : MvPolynomial (Fin (e + 1)) ℂ →ₐ[ℂ] D)
  (η : MvPolynomial (Fin (e + 1)) ℂ) (γ c₀ b z : D) (hPη : P' η = γ * c₀)
  (w : ℕ → (D →ₐ[ℂ] ℂ)) (χ : D →ₐ[ℂ] ℂ) (hconv : ∀ y, Tendsto (fun n => w n y) atTop (𝓝 (χ y)))
include hPη hconv

theorem caseA (m : ℕ) (hγ : χ γ ≠ 0) :
    ∃ C : ℝ, ∀ᶠ n in atTop, ‖w n (b ^ m * z * c₀ ^ 2)‖ ≤ C * ‖w n (P' η)‖ ^ 2 := by
  have hpos : 0 < ‖χ γ‖ := norm_pos_iff.2 hγ
  have hge : ∀ᶠ n in atTop, ‖χ γ‖ / 2 < ‖w n γ‖ := (hconv γ).norm.eventually_const_lt (half_lt_self hpos)
  refine ⟨(‖χ b‖ + 1) ^ m * (‖χ z‖ + 1) / (‖χ γ‖ / 2) ^ 2, ?_⟩
  filter_upwards [hge, evBound w χ b (hconv b), evBound w χ z (hconv z)] with n h1 h2 h3
  rw [hPη]
  simp only [map_mul, map_pow, norm_mul, norm_pow]
  have h4 : (‖χ γ‖ / 2) ^ 2 ≤ ‖w n γ‖ ^ 2 := pow_le_pow_left₀ (by positivity) h1.le 2
  have h5 : ‖w n b‖ ^ m * ‖w n z‖ ≤ (‖χ b‖ + 1) ^ m * (‖χ z‖ + 1) := by gcongr
  have h6 : (‖χ b‖ + 1) ^ m * (‖χ z‖ + 1) ≤
      (‖χ b‖ + 1) ^ m * (‖χ z‖ + 1) / (‖χ γ‖ / 2) ^ 2 * ‖w n γ‖ ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left h4 (by positivity)
  calc ‖w n b‖ ^ m * ‖w n z‖ * ‖w n c₀‖ ^ 2
      ≤ (‖χ b‖ + 1) ^ m * (‖χ z‖ + 1) / (‖χ γ‖ / 2) ^ 2 * ‖w n γ‖ ^ 2 * ‖w n c₀‖ ^ 2 := by
        exact mul_le_mul_of_nonneg_right (h5.trans h6) (by positivity)
    _ = _ := by ring

theorem caseB (hmon : (finSuccEquiv ℂ e η).Monic) (D'' : ℕ)
    (hT4 : ∀ (x : ℕ → (D →ₐ[ℂ] ℂ)) (c : Fin (e + 1) → ℂ) (d : ℕ → ℝ),
      (∀ n i, ‖x n (P' (X i)) - c i‖ ≤ d n) → Tendsto d atTop (𝓝 0) → Tendsto (fun n => x n b) atTop (𝓝 0) →
      ∃ C : ℝ, ∀ᶠ n in atTop, ‖x n b‖ ^ D'' ≤ C * d n)
    (hdec : ∀ (x : ℕ → (D →ₐ[ℂ] ℂ)) (χ : D →ₐ[ℂ] ℂ) (c : Fin (e + 1) → ℂ) (s : ℕ → ℂ), (∀ n, x n (P' η) ≠ 0) →
      (∀ n i, x n (P' (X i)) = (c + Pi.single 0 (s n) : Fin (e + 1) → ℂ) i) → (∀ n, s n ≠ 0) →
      Tendsto s atTop (𝓝 0) → (∀ y, Tendsto (fun n => x n y) atTop (𝓝 (χ y))) → χ γ = 0 → χ b ≠ 0 →
      ∃ (C : ℝ) (ψ : ℕ → ℕ), StrictMono ψ ∧
        ∀ n, ‖x (ψ n) z‖ ≤ C * ‖s (ψ n)‖ ^ (2 * (finSuccEquiv ℂ e η).natDegree))
    (hwη : ∀ n, w n (P' η) ≠ 0) (cl : Fin e → ℂ) (hline : ∀ n j, w n (P' (X j.succ)) = cl j) (hγ : χ γ = 0) :
    ∃ (C : ℝ) (r : ℕ → ℕ), StrictMono r ∧ ∀ᶠ n in atTop,
      ‖w (r n) (b ^ (D'' * (2 * (finSuccEquiv ℂ e η).natDegree)) * z * c₀ ^ 2)‖ ≤ C * ‖w (r n) (P' η)‖ ^ 2 := by
  set K := 2 * (finSuccEquiv ℂ e η).natDegree with hK
  set c' : Fin (e + 1) → ℂ := fun i => χ (P' (X i)) with hc'
  set s : ℕ → ℂ := fun n => w n (P' (X 0)) - c' 0 with hs'
  have hc'succ : ∀ j, c' j.succ = cl j := fun j =>
    tendsto_nhds_unique (hconv _) (by simp only [hline]; exact tendsto_const_nhds)
  have hcoord : ∀ n i, w n (P' (X i)) = (c' + Pi.single 0 (s n) : Fin (e + 1) → ℂ) i := by
    intro n i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [s]
    · simp [hline, hc'succ, Pi.single_eq_of_ne (Fin.succ_ne_zero j)]
  have hχη : χ (P' η) = 0 := by rw [hPη, map_mul, hγ, zero_mul]
  have heval : ∀ n, w n (P' η) = eval (c' + Pi.single 0 (s n)) η := by
    intro n
    rw [charEval, show (fun i => w n (P' (X i))) = (c' + Pi.single 0 (s n) : Fin (e + 1) → ℂ) from
      funext (hcoord n)]
  have hs0 : ∀ n, s n ≠ 0 := by
    intro n h0
    apply hwη n
    rw [heval, h0, Pi.single_zero, add_zero, ← hχη, charEval]
  have hs : Tendsto s atTop (𝓝 0) := by
    have := (hconv (P' (X 0))).sub_const (c' 0)
    simpa [s, c'] using this
  obtain ⟨κ, hκ, δ, hδ, hlow⟩ := polyLow η hmon c'
  have hsδ : ∀ᶠ n in atTop, ‖s n‖ < δ := hs.norm.eventually_lt_const (by simpa using hδ)
  have hlowev : ∀ᶠ n in atTop, ‖s n‖ ^ K ≤ ‖w n (P' η)‖ ^ 2 / κ ^ 2 := hsδ.mono fun n hn => by
    have h1 := hlow (s n) hn
    rw [← heval] at h1
    rw [le_div_iff₀ (by positivity), hK, pow_mul']
    calc (‖s n‖ ^ (finSuccEquiv ℂ e η).natDegree) ^ 2 * κ ^ 2
        = (κ * ‖s n‖ ^ (finSuccEquiv ℂ e η).natDegree) ^ 2 := by ring
      _ ≤ ‖w n (P' η)‖ ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
  by_cases hb : χ b = 0
  · obtain ⟨C₁, hC₁⟩ := hT4 w c' (fun n => ‖s n‖)
      (fun n i => by
        rw [hcoord n i, Pi.add_apply, add_sub_cancel_left]
        refine Fin.cases ?_ (fun j => ?_) i
        · simp
        · simp [Pi.single_eq_of_ne (Fin.succ_ne_zero j)])
      (by simpa using hs.norm) (by rw [← hb]; exact hconv b)
    refine ⟨(max C₁ 0) ^ K * (‖χ z‖ + 1) * (‖χ c₀‖ + 1) ^ 2 / κ ^ 2, id, strictMono_id, ?_⟩
    filter_upwards [hC₁, hlowev, evBound w χ z (hconv z), evBound w χ c₀ (hconv c₀)] with n h1 h2 h3 h4
    simp only [id, map_mul, map_pow, norm_mul, norm_pow]
    have hbK : ‖w n b‖ ^ (D'' * K) ≤ (max C₁ 0) ^ K * ‖s n‖ ^ K := by
      rw [pow_mul, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity)
        (h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))) K
    calc ‖w n b‖ ^ (D'' * K) * ‖w n z‖ * ‖w n c₀‖ ^ 2
        ≤ ((max C₁ 0) ^ K * ‖s n‖ ^ K) * (‖χ z‖ + 1) * (‖χ c₀‖ + 1) ^ 2 := by gcongr
      _ ≤ ((max C₁ 0) ^ K * (‖w n (P' η)‖ ^ 2 / κ ^ 2)) * (‖χ z‖ + 1) * (‖χ c₀‖ + 1) ^ 2 := by gcongr
      _ = _ := by ring
  · obtain ⟨C₂, ψ, hψ, hC₂⟩ := hdec w χ c' s hwη hcoord hs0 hs hconv hγ hb
    refine ⟨(‖χ b‖ + 1) ^ (D'' * K) * max C₂ 0 * (‖χ c₀‖ + 1) ^ 2 / κ ^ 2, ψ, hψ, ?_⟩
    have ht := hψ.tendsto_atTop
    filter_upwards [ht.eventually hlowev, ht.eventually (evBound w χ b (hconv b)),
      ht.eventually (evBound w χ c₀ (hconv c₀))] with n h2 h3 h4
    simp only [map_mul, map_pow, norm_mul, norm_pow]
    have hz : ‖w (ψ n) z‖ ≤ max C₂ 0 * ‖s (ψ n)‖ ^ K :=
      (hC₂ n).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    calc ‖w (ψ n) b‖ ^ (D'' * K) * ‖w (ψ n) z‖ * ‖w (ψ n) c₀‖ ^ 2
        ≤ (‖χ b‖ + 1) ^ (D'' * K) * (max C₂ 0 * ‖s (ψ n)‖ ^ K) * (‖χ c₀‖ + 1) ^ 2 := by gcongr
      _ ≤ (‖χ b‖ + 1) ^ (D'' * K) * (max C₂ 0 * (‖w (ψ n) (P' η)‖ ^ 2 / κ ^ 2)) * (‖χ c₀‖ + 1) ^ 2 := by
        gcongr
      _ = _ := by ring

end cases

end MinimalPrimeReduction
end UniformisedCompactification
end
end
section
open Filter Topology MvPolynomial
noncomputable section
namespace UniformisedCompactification
namespace MinimalPrimeReduction

theorem core : Core := by
  intro hA hP A D _ _ _ _ _ _ ι e P η γ c₀ b z hinj hfin hmon hPη hdec
  set P' : MvPolynomial (Fin (e + 1)) ℂ →ₐ[ℂ] D := ι.comp P with hP'
  have hT := hP (Fin (e + 1)) D P' hfin
  obtain ⟨D'', _, hD''⟩ := hT.2.2.2 b
  have hPη' : P' η = ι γ * ι c₀ := by rw [hP', AlgHom.comp_apply, hPη, map_mul]
  obtain ⟨d, a, hda⟩ := hA e 2 D P' η 1 (b ^ (D'' * (2 * (finSuccEquiv ℂ e η).natDegree)) * z * ι c₀ ^ 2)
    hinj hfin hmon one_ne_zero (by
      intro c R _
      by_contra hcon
      push_neg at hcon
      choose y hyc hyR hy0 hyG using fun n : ℕ => hcon n
      have hR : 0 ≤ R := (norm_nonneg _).trans (hyR 0)
      have hbd : ∀ n i, ‖y n (P' (X i))‖ ≤ R + ∑ j, ‖c j‖ := by
        intro n i
        refine Fin.cases ?_ (fun j => ?_) i
        · exact le_add_of_le_of_nonneg (hyR n) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
        · rw [hyc n j]
          have := Finset.single_le_sum (f := fun j => ‖c j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
          linarith
      obtain ⟨χ, φs, hφs, hconv⟩ := hT.2.1 y _ hbd
      have hend : ∀ (C : ℝ) (r : ℕ → ℕ), StrictMono r → (∀ᶠ n in atTop,
          ‖y (φs (r n)) (b ^ (D'' * (2 * (finSuccEquiv ℂ e η).natDegree)) * z * ι c₀ ^ 2)‖ ≤
            C * ‖y (φs (r n)) (P' η)‖ ^ 2) → False := fun C r hr hev =>
        finishLem (fun n => ‖y (φs n) (P' η)‖ ^ 2)
          (fun n => ‖y (φs n) (b ^ (D'' * (2 * (finSuccEquiv ℂ e η).natDegree)) * z * ι c₀ ^ 2)‖) φs hφs.id_le
          (fun n => pow_pos (norm_pos_iff.2 (hy0 _)) 2) (fun n => hyG (φs n)) C r hr hev
      by_cases hγ : χ (ι γ) = 0
      · obtain ⟨C, r, hr, hev⟩ := caseB P' η (ι γ) (ι c₀) b z hPη' (fun n => y (φs n)) χ hconv hmon D'' hD''
          hdec (fun n => hy0 _) c (fun n j => hyc _ j) hγ
        exact hend C r hr hev
      · obtain ⟨C, hev⟩ := caseA P' η (ι γ) (ι c₀) b z hPη' (fun n => y (φs n)) χ hconv _ hγ
        exact hend C id strictMono_id hev)
  exact ⟨D'' * (2 * (finSuccEquiv ℂ e η).natDegree), d, a, hda⟩

end MinimalPrimeReduction

theorem ringTheoreticFiniteness_holds : RingTheoreticFiniteness := MinimalPrimeReduction.ringTheoreticFiniteness_of_core MinimalPrimeReduction.core

end UniformisedCompactification
end
end
section
namespace UniformisedCompactification
theorem coreC_of₂ (eis : EisensteinSeriesBoundaryValues) (nz : ExistsAdaptedSeries) (arc : CuspFormArcDecay) (aeis : EisensteinSeriesAreSections) (afam : ExistsSectionFamily) (abr : BranchLiftsWithMonodromy) : CoreC :=
  coreC_of' tQA ringTheoreticFiniteness_holds eis nz arc aeis (sectionsAreForms_of_holomorphic piHol') afam alTop' abr algebraicity_integral
end UniformisedCompactification
end
section
open CategoryTheory AlgebraicGeometry MvPolynomial
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂)
open UnitarySimilitudeShimura.AutomorphicAmpleness (ComplexPointsOver In jpA)
noncomputable section
namespace UniformisedCompactification
namespace LocalisationAtInfinity

theorem ext_loc {B : Type} [CommRing B] [Algebra ℂ B] (b : B) (σ : B →ₐ[ℂ] ℂ) (h : σ b ≠ 0) :
    ∃ χ : Localization.Away b →ₐ[ℂ] ℂ, χ.comp (IsScalarTower.toAlgHom ℂ B _) = σ := by
  let χ0 : Localization.Away b →+* ℂ := IsLocalization.Away.lift b (g := σ.toRingHom) (isUnit_iff_ne_zero.2 h)
  have h0 : ∀ x, χ0 (algebraMap B _ x) = σ x := fun x => IsLocalization.Away.lift_eq b _ x
  refine ⟨{ χ0 with commutes' := fun c => ?_ }, AlgHom.ext fun x => h0 x⟩
  change χ0 (algebraMap ℂ (Localization.Away b) c) = algebraMap ℂ ℂ c
  rw [IsScalarTower.algebraMap_apply ℂ B (Localization.Away b), h0, σ.commutes]

theorem comp_inj {B : Type} [CommRing B] [Algebra ℂ B] (b : B) :
    Function.Injective fun χ : Localization.Away b →ₐ[ℂ] ℂ => χ.comp (IsScalarTower.toAlgHom ℂ B _) := by
  intro χ₁ χ₂ h
  have h' : χ₁.toRingHom.comp (algebraMap B _) = χ₂.toRingHom.comp (algebraMap B _) :=
    RingHom.ext fun x => AlgHom.congr_fun h x
  exact AlgHom.coe_ringHom_injective (IsLocalization.ringHom_ext (Submonoid.powers b) h')

theorem fib_loc {B : Type} [CommRing B] [Algebra ℂ B] (b : B) (D : ℕ) (S : Set (B →ₐ[ℂ] ℂ)) (hS : S.Finite)
    (hD : S.ncard ≤ D) (F : Set (Localization.Away b →ₐ[ℂ] ℂ))
    (h : ∀ χ ∈ F, χ.comp (IsScalarTower.toAlgHom ℂ B _) ∈ S) : F.ncard ≤ D :=
  (Set.ncard_le_ncard_of_injOn _ h (fun _ _ _ _ e => comp_inj b e) hS).trans hD

theorem char_eval {n : ℕ} {B : Type} [CommRing B] [Algebra ℂ B] (P : MvPolynomial (Fin n) ℂ →ₐ[ℂ] B)
    (σ : B →ₐ[ℂ] ℂ) (p : MvPolynomial (Fin n) ℂ) : σ (P p) = eval (pointCoordinates₂ P σ) p := by
  have : σ.comp P = aeval (pointCoordinates₂ P σ) := MvPolynomial.algHom_ext fun i => by simp [pointCoordinates₂]
  rw [← coe_aeval_eq_eval, ← this]; rfl

theorem pt_swap {e : ℕ} (k : Fin (e + 1)) (a : Fin (e + 1) → ℂ) (s : ℂ) (l : Fin (e + 1)) :
    ((fun i => a (Equiv.swap 0 k i)) + Pi.single 0 s : Fin (e + 1) → ℂ) (Equiv.swap 0 k l) = Function.update a k (a k + s) l := by
  by_cases hl : l = k
  · subst hl; simp [Equiv.swap_apply_right]
  · have h0 : Equiv.swap 0 k l ≠ 0 := fun h => hl (by
      rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_left] at h; exact h)
    simp [h0, Function.update_of_ne hl, Equiv.swap_apply_self]

variable {Y : SmallScheme₂} {f : Y ⟶ Sp ℂ}

theorem pt_map {W : Y.Opens} (hW : IsAffineOpen W) [Algebra ℂ Γ(Y, W)] (hA : algebraMap ℂ Γ(Y, W) = UnitarySimilitudeShimura.AutomorphicAmpleness.rho f W)
    (T : Type) [CommRing T] [Algebra ℂ T] (lam : Γ(Y, W) →ₐ[ℂ] T) :
    ∃ y : Sp T ⟶ Y, y ≫ f = specMapOfRingHom₂ (algebraMap ℂ T) ∧
      ∀ χ : T →ₐ[ℂ] ℂ, specMapOfRingHom₂ χ.toRingHom ≫ y = (jpA hW hA (χ.comp lam)).1 := by
  refine ⟨Spec.map (CommRingCat.ofHom lam.toRingHom) ≫ hW.fromSpec, ?_, fun χ => ?_⟩
  · rw [Category.assoc, UnitarySimilitudeShimura.AutomorphicAmpleness.fromSpec_f, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    refine RingHom.ext fun c => ?_
    change lam (UnitarySimilitudeShimura.AutomorphicAmpleness.rho f W c) = _
    rw [← hA, lam.commutes]
  · show _ = Spec.map (CommRingCat.ofHom (χ.toRingHom.comp lam.toRingHom)) ≫ hW.fromSpec
    rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]

end LocalisationAtInfinity
end UniformisedCompactification
end
end
section
open MvPolynomial
noncomputable section
namespace UniformisedCompactification
namespace LocalisationAtInfinity

variable {e : ℕ} {B : Type} [CommRing B] [Algebra ℂ B] (P : MvPolynomial (Fin (e + 1)) ℂ →ₐ[ℂ] B)
  (δ : MvPolynomial (Fin (e + 1)) ℂ) (k : Fin (e + 1))

def Psw : MvPolynomial (Fin (e + 1)) ℂ →ₐ[ℂ] B := P.comp (rename (Equiv.swap 0 k))

theorem rename_swap_rename_swap₃ (p : MvPolynomial (Fin (e + 1)) ℂ) : rename (Equiv.swap 0 k) (rename (Equiv.swap 0 k) p) = p := by
  rw [rename_rename, show (⇑(Equiv.swap (0 : Fin (e + 1)) k) ∘ ⇑(Equiv.swap 0 k)) = id from
    funext fun x => Equiv.swap_apply_self _ _ _, rename_id_apply]

theorem swapVariables_finite (hf : P.toRingHom.Finite) : (Psw P k).toRingHom.Finite :=
  RingHom.Finite.comp (g := P.toRingHom) (f := (rename (Equiv.swap (0 : Fin (e + 1)) k)).toRingHom) hf
    (RingHom.Finite.of_surjective _ (renameEquiv ℂ (Equiv.swap (0 : Fin (e + 1)) k)).surjective)

theorem swapVariables_awayMap_etale (het : ∀ x, δ ∣ x → (Localization.awayMap P.toRingHom x).Etale) (x : MvPolynomial (Fin (e + 1)) ℂ)
    (hx : δ ∣ rename (Equiv.swap 0 k) x) : (Localization.awayMap (Psw P k).toRingHom x).Etale :=
  GenericEtaleMonic.away_comp P.toRingHom (rename (Equiv.swap (0 : Fin (e + 1)) k)).toRingHom
    (renameEquiv ℂ (Equiv.swap (0 : Fin (e + 1)) k)).bijective x (het _ hx)

abbrev FinitePointChart₂ : Type := Localization.Away ((Psw P k).toRingHom (rename (Equiv.swap 0 k) δ))

def PTf : MvPolynomial (Fin (e + 1)) ℂ →ₐ[ℂ] FinitePointChart₂ P δ k := (IsScalarTower.toAlgHom ℂ B _).comp (Psw P k)

theorem fin_case (hf : P.toRingHom.Finite) (het : ∀ x, δ ∣ x → (Localization.awayMap P.toRingHom x).Etale) :
    ∃ (D : ℕ) (hη : IsUnit (PTf P δ k (rename (Equiv.swap 0 k) δ))),
      (IsLocalization.Away.lift (S := Localization.Away (rename (Equiv.swap 0 k) δ)) (rename (Equiv.swap 0 k) δ)
        (g := (PTf P δ k).toRingHom) hη).Finite ∧
      (IsLocalization.Away.lift (S := Localization.Away (rename (Equiv.swap 0 k) δ)) (rename (Equiv.swap 0 k) δ)
        (g := (PTf P δ k).toRingHom) hη).Etale ∧
      ∀ c : Fin (e + 1) → ℂ, {χ : FinitePointChart₂ P δ k →ₐ[ℂ] ℂ | ∀ i, χ (PTf P δ k (X i)) = c i}.ncard ≤ D := by
  obtain ⟨D, hD⟩ := GenericEtaleMonic.fibre_bound (Fin (e + 1)) B (Psw P k) (swapVariables_finite P k hf)
  have hη : IsUnit (PTf P δ k (rename (Equiv.swap 0 k) δ)) :=
    IsLocalization.Away.algebraMap_isUnit ((Psw P k).toRingHom (rename (Equiv.swap 0 k) δ))
  have e1 : IsLocalization.Away.lift (S := Localization.Away (rename (Equiv.swap 0 k) δ)) (rename (Equiv.swap 0 k) δ)
      (g := (PTf P δ k).toRingHom) hη = Localization.awayMap (Psw P k).toRingHom (rename (Equiv.swap 0 k) δ) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (rename (Equiv.swap 0 k) δ))
    rw [IsLocalization.Away.lift_comp]
    refine RingHom.ext fun x => ?_
    simp only [Localization.awayMap, IsLocalization.Away.map, RingHom.comp_apply, IsLocalization.map_eq]
    rfl
  refine ⟨D, hη, ?_, ?_, fun c => ?_⟩
  · rw [e1]
    exact RingHom.localization_away_map_finite _ _ _ _ _ _ (swapVariables_finite P k hf)
  · rw [e1]
    exact swapVariables_awayMap_etale P δ k het _ (by rw [rename_swap_rename_swap₃])
  · exact fib_loc _ D _ (hD c).1 (hD c).2 _ fun χ hχ i => hχ i

end LocalisationAtInfinity
end UniformisedCompactification
end
end
section
open MvPolynomial
noncomputable section
namespace UniformisedCompactification
namespace LocalisationAtInfinity

variable {e : ℕ} {B : Type} [CommRing B] [Algebra ℂ B] (P : MvPolynomial (Fin (e + 1)) ℂ →ₐ[ℂ] B)
  (δ : MvPolynomial (Fin (e + 1)) ℂ) (k : Fin (e + 1))

def muI : MvPolynomial (Fin (e + 1)) ℂ := X 0 * rename (Equiv.swap 0 k) δ

theorem X_zero_dvd_interiorEquation : (X 0 : MvPolynomial (Fin (e + 1)) ℂ) ∣ muI δ k := dvd_mul_right _ _

theorem inf_case (hf : P.toRingHom.Finite) (het : ∀ x, δ ∣ x → (Localization.awayMap P.toRingHom x).Etale) :
    ∃ (D : ℕ) (hQ : IsUnit (CoordinatesAtInfinity (Psw P k) (X_zero_dvd_interiorEquation δ k) (polyAtInfinity (muI δ k)))),
      (IsLocalization.Away.lift (S := Localization.Away (polyAtInfinity (muI δ k))) (polyAtInfinity (muI δ k))
        (g := (CoordinatesAtInfinity (Psw P k) (X_zero_dvd_interiorEquation δ k)).toRingHom) hQ).Finite ∧
      (IsLocalization.Away.lift (S := Localization.Away (polyAtInfinity (muI δ k))) (polyAtInfinity (muI δ k))
        (g := (CoordinatesAtInfinity (Psw P k) (X_zero_dvd_interiorEquation δ k)).toRingHom) hQ).Etale ∧
      ∀ c : Fin (e + 1) → ℂ, {χ : Localization.Away ((Psw P k).toRingHom (muI δ k)) →ₐ[ℂ] ℂ |
        ∀ i, χ (CoordinatesAtInfinity (Psw P k) (X_zero_dvd_interiorEquation δ k) (X i)) = c i}.ncard ≤ D := by
  obtain ⟨D, hD⟩ := GenericEtaleMonic.fibre_bound (Fin (e + 1)) B (Psw P k) (swapVariables_finite P k hf)
  have hfin : (Localization.awayMap (Psw P k).toRingHom (muI δ k)).Finite :=
    RingHom.localization_away_map_finite _ _ _ _ _ _ (swapVariables_finite P k hf)
  have het' : (Localization.awayMap (Psw P k).toRingHom (muI δ k)).Etale := by
    refine swapVariables_awayMap_etale P δ k het _ ?_
    rw [muI, map_mul, rename_swap_rename_swap₃]
    exact dvd_mul_left _ _
  obtain ⟨hQ, h1, h2⟩ := exists_isUnit_coordinatesAtInfinity_polyAtInfinity (Psw P k) (X_zero_dvd_interiorEquation δ k) hfin het'
  refine ⟨D, hQ, h1, h2, fun c => ?_⟩
  refine fib_loc _ D _ (hD (Function.update c 0 (c 0)⁻¹)).1 (hD _).2 _ fun χ hχ i => ?_
  have hχ' : ∀ i, χ (CoordinatesAtInfinity (Psw P k) (X_zero_dvd_interiorEquation δ k) (X i)) = c i := hχ
  change χ (algebraMap B _ (Psw P k (X i))) = _
  by_cases hi : i = 0
  · subst hi
    have h0 := hχ' 0
    rw [CoordinatesAtInfinity, aeval_X, Function.update_self] at h0
    rw [Function.update_self, ← h0]
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← map_mul]
    have : algebraMap B (Localization.Away ((Psw P k).toRingHom (muI δ k))) (Psw P k (X 0)) =
        ((tU (Psw P k) (X_zero_dvd_interiorEquation δ k) : (Localization.Away ((Psw P k).toRingHom (muI δ k)))ˣ) :
          Localization.Away ((Psw P k).toRingHom (muI δ k))) := (coe_tU_eq_algebraMap _ _).symm
    rw [this, Units.mul_inv, map_one]
  · have h0 := hχ' i
    rw [CoordinatesAtInfinity, aeval_X, Function.update_of_ne hi] at h0
    rw [Function.update_of_ne hi, ← h0]
    rfl

end LocalisationAtInfinity
end UniformisedCompactification
end
end
section
open CategoryTheory AlgebraicGeometry MvPolynomial
open NumberField
open UnitaryShimuraModels (Coc)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ IsQuasiCompactSeparated)
open UnitarySimilitudeShimura.AutomorphicAmpleness (ComplexPointsOver In jpA)
noncomputable section
namespace UniformisedCompactification
namespace LocalisationAtInfinity

theorem circ (ε : ℝ) (hε : 0 < ε) (v : ℂ) (hv : 0 < v.im) :
    (ε : ℂ) * Complex.exp (2 * Real.pi * Complex.I * v) ≠ 0 ∧
      ‖(ε : ℂ) * Complex.exp (2 * Real.pi * Complex.I * v)‖ < ε := by
  refine ⟨mul_ne_zero (by exact_mod_cast hε.ne') (Complex.exp_ne_zero _), ?_⟩
  have hre : (2 * (Real.pi : ℂ) * Complex.I * v).re = -(2 * Real.pi * v.im) := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [norm_mul, Complex.norm_exp, hre, Complex.norm_real, Real.norm_of_nonneg hε.le]
  have : Real.exp (-(2 * Real.pi * v.im)) < 1 := by
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by nlinarith [Real.pi_pos])
  nlinarith

variable {F : Type} [Field F] [NumberField F] [IsCMField F] {X Y : SmallScheme₂} [IsQuasiCompactSeparated Y] {f : Y ⟶ Sp ℂ}
  [SmoothOfRelativeDimension (domainDim F) f] {ω : Coc X} {a : Y ⟶ X} [IsAffineHom a]

theorem loc_fin (hB : BranchLiftsWithMonodromy) (u : Unif F f ω a) {W : Y.Opens} (hW : IsAffineOpen W) [Algebra ℂ Γ(Y, W)]
    (hA : algebraMap ℂ Γ(Y, W) = UnitarySimilitudeShimura.AutomorphicAmpleness.rho f W) {e : ℕ} (P : MvPolynomial (Fin (e + 1)) ℂ →ₐ[ℂ] Γ(Y, W))
    (hfin : P.toRingHom.Finite) (δ : MvPolynomial (Fin (e + 1)) ℂ)
    (het : ∀ x, δ ∣ x → (Localization.awayMap P.toRingHom x).Etale) (k : Fin (e + 1)) (c : Fin (e + 1) → ℂ)
    (s₀ : ℂ) (ε : ℝ) (hε : 0 < ε) (hne : ∀ s : ℂ, s ≠ 0 → ‖s‖ < ε → eval (Function.update c k (s₀ + s)) δ ≠ 0) :
    ∃ (B : Type) (_ : Finite B) (j : B → u.J) (Z : B → ℂ → Frame₃ F),
      (∀ β, DifferentiableOn ℂ (Z β) {v | 0 < v.im} ∧ ∀ v : ℂ, 0 < v.im → IsNeg (Z β v)) ∧
      ∀ σ : Γ(Y, W) →ₐ[ℂ] ℂ, (∀ l, l ≠ k → pointCoordinates₂ P σ l = c l) → ∀ v : ℂ, 0 < v.im →
        pointCoordinates₂ P σ k = s₀ + ε * Complex.exp (2 * Real.pi * Complex.I * v) → ∃ β, u.π (j β) (Z β v) = (jpA hW hA σ).1 := by
  obtain ⟨D, hη, h1, h2, hcard⟩ := fin_case P δ k hfin het
  obtain ⟨y, hy, hyp⟩ := pt_map hW hA (FinitePointChart₂ P δ k) (IsScalarTower.toAlgHom ℂ Γ(Y, W) (FinitePointChart₂ P δ k))
  have hne' : ∀ s : ℂ, s ≠ 0 → ‖s‖ < ε → eval ((fun i => Function.update c k s₀ (Equiv.swap 0 k i)) +
      Pi.single 0 s) (rename (Equiv.swap 0 k) δ) ≠ 0 := by
    intro s hs hlt
    rw [eval_rename]
    have e1 : ((fun i => Function.update c k s₀ (Equiv.swap 0 k i)) + Pi.single 0 s : Fin (e + 1) → ℂ) ∘
        (Equiv.swap 0 k) = Function.update c k (s₀ + s) := funext fun l => by
      have := pt_swap k (Function.update c k s₀) s l
      rw [Function.update_self, Function.update_idem] at this
      exact this
    rw [e1]; exact hne s hs hlt
  obtain ⟨Bt, hBt, j, Z, γ, hZ, hpt⟩ := hB F X Y f ω a u e D (FinitePointChart₂ P δ k) (PTf P δ k) (rename (Equiv.swap 0 k) δ)
    hη y hy h1 h2 hcard _ ε hε hne'
  refine ⟨Bt, hBt, j, Z, fun β => ⟨(hZ β).1, fun v hv => ((hZ β).2.2 v hv).1⟩, fun σ hσ v hv hk => ?_⟩
  obtain ⟨hs0, hslt⟩ := circ ε hε v hv
  have hcrd : pointCoordinates₂ P σ = Function.update c k (s₀ + ε * Complex.exp (2 * Real.pi * Complex.I * v)) :=
    funext fun l => by
      by_cases hl : l = k
      · subst hl; rw [Function.update_self]; exact hk
      · rw [Function.update_of_ne hl]; exact hσ l hl
  have hb : σ ((Psw P k).toRingHom (rename (Equiv.swap 0 k) δ)) ≠ 0 := by
    change σ (P (rename (Equiv.swap 0 k) (rename (Equiv.swap 0 k) δ))) ≠ 0
    rw [rename_swap_rename_swap₃, char_eval, hcrd]; exact hne _ hs0 hslt
  obtain ⟨χ, hχ⟩ := ext_loc _ σ hb
  obtain ⟨β, hβ⟩ := hpt χ v hv (fun i => by
    change χ (algebraMap _ _ (P (rename (Equiv.swap 0 k) (MvPolynomial.X i)))) = _
    have := pt_swap k (Function.update c k s₀) (ε * Complex.exp (2 * Real.pi * Complex.I * v)) (Equiv.swap 0 k i)
    rw [Equiv.swap_apply_self, Function.update_self, Function.update_idem] at this
    rw [this, rename_X, ← hcrd]
    exact AlgHom.congr_fun hχ _)
  exact ⟨β, by rw [hβ, hyp χ, hχ]⟩

end LocalisationAtInfinity
end UniformisedCompactification
end
end
section
open CategoryTheory AlgebraicGeometry MvPolynomial
open NumberField
open UnitaryShimuraModels (Coc)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ IsQuasiCompactSeparated)
open UnitarySimilitudeShimura.AutomorphicAmpleness (ComplexPointsOver In jpA)
noncomputable section
namespace UniformisedCompactification
namespace LocalisationAtInfinity

variable {F : Type} [Field F] [NumberField F] [IsCMField F] {X Y : SmallScheme₂} [IsQuasiCompactSeparated Y] {f : Y ⟶ Sp ℂ}
  [SmoothOfRelativeDimension (domainDim F) f] {ω : Coc X} {a : Y ⟶ X} [IsAffineHom a]

theorem loc_inf (hB : BranchLiftsWithMonodromy) (u : Unif F f ω a) {W : Y.Opens} (hW : IsAffineOpen W) [Algebra ℂ Γ(Y, W)]
    (hA : algebraMap ℂ Γ(Y, W) = UnitarySimilitudeShimura.AutomorphicAmpleness.rho f W) {e : ℕ} (P : MvPolynomial (Fin (e + 1)) ℂ →ₐ[ℂ] Γ(Y, W))
    (hfin : P.toRingHom.Finite) (δ : MvPolynomial (Fin (e + 1)) ℂ)
    (het : ∀ x, δ ∣ x → (Localization.awayMap P.toRingHom x).Etale) (k : Fin (e + 1)) (c : Fin (e + 1) → ℂ)
    (ε : ℝ) (hε : 0 < ε) (hne : ∀ z : ℂ, 1 / ε < ‖z‖ → eval (Function.update c k z) δ ≠ 0) :
    ∃ (B : Type) (_ : Finite B) (j : B → u.J) (Z : B → ℂ → Frame₃ F),
      (∀ β, DifferentiableOn ℂ (Z β) {v | 0 < v.im} ∧ ∀ v : ℂ, 0 < v.im → IsNeg (Z β v)) ∧
      ∀ σ : Γ(Y, W) →ₐ[ℂ] ℂ, (∀ l, l ≠ k → pointCoordinates₂ P σ l = c l) → ∀ v : ℂ, 0 < v.im →
        pointCoordinates₂ P σ k * (ε * Complex.exp (2 * Real.pi * Complex.I * v)) = 1 →
        ∃ β, u.π (j β) (Z β v) = (jpA hW hA σ).1 := by
  obtain ⟨D, hQ, h1, h2, hcard⟩ := inf_case P δ k hfin het
  obtain ⟨y, hy, hyp⟩ := pt_map hW hA (Localization.Away ((Psw P k).toRingHom (muI δ k)))
    (IsScalarTower.toAlgHom ℂ Γ(Y, W) _)
  have hc0 : (fun i => Function.update c k 0 (Equiv.swap 0 k i)) 0 = 0 := by simp [Equiv.swap_apply_left]
  have hinv : ∀ s : ℂ, s ≠ 0 → ‖s‖ < ε → 1 / ε < ‖s⁻¹‖ := fun s hs hlt => by
    rw [norm_inv, ← one_div]; exact one_div_lt_one_div_of_lt (norm_pos_iff.2 hs) hlt
  have hne' : ∀ s : ℂ, s ≠ 0 → ‖s‖ < ε → eval ((fun i => Function.update c k 0 (Equiv.swap 0 k i)) +
      Pi.single 0 s) (polyAtInfinity (muI δ k)) ≠ 0 := by
    intro s hs hlt
    rw [PolynomialGrowthBound.eval_polyAtInfinity_add_single _ _ hc0 s hs]
    refine mul_ne_zero (pow_ne_zero _ hs) ?_
    have e0 : Function.update ((fun i => Function.update c k 0 (Equiv.swap 0 k i)) + Pi.single 0 s) 0 s⁻¹ =
        (fun i => Function.update c k 0 (Equiv.swap 0 k i)) + Pi.single 0 s⁻¹ := funext fun i => by
      by_cases hi : i = 0
      · subst hi; simp [Equiv.swap_apply_left]
      · simp [Function.update_of_ne hi, Pi.single_eq_of_ne hi]
    rw [e0, muI, eval_mul, eval_X, eval_rename]
    refine mul_ne_zero ?_ ?_
    · simp [Equiv.swap_apply_left, hs]
    · have e1 : ((fun i => Function.update c k 0 (Equiv.swap 0 k i)) + Pi.single 0 s⁻¹ : Fin (e + 1) → ℂ) ∘
          (Equiv.swap 0 k) = Function.update c k s⁻¹ := funext fun l => by
        have := pt_swap k (Function.update c k 0) s⁻¹ l
        rw [Function.update_self, Function.update_idem, zero_add] at this
        exact this
      rw [e1]; exact hne _ (hinv s hs hlt)
  obtain ⟨Bt, hBt, j, Z, γ, hZ, hpt⟩ := hB F X Y f ω a u e D _ (CoordinatesAtInfinity (Psw P k) (X_zero_dvd_interiorEquation δ k)) (polyAtInfinity (muI δ k))
    hQ y hy h1 h2 hcard _ ε hε hne'
  refine ⟨Bt, hBt, j, Z, fun β => ⟨(hZ β).1, fun v hv => ((hZ β).2.2 v hv).1⟩, fun σ hσ v hv hk => ?_⟩
  obtain ⟨hs0, hslt⟩ := circ ε hε v hv
  have hk' : pointCoordinates₂ P σ k = ((ε : ℂ) * Complex.exp (2 * Real.pi * Complex.I * v))⁻¹ := eq_inv_of_mul_eq_one_left hk
  have hcrd : pointCoordinates₂ P σ = Function.update c k ((ε : ℂ) * Complex.exp (2 * Real.pi * Complex.I * v))⁻¹ :=
    funext fun l => by
      by_cases hl : l = k
      · subst hl; rw [Function.update_self]; exact hk'
      · rw [Function.update_of_ne hl]; exact hσ l hl
  have hb : σ ((Psw P k).toRingHom (muI δ k)) ≠ 0 := by
    change σ (P (rename (Equiv.swap 0 k) (muI δ k))) ≠ 0
    rw [muI, map_mul, rename_swap_rename_swap₃, rename_X, Equiv.swap_apply_left, map_mul, map_mul, char_eval, char_eval, hcrd]
    simp only [eval_X, Function.update_self]
    exact mul_ne_zero (inv_ne_zero hs0) (hne _ (hinv _ hs0 hslt))
  obtain ⟨χ, hχ⟩ := ext_loc _ σ hb
  have hχb : ∀ b, χ (algebraMap _ _ b) = σ b := fun b => AlgHom.congr_fun hχ b
  obtain ⟨β, hβ⟩ := hpt χ v hv (fun i => by
    change χ (CoordinatesAtInfinity (Psw P k) (X_zero_dvd_interiorEquation δ k) (MvPolynomial.X i)) = _
    rw [CoordinatesAtInfinity, aeval_X]
    by_cases hi : i = 0
    · subst hi
      rw [Function.update_self]
      have ht : χ ↑(tU (Psw P k) (X_zero_dvd_interiorEquation δ k)) = ((ε : ℂ) * Complex.exp (2 * Real.pi * Complex.I * v))⁻¹ := by
        rw [coe_tU_eq_algebraMap, hχb]
        change σ (P (rename (Equiv.swap 0 k) (MvPolynomial.X 0))) = _
        rw [rename_X, Equiv.swap_apply_left]; exact hk'
      simp [Equiv.swap_apply_left]
      rw [ht, inv_inv]
    · have hk2 : Equiv.swap 0 k i ≠ k := fun h => hi (by
        rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right] at h; exact h)
      rw [Function.update_of_ne hi, hχb]
      change σ (P (rename (Equiv.swap 0 k) (MvPolynomial.X i))) = _
      rw [rename_X]
      change pointCoordinates₂ P σ (Equiv.swap 0 k i) = _
      rw [hσ _ hk2]
      simp [Pi.single_eq_of_ne hi, Function.update_of_ne hk2])
  exact ⟨β, by rw [hβ, hyp χ, hχ]⟩

end LocalisationAtInfinity

theorem PolynomialGrowthBound.growLoc : PolynomialGrowthBound.GrowLoc := by
  intro hB F _ _ _ X Y _ f _ ω a _ u W hW _ hA hdom n P hinj hfin
  have := hdom
  rcases n with _ | e
  · exact ⟨1, one_ne_zero, fun k => k.elim0⟩
  · obtain ⟨δ, hδ, -, het⟩ := GenericEtaleMonic.gen_etale _ _ P.toRingHom hfin hinj 1 one_ne_zero
    exact ⟨δ, hδ, fun k c => ⟨fun s₀ ε hε hne => LocalisationAtInfinity.loc_fin hB u hW hA P hfin δ het k c s₀ ε hε hne,
      fun ε hε hne => LocalisationAtInfinity.loc_inf hB u hW hA P hfin δ het k c ε hε hne⟩⟩

end UniformisedCompactification
end
end
section
open CategoryTheory AlgebraicGeometry MvPolynomial NumberField
open UnitaryShimuraModels (Coc evalAt)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
noncomputable section
namespace UniformisedCompactification
namespace EisensteinAlgebraicity

theorem growAll_of (hGr : PolynomialGrowthBound.GrowthWithIndependentExponents₂) (hAN : EisensteinSeriesBoundaryValues) (hTD : ∀ (F : Type) [Field F] [NumberField F] [IsCMField F], MajorantGrowthAlongDisc F)
    (hBr : BranchLiftsWithMonodromy) (hPi : PiHol) : GrowAll := by
  intro F _ _ _ X Y _ f _ ω a _ u hSieg j L m hL hW i W hWa hle _ hA hd hic n P hinj hfin
  exact hGr hAN hTD hBr hPi F X Y f ω a u hSieg j L m i hL hW W hWa hle hA hd hic n P hinj hfin

theorem eisenstein_seriesAreSections_of_growth (hGr : PolynomialGrowthBound.GrowthWithIndependentExponents₂) (hAN : EisensteinSeriesBoundaryValues) (hTD : ∀ (F : Type) [Field F] [NumberField F] [IsCMField F], MajorantGrowthAlongDisc F)
    (hBr : BranchLiftsWithMonodromy) (hPi : PiHol) : EisensteinSeriesAreSections :=
  eisenstein_seriesAreSections_of_growth_extension hAN (growAll_of hGr hAN hTD hBr hPi) ext

theorem eisenstein_seriesAreSections_of_growth_osgood (hGr : PolynomialGrowthBound.GrowthWithIndependentExponents₂) (hAN : EisensteinSeriesBoundaryValues) (hTD : ∀ (F : Type) [Field F] [NumberField F] [IsCMField F], MajorantGrowthAlongDisc F)
    (hBr : BranchLiftsWithMonodromy) : EisensteinSeriesAreSections :=
  eisenstein_seriesAreSections_of_growth hGr hAN hTD hBr (piHol osgood)

end EisensteinAlgebraicity
end UniformisedCompactification
end
end
section
open NumberField
namespace UniformisedCompactification
theorem algebraic_section_properties (hAN : EisensteinSeriesBoundaryValues) (hTD : ∀ (F : Type) [Field F] [NumberField F] [IsCMField F], MajorantGrowthAlongDisc F)
    (hTF : ∀ (F : Type) [Field F] [NumberField F] [IsCMField F], FreeProperlyDiscontinuous F) (hfam : SeriesFamilyNoCommonZero)
    (hNz : ∀ (F : Type) [Field F] [NumberField F] [IsCMField F], InteriorNonvanishingSeparation₂ F) :
    EisensteinSeriesAreSections ∧ SectionsAreForms ∧ ExistsSectionFamily ∧ UniformisationContinuousOpen ∧ BranchLiftsWithMonodromy ∧ IntegralOfBoundedOnLines := by
  have hBr : BranchLiftsWithMonodromy := branchLiftsWithMonodromy_of_hypotheses piHol' alTop' hTF
  have hE : EisensteinSeriesAreSections := EisensteinAlgebraicity.eisenstein_seriesAreSections_of_growth_osgood (PolynomialGrowthBound.growthWithIndependentExponents_of_local PolynomialGrowthBound.growLoc) hAN hTD hBr
  exact ⟨hE, sectionsAreForms_of_holomorphic piHol', existsSectionFamily_of_series hE hAN hfam hNz, alTop', hBr, algebraicity_integral⟩
end UniformisedCompactification
end
section
namespace UniformisedCompactification
theorem coreC_of₃ (nz : ExistsAdaptedSeries) (arc : CuspFormArcDecay) (fam : SeriesFamilyNoCommonZero)
    (nzi : ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsCMField F], InteriorNonvanishingSeparation₂ F) : CoreC :=
  have h := algebraic_section_properties eisensteinSeriesBoundaryValues_holds (fun F _ _ _ => majorant_polynomial_along_disc F) (fun F _ _ _ => freeProperlyDiscontinuous_holds F) fam nzi
  coreC_of₂ eisensteinSeriesBoundaryValues_holds nz arc h.1 h.2.2.1 h.2.2.2.2.1
end UniformisedCompactification
end
section
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace UniformisedCompactification.HermitianPlaneTermSizes
open UniformisedCompactification.EisensteinNonvanishing UniformisedCompactification.MajorantFiniteness
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem majorantMatrix_eq_of_normalised₂ {z : Matrix RankFourIndex (Fin 2) ℂ} (h : zᴴ * Sfm ℂ * z = -1) :
    majorantMatrix₂ z = Sfm ℂ + (2 : ℂ) • (Sfm ℂ * z * (zᴴ * Sfm ℂ)) := by
  have e : (-1 : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ = -1 := Matrix.inv_eq_left_inv (by simp)
  unfold majorantMatrix₂
  rw [h, e]
  simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_one, smul_neg, sub_neg_eq_add, Matrix.mul_assoc]

theorem rigid_plane {g : Matrix RankFourIndex RankFourIndex ℂ} (hg : gᴴ * Sfm ℂ * g = Sfm ℂ) {z' z : Matrix RankFourIndex (Fin 2) ℂ}
    (h' : z'ᴴ * Sfm ℂ * z' = -1) (h : zᴴ * Sfm ℂ * z = -1) (e : gᴴ * majorantMatrix₂ z * g = majorantMatrix₂ z') :
    ∃ u : Matrix (Fin 2) (Fin 2) ℂ, u.det ≠ 0 ∧ g * z' = z * u := by
  rw [majorantMatrix_eq_of_normalised₂ h, majorantMatrix_eq_of_normalised₂ h', Matrix.mul_add, Matrix.add_mul, hg, Matrix.mul_smul, Matrix.smul_mul] at e
  have e1 := smul_right_injective _ (two_ne_zero (α := ℂ)) (add_left_cancel e)
  have ss : Sfm ℂ * Sfm ℂ = 1 := by
    ext (i | i) (j | j) <;> simp [Sfm, mul_apply, Fintype.sum_sum_type, one_apply]
  set u₀ := zᴴ * Sfm ℂ * (g * z') with hu₀
  have e2 : gᴴ * Sfm ℂ * (z * u₀) = -(Sfm ℂ * z') := by
    have := congrArg (· * z') e1
    simp only [Matrix.mul_assoc] at this h' ⊢
    rw [hu₀]
    simp only [Matrix.mul_assoc]
    rw [this, h']
    simp
  have e3 : gᴴ * Sfm ℂ * (g * z') = Sfm ℂ * z' := by rw [← Matrix.mul_assoc, hg]
  have e4 : (gᴴ * Sfm ℂ) * (g * Sfm ℂ) = 1 := by
    rw [← Matrix.mul_assoc, hg, ss]
  have e5 : (g * Sfm ℂ) * (gᴴ * Sfm ℂ) = 1 := mul_eq_one_comm.mp e4
  have e6 : z * u₀ + g * z' = 0 := by
    have : (gᴴ * Sfm ℂ) * (z * u₀ + g * z') = 0 := by rw [Matrix.mul_add, e2, e3]; simp
    have h2 := congrArg (fun x => (g * Sfm ℂ) * x) this
    simpa [← Matrix.mul_assoc, e5] using h2
  have e7 : g * z' = z * (-u₀) := by
    rw [Matrix.mul_neg]; exact eq_neg_of_add_eq_zero_right e6
  refine ⟨-u₀, fun h0 => ?_, e7⟩
  have e8 : (g * z')ᴴ * Sfm ℂ * (g * z') = -1 := by
    have : (g * z')ᴴ * Sfm ℂ * (g * z') = z'ᴴ * (gᴴ * Sfm ℂ * g) * z' := by
      simp only [conjTranspose_mul, Matrix.mul_assoc]
    rw [this, hg]
    simpa [Matrix.mul_assoc] using h'
  have e9 : (z * (-u₀))ᴴ * Sfm ℂ * (z * (-u₀)) = (-u₀)ᴴ * (zᴴ * Sfm ℂ * z) * (-u₀) := by
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  rw [e7, e9, h] at e8
  have e10 := congrArg det e8
  rw [det_mul, h0, mul_zero] at e10
  simp [det_neg] at e10

theorem equiv_of {Γ : Subgroup (GL RankFourIndex F)} {Z Z' : Frame₃ F} {k k' : PlacewiseMatrixTwo F} (hk : detProd k ≠ 0)
    (hk' : detProd k' ≠ 0) {γ : GL RankFourIndex F} (hγ : γ ∈ Γ) {u : PlacewiseMatrixTwo F} (hu : ∀ w, (u w).det ≠ 0)
    (hE : ∀ w : InfinitePlace F, γ.val.map w.embedding * changeFrame₃ Z' k' w = changeFrame₃ Z k w * u w) :
    ∃ γ' ∈ Γ, ∃ h, detProd h ≠ 0 ∧ Z' = changeFrame₃ (actF γ'.val Z) h := by
  have d1 := fun w => Finset.prod_ne_zero_iff.mp hk w (Finset.mem_univ w)
  have d2 := fun w => Finset.prod_ne_zero_iff.mp hk' w (Finset.mem_univ w)
  refine ⟨γ⁻¹, Γ.inv_mem hγ, fun w => k w * u w * (k' w)⁻¹, ?_, ?_⟩
  · refine Finset.prod_ne_zero_iff.mpr fun w _ => ?_
    rw [det_mul, det_mul]
    exact mul_ne_zero (mul_ne_zero (d1 w) (hu w)) (by simpa [Matrix.det_nonsing_inv] using d2 w)
  funext w
  have e1 : (γ⁻¹).val.map w.embedding * γ.val.map w.embedding = 1 := by
    rw [← Matrix.map_mul, Units.inv_mul]
    simp
  have e2 := congrArg (fun x => (γ⁻¹).val.map w.embedding * x * (k' w)⁻¹) (hE w)
  simp only [changeFrame₃, actF] at e2 ⊢
  rw [← Matrix.mul_assoc, e1, Matrix.one_mul, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (d2 w)), Matrix.mul_one] at e2
  rw [e2]
  simp only [Matrix.mul_assoc]

theorem pdS : PdS F := by
  intro Γ Λ n hA Z Z' hZ hZ' hne
  obtain ⟨P, k, hk, hAd⟩ := norm_frame hZ
  obtain ⟨P', k', hk', hAd'⟩ := norm_frame hZ'
  have hZ₁ : IsNeg (changeFrame₃ Z k) := fun w => (hAd w).neg
  have hZ₂ : IsNeg (changeFrame₃ Z' k') := fun w => (hAd' w).neg
  obtain ⟨c, C, hc, hC, hev⟩ := frame_bound hZ₁
  obtain ⟨c', C', hc', hC', hev'⟩ := frame_bound hZ₂
  set B : ℝ := 1 + ∑ w, C' w / c w with hBd
  have hsum : ∀ w, C' w / c w ≤ ∑ w, C' w / c w := fun w =>
    Finset.single_le_sum (f := fun w => C' w / c w) (fun w _ => (div_pos (hC' w) (hc w)).le) (Finset.mem_univ w)
  have hB : 0 ≤ B := by
    have : 0 ≤ ∑ w, C' w / c w := Finset.sum_nonneg fun w _ => (div_pos (hC' w) (hc w)).le
    linarith
  have hS := bdd_fin hA B hB
  set S := {γ : GL RankFourIndex F | γ ∈ Γ ∧ ∀ (w : InfinitePlace F) i j, ‖γ.val.map w.embedding i j‖ ≤ B}
  have hsep : ∀ᶠ q : Frame₃ F × Frame₃ F in 𝓝 (changeFrame₃ Z' k', changeFrame₃ Z k), ∀ γ ∈ S, ¬ ∀ w : InfinitePlace F,
      (γ.val.map w.embedding)ᴴ * majorantMatrix₂ (q.2 w) * γ.val.map w.embedding = majorantMatrix₂ (q.1 w) := by
    refine (Filter.eventually_all_finite hS).mpr fun γ hγ => ?_
    have h0 : ¬ ∀ w : InfinitePlace F, (γ.val.map w.embedding)ᴴ * majorantMatrix₂ (changeFrame₃ Z k w) * γ.val.map w.embedding =
        majorantMatrix₂ (changeFrame₃ Z' k' w) := fun hall => by
      choose u hu hE using fun w => rigid_plane (MajorantStandardSequence.uni_place (hA.uni γ hγ.1) w) (hAd' w).formSelfEqNegOne (hAd w).formSelfEqNegOne (hall w)
      exact hne (equiv_of hk hk' hγ.1 hu hE)
    push Not at h0
    obtain ⟨w, hw⟩ := h0
    have c1 : ContinuousAt (fun q : Frame₃ F × Frame₃ F => majorantMatrix₂ (q.1 w)) (changeFrame₃ Z' k', changeFrame₃ Z k) :=
      ContinuousAt.comp (f := Prod.fst) (g := fun Z : Frame₃ F => majorantMatrix₂ (Z w)) (continuousAt_majorantMatrix_frame₂ hZ₂ w) continuousAt_fst
    have c2 : ContinuousAt (fun q : Frame₃ F × Frame₃ F => majorantMatrix₂ (q.2 w)) (changeFrame₃ Z' k', changeFrame₃ Z k) :=
      ContinuousAt.comp (f := Prod.snd) (g := fun Z : Frame₃ F => majorantMatrix₂ (Z w)) (continuousAt_majorantMatrix_frame₂ hZ₁ w) continuousAt_snd
    have c3 : ContinuousAt (fun q : Frame₃ F × Frame₃ F => (γ.val.map w.embedding)ᴴ * majorantMatrix₂ (q.2 w) *
        γ.val.map w.embedding - majorantMatrix₂ (q.1 w)) (changeFrame₃ Z' k', changeFrame₃ Z k) :=
      ((continuous_mul_const _).continuousAt.comp ((continuous_const_mul _).continuousAt.comp c2)).sub c1
    filter_upwards [c3.eventually_ne (sub_ne_zero.mpr hw)] with q hq hall
    exact hq (sub_eq_zero.mpr (hall w))
  rw [nhds_prod_eq] at hsep
  obtain ⟨t₁, ht₁, t₂, ht₂, hsub⟩ := Filter.mem_prod_iff.mp hsep
  obtain ⟨ρ₁, hρ₁, hn₁⟩ := near P' (changeFrame₃ Z' k') (Filter.inter_mem ht₁ hev')
  obtain ⟨ρ₂, hρ₂, hn₂⟩ := near P (changeFrame₃ Z k) (Filter.inter_mem ht₂ hev)
  have hρ : 0 < min ρ₁ ρ₂ := lt_min hρ₁ hρ₂
  refine ⟨min ρ₁ ρ₂ ^ 2 / 4, by positivity, fun L hL hd h1 γ hγ => ?_⟩
  by_contra h2
  rw [not_le] at h2
  rw [← nu_frame L Z' hk'] at h1
  rw [← nu_frame _ Z hk] at h2
  have hu := hA.uni γ hγ
  have hL' := semi_act hL hu
  have hd' : 0 < dhL (γ.val * L) := by rw [planeGramDet_unitary_mul L hu]; exact hd
  obtain ⟨E₁, b₁, o₁, n₁⟩ := perp_frame hAd' hL hd
  obtain ⟨E₂, b₂, o₂, n₂⟩ := perp_frame hAd hL' hd'
  obtain ⟨h, hh⟩ := act_planes hu (fun w => place_pos hL' hd' w) n₂ o₁ o₂
  have m₁ := hn₁ E₁ fun w i j => lt_of_lt_of_le (small_of hρ h1 b₁ w i j) (min_le_left _ _)
  have m₂ := hn₂ E₂ fun w i j => lt_of_lt_of_le (small_of hρ h2 b₂ w i j) (min_le_right _ _)
  have hrel := act_rel hu n₁ hh
  have hmem : γ ∈ S := by
    refine ⟨hγ, fun w i j => ?_⟩
    have e1 := entry_bound (hc w) _ _ _ (hrel w) (fun x => (m₂.2 w x).1) (fun x => (m₁.2 w x).2) i j
    have e2 := hsum w
    have e3 := norm_nonneg (γ.val.map w.embedding i j)
    rw [hBd]
    nlinarith [sq_nonneg (‖γ.val.map w.embedding i j‖ - 1)]
  exact hsub (Set.mk_mem_prod m₁.1 m₂.1) γ hmem hrel

theorem interior_geometry_of_series (F : Type) [Field F] [NumberField F] [IsCMField F] : InteriorPlaneGeometry F :=
  interiorPlaneGeometry_of_weakApproximation nuGe UnitaryWeakApproximation₂.weak_approximation pdI pdS

end UniformisedCompactification.HermitianPlaneTermSizes
end
end
section
namespace UniformisedCompactification
theorem nzIAll (F : Type) [Field F] [NumberField F] [NumberField.IsCMField F] : InteriorNonvanishingSeparation₂ F :=
  MonodromySquareZero.interiorNonvanishing_of_geometry (HermitianPlaneTermSizes.interior_geometry_of_series F)
theorem seriesFamilyNoCommonZero_holds : SeriesFamilyNoCommonZero := seriesFamilyNoCommonZero_of_forall fun F _ _ _ =>
  exists_family_of_series_products F (MonodromySquareZero.eisenstein_moderateGrowth_of_growth eisensteinHermitianForm_growth_holds) (MonodromySquareZero.bvF klingen_boundaryValue_holomorphic) (MonodromySquareZero.nzF (EisensteinNonvanishing.klingenDominantTerm_holds F)) (nzIAll F)
    (standardSequencePropertiesOver_of_witt F (htInfA F) witt_isotropic_subspace_eq_cusp) witt_isotropic_subspace_eq_cusp (freeProperlyDiscontinuous_holds F)
theorem series_analysis_holds : EisensteinSeriesBoundaryValues ∧ ExistsAdaptedSeries ∧ StandardSequenceProperties ∧ CuspFormArcDecay ∧ SeriesFamilyNoCommonZero := ⟨eisensteinSeriesBoundaryValues_holds, existsAdaptedSeries_holds, standardSequenceProperties_holds, cuspFormArcDecay_holds, seriesFamilyNoCommonZero_holds⟩
end UniformisedCompactification
end
section
namespace UniformisedCompactification
theorem coreC : CoreC := coreC_of₃ existsAdaptedSeries_holds cuspFormArcDecay_holds seriesFamilyNoCommonZero_holds fun F _ _ _ => nzIAll F
end UniformisedCompactification
end
section
open CategoryTheory AlgebraicGeometry NumberField Matrix Filter Topology
open UnitaryShimuraModels (Coc evalAt)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂)
open UnitarySimilitudeShimura.AutomorphicAmpleness (ComplexPointsOver In ev)
noncomputable section
set_option linter.unusedSectionVars false
namespace UniformisedCompactification.StandardChartPoints
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem std_chg_eq {ζ ζ' : PlacewiseMatrixTwo F} {h : PlacewiseMatrixTwo F} (e : standardFrame₂ ζ' = changeFrame₃ (standardFrame₂ ζ) h) : ζ' = ζ := by
  funext w
  have e1 := congrFun e w
  simp only [standardFrame₂, changeFrame₃, fromRows_mul, Matrix.one_mul] at e1
  obtain ⟨e2, e3⟩ := fromRows_inj e1
  rw [e2, ← e3, Matrix.mul_one]

def zetaOf (Z : Frame₃ F) : PlacewiseMatrixTwo F := fun w => FlatFrameCoordinates.matrixTauCoord₂ (Z w)

theorem std_zetaOf {Z : Frame₃ F} (hb : FlatFrameCoordinates.IsBottomBlockInvertible Z) :
    standardFrame₂ (zetaOf Z) = changeFrame₃ Z (fun w => ((Z w).toRows₂)⁻¹) := by
  funext w
  simp only [standardFrame₂, changeFrame₃, zetaOf, FlatFrameCoordinates.matrixTauCoord₂]
  have e : Z w * ((Z w).toRows₂)⁻¹ = fromRows ((Z w).toRows₁ * ((Z w).toRows₂)⁻¹)
      ((Z w).toRows₂ * ((Z w).toRows₂)⁻¹) := by rw [← fromRows_mul, fromRows_toRows]
  rw [e, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (hb w))]

theorem act_chg (g : Matrix RankFourIndex RankFourIndex F) (Z : Frame₃ F) (h : PlacewiseMatrixTwo F) : actF g (changeFrame₃ Z h) = changeFrame₃ (actF g Z) h := by
  funext w; simp only [actF, changeFrame₃, Matrix.mul_assoc]

theorem act_act_inv (γ : GL RankFourIndex F) (Z : Frame₃ F) : actF γ.val (actF (γ⁻¹).val Z) = Z := by
  have := FlatFrameCoordinates.act_inv_act γ⁻¹ Z
  rwa [inv_inv] at this

theorem inv_det_ne {h : PlacewiseMatrixTwo F} (hh : ∀ w, (h w).det ≠ 0) (w : InfinitePlace F) : ((h w)⁻¹).det ≠ 0 := by
  rw [det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_ne_zero (hh w)

theorem detProduct_ne_zero_of_det_ne_zero {h : PlacewiseMatrixTwo F} (hh : ∀ w, (h w).det ≠ 0) : detProd h ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun w _ => hh w

theorem bot_det_ne {Z : Frame₃ F} (hb : FlatFrameCoordinates.IsBottomBlockInvertible Z) (w : InfinitePlace F) : (((Z w).toRows₂)⁻¹).det ≠ 0 :=
  inv_det_ne (h := fun w => (Z w).toRows₂) hb w

variable {Y : SmallScheme₂} {f : Y ⟶ Sp ℂ}

theorem gen_eq (U : Y.Opens) (φ : Γ(Y, U)) (O : Set ℂ) :
    {x : UniformisedCohomology.Pts f | ∃ c ∈ O, x.Val U φ c} = {y : ComplexPointsOver f | In y U ∧ ev U φ y ∈ O} := by
  ext x
  constructor
  · rintro ⟨c, hc, h, rfl⟩
    exact ⟨h, by rw [UnitarySimilitudeShimura.AutomorphicAmpleness.ev_of _ h]; exact hc⟩
  · rintro ⟨h, hm⟩
    exact ⟨_, hm, h, (UnitarySimilitudeShimura.AutomorphicAmpleness.ev_of _ h).symm⟩

def toPts : ComplexPointsOver f ≃ₜ UniformisedCohomology.Pts f where
  toFun y := y
  invFun y := y
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    refine continuous_generateFrom_iff.2 ?_
    rintro S ⟨U, φ, O, hO, rfl⟩
    have := UnitarySimilitudeShimura.AutomorphicAmpleness.isOpen_gen (f := f) U φ hO
    rw [← gen_eq] at this
    exact this
  continuous_invFun := by
    refine continuous_generateFrom_iff.2 ?_
    rintro S ⟨U, φ, O, hO, rfl⟩
    rw [← gen_eq]
    exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨U, φ, O, hO, rfl⟩

end UniformisedCompactification.StandardChartPoints
end
end
section
open CategoryTheory AlgebraicGeometry NumberField Matrix Filter Topology Metric
open UnitaryShimuraModels (Coc evalAt)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂)
open UnitarySimilitudeShimura.AutomorphicAmpleness (ComplexPointsOver In ev)
noncomputable section
set_option linter.unusedSectionVars false
namespace UniformisedCompactification.StandardChartPoints
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {F : Type} [Field F] [NumberField F] [IsCMField F] {X Y : SmallScheme₂} {f : Y ⟶ Sp ℂ} {ω : Coc X} {a : Y ⟶ X}

def ptStd (u : Unif F f ω a) (j : u.J) (ζ : {ζ : PlacewiseMatrixTwo F // InDom ζ}) : ComplexPointsOver f :=
  FlatFrameCoordinates.ptOf u j (standardFrame₂ ζ.1) ((FlatFrameCoordinates.neg_std_iff _).2 ζ.2)

theorem std_cont : Continuous (fun ζ : PlacewiseMatrixTwo F => standardFrame₂ ζ) := by
  refine continuous_iff_continuousAt.2 fun ζ => ?_
  have := (FlatFrameCoordinates.actStd_diff (1 : GL RankFourIndex F).val ζ).continuousAt
  simp only [FlatFrameCoordinates.actF_val_one] at this
  exact this

theorem ptStd_cont (ho : Osgood) [SmoothOfRelativeDimension (domainDim F) f] (u : Unif F f ω a) (j : u.J) :
    Continuous (ptStd u j) := by
  have : FirstCountableTopology (Matrix (Fin 2) (Fin 2) ℂ) :=
    inferInstanceAs (FirstCountableTopology (Fin 2 → Fin 2 → ℂ))
  refine continuous_iff_seqContinuous.2 ?_
  intro x ζ₀ hx
  have hl : Tendsto (fun m => standardFrame₂ (x m).1) atTop (𝓝 (standardFrame₂ ζ₀.1)) :=
    (std_cont.comp continuous_subtype_val).continuousAt.tendsto.comp hx
  exact FlatFrameCoordinates.tendsto_pt ho u j _ _ (fun m => (FlatFrameCoordinates.neg_std_iff _).2 (x m).2)
    ((FlatFrameCoordinates.neg_std_iff _).2 ζ₀.2) hl

theorem ptStd_locInj (hT : FreeProperlyDiscontinuous F) (u : Unif F f ω a) (j : u.J) (ζ₀ : {ζ : PlacewiseMatrixTwo F // InDom ζ}) :
    ∃ U ∈ 𝓝 ζ₀, Set.InjOn (ptStd u j) U := by
  obtain ⟨-, hnb⟩ := hT _ _ _ (u.ari j)
  obtain ⟨N, hN, hprop⟩ := hnb (standardFrame₂ ζ₀.1) ((FlatFrameCoordinates.neg_std_iff _).2 ζ₀.2)
  refine ⟨{ζ | standardFrame₂ ζ.1 ∈ N}, (std_cont.comp continuous_subtype_val).continuousAt.preimage_mem_nhds hN, ?_⟩
  intro ζ hζ ζ' hζ' e
  have hS := (FlatFrameCoordinates.neg_std_iff _).2 ζ.2
  have hS' := (FlatFrameCoordinates.neg_std_iff _).2 ζ'.2
  obtain ⟨-, γ, hγ, h, hh, e'⟩ := (u.eq_iff j j _ _ hS hS').1 (congrArg Subtype.val e)
  have hh' : ∀ w, (h w).det ≠ 0 := FlatFrameCoordinates.det_ne_zero_of_detProd_ne_zero₂ h hh
  have e2 : actF γ.val (standardFrame₂ ζ.1) = changeFrame₃ (standardFrame₂ ζ'.1) (fun w => (h w)⁻¹) := by
    rw [e', FlatFrameCoordinates.chg_chg_inv _ hh']
  have := hprop γ hγ _ hζ hS _ hζ' _ e2
  subst this
  rw [FlatFrameCoordinates.actF_val_one] at e'
  exact (Subtype.ext (std_chg_eq e')).symm

end UniformisedCompactification.StandardChartPoints
end
end
section
open CategoryTheory AlgebraicGeometry NumberField Matrix Filter Topology Metric
open UnitaryShimuraModels (Coc evalAt)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂)
open UnitarySimilitudeShimura.AutomorphicAmpleness (ComplexPointsOver In ev)
noncomputable section
set_option linter.unusedSectionVars false
namespace UniformisedCompactification.StandardChartPoints
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {F : Type} [Field F] [NumberField F] [IsCMField F] {X Y : SmallScheme₂} {f : Y ⟶ Sp ℂ} {ω : Coc X} {a : Y ⟶ X}

theorem chg_chg (Z : Frame₃ F) (h h' : PlacewiseMatrixTwo F) : changeFrame₃ (changeFrame₃ Z h) h' = changeFrame₃ Z (fun w => h w * h' w) := by
  funext w; simp only [changeFrame₃, Matrix.mul_assoc]

theorem zetaOf_cont {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (V : E → Frame₃ F) (x : E)
    (hV : DifferentiableAt ℂ V x) (hd : FlatFrameCoordinates.IsBottomBlockInvertible (V x)) : ContinuousAt (fun p => zetaOf (V p)) x := by
  refine continuousAt_pi.2 fun w => ?_
  have h : ∀ c d, ContinuousAt (fun p => FlatFrameCoordinates.matrixTauCoord₂ (V p w) c d) x := fun c d =>
    (FlatFrameCoordinates.differentiableAt_matrixTauCoord₂ (fun p => V p w) x (fun i k => (FlatFrameCoordinates.frameEntryCLM₃ w i k).differentiableAt.comp x hV) (hd w) c d).continuousAt
  exact continuousAt_pi.2 fun c => continuousAt_pi.2 fun d => h c d

theorem pt_zetaOf (u : Unif F f ω a) (j : u.J) {γ : GL RankFourIndex F} (hγ : γ ∈ u.Γ j) {Z : Frame₃ F} (hZ : IsNeg Z)
    (hb : FlatFrameCoordinates.IsBottomBlockInvertible (actF (γ⁻¹).val Z)) :
    InDom (zetaOf (actF (γ⁻¹).val Z)) ∧
      u.π j (standardFrame₂ (zetaOf (actF (γ⁻¹).val Z))) = u.π j Z := by
  have hγi : IsUni γ⁻¹ := (u.ari j).uni _ (inv_mem hγ)
  have hB := bot_det_ne hb
  have e := std_zetaOf hb
  have hS : IsNeg (standardFrame₂ (zetaOf (actF (γ⁻¹).val Z))) := by
    rw [e]; exact FlatFrameCoordinates.isNeg_changeFrame (FlatFrameCoordinates.isNeg_actF hγi hZ) hB
  refine ⟨(FlatFrameCoordinates.neg_std_iff _).1 hS, (u.eq_iff j j _ _ hS hZ).2 ⟨rfl, γ, hγ, _, detProduct_ne_zero_of_det_ne_zero (inv_det_ne hB), ?_⟩⟩
  rw [e, act_chg, act_act_inv, FlatFrameCoordinates.chg_chg_inv _ hB]

theorem ptStd_open (ho : Osgood) [SmoothOfRelativeDimension (domainDim F) f] (u : Unif F f ω a) (j : u.J) :
    IsOpenMap (ptStd u j) := by
  refine isOpenMap_iff_nhds_le.2 fun ζ S hS => ?_
  rw [Filter.mem_map] at hS
  obtain ⟨T, hT, hTS⟩ := (mem_nhds_subtype _ _ _).1 hS
  have hZ₀ : IsNeg (standardFrame₂ ζ.1) := (FlatFrameCoordinates.neg_std_iff _).2 ζ.2
  obtain ⟨i, hi⟩ := FlatFrameCoordinates.exists_chart u j _ hZ₀
  obtain ⟨W, hW, γ, O, ψ, v, q, r, hle, hγ, hbot, hO, hO0, hψ0, hψd, hψ, hv, hφv, hvq, hevq, hq0, hinj, hr, hnhd⟩ :=
    FlatFrameCoordinates.chartAt ho u j _ hZ₀ i hi
  have h00 : (0 : Fin (domainDim F) → ℂ) ∈ ball 0 r := mem_ball_self hr
  have ek : FlatFrameCoordinates.flatTauCoord₂ (actF γ.val (standardFrame₂ ζ.1)) = FlatFrameCoordinates.flatTauCoord₂ (v 0) := by
    have := (hψ _ hO0).2; rw [hψ0] at this; exact this.symm
  obtain ⟨h0, hh0, e0⟩ := FlatFrameCoordinates.exists_changeFrame_of_flatTauCoord_eq hbot (FlatFrameCoordinates.isBottomBlockInvertible_of_neg (hvq 0 h00).1) ek
  have eV0 : actF (γ⁻¹).val (v 0) = changeFrame₃ (standardFrame₂ ζ.1) h0 := by rw [e0, act_chg, FlatFrameCoordinates.act_inv_act]
  have hb0 : FlatFrameCoordinates.IsBottomBlockInvertible (actF (γ⁻¹).val (v 0)) := by
    rw [eV0]; exact FlatFrameCoordinates.isBottomBlockInvertible_of_neg (FlatFrameCoordinates.isNeg_changeFrame hZ₀ (FlatFrameCoordinates.det_ne_zero_of_detProd_ne_zero₂ h0 hh0))
  have key : ∀ Z', Z' = changeFrame₃ (standardFrame₂ ζ.1) h0 → FlatFrameCoordinates.IsBottomBlockInvertible Z' → zetaOf Z' = ζ.1 := by
    rintro Z' rfl hb
    have := std_zetaOf hb
    rw [chg_chg] at this
    exact std_chg_eq this
  have ez0 : zetaOf (actF (γ⁻¹).val (v 0)) = ζ.1 := key _ eV0 hb0
  have hVd : DifferentiableAt ℂ (fun z => actF (γ⁻¹).val (v z)) 0 :=
    (FlatFrameCoordinates.act_diff (γ⁻¹).val (v 0)).comp (0 : Fin (domainDim F) → ℂ) (hv.differentiableAt (ball_mem_nhds 0 hr))
  have hev : ∀ᶠ z in 𝓝 (0 : Fin (domainDim F) → ℂ), FlatFrameCoordinates.IsBottomBlockInvertible (actF (γ⁻¹).val (v z)) ∧
      zetaOf (actF (γ⁻¹).val (v z)) ∈ T :=
    (FlatFrameCoordinates.isBottomBlockInvertible_nhds _ 0 hVd hb0).and ((zetaOf_cont _ 0 hVd hb0).preimage_mem_nhds (by rw [ez0]; exact hT))
  obtain ⟨ε, hε, hεp⟩ := Metric.eventually_nhds_iff.1 hev
  filter_upwards [hnhd ε hε] with y ⟨z, hz, hzy⟩
  have hz1 : z ∈ ball (0 : Fin (domainDim F) → ℂ) r := ball_subset_ball (min_le_left _ _) hz
  have hz2 : dist z 0 < ε := lt_of_lt_of_le (mem_ball.1 hz) (min_le_right _ _)
  obtain ⟨hb, hmem⟩ := hεp hz2
  obtain ⟨hD, hπ⟩ := pt_zetaOf u j hγ (hvq z hz1).1 hb
  have hy : ptStd u j ⟨_, hD⟩ = y := by rw [← hzy]; exact Subtype.ext (hπ.trans (hvq z hz1).2.1.symm)
  exact hy ▸ hTS (show (⟨_, hD⟩ : {ζ : PlacewiseMatrixTwo F // InDom ζ}) ∈ Subtype.val ⁻¹' T from hmem)

end UniformisedCompactification.StandardChartPoints
end
end
section
open CategoryTheory AlgebraicGeometry NumberField Topology
open UnitaryShimuraModels (Coc)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂)
noncomputable section
namespace UniformisedCompactification

theorem StandardChartPoints.ptStd_locHomeo {F : Type} [Field F] [NumberField F] [IsCMField F] {X Y : SmallScheme₂} {f : Y ⟶ Sp ℂ}
    {ω : Coc X} {a : Y ⟶ X} [SmoothOfRelativeDimension (domainDim F) f] (hT : FreeProperlyDiscontinuous F) (u : Unif F f ω a) (j : u.J) :
    IsLocalHomeomorph (StandardChartPoints.ptStd u j) := by
  refine isLocalHomeomorph_iff_isOpenEmbedding_restrict.2 fun ζ => ?_
  obtain ⟨U, hU, hinj⟩ := StandardChartPoints.ptStd_locInj hT u j ζ
  obtain ⟨U', hsub, hU'o, hζ⟩ := mem_nhds_iff.1 hU
  exact ⟨U', hU'o.mem_nhds hζ, IsOpenEmbedding.of_continuous_injective_isOpenMap
    ((StandardChartPoints.ptStd_cont osgood u j).comp continuous_subtype_val)
    (fun x y e => Subtype.ext (hinj (hsub x.2) (hsub y.2) e)) ((StandardChartPoints.ptStd_open osgood u j).domRestrict hU'o)⟩

theorem piLoc (hf : ∀ (F : Type) [Field F] [NumberField F] [IsCMField F], UniformisedCompactification.FreeProperlyDiscontinuous F) : PiLoc := by
  intro F _ _ _ X Y _ f _ ω a _ u j p hp
  have e : p = StandardChartPoints.toPts ∘ StandardChartPoints.ptStd u j := funext fun ζ => Subtype.ext (hp ζ)
  rw [e]
  exact StandardChartPoints.toPts.isLocalHomeomorph.comp (StandardChartPoints.ptStd_locHomeo (hf F) u j)

end UniformisedCompactification
end
end
section
open NumberField
namespace UniformisedCompactification
theorem mainAbs : MainAbs := mainAbs_core coreC
theorem siegAll (F : Type) [Field F] [NumberField F] [IsCMField F] (hU : UnitaryLift.Unr F) : SiegAll F := sgA F hU
theorem piLocAll : PiLoc := piLoc fun F _ _ _ => freeProperlyDiscontinuous_holds F
end UniformisedCompactification
end
