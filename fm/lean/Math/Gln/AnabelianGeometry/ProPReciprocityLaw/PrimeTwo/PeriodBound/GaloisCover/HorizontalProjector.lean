import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.PeriodBound.GaloisCover.StandardEtaleBase
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.PeriodBound.GaloisCover.OverconvergentSummation

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.ProP.Two.SmallDisc.Cover.GaloisCover

open NormalisedTower MvPowerSeries
open Filter hiding map

variable {O A G J F : Type} [CommRing O] [CommRing A] [Group G] [MulSemiringAction G A] [Field F]
  (X : GaloisCover O A G J)

def normalisation : Subring A := (integralClosure X.base A).toSubring

theorem isIntegrallyClosedIn : IsIntegrallyClosedIn X.normalisation A :=
  isIntegrallyClosedIn_integralClosure _ _

theorem base_le_normalisation : X.base ≤ X.normalisation := fun f h => isIntegral_algebraMap (x := (⟨f, h⟩ : X.base))

theorem normalisation_le {S : Subring A} (closed : IsIntegrallyClosedIn S A) (le : X.base ≤ S) :
    X.normalisation ≤ S :=
  fun _ => map_mem_of_isIntegral (R := X.base) closed (.id A) fun r => le r.2

theorem smul_mem (τ : G) {f : A} (hf : f ∈ X.normalisation) : τ • f ∈ X.normalisation :=
  map_mem_of_isIntegral (R := X.base) X.isIntegrallyClosedIn (MulSemiringAction.toRingHom G A τ)
    (fun r => show τ • r.1 ∈ _ from (X.smul_base τ r.2).symm ▸ X.base_le_normalisation r.2) hf

structure Taylor where
  series : A →+* MvPowerSeries J A
  constantCoeff_series : ∀ f, constantCoeff (series f) = f
  series_const : ∀ c, series (X.const c) = C (X.const c)
  series_coordinate : ∀ i, series (X.y i) = C (X.y i) + .X i
  series_smul : ∀ τ f, series (τ • f) = map (MulSemiringAction.toRingHom G A τ) (series f)
  series_mem : ∀ f, series f ∈ saturation (contracted X.normalisation)
  series_primitive_mem_contracted : series X.a ∈ contracted X.normalisation

namespace Taylor

variable {X} [Finite J] (T : X.Taylor)

theorem coeff_mem {f : A} (hf : f ∈ X.normalisation) : ∀ β, coeff β (T.series f) ∈ X.normalisation := by
  let S := (map X.normalisation.subtype).range.comap T.series
  have hc c : X.const c ∈ S := ⟨C ⟨_, X.base_le_normalisation (X.const_mem c)⟩, by simp [T.series_const]⟩
  have hy i : X.y i ∈ S := ⟨C ⟨_, X.base_le_normalisation (X.y_mem i)⟩ + .X i, by simp [T.series_coordinate]⟩
  refine mem_range_map.1 (X.normalisation_le
    (isIntegrallyClosedIn_comap X.isIntegrallyClosedIn X.isUnit_two _ T.series_mem)
    (X.base_le_iff.2 ⟨hc, hy, mem_range_map.2 fun β => ?_, ?_⟩) hf)
  · obtain ⟨s, e⟩ := mem_contracted.1 T.series_primitive_mem_contracted β
    exact e ▸ (2 ^ β.degree * s).2
  obtain ⟨P, e⟩ := X.poly_mem hc hy X.d
  have zero : (constantCoeff P).1 = X.poly X.d := (congrArg constantCoeff e).trans (T.constantCoeff_series _)
  obtain ⟨Q, hQ⟩ := ((isUnit_iff_constantCoeff (φ := P)).2 (.of_mul_eq_one ⟨_, X.base_le_normalisation X.inv_mem⟩
    (Subtype.ext ((congrArg (· * X.inv) zero).trans X.mul_inv)))).exists_left_inv
  exact ⟨Q, left_inv_eq_right_inv (a := T.series (X.poly X.d)) (by rw [← e, ← map_mul, hQ, map_one])
    (by rw [← map_mul, X.mul_inv, map_one])⟩

abbrev horizontal : Summation A A J :=
  ⟨X.normalisation, T.series, fun i => -X.y i, X.isUnit_two, fun i => neg_mem (X.base_le_normalisation (X.y_mem i)),
    T.series_mem⟩

theorem le_integers : X.normalisation ≤ T.horizontal.integers := fun f hf =>
  T.horizontal.mem_integers.2 (.of_forall fun N => MvPolynomial.eval_mem (fun β _ => by
    rw [coeff_truncTotal_eq_ite]
    split_ifs
    exacts [T.coeff_mem hf β, zero_mem _]) T.horizontal.point_mem)

theorem mem_integers_of_mem_fibre {f : A} (hf : f ∈ X.fibre) : f ∈ T.horizontal.integers := by
  obtain ⟨c, rfl⟩ := Finsupp.mem_ideal_span_range_iff_exists_finsupp.1 hf
  refine sum_mem fun i _ => T.horizontal.mem_integers.2 ?_
  filter_upwards [T.horizontal.sum_mul (c i) (X.y i),
    T.horizontal.sum_polynomial (f := X.y i) (.C (X.y i) + .X i) (by simp [T.series_coordinate])] with N ⟨s, e⟩ h
  simpa [e, h] using mul_mem (ofNat_mem _ 2) s.2

theorem sum_smul (τ : G) (f : A) (N : ℕ) : T.horizontal.sum N (τ • f) = τ • T.horizontal.sum N f := by
  refine Eq.trans ?_ (MvPolynomial.map_eval (MulSemiringAction.toRingHom G A τ) _ _).symm
  simp [Summation.sum_apply, T.series_smul, truncTotal, truncFinset_map, Function.comp_def,
    X.smul_base τ (X.y_mem _)]

theorem smul_mem_integers (τ : G) {f : A} (hf : f ∈ T.horizontal.integers) :
    τ • f ∈ T.horizontal.integers :=
  (T.horizontal.mem_integers.1 hf).mono fun N m => T.sum_smul τ f N ▸ X.smul_mem τ m

theorem exists_map_eq (χ : A →+* F) (hy : ∀ i, χ (X.y i) = 0) {f : A} (hf : f ∈ T.horizontal.integers) :
    ∃ s ∈ X.normalisation, χ s = χ f := by
  obtain ⟨N, m, pos⟩ := ((T.horizontal.mem_integers.1 hf).and (eventually_gt 0)).exists
  refine ⟨_, m, (MvPolynomial.map_eval χ _ _).trans ?_⟩
  simp [Function.comp_def, hy, constantCoeff_truncTotal_eq_ite, pos, T.constantCoeff_series]

theorem exists_point (φ : X.normalisation →+* F) (two : (2 : F) = 0) (ha : φ ⟨_, X.base_le_normalisation X.primitive_mem_base⟩ = 0)
    (σ : G) (inert : ∀ f : X.normalisation, φ ⟨_, X.smul_mem σ f.2⟩ = φ f) :
    ∃ (F' : Type) (_ : Field F') (ψ : T.horizontal.integers →+* F'), (2 : F') = 0 ∧
      ψ ⟨_, T.le_integers (X.base_le_normalisation X.primitive_mem_base)⟩ = 0 ∧
      ∀ f : T.horizontal.integers, ψ (⟨_, T.smul_mem_integers σ f.2⟩ - f) = 0 := by
  obtain ⟨ψ, h⟩ := T.horizontal.exists_residue φ two
  refine ⟨Germ (hyperfilter ℕ : Filter ℕ) F, inferInstance, ψ, congrArg Germ.const two, h _ ?_,
    fun f => h _ ?_⟩
  · filter_upwards [T.horizontal.sum_contracted T.series_primitive_mem_contracted] with N ⟨s, e⟩
    exact ⟨⟨_, X.base_le_normalisation X.primitive_mem_base⟩ + 2 * s, by simp [ha, map_ofNat, two],
      e.trans (congrArg (· + _) (T.constantCoeff_series _))⟩
  · filter_upwards [T.horizontal.mem_integers.1 f.2] with N m
    exact ⟨⟨_, X.smul_mem σ m⟩ - ⟨_, m⟩, (map_sub _ _ _).trans (sub_eq_zero.2 (inert ⟨_, m⟩)),
      (map_sub _ _ _).trans (congrArg (· - _) (T.sum_smul σ f N))⟩

end Taylor

end MainClauses.AnabelianReciprocity.ProP.Two.SmallDisc.Cover.GaloisCover
