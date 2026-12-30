import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.PeriodBound.ChartStatements
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.PeriodBound.GaloisCover.TorsionTower

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.ProP.Two.SmallDisc.Cover

open MumfordTateTateForms.LG Two.Dyadic NormalisedTower MvPowerSeries

variable {K₀ K : IntermediateField ℚ ℂ} {n g l : ℕ} {Φ : Raw K₀ n g}

theorem two_pow_mul_mem {A : Type} [CommRing A] {S : Subring A} {x : A} (sat : x ∈ saturation S)
    (β : Fin n →₀ ℕ) (h : (∏ i, (β i).factorial : ℕ) * x ∈ S) : 2 ^ β.degree * x ∈ S := by
  have le : (∏ i, (β i).factorial).factorization 2 ≤ β.degree := by
    rw [Nat.factorization_prod_apply fun _ _ => Nat.factorial_ne_zero _, β.degree_eq_sum]
    exact Finset.sum_le_sum fun i _ =>
      (Nat.factorization_def _ Nat.prime_two).trans_le (padicValNat_factorial_le 2 _)
  have ne : ∏ i, (β i).factorial ≠ 0 := by positivity
  generalize ∏ i, (β i).factorial = N at h le ne
  obtain ⟨k, hk⟩ := sat
  obtain ⟨u, w, e⟩ := Nat.isCoprime_iff_coprime.2 ((Nat.coprime_ordCompl Nat.prime_two ne).pow_left k)
  rw [← Nat.ordProj_mul_ordCompl_eq_self N 2] at h
  generalize N / 2 ^ N.factorization 2 = r at h e
  replace e := congrArg (Int.cast (R := A)) e
  push_cast at h e
  rw [← pow_sub_mul_pow 2 le, mul_assoc]
  refine mul_mem (pow_mem (ofNat_mem S 2) _) ?_
  convert add_mem (mul_mem (pow_mem (ofNat_mem S 2) (N.factorization 2)) (mul_mem (intCast_mem S u) hk))
    (mul_mem (intCast_mem S w) h) using 1
  linear_combination -(2 ^ N.factorization 2 * x) * e

section

variable {S S' : Subring (BaseFunction Φ)} (h : Φ.Fam l) (an : S ≤ AnalyticFunctionRing h) (mem : ∀ β (f : S), hasse Φ β f ∈ S')

theorem series_ext {P Q : MvPowerSeries (Fin n) S} (e : ∀ τ, map (value S τ) P = map (value S τ) Q) :
    P = Q :=
  MvPowerSeries.ext fun β => value_ext fun τ => congrArg (coeff β) (e τ)

def taylorSeries : S →+* MvPowerSeries (Fin n) S' :=
  let s τ := (serHom h τ).comp (Subring.inclusion an)
  { toFun f β := ⟨_, mem β f⟩
    map_one' := series_ext fun τ => (s τ).map_one.trans (map_one _).symm
    map_zero' := series_ext fun τ => (s τ).map_zero.trans (map_zero _).symm
    map_add' f f' := series_ext fun τ => Eq.trans (by exact (s τ).map_add f f') (map_add _ _ _).symm
    map_mul' f f' := series_ext fun τ => Eq.trans (by exact (s τ).map_mul f f') (map_mul _ _ _).symm }

theorem baseDeriv_eq_factorial_mul_coeff_taylorSeries (f : S) (β) : dy Φ β f = ((∏ i, (β i).factorial : ℕ) * coeff β (taylorSeries h an mem f)).1 :=
  rfl

variable (le : S ≤ S')

theorem coeff_zero_taylorSeries_eq_inclusion (f : S) : coeff 0 (taylorSeries h an mem f) = Subring.inclusion le f :=
  Subtype.ext (by simpa [coordDeriv_index_zero h] using (baseDeriv_eq_factorial_mul_coeff_taylorSeries h an mem f 0).symm)

theorem taylorSeries_const {f : S} (c : ℂ) (e : f.1 = cst Φ c) :
    taylorSeries h an mem f = C (Subring.inclusion le f) := by
  obtain ⟨f, hf⟩ := f
  subst e
  exact series_ext fun τ => by rw [map_C]; exact ser_cst h c τ

theorem taylorSeries_coordinate {f : S} (i) (e : f.1 = yy Φ i) :
    taylorSeries h an mem f = C (Subring.inclusion le f) + X i := by
  obtain ⟨f, hf⟩ := f
  subst e
  exact series_ext fun τ => by rw [map_add, map_C, map_X]; exact chartSeries_coordinate h i τ

end

theorem isIntegral_of_mem {A : Type} [CommRing A] {R : Subring A} {f : A} (h : f ∈ R) : IsIntegral R f :=
  isIntegral_algebraMap (x := (⟨f, h⟩ : R))

theorem isIntegral_mono (le : K₀ ≤ K) {f : BaseFunction Φ} (hf : IsIntegral (RegK Φ K₀) f) : IsIntegral (RegK Φ K) f :=
  map_mem_of_isIntegral (R := RegK Φ K₀) (isIntegrallyClosedIn_integralClosure (RegK Φ K) (BaseFunction Φ)) (.id _)
    (fun r => isIntegral_of_mem (regularFunctions_mono_field le r.2)) hf

variable (o : IsOverconvergent Φ l) (h : MumfordTateTateForms.LG.Std (invertTwo Φ) K l) (ν : ℕ)
include o h

theorem hasse_mem_levelRing (β) (f : LevelRing (invertTwo Φ) K (l ^ ν)) :
    hasse (invertTwo Φ) β f ∈ LevelRing (invertTwo Φ) K (l ^ ν) := by
  have := finite_levelRing_aut_over h ν
  have := Fintype.ofFinite (ovr (invertTwo Φ) K (l ^ ν))
  let j := Subring.inclusion (le_top (a := LevelRing (invertTwo Φ) K (l ^ ν)))
  let := j.toAlgebra
  obtain ⟨r, e⟩ := (tower o.toIsModel h ν).coeff_mem_range
    (taylorSeries (S' := ⊤) h.fam (levelRing_le_analyticFunctionRing h.fam) fun _ _ => Subring.mem_top _)
    (coeff_zero_taylorSeries_eq_inclusion h.fam (levelRing_le_analyticFunctionRing h.fam) _ le_top)
    (fun c β => by rw [taylorSeries_const _ _ _ le_top c rfl, ← map_C]; exact ⟨_, rfl⟩)
    (fun i β => by rw [taylorSeries_coordinate _ _ _ le_top i rfl, ← map_C, ← map_X j, ← map_add]; exact ⟨_, rfl⟩) β f
  exact (show r.1 = hasse (invertTwo Φ) β f from congrArg Subtype.val e) ▸ r.2

theorem isIntegral_torsionThetaJet (m i α) : IsIntegral (RegK Φ K) (dz Φ (l ^ ν) m i α) := by
  simpa [show ∀ f, dy Φ 0 f = f from coordDeriv_index_zero (Φ := invertTwo Φ) h.fam] using
    isIntegral_mono h.le (o.jets ν m i α 0)

theorem mem_saturation (f) : f ∈ saturation (tower o.toIsModel h ν).normalisation :=
  levelRing_induction (P := (· ∈ saturation (tower o.toIsModel h ν).normalisation))
    (fun f hf => two_saturation_mono (GaloisCover.base_le_normalisation _) ((tower _ h ν).fixed_iff.1 fun σ => σ.2 f hf))
    (le_saturation (IsIntegral.of_pow (odd_level_pow h ν).pos (by rw [(isPrimitiveRoot_levelRootOfUnity h ν).1]; exact isIntegral_one)))
    (fun m i => le_saturation ((mem_normalisation _ h ν).2 (isIntegral_torsionThetaJet o h ν m i 0)))
    (fun _ _ => add_mem) (fun _ _ => mul_mem) f

abbrev towerSeries := taylorSeries h.fam (levelRing_le_analyticFunctionRing h.fam) (hasse_mem_levelRing o h ν)

theorem towerSeries_mem_contracted {f : LevelRing (invertTwo Φ) K (l ^ ν)} (k : ℕ)
    (bound : ∀ β, IsIntegral (RegK Φ K₀) (cst Φ (2 ^ k / 4 ^ β.degree) * dy Φ β f.1)) :
    2 ^ k * towerSeries o h ν f ∈ contracted (tower o.toIsModel h ν).normalisation := by
  refine mem_contracted.2 fun β => ?_
  have unit := (tower o.toIsModel h ν).isUnit_two.pow β.degree
  obtain ⟨x, e⟩ := (unit.mul unit).dvd (a := 2 ^ k * coeff β (towerSeries o h ν f))
  refine ⟨⟨_, two_pow_mul_mem (mem_saturation o h ν x) β ((mem_normalisation _ h ν).2 ?_)⟩,
    by rw [coeff_two_pow_mul, e, mul_assoc]⟩
  refine (congrArg (IsIntegral (RegK Φ K)) (funext fun τ => ?_)).mp (isIntegral_mono h.le (bound β))
  replace e : 2 ^ k * hasse Φ β f.1 τ = 2 ^ β.degree * 2 ^ β.degree * x.1 τ := congrArg (·.1 τ) e
  change 2 ^ k / 4 ^ β.degree * ((_ : ℕ) * hasse Φ β f.1 τ) = (_ : ℕ) * x.1 τ
  rw [mul_left_comm, div_mul_eq_mul_div, e, ← mul_pow]
  norm_num

theorem towerSeries_mem (f) :
    towerSeries o h ν f ∈ saturation (contracted (tower o.toIsModel h ν).normalisation) := by
  let S := (saturation (contracted (tower o.toIsModel h ν).normalisation)).comap (towerSeries o h ν)
  have const (f : LevelRing (invertTwo Φ) K (l ^ ν)) c (e : f.1 = cst Φ c) : f ∈ S :=
    (mem_saturation o h ν f).imp fun k hk => mem_contracted.2 fun β => by
      rw [coeff_two_pow_mul, taylorSeries_const _ _ _ le_rfl c e, coeff_C]
      split_ifs with e
      exacts [⟨⟨_, hk⟩, by rw [e, map_zero, pow_zero, one_mul]; rfl⟩, ⟨0, by simp⟩]
  have base (f : LevelRing (invertTwo Φ) K (l ^ ν)) (hf : f.1 ∈ RegK Φ K₀) : f ∈ S :=
    (o.base _ hf).imp fun k hk => towerSeries_mem_contracted o h ν k fun β => isIntegral_of_mem (hk β)
  refine levelRing_induction (P := (· ∈ S)) (fun f hf => ?_) (const _ _ rfl)
    (fun m i => ⟨0, towerSeries_mem_contracted o h ν 0 fun β => by
      rw [pow_zero, one_div]; exact o.jets ν m i 0 β⟩) (fun _ _ => add_mem) (fun _ _ => mul_mem) f
  obtain ⟨k, hk⟩ := (tower o.toIsModel h ν).fixed_iff.1 fun σ => σ.2 f hf
  obtain ⟨j, hj⟩ := ((tower o.toIsModel h ν).base_le_iff (S := S)).2 ⟨fun c => const _ c rfl,
    fun i => base _ (pol_le (coordinate_mem_polynomialSubring i)), base _ a_mem, base _ (invDiscriminant_mem_regularFunctions o.odd.pos.ne')⟩ hk
  exact ⟨j + k, by rwa [map_mul, map_pow, map_ofNat, ← mul_assoc, ← pow_add] at hj⟩

def taylor : (tower o.toIsModel h ν).Taylor where
  series := towerSeries o h ν
  constantCoeff_series := coeff_zero_taylorSeries_eq_inclusion h.fam (levelRing_le_analyticFunctionRing h.fam) _ le_rfl
  series_const c := taylorSeries_const _ _ _ le_rfl c rfl
  series_coordinate i := taylorSeries_coordinate _ _ _ le_rfl i rfl
  series_smul σ f := MvPowerSeries.ext fun β => by
    obtain ⟨f', e, comm⟩ := exists_levelRing_baseDeriv_equivariant h ν β f
    simp only [baseDeriv_eq_factorial_mul_coeff_taylorSeries h.fam (levelRing_le_analyticFunctionRing h.fam) (hasse_mem_levelRing o h ν), Subtype.val_inj] at e comm
    have k := comm σ σ.2
    rw [e, map_mul, map_natCast] at k
    exact value_ext fun τ => mul_left_cancel₀ (a := ((∏ i, (β i).factorial : ℕ) : ℂ))
      (Nat.cast_ne_zero.2 (by positivity)) (congrArg (·.1 τ) k.symm)
  series_mem := towerSeries_mem o h ν
  series_primitive_mem_contracted := by
    simpa only [pow_zero, one_mul] using
      towerSeries_mem_contracted o h ν (f := (tower o.toIsModel h ν).a) 0 fun β => by
        rw [pow_zero, one_div]
        exact isIntegral_of_mem (o.sheet β)

end MainClauses.AnabelianReciprocity.ProP.Two.SmallDisc.Cover
