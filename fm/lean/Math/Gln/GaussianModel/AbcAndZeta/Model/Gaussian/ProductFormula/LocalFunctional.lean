import Gln.ForMathlib.Valuation.AbsoluteValue.Real
import Gln.GaussianModel.AbcAndZeta.Model.Gaussian.Spreading.Main
import Gln.GaussianModel.AbcAndZeta.Model.Gaussian.Spreading.Triangle
import Gln.ForMathlib.NumberField.House.Bounds
import Gln.ForMathlib.NumberField.Prime.Weight
later_mathlib

open Finset Filter NumberField IsDedekindDomain Topology Tensor Real Bornology Classical
  TopologicalSpace Pointwise
open Fintype (card)

noncomputable section

namespace Tensor.GeodesicFunctional

variable {O : Type} [NormedDomain O] {F : GeodesicFunctional O} {𝒱 : WeightedValuedPoints O}

variable (F) in
structure LocalFunctional (v : ValuedPoint O) extends GeodesicFunctional v.Ω where
  ghzRateOn_eq : toGeodesicFunctional.ghzRateOn = F.ghzRateOn
  le (a) : toGeodesicFunctional (v.baseChange a) ≤ F a

abbrev LocalFunctional.withRates {v} (G : F.LocalFunctional v) : F.WithRates v :=
  ⟨G.1, G.ghzRateOn_eq⟩

theorem exists_localFunctional {A : AddSubmonoid (Classes O Plane × ℝ)}
    (lower : ∀ p ∈ A, ∀ u : _ → ℝ, (∀ i, (𝒱.valuedPoint i).IsApproximated (p.1, u i) F.logBounds) →
      p.2 ≤ ∑ i, 𝒱.weight i * u i)
    (labels : ∀ {V : Type} [Fintype V] (y : V → Plane) z,
      F (.push y (.greenbergerHorneZeilinger Bool)) = exp z → (.push y (.greenbergerHorneZeilinger Bool), z) ∈ A) (a) :
    ∃ G : ∀ i, F.LocalFunctional (𝒱.valuedPoint i),
      (∀ i e, (∀ z, F e = exp z → (e, z) ∈ A) → (G i).1 ((𝒱.valuedPoint i).baseChange e) = F e) ∧
      ∀ x (y : _ → ℝ), (a, x) ∈ A → (∀ i, (G i).1 ((𝒱.valuedPoint i).baseChange a) ≤ exp (y i)) →
        x ≤ ∑ i, 𝒱.weight i * y i := by
  let v := 𝒱.valuedPoint
  let U (i) := F.logBounds.map (v i).boundBaseChange
  let C (i) := (impliedBounds (U i)).comap (v i).boundBaseChange
  let Γ := F.logGraph ⊓ A
  have good (i) : Γ ≤ C i := fun _ pin => ValuedPoint.IsApproximated.of_mem pin.1.le
  have pins (i) : ∀ u ∈ Γ, ∀ x, (u.1, x) ∈ C i → u.2 ≤ x := by
    intro (e, z) pin x cost
    have implied (j) : (e, z + if j = i then x - z else 0) ∈ C j := by
      split_ifs with same
      · rwa [add_sub_cancel, same]
      · simpa using good j pin
    have mean : z ≤ z + 𝒱.weight i * (x - z) := by
      simpa [mul_add, sum_add_distrib, ← sum_mul] using lower _ pin.2 _ implied
    simpa [𝒱.weight_pos i] using mean
  have finite (i) : ∀ b, ∃ x, (b, x) ∈ impliedBounds (U i) :=
    exists_mem_impliedBounds 0 fun p => ⟨F.dist 0 p * log 2, le_impliedBounds
      ⟨(.boolEdgeWire _ 0 p, F.dist 0 p * log 2), by simp, by simp [Classes.edge]⟩⟩
  choose G _ below pinned dual using fun i => F.exists_comp_le (finite i) (v i).baseChange
    inf_le_left (fun q hq => ⟨q, hq, rfl⟩) (pins i) ((v i).baseChange a)
  have exact (i e) (mem : ∀ z, F e = exp z → (e, z) ∈ A) : G i ((v i).baseChange e) = F e :=
    pinned i e fun z value => ⟨value, mem z value⟩
  have nearly (i y) (lt : G i ((v i).baseChange a) < exp y) :
      ∃ u ∈ Γ, (a, y) + u ∈ C i := by simpa only [← map_add] using! dual i y lt
  have rate_eq (i) {V} [Fintype V] (y : V → Plane) : (G i).ghzRate y = F.ghzRate y :=
    congrArg (log · / log 2) (by simpa using exact i _ (labels y))
  let flat (i) : F.LocalFunctional (v i) :=
    { F.ofDistEq (G i) (funext₂ fun _ _ => rate_eq i _) with
      ghzRateOn_eq := funext fun _ => iSup_congr fun _ => rate_eq i _
      le := below i }
  refine ⟨flat, exact, fun x y mem le => le_of_forall_pos_le_add fun ε hε => ?_⟩
  obtain ⟨⟨e, z⟩, pin, cost : ∀ i ∈ Set.univ, (a + e, y i + ε + z) ∈ C i⟩ :=
    Γ.exists_forall_add_mem good Set.finite_univ fun i _ =>
      nearly i (y i + ε) ((le i).trans_lt (by simpa))
  have mean : x + z ≤ ∑ i, 𝒱.weight i * (y i + ε + z) :=
    lower _ (add_mem mem pin.2) _ (cost · trivial)
  simpa [mul_add, sum_add_distrib, ← sum_mul] using mean

theorem exists_localFunctional_eq {v : ValuedPoint O} (trivial : v.HasOrder 0)
    (hF : F.ObeysLiouville) :
    ∃ G : F.LocalFunctional v, ∀ a, G.1 (v.baseChange a) = F a := by
  let 𝒱 : WeightedValuedPoints O := {
    valuedPoint (_ : Unit) := v
    weight := 1
    weight_pos _ := one_pos
    sum_weight := by simp
    massCoeff := 0
    product_formula ne small _ := by simpa [trivial _ ne] using small () }
  have lower (p) (value : p ∈ F.logGraph) (u : _ → ℝ)
      (cost : ∀ i, v.IsApproximated (p.1, u i) F.logBounds) : p.2 ≤ ∑ i, 𝒱.weight i * u i := by
    obtain ⟨h, mass⟩ := p.1.exists_mem_logMassBounds
    have adelic : (p.1, ∑ i, 𝒱.weight i * u i) ∈ 𝒱.adelicLogBounds F.logBounds :=
      ⟨h, mass, u, cost, by simp [𝒱]⟩
    exact exp_le_exp.1 (value.ge.trans (hF 𝒱 adelic :))
  obtain ⟨G, eq, -⟩ := exists_localFunctional (A := F.logGraph) lower (fun _ _ => id) 0
  exact ⟨G (), fun a => eq () a fun _ => id⟩

end Tensor.GeodesicFunctional

namespace Gaussian.Layout

variable {O : Type} [NormedDomain O] {F : GeodesicFunctional O} {𝒱 : WeightedValuedPoints O}
  {k : NonemptyCompacts Plane}

variable (F k) in
def spreadBounds : AddSubmonoid (Classes O Plane × ℝ) where
  carrier := {p | ∃ (T : WeightedSamples O Plane) (h : ℝ), classOf T.partitions T.weight = p.1 ∧
    LogMassLE T.weight h ∧
      exp (p.2 + F.ghzRateOn k * h) ≤ (T.partitions.spread fun _ => k).size F T.weight}
  zero_mem' := ⟨⟨⊤, (1 : Unit → O)⟩, 0, rfl, by simp [LogMassLE],
    by simpa using apply_restrict_le_size F (μ := (1 : Unit → O)) ∅⟩
  add_mem' := by
    rintro p q ⟨S, h, eq, mass, large⟩ ⟨T, h', eq', mass', large'⟩
    refine ⟨S.kron T, h + h', congrArg₂ (· + ·) eq eq', mass.kron mass', ?_⟩
    grw [Prod.snd_add, mul_add, add_add_add_comm, exp_add, large, large', ← size_prod]
    exacts [size_le_of_partitionAt F (by simp [forall_and]), size_nonneg ..]

variable [F.IsHomogeneous]

theorem push_ghz_mem_spreadBounds {V : Type} [Fintype V] (y : V → Plane) (z)
    (value : F (.push y (.greenbergerHorneZeilinger Bool)) = exp z) : (.push y (.greenbergerHorneZeilinger Bool), z) ∈ spreadBounds F k := by
  obtain rfl : F.ghzRate y * log (card Bool) = z := exp_eq_exp.1 ((F.comap_ghz ..).symm.trans value)
  cases isEmpty_or_nonempty V
  · simpa [Functional.ghzRate] using! zero_mem _
  let S : NonemptyCompacts Plane := ⟨⟨_, (Set.finite_range y).isCompact⟩, Set.range_nonempty y⟩
  refine ⟨⟨.push ⊥ y, (1 : Bool → O)⟩, log (card Bool), by rw [Classes.ghz_eq_classOf]; rfl,
    by simp [LogMassLE, le_exp_log], ?_⟩
  calc exp (F.ghzRate y * log (card Bool) + F.ghzRateOn k * log (card Bool))
    _ ≤ (constOn (S + k) ⊥).size F (1 : Bool → O) := by
        grw [size_constOn, F.ghzRateOn_add, add_mul, F.ghzRate_le_ghzRateOn (S := S) (⟨·, rfl⟩)]
    _ ≤ ((Partitions.push ⊥ y).spread fun _ => k).size F 1 :=
        size_le_of_partitionAt F fun _ _ _ known ⟨_, ⟨v, rfl⟩, a, ha, eq⟩ =>
          Partitions.push_apply.1 (known (y v) (by simpa [← eq])) v rfl

variable (𝒱) in
theorem exists_localFunctional_size_spread_le [F.IsCurved] (hF : F.ObeysLiouville) :
    ∃ k : NonemptyCompacts Plane, F.ghzRateOn k = 𝒱.massCoeff ∧ k.IsLowestRightmost 0 ∧
      ∀ T : WeightedSamples O Plane,
      ∃ G : ∀ i, F.LocalFunctional (𝒱.valuedPoint i), ∀ h (y : _ → ℝ),
        LogMassLE T.weight h →
        (∀ i, (G i).1 (classOf T.partitions ((𝒱.valuedPoint i).hom ∘ T.weight)) ≤ exp (y i)) →
        (T.partitions.spread fun _ => k).size F T.weight ≤
          exp (∑ i, 𝒱.weight i * y i + 𝒱.massCoeff * h) := by
  obtain ⟨k, rate, keeps⟩ := exists_spreadSizeLE 𝒱 hF
  have lower : ∀ p ∈ spreadBounds F k, ∀ u : _ → ℝ,
      (∀ i, (𝒱.valuedPoint i).IsApproximated (p.1, u i) F.logBounds) →
        p.2 ≤ ∑ i, 𝒱.weight i * u i := by
    rintro ⟨_, x⟩ ⟨S, h, rfl, mass, large⟩ u cost
    simpa [rate] using large.trans (keeps S _ ⟨u, h, rfl, mass, cost⟩)
  obtain ⟨e, he, extreme⟩ := k.exists_isLowestRightmost
  have mem {x} : x ∈ k + {-e} ↔ x + e ∈ k := by simp [← SetLike.mem_coe]
  refine ⟨k + {-e}, by simpa,
    ⟨by simpa [mem], fun x hx => by simpa using extreme _ (mem.1 hx)⟩, fun T => ?_⟩
  have moved : (T.partitions.spread fun _ => k + {-e}).size F T.weight ≤
      (T.partitions.spread fun _ => k).size F T.weight :=
    size_le_of_add F e fun p _ _ known q hq => known q (by simpa [mem, add_sub_right_comm] using hq)
  obtain ⟨G, -, mean⟩ :=
    F.exists_localFunctional lower push_ghz_mem_spreadBounds (classOf T.partitions T.weight)
  refine ⟨G, fun h y mass small => le_of_not_gt fun large => ?_⟩
  obtain ⟨x, hx⟩ := range_exp.ge ((exp_pos _).trans large)
  have le : x - 𝒱.massCoeff * h ≤ ∑ i, 𝒱.weight i * y i :=
    mean _ y ⟨T, h, rfl, mass, by simpa [rate, hx]⟩ small
  linarith [exp_lt_exp.1 (hx ▸ large)]

variable {K : Type} [Field K] [NumberField K] {h t : ℝ}

scoped instance : NormedDomain (𝓞 K) where
  __ := House.normedCommRing
  __ : IsDomain (𝓞 K) := inferInstance
  __ : CharZero (𝓞 K) := inferInstance
  norm_one := by simp [house]

theorem _root_.Tensor.exists_valuedPoint_hasOrder (E : Type) [Field E] [Algebra K E]
    (𝔭 : HeightOneSpectrum (𝓞 K)) (ht : 0 < t) :
    ∃ w : ValuedPoint (𝓞 E), (w.comap (𝓞 K)).HasOrder fun a => t * 𝔭.ord (a : K) := by
  have base : 1 < NNReal.mk _ (exp_nonneg t) := one_lt_exp_iff.2 ht
  let v := (𝔭.valuation K).map _ (WithZeroMulInt.toNNReal_strictMono base).monotone
  have v_eq (a) (ha : a ≠ 0) : v a = exp (-(t * 𝔭.ord a)) :=
    calc (v a : ℝ) = exp t ^ (𝔭.valuation K a).log :=
          congrArg _ (WithZeroMulInt.toNNReal_eq_zpow_log base.ne_bot (by simpa)) |>.trans (by simp)
      _ = exp (-(t * 𝔭.ord a)) := by simp [HeightOneSpectrum.ord, Valuation.ord, exp_mul]
  obtain ⟨u, hu⟩ := FunctionField.exists_valuation_comap_eq (K := E) v
  have integral (a : 𝓞 E) : u a ≤ 1 :=
    (Valuation.integer.integers u).mem_of_integral a.isIntegral_coe.tower_top
  obtain ⟨w, abv_eq⟩ := exists_valuedPoint_abv_eq_valuation u integral
  refine ⟨w, fun a ha => ?_⟩
  calc _ = (u (algebraMap K E a) : ℝ) := abv_eq _
    _ = v a := by rw [← hu, u.comap_apply]
    _ = _ := v_eq a (by simpa)

variable {v : HeightOneSpectrum (𝓞 K) → ValuedPoint (𝓞 K)} {P : Finset (HeightOneSpectrum (𝓞 K))}

theorem sum_normalizedLogNorm_mul_ord_le {z : 𝓞 K} (ne : z ≠ 0) (le : ‖z‖ ≤ exp h) :
    ∑ 𝔭 ∈ P, 𝔭.normalizedLogNorm * 𝔭.ord (z : K) ≤ h := by
  have one_le : 1 ≤ ‖z‖ := one_le_house_of_isIntegral z.isIntegral_coe (by simpa)
  calc _ ≤ ∑ 𝔭 ∈ P ∪ primeSupport z, 𝔭.normalizedLogNorm * 𝔭.nnord z :=
        sum_le_sum_of_subset_of_nonneg subset_union_left fun 𝔭 _ _ =>
          mul_nonneg 𝔭.normalizedLogNorm_pos.le (𝔭.nnord z).2
    _ = meanLogAbs (z : K) := (meanLogAbs_eq_sum_of_subset subset_union_right).symm
    _ ≤ h := (meanLogAbs_le_log_of_house_le (one_le.trans le) le).trans_eq (log_exp h)

def _root_.Tensor.WeightedValuedPoints.ofPrimes (ht : 0 < t)
    (hv : ∀ 𝔭, (v 𝔭).HasOrder fun a => t * 𝔭.ord (a : K)) {w : ℝ}
    (total : ∑ 𝔭 ∈ P, 𝔭.normalizedLogNorm = w) (pos : 0 < w) : WeightedValuedPoints (𝓞 K) where
  valuedPoint (𝔭 : P) := v 𝔭
  weight 𝔭 := w⁻¹ * 𝔭.1.normalizedLogNorm
  weight_pos 𝔭 := mul_pos (inv_pos.2 pos) 𝔭.1.normalizedLogNorm_pos
  sum_weight := by simp [← mul_sum, sum_attach, total, pos.ne']
  massCoeff := w⁻¹ * t
  product_formula {z y h} ne small le := by
    have deep (𝔭 : P) : -(t * 𝔭.1.ord (z : K)) ≤ y 𝔭 := exp_le_exp.1 (hv _ z ne ▸ small 𝔭)
    grw [← sum_normalizedLogNorm_mul_ord_le (P := P) ne le, ← deep, mul_sum, ← sum_coe_sort P]
    · simp [mul_mul_mul_comm]
    · exact (mul_pos (inv_pos.2 pos) (HeightOneSpectrum.normalizedLogNorm_pos _)).le

end Gaussian.Layout
