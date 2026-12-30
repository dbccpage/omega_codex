import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LogarithmicDerivative.Part05
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LaurentSeries.SubringEvaluation
noncomputable section
open Classical Filter Topology
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
section
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r r' : ℕ} {R : Type} [NormedCommRing R] {P : HeightTwoPeriodRing k ρ f R} {S : Sv P r} {S' : Sv P r'}

def SourceCoeffSeries (W : DoubleSeries S S') (j : Fin (r + 1)) (n : ℤ) (x : W.K) : S'.K :=
  S'.C.of fun j' m => S.C.co (W.C.co x j' m) j n

theorem coeff_sourceCoeffSeries (W : DoubleSeries S S') (j : Fin (r + 1)) (n : ℤ) (x : W.K) (j' : Fin (r' + 1)) (m : ℤ) :
    S'.C.co (SourceCoeffSeries W j n x) j' m = S.C.co (W.C.co x j' m) j n := by
  unfold SourceCoeffSeries
  rw [co_of_eq_of_bounded_of_tendsto S'.C.toLr ⟨‖x‖, fun j' m => (norm_co_le_norm S.C.toLr _ j n).trans (norm_co_le_norm W.C.toLr x j' m)⟩ fun j' => ?_]
  have h1 := ((W.C.rg (W.C.co x)).1 ⟨x, rfl⟩).2 j'
  have h2 := ((continuous_seriesCoeff S.C j n).tendsto 0).comp h1
  simpa [Function.comp_def] using h2

theorem sourceCoeffSeries_add (W : DoubleSeries S S') (j : Fin (r + 1)) (n : ℤ) (x y : W.K) :
    SourceCoeffSeries W j n (x + y) = SourceCoeffSeries W j n x + SourceCoeffSeries W j n y := by
  refine laurent_ext_coeff S'.C.toLr fun j' m => ?_
  rw [map_add, Pi.add_apply, Pi.add_apply]
  simp only [coeff_sourceCoeffSeries, map_add, Pi.add_apply]

theorem sourceCoeffSeries_zero (W : DoubleSeries S S') (j : Fin (r + 1)) (n : ℤ) : SourceCoeffSeries W j n 0 = 0 := by
  refine laurent_ext_coeff S'.C.toLr fun j' m => ?_
  simp only [coeff_sourceCoeffSeries, map_zero, Pi.zero_apply]

theorem h_sourceCoeffSeries (h3 : L3) (W : DoubleSeries S S') (j : Fin (r + 1)) (n : ℤ) (x : W.K) :
    S'.C.h (SourceCoeffSeries W j n x) = SourceCoeffSeries W j n (W.C.h x) := by
  let φ : S.K →+ ℂ_[l] := AddMonoidHom.mk' (fun s => S.C.co s j n) fun u v => by simp [map_add]
  have hφ : Continuous φ := continuous_seriesCoeff S.C j n
  have hι : ∀ (c : IntegerSubring₃ k) (s : S.K), φ (W.C.ι c * s) = S'.C.ι c * φ s := by
    intro c s
    rw [W.ok.1, S'.V.md.1]
    exact coeff_const_mul_logDeriv S.C.toLr _ s j n
  have hUp : W.C.Up S'.C.toLr φ (SourceCoeffSeries W j n) := fun x j' m => coeff_sourceCoeffSeries W j n x j' m
  exact ((h3 r' (IntegerSubring₃ k) S.K W.K S'.D W.C).2.2.2 ℂ_[l] S'.K S'.C φ (SourceCoeffSeries W j n) hφ hι hUp x).2.symm

theorem coeff_mul_eq_sum_antidiagonal {u v : S.K} (hu : u ∈ S.C.B) (hv : v ∈ S.C.B) (j : Fin (r + 1)) (n : ℕ) :
    S.C.co (u * v) j n = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, S.C.co u j p.1 * S.C.co v j p.2 := by
  have neg : ∀ w ∈ S.C.B, ∀ i : ℤ, i < 0 → S.C.co w j i = 0 := fun w hw i hi => by
    have h := congrFun ((S.C.ft w).2.1.1 hw) (j, (-i - 1).toNat)
    simp only [po, Pi.zero_apply] at h
    have e : -((((-i - 1).toNat : ℕ) : ℤ) + 1) = i := by omega
    rwa [e] at h
  have hs : HasSum (fun i : ℤ => S.C.co u j i * S.C.co v j (n - i))
      (∑ i ∈ (Finset.range (n + 1)).map ⟨Nat.cast, Nat.cast_injective⟩, S.C.co u j i * S.C.co v j (n - i)) :=
    hasSum_sum_of_ne_finset_zero fun i hi => by
      by_cases h0 : i < 0
      · rw [neg u hu i h0, zero_mul]
      · have : (n : ℤ) < i := by
          by_contra hc
          apply hi
          simp only [Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
          exact ⟨i.toNat, by omega, by omega⟩
        rw [neg v hv (n - i) (by omega), mul_zero]
  refine (S.C.mu u v j n).unique ?_
  convert hs using 1
  rw [Finset.sum_map, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => S.C.co u j a * S.C.co v j b)]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha' : a ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  simp only [Function.Embedding.coeFn_mk]
  rw [Nat.cast_sub ha']

theorem sourceCoeffSeries_mul (W : DoubleSeries S S') {x y : W.K} (hx : ∀ j n, W.C.co x j n ∈ S.C.B) (hy : ∀ j n, W.C.co y j n ∈ S.C.B)
    (j : Fin (r + 1)) (n : ℕ) :
    SourceCoeffSeries W j n (x * y) = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, SourceCoeffSeries W j p.1 x * SourceCoeffSeries W j p.2 y := by
  refine laurent_ext_coeff S'.C.toLr fun j' m => ?_
  rw [coeff_sourceCoeffSeries, map_sum, Finset.sum_apply, Finset.sum_apply]
  have h1 := (W.C.mu x y j' m).map (AddMonoidHom.mk' (fun s : S.K => S.C.co s j n) fun u v => by simp [map_add])
    (continuous_seriesCoeff S.C j n)
  have h2 : HasSum (fun i => ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
      S'.C.co (SourceCoeffSeries W j p.1 x) j' i * S'.C.co (SourceCoeffSeries W j p.2 y) j' (m - i))
      (∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, S'.C.co (SourceCoeffSeries W j p.1 x * SourceCoeffSeries W j p.2 y) j' m) :=
    hasSum_sum fun p _ => S'.C.mu _ _ j' m
  refine h1.unique ?_
  convert h2 using 1
  funext i
  simp only [Function.comp_apply, AddMonoidHom.mk'_apply, coeff_sourceCoeffSeries]
  exact coeff_mul_eq_sum_antidiagonal (hx j' i) (hy j' (m - i)) j n

def SourceCoeffPowerSeriesHom (W : DoubleSeries S S') (j : Fin (r + 1)) : CoeffSubringSeries W.C S.C.B S.C.um.2.2.2 →+* PowerSeries S'.K where
  toFun x := PowerSeries.mk fun n => SourceCoeffSeries W j n x.1
  map_one' := by
    ext n
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_one]
    refine laurent_ext_coeff S'.C.toLr fun j' m => ?_
    change S'.C.co (SourceCoeffSeries W j n 1) j' m = _
    rw [coeff_sourceCoeffSeries]
    by_cases hn : n = 0 <;> by_cases hm : m = 0 <;> simp [co_one_apply_eq_ite, hn, hm]
  map_mul' x y := by
    ext n
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul]
    simp only [PowerSeries.coeff_mk]
    exact sourceCoeffSeries_mul W x.2 y.2 j n
  map_zero' := by
    ext n
    rw [PowerSeries.coeff_mk, map_zero]
    exact sourceCoeffSeries_zero W j n
  map_add' x y := by
    ext n
    rw [PowerSeries.coeff_mk, map_add, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    exact sourceCoeffSeries_add W j n x.1 y.1

theorem coeff_sourceCoeffPowerSeriesHom (W : DoubleSeries S S') (j : Fin (r + 1)) (x : CoeffSubringSeries W.C S.C.B S.C.um.2.2.2) (n : ℕ) :
    PowerSeries.coeff n (SourceCoeffPowerSeriesHom W j x) = SourceCoeffSeries W j n x.1 := by
  show PowerSeries.coeff n (PowerSeries.mk fun n : ℕ => SourceCoeffSeries W j n x.1) = _
  exact PowerSeries.coeff_mk _ _
end
end PadicSections.G.LocalCurveModels
