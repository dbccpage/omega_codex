import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.FormalLogarithm.CoefficientSeries
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LogarithmicDerivative.RestrictionMultiplicative
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LogarithmicDerivative.CoefficientRings
noncomputable section
open Classical Filter Topology
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
section
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r r' : ℕ} {R Ω κ : Type} [NormedCommRing R] [Field Ω] [Field κ] {P : HeightTwoPeriodRing k ρ f R}
  {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ} {E : El P b a ε} {S : Sv P r} {S' : Sv P r'}

theorem ringInverse_eq_right_inv {A : Type} [CommRing A] {u v : A} (h : u * v = 1) : Ring.inverse u = v := by
  have hu : IsUnit u := ⟨⟨u, v, h, by rw [mul_comm]; exact h⟩, rfl⟩
  calc Ring.inverse u = Ring.inverse u * (u * v) := by rw [h, mul_one]
    _ = v := by rw [← mul_assoc, Ring.inverse_mul_cancel u hu, one_mul]

theorem cover_const_mem_B (h3 : L3) (S : Sv P r) (s : ℂ_[l]) : S.C.c s ∈ S.C.B := ((h3 r (IntegerSubring₃ k) ℂ_[l] S.K S.D S.C).2.1 s 1).2.1

theorem psi_mem_series_over_B (h3 : L3) (W : DoubleSeries S S') (v : S'.K) : W.ψ v ∈ CoeffSubringSeries W.C S.C.B S.C.um.2.2.2 := fun j' m => by
  rw [W.ok.2 v j' m]; exact cover_const_mem_B h3 S _

theorem const_mem_series_over_B (W : DoubleSeries S S') {t : S.K} (ht : t ∈ S.C.B) : W.C.c t ∈ CoeffSubringSeries W.C S.C.B S.C.um.2.2.2 := fun j' m => by
  rw [W.C.cs]; split_ifs; exacts [ht, S.C.B.zero_mem]

theorem sourceCoeffPowerSeriesHom_psi (h3 : L3) (W : DoubleSeries S S') (j : Fin (r + 1)) (v : S'.K) :
    SourceCoeffPowerSeriesHom W j ⟨W.ψ v, psi_mem_series_over_B h3 W v⟩ = PowerSeries.C v := by
  ext n
  rw [coeff_sourceCoeffPowerSeriesHom, PowerSeries.coeff_C]
  dsimp only
  refine laurent_ext_coeff S'.C.toLr fun j' m => ?_
  rw [coeff_sourceCoeffSeries, W.ok.2 v j' m, S.C.cs]
  by_cases hn : n = 0 <;> simp [hn]

theorem sourceCoeffPowerSeriesHom_const (W : DoubleSeries S S') (j : Fin (r + 1)) {t : S.K} (ht : t ∈ S.C.B) :
    SourceCoeffPowerSeriesHom W j ⟨W.C.c t, const_mem_series_over_B W ht⟩ = DiscPowerSeries₂ S' t j := by
  ext n
  rw [coeff_sourceCoeffPowerSeriesHom]
  simp only [DiscPowerSeries₂, PowerSeries.coeff_mk]
  refine laurent_ext_coeff S'.C.toLr fun j' m => ?_
  rw [coeff_sourceCoeffSeries, W.C.cs, S'.C.cs]
  by_cases hm : m = 0 <;> simp [hm]

theorem discPowerSeries_deriv (S' : Sv P r') (x : S.K) (j : Fin (r + 1)) :
    DiscPowerSeries₂ S' (S.C.de x) j = PowerSeries.derivative (R := _) (DiscPowerSeries₂ S' x j) := by
  ext n
  rw [PowerSeries.coeff_derivative]
  simp only [DiscPowerSeries₂, PowerSeries.coeff_mk]
  rw [laurent_coeff_deriv S.C.toLr x j n, map_mul, map_intCast]
  push_cast
  ring

theorem restriction_one₂ (S' : Sv P r') (j : Fin (r + 1)) : DiscPowerSeries₂ (S := S) S' 1 j = 1 := by
  rw [← map_one S.C.c, discPowerSeries_const, map_one, map_one]

theorem coeff_differentialChordSeries (h3 : L3) (T : Tm E S S') (W : DoubleSeries S S') (j : Fin (r + 1)) (n : ℕ) :
    PowerSeries.coeff n (DifferentialChordSeries T j) =
      SourceCoeffSeries W j n (W.C.c (S.C.de (T.p 1).1 * Ring.inverse (2 * (T.p 1).2)) * T.g W 1) := by
  have hx1 : (T.p 1).1 ∈ S.C.B := T.sh.2.2.2.1
  have hy1 : (T.p 1).2 ∈ S.C.B := T.sh.2.2.2.2.2.1
  obtain ⟨z1, hz1B, hz1, -⟩ := T.sh.2.2.2.2.1
  have hcB := cover_const_mem_B h3 S
  obtain ⟨hinv2, hinv2B⟩ := inverse_two_mul_eq_and_mem S.C.c S.C.B hcB (T.p 1).2 z1 hz1B hz1
  have hSh := T.sh.1
  have hun : ∀ j, T.e j = 0 → Un S.C.B ((T.p 1).1 - S.C.c (S'.C.co T.x j 0)) := fun j hj => by
    simpa using (T.on 1).2.2.2.2 j hj
  have hinvK := inverse_sub_const_mem_subring_series W.C S.C.B S.C.um.2.2.2 S.C.c (norm_cover_const_le S) hcB (W.ψ T.x) (S'.C.co T.x)
    (fun j n => W.ok.2 T.x j n) (fun j n => ((S'.C.nr T.x 1 zero_le_one).mp hSh.2.2.1) j n)
    (fun j => ((S'.C.rg _).mp ⟨T.x, rfl⟩).2 j) T.e (fun j n hn => ((hSh.2.2.2.2.2 j).1 n).2.2.1 hn)
    (fun j hj => (hSh.2.2.2.2.2 j).2 hj) (T.p 1).1 hx1 (T.on 1).1.1 hun
  have hunit := isUnit_sub_const_of_factorization W.C S.C.B S.C.um.2.2.2 S.C.c (norm_cover_const_le S) hcB (W.ψ T.x) (S'.C.co T.x)
    (fun j n => W.ok.2 T.x j n) (fun j n => ((S'.C.nr T.x 1 zero_le_one).mp hSh.2.2.1) j n)
    (fun j => ((S'.C.rg _).mp ⟨T.x, rfl⟩).2 j) T.e (fun j n hn => ((hSh.2.2.2.2.2 j).1 n).2.2.1 hn)
    (fun j hj => (hSh.2.2.2.2.2 j).2 hj) (T.p 1).1 hx1 (T.on 1).1.1 hun
  set Ψ := SourceCoeffPowerSeriesHom W j with hΨ
  have hDK : W.ψ T.x - W.C.c (T.p 1).1 ∈ CoeffSubringSeries W.C S.C.B S.C.um.2.2.2 :=
    sub_mem (psi_mem_series_over_B h3 W T.x) (const_mem_series_over_B W hx1)
  have hΨD : Ψ ⟨_, hDK⟩ = PowerSeries.C T.x - DiscPowerSeries₂ S' (T.p 1).1 j := by
    rw [show (⟨_, hDK⟩ : CoeffSubringSeries W.C S.C.B S.C.um.2.2.2) = ⟨W.ψ T.x, psi_mem_series_over_B h3 W T.x⟩ - ⟨W.C.c (T.p 1).1, const_mem_series_over_B W hx1⟩
      from rfl, map_sub, sourceCoeffPowerSeriesHom_psi h3 W j, sourceCoeffPowerSeriesHom_const W j hx1]
  have hΨI : Ψ ⟨_, hinvK⟩ = Ring.inverse (PowerSeries.C T.x - DiscPowerSeries₂ S' (T.p 1).1 j) := by
    refine (ringInverse_eq_right_inv ?_).symm
    rw [← hΨD, ← map_mul, show (⟨_, hDK⟩ * ⟨_, hinvK⟩ : CoeffSubringSeries W.C S.C.B S.C.um.2.2.2) = 1 from
      Subtype.ext (Ring.mul_inverse_cancel _ hunit), map_one]
  have hNK : W.ψ T.y + W.C.c (T.p 1).2 ∈ CoeffSubringSeries W.C S.C.B S.C.um.2.2.2 :=
    add_mem (psi_mem_series_over_B h3 W T.y) (const_mem_series_over_B W hy1)
  have hΨN : Ψ ⟨_, hNK⟩ = PowerSeries.C T.y + DiscPowerSeries₂ S' (T.p 1).2 j := by
    rw [show (⟨_, hNK⟩ : CoeffSubringSeries W.C S.C.B S.C.um.2.2.2) = ⟨W.ψ T.y, psi_mem_series_over_B h3 W T.y⟩ + ⟨W.C.c (T.p 1).2, const_mem_series_over_B W hy1⟩
      from rfl, map_add, sourceCoeffPowerSeriesHom_psi h3 W j, sourceCoeffPowerSeriesHom_const W j hy1]
  have h2y : (2 : S.K) * (T.p 1).2 ∈ S.C.B := by rw [two_mul]; exact add_mem hy1 hy1
  have hiB : Ring.inverse (2 * (T.p 1).2) ∈ S.C.B := by rw [hinv2]; exact hinv2B
  have hdB : S.C.de (T.p 1).1 ∈ S.C.B := deriv_mem_B S.C _ hx1
  have hsB : S.C.de (T.p 1).1 * Ring.inverse (2 * (T.p 1).2) ∈ S.C.B := mul_mem hdB hiB
  have h2i : (2 : S.K) * (T.p 1).2 * Ring.inverse (2 * (T.p 1).2) = 1 := by
    rw [hinv2, show (2 : S.K) = S.C.c 2 from (map_ofNat S.C.c 2).symm]
    calc S.C.c 2 * (T.p 1).2 * (S.C.c 2⁻¹ * z1) = S.C.c (2 * 2⁻¹) * ((T.p 1).2 * z1) := by rw [map_mul]; ring
      _ = 1 := by rw [mul_inv_cancel₀ two_ne_zero, map_one, hz1, one_mul]
  have hri : DiscPowerSeries₂ S' (Ring.inverse (2 * (T.p 1).2)) j = Ring.inverse (2 * DiscPowerSeries₂ S' (T.p 1).2 j) := by
    refine (ringInverse_eq_right_inv ?_).symm
    rw [show (2 : PowerSeries S'.K) * DiscPowerSeries₂ S' (T.p 1).2 j = DiscPowerSeries₂ S' (2 * (T.p 1).2) j by
      rw [two_mul, two_mul, restriction_add], ← discPowerSeries_mul S' _ _ h2y hiB, h2i, restriction_one₂]
  have hg : T.g W 1 = (W.ψ T.y + W.C.c (T.p 1).2) * Ring.inverse (W.ψ T.x - W.C.c (T.p 1).1) := rfl
  have hgK : T.g W 1 ∈ CoeffSubringSeries W.C S.C.B S.C.um.2.2.2 := by rw [hg]; exact mul_mem hNK hinvK
  have e1 : SourceCoeffSeries W j n (W.C.c (S.C.de (T.p 1).1 * Ring.inverse (2 * (T.p 1).2)) * T.g W 1) =
      PowerSeries.coeff n (Ψ (⟨_, const_mem_series_over_B W hsB⟩ * ⟨_, hgK⟩)) := by
    rw [hΨ, coeff_sourceCoeffPowerSeriesHom]; rfl
  rw [e1, map_mul Ψ, sourceCoeffPowerSeriesHom_const W j hsB, show (⟨_, hgK⟩ : CoeffSubringSeries W.C S.C.B S.C.um.2.2.2) = ⟨_, hNK⟩ * ⟨_, hinvK⟩ from
    Subtype.ext hg, map_mul Ψ, hΨN, hΨI, discPowerSeries_mul S' _ _ hdB hiB, discPowerSeries_deriv, hri, DifferentialChordSeries]
  ring_nf

theorem discRestrictionCommutes_holds : DiscRestrictionCommutes := by
  intro h1 h3 n3 r1 l f r r' _ k ρ R Ω κ _ _ _ P b a ε E S S' T W γ j n
  have hW3 := h3 r' (IntegerSubring₃ k) S.K W.K S'.D W.C
  set s := S.C.de (T.p 1).1 * Ring.inverse (2 * (T.p 1).2) with hs
  rw [coeff_differentialChordSeries h3 T W j n, h_sourceCoeffSeries h3 W j n, (hW3.2.1 s (T.g W 1)).2.2]
  have e : -po (W.C.co (W.C.h (T.g W 1))) γ * S.C.de (T.p 1).1 * Ring.inverse (2 * (T.p 1).2) =
      -(s * po (W.C.co (W.C.h (T.g W 1))) γ) := by rw [hs]; ring
  rw [e, map_neg, Pi.neg_apply, Pi.neg_apply]
  simp only [po]
  rw [coeff_sourceCoeffSeries, coeff_const_mul_logDeriv W.C.toLr]
end
end PadicSections.G.LocalCurveModels
