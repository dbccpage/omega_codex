import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LogarithmicDerivative.RestrictionMultiplicative
noncomputable section
open Classical Filter Matrix
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
section
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r r' : ℕ} {R Ω κ : Type} [NormedCommRing R] [Field Ω] [Field κ] {P : HeightTwoPeriodRing k ρ f R}
  {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ} {E : El P b a ε} {S : Sv P r} {S' : Sv P r'}

theorem cover_const_injective (S' : Sv P r') {s t : ℂ_[l]} (h : S'.C.c s = S'.C.c t) : s = t := by
  have := congrArg (fun x => S'.C.co x 0 0) h
  simpa [S'.C.cs] using this

theorem constantCoeff_discPowerSeries (S' : Sv P r') (x : S.K) (j : Fin (r + 1)) :
    PowerSeries.constantCoeff (DiscPowerSeries₂ S' x j) = S'.C.c (S.C.co x j 0) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; simp [DiscPowerSeries₂]

theorem coeff_zero_mul_coeff_zero_eq_one (S' : Sv P r') (x u : S.K) (hx : x ∈ S.C.B) (hu : u ∈ S.C.B) (h : x * u = 1) (j : Fin (r + 1)) :
    S.C.co x j 0 * S.C.co u j 0 = 1 := by
  have h1 := congrArg PowerSeries.constantCoeff (discPowerSeries_mul S' x u hx hu j)
  rw [h, show (1 : S.K) = S.C.c 1 from (map_one _).symm, discPowerSeries_const, map_mul, constantCoeff_discPowerSeries, constantCoeff_discPowerSeries,
    PowerSeries.constantCoeff_C, ← map_mul] at h1
  exact (cover_const_injective S' h1).symm

theorem discPowerSeries_mem_coeffSubring_A (h3 : L3) (S' : Sv P r') (x : S.K) (j : Fin (r + 1)) :
    DiscPowerSeries₂ S' x j ∈ PowerSeriesCoeffSubring S'.C.A := fun n => by
  simp only [DiscPowerSeries₂, PowerSeries.coeff_mk]
  exact ((h3 r' (IntegerSubring₃ k) ℂ_[l] S'.K S'.D S'.C).2.1 _ 1).1
end

theorem chordLogDerivativeCoeffs_holds : ChordLogDerivativeCoeffs := by
  intro h1 h3 n3 r1 l f r r' _ k ρ R Ω κ _ _ _ P b a ε E S S' T j n
  unfold ChordPowerSeries DifferentialChordSeries
  have hL3 := h3 r (IntegerSubring₃ k) ℂ_[l] S.K S.D S.C
  have hL3' := h3 r' (IntegerSubring₃ k) ℂ_[l] S'.K S'.D S'.C
  have hcB : ∀ s, S.C.c s ∈ S.C.B := fun s => ((hL3.2.1) s 1).2.1
  have hcA' : ∀ s, S'.C.c s ∈ S'.C.A := fun s => ((hL3'.2.1) s 1).1
  set Aτ := PowerSeriesCoeffSubring S'.C.A with hAτ
  set δ : PowerSeries S'.K →+ PowerSeries S'.K := (PowerSeries.derivative (R := S'.K)).toLinearMap.toAddMonoidHom with hδ
  have hδe : ∀ x, δ x = PowerSeries.derivative (R := S'.K) x := fun _ => rfl
  have hmul : ∀ x y, δ (x * y) = x * δ y + y * δ x := fun x y => by
    rw [hδe, hδe, hδe, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  have hδA : ∀ x ∈ Aτ, δ x ∈ Aτ := fun x hx => derivative_of_mem_ps _ x hx
  have hδC : ∀ s, δ (PowerSeries.C s) = 0 := fun s => by rw [hδe]; simp
  have hCA : ∀ s, PowerSeries.C (S'.C.c s) ∈ Aτ := fun s => C_mem_powerSeriesCoeffSubring _ _ (hcA' s)
  have ex0 : S.C.ev (T.p 1).1 j 0 = S.C.co (T.p 1).1 j 0 := cover_eval_zero_eq_coeff_zero S _ j
  have ey0 : S.C.ev (T.p 1).2 j 0 = S.C.co (T.p 1).2 j 0 := cover_eval_zero_eq_coeff_zero S _ j
  rw [ex0, ey0]
  set X := PowerSeries.C T.x with hX
  set Y := PowerSeries.C T.y with hY
  set x0 := PowerSeries.C (S'.C.c (S.C.co (T.p 1).1 j 0)) with hx0
  set y0 := PowerSeries.C (S'.C.c (S.C.co (T.p 1).2 j 0)) with hy0
  set x1 := DiscPowerSeries₂ S' (T.p 1).1 j with hx1
  set y1 := DiscPowerSeries₂ S' (T.p 1).2 j with hy1
  set la := PowerSeries.C (S'.C.c E.la.1) with hla
  have hSh := T.sh.1
  have hp1B : (T.p 1).1 ∈ S.C.B := T.sh.2.2.2.1
  have hq1B : (T.p 1).2 ∈ S.C.B := T.sh.2.2.2.2.2.1
  obtain ⟨u1, hu1B, hu1, -⟩ := T.sh.2.2.2.2.1
  have hYeq : Y ^ 2 = X * (X - 1) * (X - la) := by
    have := congrArg PowerSeries.C hSh.2.2.2.2.1
    simpa only [map_pow, map_mul, map_sub, map_one] using this
  have hyp529 : y1 ^ 2 = x1 * (x1 - 1) * (x1 - la) := by
    have := congrArg (fun x => DiscPowerSeries₂ S' x j) (T.on 1).2.2.1
    have hB1 : (T.p 1).1 - 1 ∈ S.C.B := S.C.B.sub_mem hp1B S.C.B.one_mem
    have hB2 : (T.p 1).1 - S.C.c E.la.1 ∈ S.C.B := S.C.B.sub_mem hp1B (hcB _)
    rw [pow_two, discPowerSeries_mul S' _ _ hq1B hq1B, discPowerSeries_mul S' _ _ (S.C.B.mul_mem hp1B hB1) hB2,
      discPowerSeries_mul S' _ _ hp1B hB1, restriction_sub, restriction_sub, discPowerSeries_const,
      show (1 : S.K) = S.C.c 1 from (map_one _).symm, discPowerSeries_const, map_one, map_one] at this
    rw [pow_two]; exact this
  have hun0 := coeff_zero_mul_coeff_zero_eq_one S' _ _ hq1B hu1B hu1 j
  have hyp524 : y0 ^ 2 = x0 * (x0 - 1) * (x0 - la) := by
    have := congrArg PowerSeries.constantCoeff hyp529
    simp only [map_pow, map_mul, map_sub, map_one, hx1, hy1, constantCoeff_discPowerSeries, hla, PowerSeries.constantCoeff_C] at this
    have := congrArg PowerSeries.C this
    simpa only [map_pow, map_mul, map_sub, map_one] using this
  have ht : (2 : PowerSeries S'.K) * PowerSeries.C (S'.C.c 2⁻¹) = 1 := by
    rw [show (2 : PowerSeries S'.K) = PowerSeries.C (S'.C.c 2) by rw [map_ofNat, map_ofNat], ← map_mul, ← map_mul,
      mul_inv_cancel₀ two_ne_zero, map_one, map_one]
  have hz0 : y0 * PowerSeries.C (S'.C.c (S.C.co u1 j 0)) = 1 := by rw [hy0, ← map_mul, ← map_mul, hun0, map_one, map_one]
  have hz1 : y1 * DiscPowerSeries₂ S' u1 j = 1 := by
    rw [hy1, ← discPowerSeries_mul S' _ _ hq1B hu1B, hu1, show (1 : S.K) = S.C.c 1 from (map_one _).symm, discPowerSeries_const, map_one, map_one]
  have hx01 : ‖S.C.co (T.p 1).1 j 0‖ ≤ 1 := ((S.C.nr _ 1 zero_le_one).mp (T.on 1).1.1) j 0
  have hunx : ∀ j', T.e j' = 0 → Un (⊤ : Subring ℂ_[l]) (S.C.co (T.p 1).1 j 0 - (RingHom.id ℂ_[l]) (S'.C.co T.x j' 0)) := by
    intro j' he
    obtain ⟨u, huB, hu, hun⟩ : Un S.C.B ((T.p 1).1 - S.C.c (S'.C.co T.x j' 0)) := by simpa using (T.on 1).2.2.2.2 j' he
    have h0 := coeff_zero_mul_coeff_zero_eq_one S' _ _ (S.C.B.sub_mem hp1B (hcB _)) huB hu j
    rw [map_sub, Pi.sub_apply, Pi.sub_apply, S.C.cs, if_pos rfl] at h0
    exact ⟨_, Subring.mem_top _, h0, (((S.C.nr u 1 zero_le_one).mp hun) j 0)⟩
  have hv0u : IsUnit (T.x - S'.C.c (S.C.co (T.p 1).1 j 0)) :=
    isUnit_sub_const_of_factorization S'.C ⊤ isClosed_univ (RingHom.id ℂ_[l]) (fun s => le_rfl) (fun s => Subring.mem_top _) T.x (S'.C.co T.x)
      (fun j n => rfl) (fun j n => ((S'.C.nr T.x 1 zero_le_one).mp hSh.2.2.1) j n) (fun j => ((S'.C.rg _).mp ⟨T.x, rfl⟩).2 j) T.e
      (fun j n hn => ((hSh.2.2.2.2.2 j).1 n).2.2.1 hn) (fun j hj => (hSh.2.2.2.2.2 j).2 hj) _ (Subring.mem_top _) hx01 hunx
  have hXx0 : X - x0 = PowerSeries.C (T.x - S'.C.c (S.C.co (T.p 1).1 j 0)) := by rw [hX, hx0, map_sub]
  have hv0 : (X - x0) * Ring.inverse (X - x0) = 1 := Ring.mul_inverse_cancel _ (by rw [hXx0]; exact hv0u.map _)
  have hv1 : (X - x1) * Ring.inverse (X - x1) = 1 := (inverse_mem_powerSeriesCoeffSubring ⊤ (X - x1) (fun _ => Subring.mem_top _)
    (Ring.inverse (T.x - S'.C.c (S.C.co (T.p 1).1 j 0))) (Subring.mem_top _)
    (by rw [map_sub, hX, PowerSeries.constantCoeff_C, hx1, constantCoeff_discPowerSeries]; exact Ring.mul_inverse_cancel _ hv0u)).1
  have hyp525 : S.C.co (T.p 1).2 j 0 ≠ 0 := fun h => by rw [h, zero_mul] at hun0; exact zero_ne_one hun0
  obtain ⟨hw, hwA⟩ := inverse_mem_powerSeriesCoeffSubring S'.C.A (y1 + y0) (Aτ.add_mem (discPowerSeries_mem_coeffSubring_A h3 S' _ j) (hCA _))
    (S'.C.c (2 * S.C.co (T.p 1).2 j 0)⁻¹) (hcA' _) (by
      rw [map_add, hy1, constantCoeff_discPowerSeries, hy0, PowerSeries.constantCoeff_C, ← map_add, ← map_mul, ← two_mul,
        mul_inv_cancel₀ (mul_ne_zero two_ne_zero hyp525), map_one])
  set m := (x1 - x0) * Ring.inverse (y1 + y0) with hm
  set v0 := Ring.inverse (X - x0) with hv0d
  set v1 := Ring.inverse (X - x1) with hv1d
  have hmy : m * (y0 + y1) = x1 - x0 := by rw [hm]; linear_combination (x1 - x0) * hw
  have hw' : Ring.inverse (y1 + y0) * (y0 + y1) = 1 := by linear_combination hw
  have hchord := one_sub_slope_mul_chord_function X Y x0 y0 x1 y1 m (Ring.inverse (y1 + y0)) la v0 v1 hYeq hyp524 hyp529 hmy hw' hv0 hv1
  set ep := 1 - m * (Y + y0) * v0 with hep
  have hccm : PowerSeries.constantCoeff m = 0 := by
    rw [hm, map_mul, map_sub, hx1, constantCoeff_discPowerSeries, hx0, PowerSeries.constantCoeff_C, sub_self, zero_mul]
  obtain ⟨hepi, -⟩ := inverse_mem_powerSeriesCoeffSubring ⊤ ep (fun _ => Subring.mem_top _) 1 (Subring.mem_top _)
    (by rw [hep, map_sub, map_one, map_mul, map_mul, hccm]; ring)
  set epi := Ring.inverse ep with hepid
  have hmA : m ∈ Aτ := Aτ.mul_mem (Aτ.sub_mem (discPowerSeries_mem_coeffSubring_A h3 S' _ j) (hCA _)) hwA
  have hXA : X ∈ Aτ := C_mem_powerSeriesCoeffSubring _ _ hSh.1
  have hYA : Y ∈ Aτ := C_mem_powerSeriesCoeffSubring _ _ hSh.2.1
  have hsA : X + x0 + x1 - 1 - la ∈ Aτ :=
    Aτ.sub_mem (Aτ.sub_mem (Aτ.add_mem (Aτ.add_mem hXA (hCA _)) (discPowerSeries_mem_coeffSubring_A h3 S' _ j)) Aτ.one_mem) (hCA _)
  set E := 1 - m ^ 2 * (X + x0 + x1 - 1 - la) with hEd
  obtain ⟨hE, hEiA⟩ := inverse_mem_powerSeriesCoeffSubring S'.C.A E (Aτ.sub_mem Aτ.one_mem (Aτ.mul_mem (Aτ.pow_mem hmA 2) hsA)) 1 S'.C.A.one_mem
    (by rw [hEd, map_sub, map_one, map_mul, map_pow, hccm]; ring)
  set Ei := Ring.inverse E with hEid
  set t2 := PowerSeries.C (S'.C.c 2⁻¹) with ht2
  set z0 := PowerSeries.C (S'.C.c (S.C.co u1 j 0)) with hz0d
  set z1 := DiscPowerSeries₂ S' u1 j with hz1d
  have Q0 := point_module_inverse_family Aτ δ hmul X Y x0 y0 v0 z0 t2 la hv0 hz0 ht hYeq hyp524 hXA hYA (hCA _) (hCA _) (hCA _) (hCA _) (hCA _)
  have Q1 := point_module_inverse_family Aτ δ hmul X Y x1 y1 v1 z1 t2 la hv1 hz1 ht hYeq hyp529 hXA hYA (discPowerSeries_mem_coeffSubring_A h3 S' _ j)
    (discPowerSeries_mem_coeffSubring_A h3 S' _ j) (discPowerSeries_mem_coeffSubring_A h3 S' _ j) (hCA _) (hCA _)
  have key := sum_mul_derivation_sub_mem Aτ δ hmul hδA (fun k => ep * ![1, (Y + y1) * v1] k) (fun k => ![-(Y - y1) * t2 * z1, (X - x1) * t2 * z1] k * epi)
    ![1, (Y + y0) * v0] ![-(Y - y0) * t2 * z0, (X - x0) * t2 * z0]
    ![![Ei, Ei * m], ![m * (X + x0 + x1 - 1 - la) * Ei, 1 + m * (X + x0 + x1 - 1 - la) * Ei * m]]
    (fun l k => by
      fin_cases l <;> fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
      · exact hEiA
      · exact Aτ.mul_mem hEiA hmA
      · exact Aτ.mul_mem (Aτ.mul_mem hmA hsA) hEiA
      · exact Aτ.add_mem Aτ.one_mem (Aτ.mul_mem (Aτ.mul_mem (Aτ.mul_mem hmA hsA) hEiA) hmA))
    (fun l => by
      fin_cases l <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two, mul_one] <;>
        rw [hep] <;> rw [hEd] at hE
      · linear_combination (-(Ei * m)) * hchord - hE
      · linear_combination (-(m * (X + x0 + x1 - 1 - la) * Ei * m) - 1) * hchord - (m * (X + x0 + x1 - 1 - la)) * hE)
    (by
      calc ∑ k, ![-(Y - y1) * t2 * z1, (X - x1) * t2 * z1] k * epi * (ep * ![1, (Y + y1) * v1] k)
          = ∑ k, ![-(Y - y1) * t2 * z1, (X - x1) * t2 * z1] k * ![1, (Y + y1) * v1] k :=
            Finset.sum_congr rfl fun k _ => by linear_combination (![-(Y - y1) * t2 * z1, (X - x1) * t2 * z1] k * ![1, (Y + y1) * v1] k) * hepi
        _ = 1 := Q1.1)
    Q0.1
    (fun j' k => by
      rw [show ![-(Y - y1) * t2 * z1, (X - x1) * t2 * z1] j' * epi * (ep * ![1, (Y + y1) * v1] k) =
        ![-(Y - y1) * t2 * z1, (X - x1) * t2 * z1] j' * ![1, (Y + y1) * v1] k by
          linear_combination (![-(Y - y1) * t2 * z1, (X - x1) * t2 * z1] j' * ![1, (Y + y1) * v1] k) * hepi]
      exact Q1.2.1 j' k)
    (fun l k => by
      fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
      · rw [show ![-(Y - y0) * t2 * z0, (X - x0) * t2 * z0] l * ep =
            ![-(Y - y0) * t2 * z0, (X - x0) * t2 * z0] l * ![1, (Y + y0) * v0] 0 -
              m * (![-(Y - y0) * t2 * z0, (X - x0) * t2 * z0] l * ![1, (Y + y0) * v0] 1) by
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hep]; ring]
        exact Aτ.sub_mem (Q0.2.1 l 0) (Aτ.mul_mem hmA (Q0.2.1 l 1))
      · rw [show ![-(Y - y0) * t2 * z0, (X - x0) * t2 * z0] l * (ep * ((Y + y1) * v1)) =
            ![-(Y - y0) * t2 * z0, (X - x0) * t2 * z0] l * ![1, (Y + y0) * v0] 1 -
              m * (X + x0 + x1 - 1 - la) * (![-(Y - y0) * t2 * z0, (X - x0) * t2 * z0] l * ![1, (Y + y0) * v0] 0) by
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, hep]
            linear_combination (![-(Y - y0) * t2 * z0, (X - x0) * t2 * z0] l) * hchord]
        exact Aτ.sub_mem (Q0.2.1 l 1) (Aτ.mul_mem (Aτ.mul_mem hmA hsA) (Q0.2.1 l 0)))
  rw [sum_mul_derivation_scale δ hmul ![1, (Y + y1) * v1] _ Q1.1 ep epi hepi, Q0.2.2 (hδC _) (hδC _), Q1.2.2 (hδC _) (hδC _),
    hδC, hδC] at key
  have hy1δ : t2 * z1 * δ y1 ∈ Aτ := Aτ.mul_mem (Aτ.mul_mem (hCA _) (discPowerSeries_mem_coeffSubring_A h3 S' _ j)) (hδA _ (discPowerSeries_mem_coeffSubring_A h3 S' _ j))
  have hfin : epi * δ ep + t2 * z1 * δ x1 * ((Y + y1) * v1) ∈ Aτ := by
    have := Aτ.sub_mem (Aτ.neg_mem key) hy1δ
    convert this using 1; ring
  have h2inv : Ring.inverse (2 * y1) = t2 * z1 := by
    have hu : (2 * y1) * (t2 * z1) = 1 := by linear_combination (2 * t2) * hz1 + ht
    calc Ring.inverse (2 * y1) = Ring.inverse (2 * y1) * ((2 * y1) * (t2 * z1)) := by rw [hu, mul_one]
      _ = t2 * z1 := by rw [← mul_assoc, Ring.inverse_mul_cancel _ (IsUnit.of_mul_eq_one _ hu), one_mul]
  have hh := h_eq_zero_of_mem_A₂ S'.C _ (hfin n)
  rw [map_add, map_add] at hh
  simp only [hδe] at hh
  rw [h2inv, mul_comm (PowerSeries.derivative (R := S'.K) ep)]
  linear_combination hh
end PadicSections.G.LocalCurveModels
