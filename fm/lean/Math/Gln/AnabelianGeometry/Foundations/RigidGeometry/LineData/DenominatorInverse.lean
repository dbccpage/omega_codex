import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LineData.InverseCoefficients
noncomputable section
open Classical Filter Topology
namespace PadicSections.G.LocalCurveModels.Q
open PadicSections.B PadicSections.G.SectionDatumSenTheory
section D
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r r' : ℕ} {R : Type} [NormedCommRing R] {P : HeightTwoPeriodRing k ρ f R} {S : Sv P r} {S' : Sv P r'}

theorem norm_const_le_lineData (s : ℂ_[l]) : ‖S.C.c s‖ ≤ ‖s‖ :=
  (S.C.nr _ ‖s‖ (norm_nonneg s)).2 fun j i => by rw [S.C.cs]; split_ifs <;> simp

theorem const_mem_integralRationalCoeffSubring (U : Subring S.K) (hU1 : ∀ s, S.C.c s ∈ U) {s : ℂ_[l]} (hs : s ∈ k.1) (hsn : ‖s‖ ≤ 1) :
    S.C.c s ∈ IntegralRationalCoeffSubring S U :=
  ⟨hU1 s, (norm_const_le_lineData s).trans hsn, fun j i => by rw [S.C.cs]; split_ifs; exacts [hs, k.1.zero_mem]⟩

theorem const_mem_K_of_mem_integralRationalCoeffSubring (W : DoubleSeries S S') (U : Subring S.K) (hU : IsClosed (U : Set S.K)) {s : S.K} (hs : s ∈ IntegralRationalCoeffSubring S U) :
    W.C.c s ∈ CoeffSubringSeries W.C (IntegralRationalCoeffSubring S U) (integralRationalCoeffSubring_closed S U hU) :=
  fun j n => by rw [W.C.cs]; split_ifs; exacts [hs, Subring.zero_mem _]

theorem psi_mem_of_rational_coeff_of_norm_le_one (W : DoubleSeries S S') (U : Subring S.K) (hU : IsClosed (U : Set S.K)) (hU1 : ∀ s, S.C.c s ∈ U) {x : S'.K}
    (hx : ∀ j n, S'.C.co x j n ∈ k.1) (hxn : ‖x‖ ≤ 1) : W.ψ x ∈ CoeffSubringSeries W.C (IntegralRationalCoeffSubring S U) (integralRationalCoeffSubring_closed S U hU) :=
  fun j n => by rw [W.ok.2 x j n]; exact const_mem_integralRationalCoeffSubring U hU1 (hx j n) ((norm_co_le_norm S'.C.toLr x j n).trans hxn)

theorem continuous_bundledCover_const : Continuous (S.C.c.toAddMonoidHom) := by
  refine (LipschitzWith.of_dist_le_mul fun x y => ?_).continuous (K := 1)
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
  change ‖S.C.c x - S.C.c y‖ ≤ ‖x - y‖
  rw [← map_sub]; exact norm_const_le_lineData _

theorem psi_mem_A (hL3 : L3) (W : DoubleSeries S S') {x : S'.K} (hx : x ∈ S'.C.A) : W.ψ x ∈ W.C.A := by
  have hι : ∀ (c : IntegerSubring₃ k) (s : ℂ_[l]), S.C.c.toAddMonoidHom (S'.C.ι c * s) = W.C.ι c * S.C.c.toAddMonoidHom s := by
    intro c s
    rw [S'.V.md.1, W.ok.1]
    simp [map_mul]
  have h4 := (hL3 r' (IntegerSubring₃ k) ℂ_[l] S'.K S'.D S'.C).2.2.2 S.K W.K W.C S.C.c.toAddMonoidHom W.ψ continuous_bundledCover_const hι W.ok.2 x
  have hax : S'.C.a x = x := ((S'.C.sp x).2.2.2.1).1 hx
  rw [hax] at h4
  exact ((W.C.sp _).2.2.2.1).2 h4.1.symm

theorem ring_inverse_eq_of_mul_eq_one {K : Type} [CommRing K] {z y : K} (h : z * y = 1) : Ring.inverse z = y := by
  have hu : IsUnit z := IsUnit.of_mul_eq_one y h
  calc Ring.inverse z = Ring.inverse z * (z * y) := by rw [h, mul_one]
    _ = y := by rw [← mul_assoc, Ring.inverse_mul_cancel z hu, one_mul]
end D

section E
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r r' : ℕ} {R Ω κ : Type} [NormedCommRing R] [Field Ω] [Field κ] {P : HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ}
  {a : κ} {ε : ℤˣ} {E : El P b a ε} {S : Sv P r} {S' : Sv P r'}

theorem coeff_termDenominator (T : Tm E S S') (W : DoubleSeries S S') (i : Fin 3) (j : Fin (r' + 1)) (n : ℤ) :
    W.C.co (TermDenominator T W i) j n = S.C.c (S'.C.co T.x j n) - if n = 0 then (T.p i).1 else 0 := by
  unfold TermDenominator
  rw [map_sub, Pi.sub_apply, Pi.sub_apply, W.ok.2, W.C.cs]

theorem termDenominator_inv (T : Tm E S S') (W : DoubleSeries S S') (i : Fin 3) (U : Subring S.K) (hU : IsClosed (U : Set S.K))
    (hU1 : ∀ s, S.C.c s ∈ U) (hUn : ∀ j, T.e j = 0 → Un U ((T.p i).1 - S.C.c (S'.C.co T.x j 0)))
    (hp : (T.p i).1 ∈ IntegralRationalCoeffSubring S U) :
    ∃ y ∈ CoeffSubringSeries W.C (IntegralRationalCoeffSubring S U) (integralRationalCoeffSubring_closed S U hU), TermDenominator T W i * y = 1 := by
  obtain ⟨hxA, -, hxn, -, -, hxj⟩ := T.sh.1
  have hxc : ∀ j n, _ := fun j n => (hxj j).1 n
  have hxe : ∀ j, _ := fun j => (hxj j).2
  have hum := S.C.um.1
  have nsub : ∀ u v : S.K, ‖u - v‖ ≤ max ‖u‖ ‖v‖ := fun u v => by
    rw [sub_eq_add_neg]; simpa using IsUltrametricDist.norm_add_le_max u (-v)
  have hz : TermDenominator T W i ∈ CoeffSubringSeries W.C (IntegralRationalCoeffSubring S U) (integralRationalCoeffSubring_closed S U hU) :=
    Subring.sub_mem _ (psi_mem_of_rational_coeff_of_norm_le_one W U hU hU1 (fun j n => (hxc j n).1) hxn) (const_mem_K_of_mem_integralRationalCoeffSubring W U hU hp)
  have hcx : ∀ j n, ‖S.C.c (S'.C.co T.x j n)‖ ≤ 1 := fun j n => (norm_const_le_lineData _).trans ((norm_co_le_norm S'.C.toLr _ j n).trans hxn)
  obtain ⟨ρ', h0, h1, h2⟩ := exists_uniform_bound_lt_one_of_tendsto_atBot (S'.C.co T.x) (fun j => ((S'.C.rg _).1 ⟨T.x, rfl⟩).2 j)
    (fun j => -(2 * T.e j : ℤ)) fun j n hn => (hxc j n).2.2.1 hn
  refine exists_inv_mem_coeffSubringSeries W.C (IntegralRationalCoeffSubring S U) (integralRationalCoeffSubring_closed S U hU) hz (fun j => -(2 * T.e j : ℤ)) ρ' h0 h1 (fun j => ?_)
    (fun j n => ?_) (fun j n hn => ?_) |>.imp fun y hy => ⟨hy.1, hy.2.1⟩
  · by_cases he : T.e j = 0
    · have hN : -(2 * T.e j : ℤ) = 0 := by simp [he]
      rw [hN, coeff_termDenominator, if_pos rfl]
      obtain ⟨y, hyU, hyd, hyn⟩ := hUn j he
      have hd : ∀ j' n', S.C.co ((T.p i).1 - S.C.c (S'.C.co T.x j 0)) j' n' ∈ k.1 := by
        intro j' n'
        rw [map_sub, Pi.sub_apply, Pi.sub_apply, S.C.cs]
        refine k.1.sub_mem (hp.2.2 j' n') ?_
        split_ifs
        · exact (hxc j 0).1
        · exact k.1.zero_mem
      have hdn : ‖(T.p i).1 - S.C.c (S'.C.co T.x j 0)‖ ≤ 1 :=
        (nsub _ _).trans (max_le hp.2.1 (hcx j 0))
      have hk := coeff_inverse_mem_field S hd hdn hyd hyn
      refine ⟨-y, ⟨U.neg_mem hyU, by rw [norm_neg]; exact hyn, fun j' n' => ?_⟩, by linear_combination hyd, by rw [norm_neg]; exact hyn⟩
      rw [map_neg, Pi.neg_apply, Pi.neg_apply]
      exact k.1.neg_mem (hk j' n')
    · have hN : -(2 * T.e j : ℤ) ≠ 0 := by omega
      rw [coeff_termDenominator, if_neg hN, sub_zero]
      have h1' := hxe j (Nat.pos_of_ne_zero he)
      have hs0 : S'.C.co T.x j (-(2 * T.e j : ℤ)) ≠ 0 := fun h => by rw [h, norm_zero] at h1'; norm_num at h1'
      refine ⟨S.C.c (S'.C.co T.x j (-(2 * T.e j : ℤ)))⁻¹, const_mem_integralRationalCoeffSubring U hU1 (k.1.inv_mem (hxc j _).1) (by rw [norm_inv, h1', inv_one]), ?_,
        (norm_const_le_lineData _).trans (by rw [norm_inv, h1', inv_one])⟩
      rw [← map_mul, mul_inv_cancel₀ hs0, map_one]
  · rw [coeff_termDenominator]
    refine (nsub _ _).trans (max_le (hcx j n) ?_)
    split_ifs
    · exact hp.2.1
    · simp
  · have hn0 : n ≠ 0 := by omega
    rw [coeff_termDenominator, if_neg hn0, sub_zero]
    exact (norm_const_le_lineData _).trans (h2 j n hn)
end E
end PadicSections.G.LocalCurveModels.Q
