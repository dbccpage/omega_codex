import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ChordModules.NormBounds
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

section D
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r r' : ℕ} {R Ω κ : Type} [NormedCommRing R] [Field Ω] [Field κ]
  {P : HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ} {E : El P b a ε} {S : Sv P r} {S' : Sv P r'}
  (T : Tm E S S') (W : DoubleSeries S S')

theorem coeff_psi_eq_const_coeff (z : S'.K) (j : Fin (r' + 1)) (i : ℤ) : W.C.co (W.ψ z) j i = S.C.c (S'.C.co z j i) :=
  W.ok.2 z j i

theorem psi_const_eq_const_const (s : ℂ_[l]) : W.ψ (S'.C.c s) = W.C.c (S.C.c s) := by
  apply laurent_eq_of_coeff_eq W.C.toLr
  funext j i
  show W.C.co (W.ψ (S'.C.c s)) j i = W.C.co (W.C.c (S.C.c s)) j i
  rw [coeff_psi_eq_const_coeff, S'.C.cs, W.C.cs]
  split_ifs <;> simp

theorem norm_psi_le₂ (z : S'.K) : ‖W.ψ z‖ ≤ ‖z‖ := by
  refine (W.C.nr _ ‖z‖ (norm_nonneg _)).2 fun j i => ?_
  rw [coeff_psi_eq_const_coeff]
  exact (norm_laurent_const_le S.C.toLr _).trans ((S'.C.nr z ‖z‖ (norm_nonneg _)).1 le_rfl j i)

theorem psi_mem_A_of_mem (hL3 : L3) {z : S'.K} (hz : z ∈ S'.C.A) : W.ψ z ∈ W.C.A := by
  have hcont : Continuous S.C.c := AddMonoidHomClass.continuous_of_bound S.C.c 1 (fun x => by
    rw [one_mul]; exact norm_laurent_const_le S.C.toLr x)
  have hmul : ∀ (c : IntegerSubring₃ k) (s : ℂ_[l]), S.C.c.toAddMonoidHom (S'.C.ι c * s) = W.C.ι c * S.C.c.toAddMonoidHom s := by
    intro c s
    rw [S'.V.md.1, W.ok.1]
    simp [map_mul]
  have h := ((hL3 r' (IntegerSubring₃ k) ℂ_[l] S'.K S'.D S'.C).2.2.2 S.K W.K W.C S.C.c.toAddMonoidHom W.ψ hcont hmul W.ok.2 z).1
  have ha : S'.C.a z = z := ((S'.C.sp z).2.2.2.1).1 hz
  rw [ha] at h
  exact ((W.C.sp _).2.2.2.1).2 h.symm

theorem doubleSeries_const_mem_A (hL3 : L3) (s : S.K) : W.C.c s ∈ W.C.A :=
  ((hL3 r' (IntegerSubring₃ k) S.K W.K S'.D W.C).2.1 s 0).1

theorem exists_inv_psi_x_sub_const (s : S.K) (hs : ‖s‖ ≤ 1)
    (hs0 : ∀ j, T.e j = 0 → ∃ v, (s - S.C.c (S'.C.co T.x j 0)) * v = 1 ∧ ‖v‖ ≤ 1) :
    ∃ y, (W.ψ T.x - W.C.c s) * y = 1 ∧ ‖y‖ ≤ 1 := by
  haveI := S.C.um.1
  obtain ⟨-, -, hx1, -, -, hj⟩ := T.sh.1
  have hco' : ∀ j i, W.C.co (W.ψ T.x - W.C.c s) j i = S.C.c (S'.C.co T.x j i) - (if i = 0 then s else 0) := by
    intro j i
    rw [map_sub, Pi.sub_apply, Pi.sub_apply, coeff_psi_eq_const_coeff, W.C.cs]
  have hxle : ∀ j i, ‖S.C.c (S'.C.co T.x j i)‖ ≤ 1 := fun j i =>
    (norm_laurent_const_le S.C.toLr _).trans (((S'.C.nr T.x ‖T.x‖ (norm_nonneg _)).1 le_rfl j i).trans hx1)
  refine exists_inv_of_unit_leading_coeff W.C.toLr (isCompleteUltrametricRing_of_ce W.C.toCe) _ (fun j => if 0 < T.e j then -(2 * (T.e j : ℤ)) else 0) ρ
    (heightTwoPeriodRing_radius_nonneg P) P.ul.2.2.2.1 (fun j => ?_) (fun j i => ?_) (fun j i hi => ?_)
  · show ∃ v, W.C.co (W.ψ T.x - W.C.c s) j _ * v = 1 ∧ ‖v‖ ≤ 1
    rw [hco']
    by_cases he : 0 < T.e j
    · rw [if_pos he, if_neg (by omega), sub_zero]
      have h1 := (hj j).2 he
      have hne : S'.C.co T.x j (-(2 * (T.e j : ℤ))) ≠ 0 := by
        intro h0; rw [h0, norm_zero] at h1; exact zero_ne_one h1
      refine ⟨S.C.c (S'.C.co T.x j (-(2 * (T.e j : ℤ))))⁻¹, ?_, ?_⟩
      · rw [← map_mul, mul_inv_cancel₀ hne, map_one]
      · refine (norm_laurent_const_le S.C.toLr _).trans ?_
        rw [norm_inv, h1, inv_one]
    · have he0 : T.e j = 0 := by omega
      rw [if_neg he, if_pos rfl]
      obtain ⟨v, hv, hvn⟩ := hs0 j he0
      exact ⟨-v, by linear_combination hv, by rw [norm_neg]; exact hvn⟩
  · rw [hco']
    refine ultrametric_norm_sub_le_of_le₈ (hxle j i) ?_
    split_ifs
    · exact hs
    · simp
  · rw [hco']
    have hN : (if 0 < T.e j then -(2 * (T.e j : ℤ)) else 0) = -(2 * (T.e j : ℤ)) := by
      split_ifs with he
      · rfl
      · have : T.e j = 0 := by omega
        simp [this]
    rw [hN] at hi
    have hi0 : i ≠ 0 := by omega
    rw [if_neg hi0, sub_zero]
    refine (norm_laurent_const_le S.C.toLr _).trans ?_
    exact norm_le_radius_of_lt_one P (((hj j).1 i).1) (((hj j).1 i).2.2.1 hi)
end D

end PadicSections.G.LocalCurveModels
