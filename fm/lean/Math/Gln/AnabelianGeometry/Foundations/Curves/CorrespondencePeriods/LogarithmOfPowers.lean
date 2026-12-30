import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CorrespondencePeriods.PairingRankStatement
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LogarithmCancellation.LogarithmVanishing
import Gln.AnabelianGeometry.Foundations.Curves.DiscDivisorClasses.ClassOfProduct
import Gln.AnabelianGeometry.Foundations.Curves.ChartReadings.DegreeZero
import Gln.AnabelianGeometry.Foundations.RigidGeometry.FormalLogarithm.DiscRestriction
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

theorem nsmul_cl_eq_cl_pow (hN1 : N1) {K : Type} [NormedCommRing K] (C : Ce K) {u : K} (hu : IsUnit u) (n : ℕ) :
    n • C.cl u = C.cl (u ^ n) := by
  induction n with
  | zero => simp [unitClass_one₂]
  | succ n ih =>
    rw [succ_nsmul, ih, pow_succ, ((hN1 K C).2.1 _ _ (hu.pow n) hu).1]

theorem principalUnit_pow₂ {K : Type} [NormedCommRing K] (C : Ce K) {u : K} (hu : U1 u) (n : ℕ) : U1 (u ^ n) := by
  induction n with
  | zero => simpa using Q.principalUnit_one
  | succ n ih => rw [pow_succ]; exact Q.principalUnit_mul₄ C ih hu

theorem lo_pow_eq_nsmul (hN3 : N3) {l : ℕ} {K : Type} [NormedCommRing K] (C : Ce K) (hQ : C.IsScaledPrimeInvertible l) {u : K} (hu : U1 u) (n : ℕ) :
    lo l (u ^ n) = n • lo l u := by
  induction n with
  | zero =>
    simp only [pow_zero, zero_smul]
    have h := ((hN3 l K C hQ).1 1 (by simpa using Q.principalUnit_one)).1
    simp only [one_pow, sub_self, mul_zero] at h
    exact (tendsto_nhds_unique h tendsto_const_nhds)
  | succ n ih =>
    rw [pow_succ, ((hN3 l K C hQ).1 _ (principalUnit_pow₂ C hu n)).2.2.2.2 u hu, ih, succ_nsmul]

theorem logVanishesOnLevelZeroTorsion_of (hN1 : N1) (hN3 : N3) (hL3 : L3) : LogVanishesOnLevelZeroTorsion := by
  intro l f r _ k ρ R Ω κ _ _ _ P b S F _ _ M τ X z N hz
  have hQ : S.C.toCe.IsScaledPrimeInvertible l := bundledCover_splitting_padic_condition hL3 S
  have hG : S.at z 0 ∈ S.C.toCe.G 1 := (z.1 0).2
  obtain ⟨w, -, hw1, -, hg⟩ := (((hN1 S.K S.C.toCe).2.2 1 zero_le_one).1 _).1 hG
  have hU : U1 (1 + w) := by unfold U1; simpa using hw1
  obtain ⟨v, -, huv, -, -⟩ := (hN1 S.K S.C.toCe).1 _ hU
  have hunit : IsUnit (1 + w) := IsUnit.of_mul_eq_one v huv
  rw [hg] at hz ⊢
  rw [nsmul_cl_eq_cl_pow hN1 _ hunit, ← unitClass_one₂ S.C.toCe] at hz
  have hz' := hz
  rw [((hN1 S.K S.C.toCe).2.1 _ _ (hunit.pow _) isUnit_one).2] at hz'
  obtain ⟨x, hx, y, hy, hx1, hy1, hxy⟩ := hz'
  rw [S.V.md.2.2.1 _ hU]
  have hN := hN3 l S.K S.C.toCe hQ
  have hlo : lo l ((1 + w) ^ l ^ N) = lo l x + lo l y := by
    rw [hxy, one_mul]; exact (hN.1 x hx1).2.2.2.2 y hy1
  have h0 : S.C.toCe.h (lo l ((1 + w) ^ l ^ N)) = 0 := by
    rw [hlo, map_add, gapPart_eq_zero_of_mem_A S.C ((hN.1 x hx1).2.2.1 hx), gapPart_eq_zero_of_mem_B S.C ((hN.1 y hy1).2.2.2.1 hy), add_zero]
  rw [lo_pow_eq_nsmul hN3 _ hQ hU, map_nsmul, nsmul_eq_mul] at h0
  obtain ⟨-, ⟨i, -, -, hi⟩, -⟩ := hQ
  have : ((i : S.K) * (l : S.K)) ^ N * S.C.toCe.h (lo l (1 + w)) = S.C.toCe.h (lo l (1 + w)) := by
    rw [mul_comm i, hi, one_pow, one_mul]
  rw [← this, mul_pow, mul_assoc, ← Nat.cast_pow, h0, mul_zero]

end PadicSections.G.LocalCurveModels
