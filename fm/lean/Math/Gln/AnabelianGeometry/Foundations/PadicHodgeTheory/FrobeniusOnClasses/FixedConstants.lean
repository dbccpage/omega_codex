import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.FrobeniusOnClasses.CoverFrobenius
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.FrobeniusLifts.ApproximateHomomorphism
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.G.SectionDatumSenTheory

theorem cl_sub_cl_mem_of_norm_sub_le (hN : N1) {K : Type} [NormedCommRing K] (Cc : Ce K) {ρ : ℝ} (hρ : ρ < 1) {a a' : K} (ha : U1 a)
    (hd : ‖a' - a‖ ≤ ρ) : U1 a' ∧ IsUnit a ∧ IsUnit a' ∧ Cc.cl a' - Cc.cl a ∈ Cc.G ρ := by
  have := Cc.um.1
  obtain ⟨hN1, hN2, -⟩ := hN K Cc
  obtain ⟨v, hv1, hav, -⟩ := hN1 a ha
  have hv : ‖v‖ ≤ 1 := by
    have e : v = 1 + (v - 1) := by ring
    rw [e]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le Cc.um.2.2.1 (hv1.trans ha.le))
  set t := a' * v with ht
  have ht1 : ‖t - 1‖ ≤ ρ := by
    have e : t - 1 = (a' - a) * v := by rw [ht, sub_mul, hav]
    rw [e]; exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hv).trans hd)
  have htU : U1 t := lt_of_le_of_lt ht1 hρ
  obtain ⟨w, -, htw, -⟩ := hN1 t htU
  have hau : IsUnit a := (Units.mkOfMulEqOne _ _ hav).isUnit
  have htu : IsUnit t := (Units.mkOfMulEqOne _ _ htw).isUnit
  have hat : a' = a * t := by rw [ht, mul_left_comm, hav, mul_one]
  have ha'U : U1 a' := by
    have e : a' - 1 = (a' - a) + (a - 1) := by ring
    show ‖a' - 1‖ < 1
    rw [e]; exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt (lt_of_le_of_lt hd hρ) ha)
  refine ⟨ha'U, hau, hat ▸ hau.mul htu, ?_⟩
  rw [hat, (hN2 a t hau htu).1, add_sub_cancel_left]
  exact AddSubgroup.subset_closure ⟨t, ⟨htU, ht1⟩, rfl⟩

theorem approximateHom_norm_pow_sub_pow_le {S T : Type} [NormedField S] [NormedField T] [IsUltrametricDist T] {s : S → T} {ρ : ℝ}
    (hs : IsApproximateHom s ρ) (hρ1 : ρ ≤ 1) {c : S} (hc : ‖c‖ ≤ 1) (m : ℕ) : ‖s (c ^ m) - s c ^ m‖ ≤ ρ := by
  induction m with
  | zero => simpa using hs.1
  | succ m ih =>
    have hcm : ‖c ^ m‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hc
    have hsc : ‖s c‖ ≤ 1 := (hs.2 c c hc hc).1.trans (max_le hc hρ1)
    have e : s (c ^ (m + 1)) - s c ^ (m + 1) = (s (c ^ m * c) - s (c ^ m) * s c) + (s (c ^ m) - s c ^ m) * s c := by
      rw [pow_succ, pow_succ]; ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hs.2 _ _ hcm hc).2.2 ?_)
    rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) hsc).trans ih

theorem ringHom_pow_prime_pow_eq_self {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f : ℕ} {R : Type} [NormedCommRing R] (P : HeightTwoPeriodRing k ρ f R)
    {B : Type} [Field B] [CharP B l] (ι : IntegerSubring₃ k →+* B) (c : IntegerSubring₃ k) : ι c ^ l ^ (2 * f) = ι c := by
  have hck := mem_and_norm_le_one_of_mem_integerSubring₂ c.2
  have hcs := (P.cs ⟨c, hck.1⟩).2.2.2.2.1 hck.2
  have hw : ‖((c ^ l ^ (2 * f) - c : IntegerSubring₃ k) : ℂ_[l])‖ < 1 := by
    have : ((c ^ l ^ (2 * f) - c : IntegerSubring₃ k) : ℂ_[l]) = (c : ℂ_[l]) ^ l ^ (2 * f) - c := by simp
    rw [this]; exact lt_of_le_of_lt hcs.2.2 P.ul.2.2.2.1
  have h0 := ringHom_eq_zero_of_norm_lt_one ι _ hw
  rwa [map_sub, map_pow, sub_eq_zero] at h0
end PadicSections.G.LocalCurveModels
