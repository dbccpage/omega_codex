import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.SenTheory.SenOperatorFamily
noncomputable section
open Classical
namespace PadicSections.G.SectionDatumSenTheory

theorem G0_A_isom {l : ℕ} [Fact l.Prime] (σ : Au l) (h : Iso σ) : Isometry σ :=
  AddMonoidHomClass.isometry_of_norm σ h

theorem G0_A_qiso (l : ℕ) [Fact l.Prime] : Isometry (algebraMap ℚ_[l] ℂ_[l]) :=
  AddMonoidHomClass.isometry_of_norm (algebraMap ℚ_[l] ℂ_[l]) fun x => by
    have := PadicComplex.norm_extends' l x
    exact this

theorem G0_A_fixQ {l : ℕ} [Fact l.Prime] (σ : Au l) (h : Iso σ) (a : ℚ_[l]) :
    σ (algebraMap ℚ_[l] ℂ_[l] a) = algebraMap ℚ_[l] ℂ_[l] a := by
  have hc := (G0_A_qiso l).continuous
  have hs := (G0_A_isom σ h).continuous
  have := (Padic.denseRange_ratCast l).equalizer (hs.comp hc) hc (funext fun q => by simp)
  exact congrFun this a

theorem norm_padicInt_coe_padicComplex {l : ℕ} [Fact l.Prime] (x : ℤ_[l]) : ‖(zc x : ℂ_[l])‖ = ‖x‖ := by
  simp only [zc, RingHom.coe_comp, Function.comp_apply]
  have := PadicComplex.norm_extends' l (PadicInt.Coe.ringHom x)
  exact this

theorem G0_A_toZMod {l : ℕ} [Fact l.Prime] (c : ℤ_[l]) (m n : ℕ)
    (h : ‖c - (n : ℤ_[l])‖ ≤ ((l : ℝ) ^ m)⁻¹) : PadicInt.toZModPow m c = (n : ZMod (l ^ m)) := by
  have h2 : c - (n : ℤ_[l]) ∈ Ideal.span {(l : ℤ_[l]) ^ m} := by
    rw [← PadicInt.norm_le_pow_iff_mem_span_pow]
    simpa [zpow_neg, zpow_natCast] using h
  rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, map_natCast, sub_eq_zero] at h2
  exact h2

theorem G0_A_chi {l : ℕ} [Fact l.Prime] (σ : Au l) (m n : ℕ) (z : ℂ_[l]) (hz : z ^ l ^ m = 1)
    (h : ‖chi σ - n‖ ≤ ((l : ℝ) ^ m)⁻¹) : σ z = z ^ n := by
  rw [cyclotomicCharacter.spec l σ z hz]
  have h1 : ‖((cyclotomicCharacter ℂ_[l] l σ : ℤ_[l]ˣ) : ℤ_[l]) - (n : ℤ_[l])‖ ≤ ((l : ℝ) ^ m)⁻¹ := by
    rw [← norm_padicInt_coe_padicComplex, map_sub, map_natCast]; exact h
  rw [G0_A_toZMod _ m n h1, ZMod.val_natCast]
  conv_rhs => rw [← Nat.div_add_mod n (l ^ m), pow_add, pow_mul, hz, one_pow, one_mul]

end PadicSections.G.SectionDatumSenTheory
