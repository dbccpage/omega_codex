import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.PeriodRing.Statements

noncomputable section
open Classical Matrix

namespace PadicSections.G.GaloisFixedVectors
open PadicSections.G.SectionDatumSenTheory PadicSections.G.HilbertFormsHodgeTate

variable {l : ℕ} [Fact l.Prime]

theorem Gk_and_Gk_of_Gk_sup {k k' : FinitePadicSubfield l} {σ : Au l} (hk : FiniteDimensional ℚ_[l] (k.1 ⊔ k'.1 : IntermediateField ℚ_[l] ℂ_[l]))
    (h : IsIsometryFixingField (⟨k.1 ⊔ k'.1, hk⟩ : FinitePadicSubfield l) σ) : IsIsometryFixingField k σ ∧ IsIsometryFixingField k' σ :=
  ⟨And.intro h.1 (fun a ha => h.2 a (le_sup_left (a := k.1) ha)),
   And.intro h.1 (fun a ha => h.2 a (le_sup_right (a := k.1) ha))⟩

theorem ev_and {k : FinitePadicSubfield l} {P Q : Au l → Prop} (hP : ∀ σ, IsIsometryFixingField k σ → P σ) (hQ : HoldsOnOpenSubgroup₂ Q) :
    HoldsOnOpenSubgroup₂ fun σ => P σ ∧ Q σ := by
  obtain ⟨k', hk'⟩ := hQ
  have hk : FiniteDimensional ℚ_[l] (k.1 ⊔ k'.1 : IntermediateField ℚ_[l] ℂ_[l]) := by
    haveI := k.2; haveI := k'.2; infer_instance
  refine ⟨⟨k.1 ⊔ k'.1, hk⟩, fun σ hσ => ?_⟩
  obtain ⟨h1, h2⟩ := Gk_and_Gk_of_Gk_sup hk hσ
  exact ⟨hP σ h1, hk' σ h2⟩

theorem chi_ne (σ : Au l) : chi σ ≠ 0 := by
  unfold chi
  exact ((Units.isUnit _).map zc).ne_zero

theorem tt (hT : Tate) {k : FinitePadicSubfield l} (t : Au l → ℂ_[l]) (m : ℕ) (b : ℂ_[l]) (hb : b ≠ 0)
    (htb : ∀ σ, IsIsometryFixingField k σ → t σ ^ m * σ b = chi σ * b) (e : ℕ) (he : 0 < e) (Z : ℂ_[l])
    (hZ : HoldsOnOpenSubgroup₂ fun σ => t σ ^ e * σ Z = Z) : Z = 0 := by
  have key : Z ^ m / b ^ e = 0 := by
    refine hT l (e : ℤ) _ (by exact_mod_cast he.ne') ?_
    obtain ⟨k', hk'⟩ := ev_and htb hZ
    refine ⟨k', fun σ hσ => ?_⟩
    obtain ⟨e1, e2⟩ := hk' σ hσ
    have hσb : σ b ≠ 0 := (map_ne_zero σ).mpr hb
    rw [zpow_natCast, map_div₀, map_pow, map_pow]
    rw [mul_div_assoc', div_eq_div_iff (pow_ne_zero _ hσb) (pow_ne_zero _ hb)]
    calc chi σ ^ e * σ Z ^ m * b ^ e = (chi σ * b) ^ e * σ Z ^ m := by ring
      _ = (t σ ^ m * σ b) ^ e * σ Z ^ m := by rw [e1]
      _ = (t σ ^ e * σ Z) ^ m * σ b ^ e := by ring
      _ = Z ^ m * σ b ^ e := by rw [e2]
  rw [div_eq_zero_iff] at key
  rcases key with h | h
  · exact pow_eq_zero_iff'.mp h |>.1
  · exact absurd (pow_eq_zero_iff'.mp h).1 hb

theorem t_ne {k : FinitePadicSubfield l} (t : Au l → ℂ_[l]) (m : ℕ) (b : ℂ_[l])
    (htb : ∀ σ, IsIsometryFixingField k σ → t σ ^ m * σ b = chi σ * b) (hb : b ≠ 0) (hm : 0 < m) (σ : Au l) (hσ : IsIsometryFixingField k σ) :
    t σ ≠ 0 := by
  intro h
  have := htb σ hσ
  rw [h, zero_pow hm.ne', zero_mul] at this
  exact mul_ne_zero (chi_ne σ) hb this.symm

theorem fix_mem (hAx : AxLemma₄) (hU : U0) (k : FinitePadicSubfield l) (x : ℂ_[l]) (hx : ∀ σ, IsIsometryFixingField k σ → σ x = x) : x ∈ k.1 := by
  have hcl : IsClosed (k.1 : Set ℂ_[l]) := (hU l k).1
  obtain ⟨c, hc⟩ := hAx l
  haveI := k.2
  have halg : Algebra.IsAlgebraic ℚ_[l] k.1 := Algebra.IsAlgebraic.of_finite ℚ_[l] k.1
  have hx' : x ∈ closure (k.1 : Set ℂ_[l]) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hΔ : (0 : ℝ) < ε / (|c| + 1) := by positivity
    obtain ⟨y, hy, hxy⟩ := hc k.1 halg x (ε / (|c| + 1)) hΔ (fun σ hσ hfix => by
      rw [hx σ (And.intro hσ hfix), sub_self, norm_zero]; exact hΔ.le)
    refine ⟨y, hy, ?_⟩
    rw [dist_eq_norm]
    calc ‖x - y‖ ≤ c * (ε / (|c| + 1)) := hxy
      _ ≤ |c| * (ε / (|c| + 1)) := mul_le_mul_of_nonneg_right (le_abs_self c) hΔ.le
      _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith [abs_nonneg c]
  rwa [hcl.closure_eq] at hx'

end PadicSections.G.GaloisFixedVectors
