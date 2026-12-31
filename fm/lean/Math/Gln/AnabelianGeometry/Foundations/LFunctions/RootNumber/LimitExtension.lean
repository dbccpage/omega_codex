import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.RootNumber.Telescoping
import Gln.AnabelianGeometry.Foundations.LFunctions.RootNumber.Defs
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.TraceApproximation.Main

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open Filter Topology

theorem normalisedTrace_one₂ {l : ℕ} [Fact l.Prime] {C E : Type} [Field C] [Field E] [Algebra ℚ_[l] E]
    (j : E →ₐ[ℚ_[l]] EllAdicAlgClosure l) (W : HE.GK C →* Matrix.GeneralLinearGroup (Fin 2) E)
    (s : HE.GK C →* (EllAdicAlgClosure l)ˣ) : y0 j W s 1 = 2 := by
  simp [y0, Matrix.trace_one]
  exact map_ofNat j 2

theorem norm_heckeChar_pow_eq_one {l : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K]
    (M : Finset (B.HPlace ka K)) (ch : Ide ka K →* (PadicAlgCl l)ˣ) (hH : IsHecke M ch) :
    ∀ (k : ℕ) z, ‖((ch ^ k) z : PadicAlgCl l)‖ = 1 := by
  obtain ⟨n, hn, hch⟩ := hH.1
  intro k z
  have h1 : ‖(ch z : PadicAlgCl l)‖ = 1 := by
    have : ‖(ch z : PadicAlgCl l)‖ ^ n = 1 := by
      rw [← norm_pow, ← Units.val_pow_eq_pow_val, hch z, Units.val_one, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne').1 this
  rw [MonoidHom.pow_apply, Units.val_pow_eq_pow_val, norm_pow, h1, one_pow]

theorem traceDifferenceLimitZero_of (hFin : FunctionFieldDivisorFiniteness) (hLim : TraceClassFunctionApproximation) (hPw : TracePrimePowerNearTwo) : TraceDifferenceLimitZero := by
  intro l p _ hp hlp ka K _ _ _ _ _ g K0 om ψ pi hEnv E _ _ _ _ _ j W s hCtx M x0 ch hx0 hd hH hT
    e he hLC
  have hF : DivisorPlaceFiniteness ka K := hFin ka K hEnv.1
  have he0 : 0 < e := he
  have hχ := norm_heckeChar_pow_eq_one M ch hH
  set S := HeckeConductorPlaces M ch
  let P : ℕ → HE.GK K → PadicAlgCl l := fun i t => y0 j W s (t ^ (l ^ i)) - 2
  have hP : ∀ i t, P (i + 1) t = P i (t ^ l) := by
    intro i t
    simp only [P]
    rw [← pow_mul, pow_succ']
  have hPb : ∀ i t, ‖P i t‖ ≤ ‖(l : PadicAlgCl l)‖ ^ (2 * i) := fun i t =>
    hPw l p K E j W s hCtx t i
  have hD : ∀ i, Tendsto (fun n : ℕ => (tS pi S (P i) (ch ^ (l ^ i)) (e * l ^ (n + 1)) -
      tS pi S (P (i + 1)) (ch ^ (l ^ (i + 1))) (e * l ^ n)) / (l : PadicAlgCl l) ^ (n + 1)) atTop
      (𝓝 0) := by
    intro i
    have hfun : (fun t => P i (t ^ l)) = P (i + 1) := funext fun t => (hP i t).symm
    have hch : (ch ^ (l ^ i)) ^ l = ch ^ (l ^ (i + 1)) := by rw [← pow_mul, ← pow_succ]
    have := diff_lim hF pi S (ch ^ (l ^ i)) (hχ _) he0 (P i) ?_
    · rw [hfun, hch] at this
      exact this
    intro k
    obtain ⟨N, hNn, hNf, hNo, hNi, hNp, φ, hφc, hφa⟩ := hLim l p hp hlp K E j W s hCtx k
    let φ1 : HE.GK K ⧸ N → PadicAlgCl l := fun a => φ (a ^ (l ^ i)) - φ 1
    let φ2 : HE.GK K ⧸ N → PadicAlgCl l := fun a => φ1 (a ^ l)
    have hc1 : ∀ a b, φ1 (b * a * b⁻¹) = φ1 a := fun a b => by
      simp only [φ1]; rw [conj_pow, hφc]
    have hc2 : ∀ a b, φ2 (b * a * b⁻¹) = φ2 a := fun a b => by
      simp only [φ2]; rw [conj_pow, hc1]
    have h01 : φ1 1 = 0 := by simp [φ1]
    have h02 : φ2 1 = 0 := by simp [φ2, h01]
    refine ⟨fun t => φ1 (QuotientGroup.mk t), fun t => ?_, ?_, ?_⟩
    · have h2 : P i t - φ1 (QuotientGroup.mk t) = (y0 j W s (t ^ (l ^ i)) -
          φ (QuotientGroup.mk (t ^ (l ^ i)))) - (y0 j W s 1 - φ (QuotientGroup.mk 1)) := by
        simp only [P, φ1, normalisedTrace_one₂, QuotientGroup.mk_pow, QuotientGroup.mk_one]
        ring
      rw [h2]
      rw [sub_eq_add_neg]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hφa _) ?_)
      rw [norm_neg]
      exact hφa _
    · exact hLC i N hNo hNi hNp φ1 hc1 h01
    · have := hLC (i + 1) N hNo hNi hNp φ2 hc2 h02
      rw [← hch] at this
      refine this.congr fun n => ?_
      simp only [φ2, QuotientGroup.mk_pow]
      rfl
  have htel := tendsto_tS_div_pow_zero_of_telescoping hF pi S ch hχ he0 P hP hPb hD
  refine htel.congr fun n => ?_
  have hm : 0 < e * l ^ n := Nat.mul_pos he0 (pow_pos (Fact.out : l.Prime).pos _)
  have hP0 : P 0 = fun t => y0 j W s t - (fun _ => (2 : PadicAlgCl l)) t := by
    funext t; simp [P]
  have h2 := tS_const_mul hF pi S 2 (fun _ => (1 : PadicAlgCl l)) ch hm
  simp only [mul_one] at h2
  rw [hP0, tS_sub_fun hF pi S _ _ ch hm, h2]

theorem traceDifferenceLimitZero_holds (hFin : FunctionFieldDivisorFiniteness) (hPw : TracePrimePowerNearTwo) : TraceDifferenceLimitZero :=
  traceDifferenceLimitZero_of hFin traceClassFunctionApproximation_holds hPw

end FunctionFieldLFunctionRoots
end G
end PadicSections
