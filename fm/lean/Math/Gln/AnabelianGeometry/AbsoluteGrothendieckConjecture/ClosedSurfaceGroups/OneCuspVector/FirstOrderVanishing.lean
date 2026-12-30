import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.OneCuspVector.TorsionPointValues
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.OneCuspVector.GramFormDualVectors

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Pd
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.ConstantClassPlane AbsoluteGrothendieck.ConstantClassPlane.Free Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime] {h R : ℕ}

theorem hol_C_const (D : PB p h) (c : D.K) : Hol D.β (PowerSeries.C c) := fun _ _ =>
  ⟨{0}, fun _ => PowerSeries.C c, by simp [D.lp_β0.1, expSeries_zero₅], fun _ _ => W72.conv_C c⟩

theorem hol_add_series (D : PB p h) {f g : PowerSeries D.K} (hf : Hol D.β f) (hg : Hol D.β g) : Hol D.β (f + g) :=
  fun r hr => ((D.hFun D.K D.io h D.β D.io_norm D.β_lin).1 r hr _ _ (hf r hr) (hg r hr)).1

theorem hol_mul_series (D : PB p h) {f g : PowerSeries D.K} (hf : Hol D.β f) (hg : Hol D.β g) : Hol D.β (f * g) :=
  fun r hr => ((D.hFun D.K D.io h D.β D.io_norm D.β_lin).1 r hr _ _ (hf r hr) (hg r hr)).2.1

theorem neg_eq_C_mul_and_hol_neg (D : PB p h) {f : PowerSeries D.K} (hf : Hol D.β f) : -f = PowerSeries.C (-1 : D.K) * f ∧
    Hol D.β (-f) := by
  have e : -f = PowerSeries.C (-1 : D.K) * f := by simp
  exact ⟨e, e ▸ hol_mul_series D (hol_C_const D _) hf⟩

theorem val_sum_C_mul_es_mul (D : PB p h) {ψ : AddChar (Fin h → ℤ_[p]) D.K} (hT : Tors D.β ψ) (c : Fin R → D.K)
    (a : Fin R → Fin h → ℤ_[p]) {f : Fin R → PowerSeries D.K} (hf : ∀ i, Hol D.β (f i)) (s : Finset (Fin R)) :
    Hol D.β (∑ i ∈ s, PowerSeries.C (c i) * es (D.β (a i)) * f i) ∧
      val D.β ψ (∑ i ∈ s, PowerSeries.C (c i) * es (D.β (a i)) * f i) = ∑ i ∈ s, c i * ψ (a i) * val D.β ψ (f i) := by
  classical
  obtain ⟨-, -, hv, hC, -, he⟩ := (D.hFun D.K D.io h D.β D.io_norm D.β_lin).2.1 ψ hT
  induction s using Finset.induction_on with
  | empty => exact ⟨by simpa using hol_C_const D 0, by simpa using hC 0⟩
  | insert i s hi ih =>
    have h1 := hol_mul_series D (hol_C_const D (c i)) (hol_es_beta D (a i))
    have h2 := hol_mul_series D h1 (hf i)
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact ⟨hol_add_series D h2 ih.1, by
      rw [(hv _ _ h2 ih.1).1, ih.2, (hv _ _ h1 (hf i)).2, (hv _ _ (hol_C_const D _) (hol_es_beta D _)).2, hC, he]⟩

theorem val_eq_sum_coeff_val (D : PB p h) {ψ : AddChar (Fin h → ℤ_[p]) D.K} (hT : Tors D.β ψ)
    {T : Matrix (Fin R) (Fin R) (PowerSeries D.K)} {xs : Fin R → D.K} {ws : Fin R → Fin R → PowerSeries D.K}
    (hB : EigBasis p D.β T xs ws) {y : D.K} {v : Fin R → PowerSeries D.K} (hv : v ∈ Eig D.β T y) :
    ∃ d : Fin R → D.K, (∀ i, ¬ Eqv D.β (xs i) y → d i = 0) ∧ ((∀ i, d i = 0) → v = 0) ∧ ∀ r,
      val D.β ψ (v r) = ∑ i, d i * val D.β ψ (ws i r) ∧
      val D.β ψ (PowerSeries.derivative (R := D.K) (v r)) - y * val D.β ψ (v r) =
        ∑ i, d i * val D.β ψ (PowerSeries.derivative (R := D.K) (ws i r) - PowerSeries.C (xs i) * ws i r) := by
  obtain ⟨c, hc, e⟩ := fr_eig_co hB hv
  have : ∀ i, ∃ a, c i = 0 ∨ y - xs i = D.β a := fun i => by
    by_cases h0 : Eqv D.β (xs i) y
    · obtain ⟨a, ha⟩ := h0
      exact ⟨a, Or.inr (by rw [ha]; ring)⟩
    · exact ⟨0, Or.inl (hc i h0)⟩
  choose a ha using this
  have hw : ∀ i r, Hol D.β (ws i r) := fun i r => (hB.1.2.2.1 i).1 r
  have e1 : ∀ r, v r = ∑ i, PowerSeries.C (c i) * es (D.β (a i)) * ws i r := fun r => by
    rw [e, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases ha i with h0 | h0 <;> simp [h0]
  refine ⟨fun i => c i * ψ (a i), fun i hi => by simp only [hc i hi, zero_mul], fun h0 => ?_, fun r => ?_⟩
  · obtain ⟨⟨s, hs⟩, -⟩ := hT
    have h1 : ∀ i, c i = 0 := fun i => (mul_eq_zero.1 (h0 i)).resolve_right fun h2 => by
      have h3 := hs (a i)
      rw [h2, zero_pow (pow_ne_zero s (Fact.out : p.Prime).ne_zero)] at h3
      exact zero_ne_one h3
    funext r
    simp [e1, h1]
  · obtain ⟨s1, s2⟩ := val_sum_C_mul_es_mul D hT c a (fun i => hw i r) Finset.univ
    obtain ⟨s3, s4⟩ := val_sum_C_mul_es_mul D hT c a
      (f := fun i => PowerSeries.derivative (R := D.K) (ws i r) - PowerSeries.C (xs i) * ws i r) (fun i => by
        rw [sub_eq_add_neg]
        exact hol_add_series D (hol_derivative D (hw i r)) (neg_eq_C_mul_and_hol_neg D (hol_mul_series D (hol_C_const D _) (hw i r))).2) Finset.univ
    rw [← e1] at s1 s2
    refine ⟨s2, ?_⟩
    obtain ⟨-, -, hv, hC, -⟩ := (D.hFun D.K D.io h D.β D.io_norm D.β_lin).2.1 ψ hT
    have e2 : PowerSeries.derivative (R := D.K) (v r) = PowerSeries.C y * v r + ∑ i, PowerSeries.C (c i) * es (D.β (a i)) *
        (PowerSeries.derivative (R := D.K) (ws i r) - PowerSeries.C (xs i) * ws i r) := by
      rw [e1, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases ha i with h0 | h0
      · simp [h0]
      · rw [Derivation.leibniz, Derivation.leibniz, derivative_expSeries₂, ← h0, PowerSeries.derivative_C, map_sub]
        simp only [smul_eq_mul]
        ring
    rw [e2, (hv _ _ (hol_mul_series D (hol_C_const D y) s1) s3).1, (hv _ _ (hol_C_const D y) s1).2, hC, s4, add_sub_cancel_left]

theorem eigensection_first_order_cusp_multiple (D : PDc p h R) {ψ : AddChar (Fin h → ℤ_[p]) D.K} (hT : Tors D.β ψ) {v : Fin R → PowerSeries D.K}
    (hv : v ∈ D.Kx) (c : D.K) (h0 : ∀ r, val D.β ψ (v r) = c * val D.β ψ (restrictYZero (D.cu r)))
    (h1 : ∀ r, val D.β ψ (PowerSeries.derivative (R := D.K) (v r)) - D.x * val D.β ψ (v r) -
      c * val D.β ψ (PowerSeries.derivative (R := D.K) (restrictYZero (D.cu r))) = 0) : v = 0 := by
  obtain ⟨xs, ws, hB⟩ := D.eb
  obtain ⟨d, d1, d2, d3⟩ := val_eq_sum_coeff_val D.toPB hT hB (Kx_le_eig D hv)
  obtain ⟨d', d1', -, d3'⟩ := val_eq_sum_coeff_val D.toPB hT hB (y := 0) (v := fun r => restrictYZero (D.cu r))
    (Submodule.subset_span ⟨fun r => hol_res0_of_A D.toPB fun n => (D.cuspVectorBounded n r).1, fr_res_eig D.cusp_eigen_or_tower⟩)
  have e : ∀ y : Fin R → D.K, ∑ i, (d i - c * d' i) * y i = ∑ i, d i * y i - c * ∑ i, d' i * y i := fun y => by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have h2 := hB.2.2.2.1 ψ hT (fun i => d i - c * d' i)
    (fun r => by rw [e, ← (d3 r).1, ← (d3' r).1, h0, sub_self])
    (fun r => by rw [e, ← (d3 r).2, ← (d3' r).2, zero_mul, sub_zero, h1])
  refine d2 fun i => ?_
  by_cases h3 : Eqv D.β (xs i) D.x
  · have h4 : d i - c * d' i = 0 := congrFun h2 i
    rwa [d1' i fun h5 => D.x_ne (fr_eqv_trans D.toPB (fr_eqv_symm D.toPB h5) h3), mul_zero, sub_zero] at h4
  · exact d1 i h3

end
end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Pd
