import Gln.AutomorphicForms.GeneralLinear.EisensteinSums.PowerSumIndependence
import Gln.AutomorphicForms.GeneralLinear.Proofs.PrimePowerMeans.NormSquareExpansion

open NumberField IsDedekindDomain RamanujanSelberg Polynomial Filter Topology Set
open scoped Classical NNReal ENNReal ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.PrimePowerMeanDiagonal
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletAnalysis GeneralLinearForms.LargePlaceSets GeneralLinearForms.PrimePowerMeans GeneralLinearForms.EisensteinSums

theorem diag {B : Type} (s : Finset (ℝ × B)) (x : ℝ × B → ℂ) (P : B → B → Prop) (hP : ∀ c d, P c d ↔ c = d)
    (hs : ∀ i ∈ s, i.1 ≤ 0) :
    ∑ i ∈ s ×ˢ s, (x i.1 * conj (x i.2)) * (if i.1.1 + i.2.1 = 0 then (if P i.1.2 i.2.2 then (1 : ℂ) else 0) else 0) =
      ((∑ c ∈ s, (if c.1 = 0 then ‖x c‖ ^ 2 else 0) : ℝ) : ℂ) := by
  rw [Finset.sum_product, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun c hc => ?_
  simp only [hP]
  rw [Finset.sum_eq_single c]
  · by_cases h : c.1 = 0
    · simp [h, Complex.mul_conj']
    · have : c.1 + c.1 ≠ 0 := fun h' => h (by linarith)
      simp [h, this]
  · intro d hd hdc
    by_cases h : c.1 + d.1 = 0
    · have h1 := hs c hc
      have h2 := hs d hd
      have : c.2 ≠ d.2 := fun h' => hdc (Prod.ext (by linarith) h'.symm)
      simp [this]
    · simp [h]
  · intro h; exact absurd hc h

theorem main : NumberFieldPlaces.St_q1 → DirichletAnalysis.St_pole → EulerProductPoles.St_pair → St_nr := by
  intro hq1 hpole hpair Θ F _ _ S C μ hok hμ
  have hq : ∀ v : Pl F, 2 ≤ q v := (hq1 F).1
  have hQ : ∀ p : PlaceExponentPair F, 1 < Qp p := fun p =>
    one_lt_pow₀ (by linarith [hq p.1]) p.2.pos.ne'
  have A := hpole (PlaceExponentPair F) Qp hQ
  have key := A.sum ((ℝ × C.B) × (ℝ × C.B)) (μ.support ×ˢ μ.support).val (Ici 1)
    (fun i p => (μ i.1 * conj (μ i.2)) * (((Qp p ^ (i.1.1 + i.2.1) : ℝ) : ℂ) *
      lw S (fun p => ps 1 (C.sys i.1.2) p * conj (ps 1 (C.sys i.2.2) p)) p))
    (fun i => (μ i.1 * conj (μ i.2)) *
      (if i.1.1 + i.2.1 = 0 then (if EqOff S (C.sys i.1.2) (C.sys i.2.2) then 1 else 0) else 0))
    (fun i hi => by
      refine A.smul _ _ _ _ ?_
      have h0 := hpair Θ hok F S _ _ (C.cusp i.1.2) (C.cusp i.2.2)
      have hi' := Finset.mem_product.1 (show i ∈ μ.support ×ˢ μ.support from hi)
      by_cases h : i.1.1 + i.2.1 = 0
      · simp only [h, Real.rpow_zero, Complex.ofReal_one, one_mul, if_true]; exact h0
      · have h1 := hμ _ hi'.1
        have h2 := hμ _ hi'.2
        have h3 : 0 < -(i.1.1 + i.2.1) := by
          rcases lt_or_eq_of_le (add_nonpos h1 h2) with h4 | h4
          · linarith
          · exact absurd h4 h
        have := A.down _ _ _ h3 h0
        simpa [h] using this)
  unfold HasSimplePoleOnLogDerivSeries
  have e1 : lw S (fun p => ((‖μ.sum fun x a => a * (((Qp p ^ x.1 : ℝ) : ℂ) * ps 1 (C.sys x.2) p)‖ ^ 2 : ℝ) : ℂ)) =
      fun p => ((μ.support ×ˢ μ.support).val.map fun i => (μ i.1 * conj (μ i.2)) * (((Qp p ^ (i.1.1 + i.2.1) : ℝ) : ℂ) *
        lw S (fun p => ps 1 (C.sys i.1.2) p * conj (ps 1 (C.sys i.2.2) p)) p)).sum := by
    funext p
    change _ = ∑ i ∈ μ.support ×ˢ μ.support, _
    by_cases hp : p.1 ∈ S
    · simp [lw, hp]
    · simp only [lw, hp, if_false, Finsupp.sum]
      rw [NormSquareExpansion.sq_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Real.rpow_add (by linarith [hQ p]), map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
      ring
  have e2 : ((μ.sum fun x a => if x.1 = 0 then ‖a‖ ^ 2 else 0 : ℝ) : ℂ) =
      ((μ.support ×ˢ μ.support).val.map fun i => (μ i.1 * conj (μ i.2)) *
        (if i.1.1 + i.2.1 = 0 then (if EqOff S (C.sys i.1.2) (C.sys i.2.2) then (1 : ℂ) else 0) else 0)).sum := by
    change _ = ∑ i ∈ μ.support ×ˢ μ.support, _
    rw [diag _ _ (fun c d => EqOff S (C.sys c) (C.sys d))
      (fun c d => ⟨C.inj c d, fun h => h ▸ fun _ _ => rfl⟩) hμ]
    rfl
  rw [e1, e2]
  exact key

end GeneralLinearForms.Proofs₂.PrimePowerMeanDiagonal
