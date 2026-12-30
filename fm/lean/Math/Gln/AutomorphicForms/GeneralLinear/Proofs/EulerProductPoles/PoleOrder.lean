import Gln.AutomorphicForms.GeneralLinear.Proofs.EulerProductPoles.AnalyticOrderSum

open Filter Complex Set Metric
open scoped Topology Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.EulerProductPoleOrder₃
open NumberField IsDedekindDomain RamanujanSelberg
open scoped ComplexConjugate
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletAnalysis GeneralLinearForms.EulerProductPoles

theorem u_zero {F : Type} [Field F] [NumberField F] (S : Finset (Pl F)) (a : Sys F) (u : ℝ)
    (hq : ∀ (S : Finset (Pl F)) (u : ℝ), (∀ v ∉ S, qs v (u * I) = 1) → u = 0) (n : ℕ) (hn : 0 < n)
    (hcard : ∀ v ∉ S, (a v).card = n) (hprod : ∀ v ∉ S, (a v).prod ≠ 0)
    (h : ∀ v ∉ S, a v = (a v).map (· * qs v (u * I))) : u = 0 := by
  have h1 : ∀ v ∉ S, qs v (((n * u : ℝ) : ℂ) * I) = 1 := by
    intro v hv
    have e := congrArg Multiset.prod (h v hv)
    rw [Multiset.prod_map_mul, Multiset.map_id', Multiset.map_const', Multiset.prod_replicate, hcard v hv] at e
    have hc : qs v (u * I) ^ n = 1 := mul_left_cancel₀ (hprod v hv) (by rw [mul_one]; exact e.symm)
    unfold qs at hc ⊢
    rw [show -(((n * u : ℝ) : ℂ) * I) = (n : ℂ) * (-((u : ℂ) * I)) by push_cast; ring, Complex.cpow_nat_mul]
    exact hc
  have := hq S (n * u) h1
  rcases mul_eq_zero.1 this with h0 | h0
  · exact absurd h0 (Nat.cast_ne_zero.2 hn.ne')
  · exact h0

theorem main : NumberFieldPlaces.St_q1 → AllFieldsEulerProductRules → St_ord := by
  intro hq1 heul Θ F _ _ S hok
  have api := hok.api F
  have hone : Θ.Cusp S one := api.one S
  have EA := heul F
  choose! H u mm hHd hHne hEul hcase using hok.g3 F S
  set o : ℝ → Sys F → ℤ := fun w a => if Θ.Cusp S a ∧ 0 < 1 + w then
    (mm a one : ℤ) * (if w = 0 ∧ u a one = 0 then 1 else 0) - (analyticOrderNatAt (H a one) (1 + (w : ℂ)) : ℤ)
    else 0 with hodef
  have hi : ∀ w a, Θ.Cusp S a → 0 < o w a → w = 0 ∧ EqOff S a one := by
    intro w a ha hpos
    simp only [hodef] at hpos
    by_cases h : Θ.Cusp S a ∧ 0 < 1 + w
    · rw [if_pos h] at hpos
      by_cases hP : w = 0 ∧ u a one = 0
      · rw [if_pos hP] at hpos
        refine ⟨hP.1, ?_⟩
        rcases hcase a one ha hone with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · intro v hv
          rw [h2 v hv, hP.2]
          simp [tw, qs]
        · rw [h1] at hpos; simp at hpos; omega
      · rw [if_neg hP] at hpos; simp at hpos; omega
    · rw [if_neg h] at hpos; exact absurd hpos (lt_irrefl 0)
  have hbind : ∀ t : Multiset ℂ, (t.bind fun a => {a}) = t := fun t => by
    induction t using Multiset.induction_on <;> simp [*]
  have hL : ∀ x : ℝ × Sys F, Θ.Cusp S x.2 → IsEuler S (fun v => eulerFactorPolynomial (x.2 v))
      (fun s => H x.2 one s / (s - 1 - u x.2 one * I) ^ mm x.2 one) := fun x hx =>
    EA.congr S (fun v => eulerFactorPolynomial (ten (x.2 v) (cj one v))) (fun v => eulerFactorPolynomial (x.2 v)) _ _
      (fun v _ => by simp [ten, cj, one, hbind]) (fun s _ => rfl) (hEul x.2 one hx hone)
  have hsum : ∀ a b (m : Multiset (ℝ × Sys F)), Θ.Cusp S a → Θ.Cusp S b → Terms S a (cj b) m →
      (∀ x ∈ m, Θ.Cusp S x.2 ∧ |x.1| < 1 / 2) → ∀ w : ℝ, -1 / 2 < w →
      (m.map fun x => o (w - x.1) x.2).sum =
        (mm a b : ℤ) * (if w - 0 = 0 ∧ u a b = 0 then 1 else 0) - (analyticOrderNatAt (H a b) (1 + (w : ℂ)) : ℤ) := by
    intro a b m ha hb hT hm w hw
    have e : (m.map fun x => o (w - x.1) x.2) = (m.map fun x => (mm x.2 one : ℤ) *
        (if w - x.1 = 0 ∧ u x.2 one = 0 then 1 else 0) - (analyticOrderNatAt (H x.2 one) (1 + ((w - x.1 : ℝ) : ℂ)) : ℤ)) := by
      apply Multiset.map_congr rfl
      intro x hx
      have h1 : Θ.Cusp S x.2 ∧ 0 < 1 + (w - x.1) :=
        ⟨(hm x hx).1, by have := (abs_lt.mp (hm x hx).2).2; linarith⟩
      simp only [hodef]
      rw [if_pos h1]
    rw [e]
    refine key m Prod.fst (fun x => H x.2 one) (fun x => u x.2 one) (fun x => mm x.2 one) (H a b) (u a b) (mm a b)
      (fun x hx => (hm x hx).2) (fun x hx => ⟨hHd x.2 one (hm x hx).1 hone, hHne x.2 one (hm x hx).1 hone⟩)
      (hHd a b ha hb) (hHne a b ha hb) ?_ w hw
    intro s hs
    have h1 := hEul a b ha hb s (by linarith)
    have h2 := EA.prod S (fun v => ten (a v) (cj b v)) m
      (fun x s => H x.2 one s / (s - 1 - u x.2 one * I) ^ mm x.2 one) s
      (fun v hv => hT v hv) (fun x hx => ⟨hL x (hm x hx).1, by have := (abs_lt.mp (hm x hx).2).2; linarith⟩)
    exact h1.unique h2
  refine ⟨o, hi, ?_⟩
  intro a b m ha hb hT hm w
  have hS := hsum a b m ha hb hT hm
  refine ⟨fun hw0 => ?_, fun hwp => ?_, fun hwn => ?_⟩
  · subst hw0
    rw [hS 0 (by norm_num)]
    have hord : analyticOrderNatAt (H a b) (1 + ((0 : ℝ) : ℂ)) = 0 := ordNat_zero (hHne a b ha hb _ (by simp))
    rw [hord]
    rcases hcase a b ha hb with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1]
      by_cases hu : u a b = 0
      · have hE : EqOff S a b := fun v hv => by rw [h2 v hv, hu]; simp [tw, qs]
        rw [if_pos ⟨by norm_num, hu⟩, if_pos hE]; simp
      · have hE : ¬ EqOff S a b := by
          intro hE
          obtain ⟨n, hn, hcard⟩ := api.card S a ha
          exact hu (u_zero S a (u a b) (hq1 F).2.2 n hn hcard
            (fun v hv h0 => by have := (api.nrm S a ha v hv).1; rw [h0, norm_zero] at this; exact zero_ne_one this)
            (fun v hv => (hE v hv).trans (h2 v hv)))
        rw [if_neg (fun h => hu h.2), if_neg hE]; simp
    · rw [h1, if_neg h2]; simp
  · rw [hS w (by linarith), if_neg (fun h => by linarith [h.1]),
      ordNat_zero (hHne a b ha hb _ (by simp; linarith))]
    simp
  · by_cases hw2 : -1 / 2 < w
    · rw [hS w hw2, if_neg (fun h => by linarith [h.1]), mul_zero, zero_sub]
      exact neg_nonpos.2 (Nat.cast_nonneg _)
    · have hle : ∀ x ∈ m, o (w - x.1) x.2 ≤ 0 := by
        intro x hx
        by_contra hc
        have h1 := (hi (w - x.1) x.2 (hm x hx).1 (not_le.mp hc)).1
        have h2 := (abs_lt.mp (hm x hx).2).1
        linarith
      calc (m.map fun x => o (w - x.1) x.2).sum ≤ (m.map fun _ => (0 : ℤ)).sum := Multiset.sum_map_le_sum_map _ _ hle
        _ = 0 := by simp

end GeneralLinearForms.Proofs₂.EulerProductPoleOrder₃
