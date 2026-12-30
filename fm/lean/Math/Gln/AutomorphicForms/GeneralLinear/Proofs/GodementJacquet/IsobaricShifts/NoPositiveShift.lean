import Gln.AutomorphicForms.GeneralLinear.Proofs.EulerProductPoles.ResiduesOfPairs

open Filter Complex Set
open scoped ComplexConjugate Classical NNReal

noncomputable section
namespace GeneralLinearForms.GodementJacquet.CuspidalSumNoShift
open GeneralLinearForms.Proofs₂.EulerProductShiftBound

theorem pairs' {ι κ : Type} (Q : ι → ℝ) (hP : GeneralLinearForms.DirichletAnalysis.DirichletSeriesPoleRules Q) (W : ι → ℝ) (U : κ → ι → ℂ) (E : κ → κ → Prop)
    (m : Multiset (ℝ × κ))
    (h1 : ∀ x ∈ m, ∀ x' ∈ m, GeneralLinearForms.DirichletAnalysis.PoleOn Q (Ici 1) (fun p => U x.2 p * conj (U x'.2 p) * W p) (if E x.2 x'.2 then 1 else 0))
    (Y : ℝ) (hmax : ∀ x ∈ m, x.1 ≤ Y) (x : (ℝ × κ) × (ℝ × κ)) (hx : x ∈ m ×ˢ m) :
    GeneralLinearForms.DirichletAnalysis.PoleOn Q (Ici 1)
      (fun p => ((Q p ^ (x.1.1 + x.2.1 - 2 * Y) : ℝ) : ℂ) * (U x.1.2 p * conj (U x.2.2 p) * W p)) (Nf E Y x : ℂ) := by
  rw [Multiset.mem_product] at hx
  have hle : x.1.1 + x.2.1 - 2 * Y ≤ 0 := by
    have := hmax _ hx.1
    have := hmax _ hx.2
    linarith
  by_cases hneg : x.1.1 + x.2.1 - 2 * Y < 0
  · have := hP.down _ _ (-(x.1.1 + x.2.1 - 2 * Y)) (by linarith) (h1 x.1 hx.1 x.2 hx.2)
    simp only [neg_neg] at this
    simpa [Nf, hneg] using this
  · have h0 : x.1.1 + x.2.1 - 2 * Y = 0 := by linarith
    have := h1 x.1 hx.1 x.2 hx.2
    simp only [h0, Real.rpow_zero, ofReal_one, one_mul]
    by_cases hE : E x.1.2 x.2.2
    · simpa [Nf, hneg, hE] using this
    · simpa [Nf, hneg, hE] using this

theorem key {ι κ : Type} (Q : ι → ℝ) (hQ : ∀ p, 1 < Q p) (hP : GeneralLinearForms.DirichletAnalysis.DirichletSeriesPoleRules Q)
    (W : ι → ℝ) (U : κ → ι → ℂ) (E : κ → κ → Prop) (hE : ∀ e, E e e) (m : Multiset (ℝ × κ))
    (h1 : ∀ x ∈ m, ∀ x' ∈ m, GeneralLinearForms.DirichletAnalysis.PoleOn Q (Ici 1) (fun p => U x.2 p * conj (U x'.2 p) * W p) (if E x.2 x'.2 then 1 else 0))
    (A : ι → ℂ) (h3 : ∀ p, W p ≠ 0 → A p = (m.map fun x => ((Q p ^ x.1 : ℝ) : ℂ) * U x.2 p).sum)
    (h4 : ∀ s : ℝ, 1 < s → Summable fun p => ‖A p * conj (A p) * W p‖ * Q p ^ (-s)) :
    ∀ x ∈ m, x.1 ≤ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨x₀, hx₀, hlt⟩ := hcon
  have hm : m ≠ 0 := fun h => by simp [h] at hx₀
  obtain ⟨xs, hxs, hmax⟩ := Multiset.exists_max_image Prod.fst hm
  obtain ⟨Y, hY⟩ : ∃ Y, Y = xs.1 := ⟨_, rfl⟩
  rw [← hY] at hmax
  have hYl : 0 < Y := lt_of_lt_of_le hlt (hmax x₀ hx₀)
  have hsumP := hP.sum _ (m ×ˢ m) (Ici 1) _ _ (pairs' Q hP W U E m h1 Y hmax)
  have hq : ∀ p, 0 < Q p := fun p => lt_trans zero_lt_one (hQ p)
  have hc := hP.shift _ 1 (-(2 * Y)) (hP.conv _ 1 h4)
  have hc' := hP.mono _ (Ici 1) _ _ (fun x (hx : (1 : ℝ) ≤ x) => (show (1 : ℝ) + -(2 * Y) < x by linarith)) hc
  have hpt : ∀ p, ((Q p ^ (-(2 * Y)) : ℝ) : ℂ) * (A p * conj (A p) * W p) =
      ((m ×ˢ m).map fun x => ((Q p ^ (x.1.1 + x.2.1 - 2 * Y) : ℝ) : ℂ) * (U x.1.2 p * conj (U x.2.2 p) * W p)).sum := by
    intro p
    by_cases hw : W p = 0
    · simp [hw]
    have e1 : A p * conj (A p) = ((m ×ˢ m).map fun x =>
        ((Q p ^ x.1.1 : ℝ) : ℂ) * ((Q p ^ x.2.1 : ℝ) : ℂ) * (U x.1.2 p * conj (U x.2.2 p))).sum := by
      rw [h3 p hw, map_multiset_sum, Multiset.map_map, psum]
      apply congrArg
      apply Multiset.map_congr rfl
      intro x _
      simp only [Function.comp, map_mul, Complex.conj_ofReal]
      ring
    have e3 : ((Q p ^ (-(2 * Y)) : ℝ) : ℂ) * (A p * conj (A p) * W p) =
        ((Q p ^ (-(2 * Y)) : ℝ) : ℂ) * (W p : ℂ) * (A p * conj (A p)) := by ring
    rw [e3, e1, ← Multiset.sum_map_mul_left]
    apply congrArg
    apply Multiset.map_congr rfl
    intro x _
    have : Q p ^ (x.1.1 + x.2.1 - 2 * Y) = Q p ^ x.1.1 * Q p ^ x.2.1 * Q p ^ (-(2 * Y)) := by
      rw [sub_eq_add_neg, Real.rpow_add (hq p), Real.rpow_add (hq p)]
    rw [this]
    push_cast
    ring
  have hG := poleOn_congr Q (Ici 1) _ _ _ hc' hpt
  have hu := hP.uniq _ _ _ hG hsumP
  have hK : ((m ×ˢ m).map fun x => (Nf E Y x : ℂ)).sum = (((m ×ˢ m).map (Nf E Y)).sum : ℕ) := by
    rw [Nat.cast_multiset_sum, Multiset.map_map]
    rfl
  rw [hK] at hu
  have hK1 : 1 ≤ ((m ×ˢ m).map (Nf E Y)).sum := by
    have hmem : Nf E Y (xs, xs) ∈ (m ×ˢ m).map (Nf E Y) :=
      Multiset.mem_map_of_mem _ (Multiset.mem_product.2 ⟨hxs, hxs⟩)
    have h1' : Nf E Y (xs, xs) = 1 := by
      have : ¬ (xs.1 + xs.1 - 2 * Y < 0) := by rw [hY]; linarith
      simp [Nf, this, hE]
    have := Multiset.le_sum_of_mem hmem
    omega
  have : (((m ×ˢ m).map (Nf E Y)).sum : ℂ) ≠ 0 := by
    exact_mod_cast (by omega : ((m ×ˢ m).map (Nf E Y)).sum ≠ 0)
  exact this hu.symm

theorem det_pure {κ : Type} (c : κ → Multiset ℂ) (Q : ℝ) (hQ : 0 < Q) (m : Multiset (ℝ × κ))
    (h : ∀ x ∈ m, ‖(c x.2).prod‖ = 1) :
    ‖(m.bind fun x => (c x.2).map (· * ((Q ^ x.1 : ℝ) : ℂ))).prod‖ = Q ^ (m.map fun x => x.1 * ((c x.2).card : ℝ)).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.cons_bind, Multiset.prod_add, norm_mul, ih (fun x hx => h x (Multiset.mem_cons_of_mem hx)),
      Multiset.map_cons, Multiset.sum_cons, Real.rpow_add hQ, Multiset.prod_map_mul, Multiset.map_id', norm_mul,
      h a (Multiset.mem_cons_self a s), one_mul, Multiset.map_const', Multiset.prod_replicate, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hQ.le _), Real.rpow_mul hQ.le, Real.rpow_natCast]

theorem zero_of_sum {α : Type} (m : Multiset α) (f : α → ℝ) (h : ∀ x ∈ m, f x ≤ 0) (h0 : (m.map f).sum = 0) :
    ∀ x ∈ m, f x = 0 := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons] at h0
    have hs : (s.map f).sum ≤ 0 := by
      have := Multiset.sum_map_le_sum_map f (fun _ => (0 : ℝ)) (fun x hx => h x (Multiset.mem_cons_of_mem hx))
      simpa using this
    have ha := h a (Multiset.mem_cons_self a s)
    intro x hx
    rcases Multiset.mem_cons.1 hx with rfl | hx
    · linarith
    · exact ih (fun y hy => h y (Multiset.mem_cons_of_mem hy)) (by linarith) x hx

end GeneralLinearForms.GodementJacquet.CuspidalSumNoShift
