import Gln.AutomorphicForms.GeneralLinear.EulerProductPoles.ClosedFamilyPoleOrders

noncomputable section
open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set
open scoped ComplexConjugate Classical NNReal ENNReal

namespace GeneralLinearForms.Proofs₂.EulerProductPoleIndependence
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletAnalysis GeneralLinearForms.EulerProductPoles

theorem zeroPole {ι : Type} (Q : ι → ℝ) : PoleOn Q (Ici 1) (fun _ => 0) 0 :=
  ⟨fun _ => 0, fun _ _ => analyticAt_const, Eventually.of_forall fun x => by simp⟩

theorem main : DirichletAnalysis.St_pole → NumberFieldPlaces.St_q1 → St_pair → St_indep := by
  intro hpole hq1 hpair Θ F _ _ S C hok
  have hQ : ∀ p : PlaceExponentPair F, 1 < Qp p := fun p => by
    have h2 := (hq1 F).1 p.1
    unfold Qp
    exact one_lt_pow₀ (by linarith) p.2.ne_zero
  have hQ0 : ∀ p : PlaceExponentPair F, 0 < Qp p := fun p => by linarith [hQ p]
  have hP : DirichletSeriesPoleRules (Qp (k := F)) := hpole (PlaceExponentPair F) Qp hQ
  rw [linearIndependent_iff']
  intro s g hrel
  by_contra hne
  push Not at hne
  obtain ⟨i1, hi1s, hi1⟩ := hne
  set s' := s.filter (fun i => g i ≠ 0) with hs'
  have hs'ne : s'.Nonempty := ⟨i1, Finset.mem_filter.2 ⟨hi1s, hi1⟩⟩
  obtain ⟨i₀, hi₀, hmax⟩ := s'.exists_max_image Prod.fst hs'ne
  have hgi₀ : g i₀ ≠ 0 := (Finset.mem_filter.1 hi₀).2
  set t : ℝ × C.B → PlaceExponentPair F → ℂ := fun i p => g i * (((Qp p ^ (i.1 - i₀.1) : ℝ) : ℂ) *
    (ps 1 (C.sys i.2) p * conj (ps 1 (C.sys i₀.2) p))) with ht
  have hterm : ∀ i ∈ s', PoleOn Qp (Ici 1) (lw S (t i)) (if i = i₀ then g i else 0) := by
    intro i hi
    have hpi := hpair Θ hok F S (C.sys i.2) (C.sys i₀.2) (C.cusp _) (C.cusp _)
    have hval : (if EqOff S (C.sys i.2) (C.sys i₀.2) then (1 : ℂ) else 0) = if i.2 = i₀.2 then 1 else 0 := by
      by_cases h : i.2 = i₀.2
      · rw [if_pos (show EqOff S (C.sys i.2) (C.sys i₀.2) from fun v _ => by rw [h]), if_pos h]
      · rw [if_neg h, if_neg (fun h' => h (C.inj _ _ h'))]
    rw [hval] at hpi
    rcases lt_or_eq_of_le (hmax i hi) with hlt | heq
    · have hd := hP.down _ _ (i₀.1 - i.1) (by linarith) hpi
      have hne : i ≠ i₀ := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
      rw [if_neg hne]
      have hd2 := hP.smul _ _ _ (g i) hd
      rw [mul_zero] at hd2
      convert hd2 using 1
      funext p
      unfold lw
      split_ifs
      · simp
      · rw [ht, neg_sub]
        ring
    · have hd2 := hP.smul _ _ _ (g i) hpi
      convert hd2 using 1
      · funext p
        unfold lw
        split_ifs
        · simp
        · rw [ht]
          simp only
          rw [heq, sub_self, Real.rpow_zero]
          push_cast
          ring
      · by_cases h : i.2 = i₀.2
        · rw [if_pos (Prod.ext heq h), if_pos h, mul_one]
        · rw [if_neg (fun h' => h (by rw [h'])), if_neg h, mul_zero]
  have hsum := hP.sum (ℝ × C.B) s'.val (Ici 1) (fun i => lw S (t i)) (fun i => if i = i₀ then g i else 0)
    (fun i hi => hterm i hi)
  have hres : (s'.val.map fun i => if i = i₀ then g i else 0).sum = g i₀ := by
    change ∑ i ∈ s', (if i = i₀ then g i else 0) = g i₀
    rw [Finset.sum_ite_eq' s' i₀, if_pos hi₀]
  have hfun : (fun p => (s'.val.map fun i => lw S (t i) p).sum) = fun _ => 0 := by
    funext p
    change ∑ i ∈ s', lw S (t i) p = 0
    unfold lw
    by_cases hp : p.1 ∈ S
    · simp [hp]
    · simp only [hp, if_false]
      rw [← Finset.sum_mul]
      have hr := congrFun hrel ⟨p, hp⟩
      rw [Finset.sum_apply] at hr
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hr
      rw [← Finset.sum_subset (Finset.filter_subset (fun i => g i ≠ 0) s) (fun i his hi => by
        rw [Finset.mem_filter] at hi
        push Not at hi
        rw [hi his, zero_mul])] at hr
      have e : ∑ i ∈ s', t i p = (∑ i ∈ s', g i * C.fn i ⟨p, hp⟩) *
          (((Qp p ^ (-i₀.1) : ℝ) : ℂ) * conj (ps 1 (C.sys i₀.2) p)) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        rw [ht]
        simp only [ClosedCuspFamily.fn]
        rw [Real.rpow_sub (hQ0 p), Real.rpow_neg (hQ0 p).le]
        push_cast
        ring
      rw [e, hr, zero_mul, zero_mul]
  rw [hfun, hres] at hsum
  exact hgi₀ (hP.uniq _ _ _ hsum (zeroPole _))

end GeneralLinearForms.Proofs₂.EulerProductPoleIndependence
