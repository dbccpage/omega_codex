import Gln.AutomorphicForms.GeneralLinear.Proofs.EulerProductPoles.ShiftsAndLevels

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set
open scoped ComplexConjugate Classical NNReal

noncomputable section
namespace GeneralLinearForms.Proofs₂.EulerProductShiftBound
open GeneralLinearForms.SatakeSystemBackground

theorem upper (hpole : GeneralLinearForms.DirichletAnalysis.St_pole) (hmean : GeneralLinearForms.DirichletAnalysis.St_mean) (hq1 : GeneralLinearForms.NumberFieldPlaces.St_q1) (hpair : GeneralLinearForms.EulerProductPoles.St_pair)
    (htm : GeneralLinearForms.EulerProductPoles.ClosedFamilyProductTerms) (Θ : CuspFormTheory) (F : Type) [Field F] [NumberField F] (S : Finset (Pl F)) (C : ClosedCuspFamily Θ S)
    (hΘ : Θ.Ok) (c d : C.B) (m : Multiset (ℝ × C.B)) (l : ℝ) (hT : C.Tm c d m) (hl : IsLev S (C.sys c) l) :
    ∀ x ∈ m, x.1 ≤ l := by
  have hq := (hq1 F).1
  have hQ : ∀ p : PlaceExponentPair F, 1 < Qp p := by
    intro p
    unfold Qp
    exact one_lt_pow₀ (by linarith [hq p.1]) (PNat.ne_zero p.2)
  have hP := hpole (PlaceExponentPair F) Qp hQ
  obtain ⟨n, -, hn⟩ := (hΘ.api F).card S (C.sys c) (C.cusp c)
  have hpp : ∀ e e' : C.B, GeneralLinearForms.DirichletAnalysis.PoleOn Qp (Ici 1)
      (fun p => ps 1 (C.sys e) p * conj (ps 1 (C.sys e') p) * (LogResidueWeight S p : ℂ))
      (if EqOff S (C.sys e) (C.sys e') then 1 else 0) := by
    intro e e'
    exact poleOn_congr _ _ _ _ _ (hpair Θ hΘ F S (C.sys e) (C.sys e') (C.cusp e) (C.cusp e')) (fun p => lwW S _ p)
  have hW : ∀ p, 0 ≤ LogResidueWeight S p := by
    intro p
    unfold LogResidueWeight
    split_ifs
    · exact le_rfl
    · exact Real.log_nonneg (by linarith [hq p.1])
  have h3 : ∀ p, LogResidueWeight S p ≠ 0 → ps 1 (C.sys c) p * ps 1 (C.sys d) p =
      (m.map fun x => ((Qp p ^ x.1 : ℝ) : ℂ) * ps 1 (C.sys x.2) p).sum := by
    intro p hw
    rw [(htm Θ F S C hΘ c d m hT).1 1 p (Wt_ne S p hw)]
    simp
  have h4 : ∀ p, LogResidueWeight S p ≠ 0 → ‖ps 1 (C.sys c) p‖ ≤ (n : ℝ) * Qp p ^ l := by
    intro p hw
    have := norm_powerSum_le_card_mul_pow₃ S (C.sys c) l hl hq p (Wt_ne S p hw)
    rw [hn p.1 (Wt_ne S p hw)] at this
    exact this
  exact key Qp hQ hP hmean (LogResidueWeight S) hW (fun e p => ps 1 (C.sys e) p) (fun e e' => EqOff S (C.sys e) (C.sys e'))
    (fun e v _ => rfl) hpp (ps 1 (C.sys c)) (ps 1 (C.sys d)) _ (hpp d d) m h3 n l h4

theorem main : GeneralLinearForms.DirichletAnalysis.St_pole → GeneralLinearForms.DirichletAnalysis.St_mean → GeneralLinearForms.NumberFieldPlaces.St_q1 → GeneralLinearForms.EulerProductPoles.St_pair → GeneralLinearForms.EulerProductPoles.ClosedFamilyProductTerms → GeneralLinearForms.EulerProductPoles.St_term := by
  intro hpole hmean hq1 hpair htm Θ F _ _ S C hΘ c d m l l' hT hl hl' x hx
  have hTm := htm Θ F S C hΘ c d m hT
  have hmir : ∀ y ∈ m, ((-y.1, y.2) : ℝ × C.B) ∈ m := by
    intro y hy
    rw [← hTm.2.2.1]
    exact Multiset.mem_map_of_mem (fun x : ℝ × C.B => (-x.1, x.2)) hy
  have u1 := upper hpole hmean hq1 hpair htm Θ F S C hΘ c d m l hT hl
  have u2 := upper hpole hmean hq1 hpair htm Θ F S C hΘ d c m l' hTm.2.2.2 hl'
  have hq := (hq1 F).1
  have := (hq1 F).2.1
  obtain ⟨v, hv⟩ := Infinite.exists_notMem_finset S
  refine ⟨abs_le.2 ⟨?_, u1 x hx⟩, abs_le.2 ⟨?_, u2 x hx⟩, ?_⟩
  · have := u1 _ (hmir x hx)
    dsimp only at this
    linarith
  · have := u2 _ (hmir x hx)
    dsimp only at this
    linarith
  · intro t ht
    have p1 := place S (C.sys c) (C.sys d) (m.map fun y : ℝ × C.B => (y.1, C.sys y.2)) l l' t hT hl hl' hq v hv
      (x.1, C.sys x.2) (Multiset.mem_map_of_mem _ hx) ht
    have p2 := place S (C.sys c) (C.sys d) (m.map fun y : ℝ × C.B => (y.1, C.sys y.2)) l l' t hT hl hl' hq v hv
      (-x.1, C.sys x.2) (Multiset.mem_map_of_mem (fun x : ℝ × C.B => (x.1, C.sys x.2)) (hmir x hx)) ht
    dsimp only at p1 p2
    rcases abs_cases x.1 with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith

end GeneralLinearForms.Proofs₂.EulerProductShiftBound
