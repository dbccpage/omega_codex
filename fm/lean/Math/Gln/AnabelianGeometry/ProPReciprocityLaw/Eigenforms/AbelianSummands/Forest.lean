import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Forest.Stars

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Eigenforms.Summands
open Filter Function ProP.Count ProP.Count.Forest

theorem exists_globalForest {g r p e : ℕ} [Fact p.Prime] {Ω : Mat g ℂ} {ι : ℂ ≃+* ℂ_[p]} {τ : ℂ ≃+* ℂ}
    {W : Summand Ω r} (hT : TateFacts) (hI : IndependentOfPrime) (hp : p ≠ 2) (hr : 2 ≤ r) (hΩ : IsVarietyOver ∅ Ω)
    (hτ : IsInertial ι τ) (full : IsFull numberGalois (W.rep ι))
    (unlinked : ∀ i, 0 < i → i ≤ e → ¬IsLinked numberGalois (W.rep ι) (shift τ i (W.rep ι))) :
    ∃ (V : Set (Summand Ω r × ℕ)) (n : ℕ), Finite V ∧ (∀ v ∈ V, v.2 < n + 1) ∧
      (∀ (l : ℕ) [Fact l.Prime] (κ : ℂ ≃+* ℂ_[l]), l ≠ 2 →
        AreIndependent κ τ (fun v : V => v.1.1) fun v => v.1.2) ∧
      ∀ c : ℂ ≃+* ℂ, ∃ (R : Summand Ω r) (i j : ℕ), j + e ≤ n ∧
        IsLinked numberGalois (shift τ i ((R.conj c).rep ι)) (shift τ j (W.rep ι)) ∧ ∀ t < e, (R, i + t) ∈ V := by
  have hN := normalises_numberGalois τ
  have hζ := hτ.fixes_root hp 5
  let link : Setoid ((ℂ ≃+* ℂ) → Mat r ℂ_[p]) := ⟨IsLinked numberGalois, .refl _, .symm, .trans⟩
  let T : Quotient link → Quotient link :=
    Quotient.map (shift τ 1) fun _ _ => (hN.isLinked_shift 1).2
  let q (R : Summand Ω r) : Quotient link := ⟦R.rep ι⟧
  have hTq (R i) : T^[i] (q R) = ⟦shift τ i (R.rep ι)⟧ := by
    induction i with
    | zero => rw [shift_zero]; rfl
    | succ i ih => rw [iterate_succ_apply', ih, ← shift_shift]; rfl
  have hq {R R' i j} : T^[i] (q R) = T^[j] (q R') ↔
      IsLinked numberGalois (shift τ i (R.rep ι)) (shift τ j (R'.rep ι)) := by
    rw [hTq, hTq]
    exact Quotient.eq
  clear hTq
  clear_value T q
  have hper (R) : q R ∈ periodicPts T := by
    obtain ⟨n, hn, h⟩ := R.exists_isLinked_shift ι hT hp hΩ τ
    exact ⟨n, hn, (hq (j := 0)).2 (by rwa [shift_zero])⟩
  have hfull {R} (hR : R ∈ Set.range W.conj) {l : ℕ} [Fact l.Prime] (κ : ℂ ≃+* ℂ_[l]) (hl : l ≠ 2) :
      IsFull numberGalois (R.rep κ) := by
    obtain ⟨c, rfl⟩ := hR
    rw [Summand.rep_conj]
    exact (hI p l ι _ g r Ω W hp hl hr hΩ full).1
  obtain ⟨V, hV, hVP, hinj, hwin⟩ := exists_labels T q W.finite_range_conj fun R _ => hper R
  obtain ⟨n, hn⟩ := (hV.image Prod.snd).bddAbove
  refine ⟨V, n + 2 * e, hV, fun v hv => ?_, fun l _ κ hl => ⟨fun v => ?_, fun v w hvw h => ?_⟩, fun c => ?_⟩
  · have := hn ⟨v, hv, rfl⟩
    omega
  · exact (hN.isFull_shift _).2 (hfull (hVP _ v.2) κ hl)
  · exact hvw (Subtype.ext (hinj v.2 w.2 (hq.2
      (isLinked_of_prime hI hl hp hr hΩ hζ ι (hfull (hVP _ v.2) κ hl) h))))
  have hlong : e ≤ minimalPeriod T (q (W.conj c⁻¹)) := by
    by_contra! hlt
    have h := (hq (j := 0)).1 (iterate_minimalPeriod (f := T) (x := q (W.conj c⁻¹)))
    have hf := hfull ⟨c⁻¹, rfl⟩ ι hp
    rw [Summand.rep_conj] at h hf
    exact unlinked _ (minimalPeriod_pos_of_mem_periodicPts (hper _)) hlt.le
      (by simpa only [shift_zero] using (isLinked_of_prime hI hp hp hr hΩ hζ ι hf h).symm)
  obtain ⟨s, hs, R, hR, i, h, hi⟩ := hwin _ ⟨c⁻¹, rfl⟩ e hlong 0
  refine ⟨R, i, 0 + s, by omega, ?_, hi⟩
  have := isLinked_of_prime hI hp hp hr hΩ hζ (c.trans ι) (hfull hR ι hp) (hq.1 h)
  rwa [← Summand.rep_conj, ← Summand.rep_conj, Summand.conj_conj, mul_inv_cancel, Summand.conj_one] at this

end MainClauses.AnabelianReciprocity.ProP.Eigenforms.Summands
