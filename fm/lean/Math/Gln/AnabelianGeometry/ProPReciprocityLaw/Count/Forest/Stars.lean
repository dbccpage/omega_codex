import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Germs
import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Forest.Cycles

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Count.Forest
open Filter Function

variable {g a r p l e : ℕ} [Fact p.Prime] [Fact l.Prime] {Ω : Mat g ℂ} {A : Mat a ℂ}
  {ι : ℂ ≃+* ℂ_[p]} {τ : ℂ ≃+* ℂ}

lemma isLocallyDense_of_isLinked {R : Summand Ω r} {W : Summand A r} (hτ : IsLocal ι τ)
    (hR : R.IsLocallyDense ι τ e) (h : IsLinked (decomposition ι) (R.rep ι) (W.rep ι)) :
    W.IsLocallyDense ι τ e :=
  ⟨h.isFull hR.1, fun i hi hie h' =>
    hR.2 i hi hie ((h.trans h').trans ((hτ.normalises.isLinked_shift i).2 h.symm))⟩

lemma eq_of_isLinked {R : Summand Ω r} (hτ : IsLocal ι τ) (hR : R.IsLocallyDense ι τ e) {i j : ℕ}
    (h : IsLinked (decomposition ι) (shift τ i (R.rep ι)) (shift τ j (R.rep ι))) (hi : i ≤ j + e)
    (hj : j ≤ i + e) : i = j := by
  rcases lt_trichotomy i j with hij | hij | hij
  · exact (hR.2 _ (by omega) (by omega) ((hτ.normalises.isLinked_shift_sub hij.le).1 h)).elim
  · exact hij
  · exact (hR.2 _ (by omega) (by omega) ((hτ.normalises.isLinked_shift_sub hij.le).1 h.symm)).elim

lemma isLinked_of_prime (hI : IndependentOfPrime) (hp : p ≠ 2) (hl : l ≠ 2) (hr : 2 ≤ r)
    (hΩ : IsVarietyOver ∅ Ω) (hτ : ∀ ζ : ℂ, ζ ^ 32 = 1 → τ ζ = ζ) (κ : ℂ ≃+* ℂ_[l])
    {R R' : Summand Ω r} {i j : ℕ} (hR : IsFull numberGalois (R.rep ι))
    (h : IsLinked numberGalois (shift τ i (R.rep ι)) (shift τ j (R'.rep ι))) :
    IsLinked numberGalois (shift τ i (R.rep κ)) (shift τ j (R'.rep κ)) := by
  have hN := normalises_numberGalois τ
  wlog hij : i ≤ j generalizing R R' i j
  · exact (this ((hN.isFull_shift j).1 (h.isFull ((hN.isFull_shift i).2 hR))) h.symm (by omega)).symm
  rw [hN.isLinked_shift_sub hij, ← shift_pow_one] at h ⊢
  exact (hI p l ι κ g r Ω R hp hl hr hΩ hR).2 R' _
    (fun ζ hζ => (MulAction.stabilizer (ℂ ≃+* ℂ) ζ).pow_mem (x := τ) (hτ ζ hζ) _) h

theorem exists_forest (hT : TateFacts) (hI : IndependentOfPrime) (hp : p ≠ 2) (hr : 2 ≤ r)
    (hΩ : IsVarietyOver ∅ Ω) (hτ : IsInertial ι τ) {P : Set (Summand Ω r)} (hP : P.Finite)
    (hd : ∀ W ∈ P, W.IsLocallyDense ι τ e) (n₀ : ℕ) :
    ∃ (V : Set (Summand Ω r × ℕ)) (n : ℕ), Finite V ∧ n₀ ≤ n ∧ (∀ v ∈ V, v.2 < n + 1) ∧
      (∀ (l : ℕ) [Fact l.Prime] (κ : ℂ ≃+* ℂ_[l]), l ≠ 2 →
        AreIndependent κ τ (fun v : V => v.1.1) fun v => v.1.2) ∧
      ∀ W ∈ P, ∀ m ≤ e, ∀ (c c' : ℂ ≃+* ℂ) (k : ℕ), ∃ s ≤ m, ∃ (R : Summand Ω r) (i : ℕ),
        IsLinked numberGalois (shift τ i ((R.conj c).rep ι)) (shift τ (k + s) ((W.conj c').rep ι)) ∧
        ∀ t < m, (R, i + t) ∈ V := by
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
  have hfull {R} (hR : R ∈ ⋃ W ∈ P, Set.range W.conj) {l : ℕ} [Fact l.Prime] (κ : ℂ ≃+* ℂ_[l])
      (hl : l ≠ 2) : IsFull numberGalois (R.rep κ) := by
    obtain ⟨W, hW, c, rfl⟩ := Set.mem_iUnion₂.1 hR
    rw [Summand.rep_conj]
    exact (hI p l ι _ g r Ω W hp hl hr hΩ ((hd W hW).1.mono (decomposition_le_numberGalois ι))).1
  obtain ⟨V, hV, hVP, hinj, hwin⟩ :=
    exists_labels T q (hP.biUnion fun W _ => W.finite_range_conj) fun R _ => hper R
  obtain ⟨n, hn⟩ := (hV.image Prod.snd).bddAbove
  refine ⟨V, n + n₀, hV, by omega, fun v hv => ?_, fun l _ κ hl => ⟨fun v => ?_, fun v w hvw h => ?_⟩,
    fun W hW m hm c c' k => ?_⟩
  · have := hn ⟨v, hv, rfl⟩
    omega
  · exact (hN.isFull_shift _).2 (hfull (hVP _ v.2) κ hl)
  · exact hvw (Subtype.ext (hinj v.2 w.2 (hq.2
      (isLinked_of_prime hI hl hp hr hΩ hζ ι (hfull (hVP _ v.2) κ hl) h))))
  have hmem : W.conj (c⁻¹ * c') ∈ ⋃ W ∈ P, Set.range W.conj := Set.mem_biUnion hW ⟨_, rfl⟩
  have hlong : m ≤ minimalPeriod T (q (W.conj (c⁻¹ * c'))) := by
    by_contra! hlt
    have h := (hq (j := 0)).1 (iterate_minimalPeriod (f := T) (x := q (W.conj (c⁻¹ * c'))))
    have hf := hfull hmem ι hp
    rw [Summand.rep_conj] at h hf
    exact (minimalPeriod_pos_of_mem_periodicPts (hper _)).ne' (eq_of_isLinked hτ.1 (hd W hW)
      ((isLinked_of_prime hI hp hp hr hΩ hζ ι hf h).mono (decomposition_le_numberGalois ι))
      (by omega) (by omega))
  obtain ⟨s, hs, R, hR, i, h, hi⟩ := hwin _ hmem m hlong k
  refine ⟨s, hs, R, i, ?_, hi⟩
  have := isLinked_of_prime hI hp hp hr hΩ hζ (c.trans ι) (hfull hR ι hp) (hq.1 h)
  rwa [← Summand.rep_conj, ← Summand.rep_conj, Summand.conj_conj, mul_inv_cancel_left] at this

end MainClauses.AnabelianReciprocity.ProP.Count.Forest
