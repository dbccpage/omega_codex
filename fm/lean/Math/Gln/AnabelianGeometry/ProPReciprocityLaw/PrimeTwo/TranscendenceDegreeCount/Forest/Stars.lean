import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Forest.Stars
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.TateModule.GaloisRepresentationOnParts
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.TateModule.IndependenceOfEll

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Two.Count.Forest
open Filter Function ProP.Count
open ProP.Count.Forest (eq_of_isLinked exists_labels)

variable {g r p l e : ℕ} [Fact p.Prime] [Fact l.Prime] {Ω : Mat g ℂ} {ι : ℂ ≃+* ℂ_[p]} {τ : ℂ ≃+* ℂ}
  (core : MumfordTateTateForms.CoreGen) (hΩ : IsVarietyOver ∅ Ω)
include core hΩ

lemma isLinked_of_prime (κ : ℂ ≃+* ℂ_[l]) {R R' : Summand Ω r} {i j : ℕ}
    (h : IsLinked numberGalois (shift τ i (R.rep ι)) (shift τ j (R'.rep ι))) :
    IsLinked numberGalois (shift τ i (R.rep κ)) (shift τ j (R'.rep κ)) := by
  wlog hij : i ≤ j generalizing R R' i j
  · exact (this h.symm (by omega)).symm
  rw [(normalises_numberGalois τ).isLinked_shift_sub hij] at h ⊢
  exact Tate.isLinked_of_isLinked ι κ R core hΩ R' _ h

theorem exists_forest (hτ : IsLocal ι τ) {P : Set (Summand Ω r)} (hP : P.Finite)
    (hd : ∀ W ∈ P, W.IsLocallyDense ι τ e) (n₀ : ℕ) :
    ∃ (V : Set (Summand Ω r × ℕ)) (n : ℕ), Finite V ∧ n₀ ≤ n ∧ (∀ v ∈ V, v.2 < n + 1) ∧
      (∀ (l : ℕ) [Fact l.Prime] (κ : ℂ ≃+* ℂ_[l]), AreIndependent κ τ (fun v : V => v.1.1) fun v => v.1.2) ∧
      ∀ W ∈ P, ∀ m ≤ e, ∀ (c c' : ℂ ≃+* ℂ) (k : ℕ), ∃ s ≤ m, ∃ (R : Summand Ω r) (i : ℕ),
        IsLinked numberGalois (shift τ i ((R.conj c).rep ι)) (shift τ (k + s) ((W.conj c').rep ι)) ∧
        ∀ t < m, (R, i + t) ∈ V := by
  have hN := normalises_numberGalois τ
  let link : Setoid ((ℂ ≃+* ℂ) → Mat r ℂ_[p]) := ⟨IsLinked numberGalois, .refl _, .symm, .trans⟩
  let T : Quotient link → Quotient link := Quotient.map (shift τ 1) fun _ _ => (hN.isLinked_shift 1).2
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
    obtain ⟨n, hn, h⟩ := Tate.exists_isLinked_shift R ι hΩ τ
    exact ⟨n, hn, (hq (j := 0)).2 (by rwa [shift_zero])⟩
  obtain ⟨V, hV, hVP, hinj, hwin⟩ :=
    exists_labels T q (hP.biUnion fun W _ => W.finite_range_conj) fun R _ => hper R
  obtain ⟨n, hn⟩ := (hV.image Prod.snd).bddAbove
  refine ⟨V, n + n₀, hV, by omega, fun v hv => ?_, fun l _ κ => ⟨fun v => ?_, fun v w hvw h => ?_⟩,
    fun W hW m hm c c' k => ?_⟩
  · have := hn ⟨v, hv, rfl⟩
    omega
  · obtain ⟨W, hW, c, h⟩ := Set.mem_iUnion₂.1 (hVP _ v.2)
    beta_reduce
    rw [hN.isFull_shift, ← h, Summand.rep_conj]
    exact Tate.isFull_of_isFull ι _ W core hΩ ((hd W hW).1.mono (decomposition_le_numberGalois ι))
  · exact hvw (Subtype.ext (hinj v.2 w.2 (hq.2 (isLinked_of_prime core hΩ ι h))))
  have hlong : m ≤ minimalPeriod T (q (W.conj (c⁻¹ * c'))) := by
    by_contra! hlt
    have h := (hq (j := 0)).1 (iterate_minimalPeriod (f := T) (x := q (W.conj (c⁻¹ * c'))))
    rw [Summand.rep_conj] at h
    exact (minimalPeriod_pos_of_mem_periodicPts (hper _)).ne' (eq_of_isLinked hτ (hd W hW)
      ((isLinked_of_prime core hΩ ι h).mono (decomposition_le_numberGalois ι)) (by omega) (by omega))
  obtain ⟨s, hs, R, -, i, h, hi⟩ := hwin _ (Set.mem_biUnion hW ⟨_, rfl⟩) m hlong k
  refine ⟨s, hs, R, i, ?_, hi⟩
  have := isLinked_of_prime core hΩ (c.trans ι) (hq.1 h)
  rwa [← Summand.rep_conj, ← Summand.rep_conj, Summand.conj_conj, mul_inv_cancel_left] at this

end MainClauses.AnabelianReciprocity.ProP.Two.Count.Forest
