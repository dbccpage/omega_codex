import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FrobeniusCharacters.EvaluationFrobeniusFixed

noncomputable section

namespace PadicSections
namespace G
namespace HE

variable {K : Type} [Field K] {p l : ℕ} {D : Datum K}

theorem card_nthRootsFinset_le {R : Type} [Field R] (n : ℕ) (a : R) :
    (Polynomial.nthRootsFinset n a).card ≤ n := by
  classical
  rw [Polynomial.nthRootsFinset_def]
  exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots n a)

theorem dvd_and_exists_ev_eq_pow_at_frobenius [Fact p.Prime] [CharP (Cl K) p] (hl : l.Prime) (hpl : p ≠ l) [CharP D.Om p]
    (hO : OmAx l D) {i : ℕ} {u : ValuationSubring (Cl K)} (G : EvaluationClauseAt p D i u) {m b : ℕ}
    (hFb : ∀ z ∈ rootsField D.Om l b, z ∈ D.R i) {ph : GK K} (hph : ph ∈ GLa l D m b) {n : ℕ}
    (hF : Fr p ph u n) {be : D.Om} (hbe : be ∈ LevelCompositumField l D m b) (hbi : be ∈ D.R i) :
    (Qb l D b - 1) ∣ (p ^ n - 1) ∧ ∃! z, z ∈ rootsField D.Om l b ∧
      D.ev i u z = D.ev i u be ^ ((p ^ n - 1) / (Qb l D b - 1)) := by
  classical
  have hp : p.Prime := Fact.out
  set F := rootsField D.Om l b with hFdef
  have : Finite F := (rootsField_finite p l hp hl hpl b (F := D.Om)).to_subtype
  let _ : Fintype F := Fintype.ofFinite F
  have hfix := frobenius_fixes_compositum hO G hFb hph hF
  have hFL : ∀ z ∈ F, z ∈ LevelCompositumField l D m b := fun z hz => le_sup_right (a := D.Omm m) hz
  have hpow : ∀ z ∈ F, z ^ (p ^ n) = z := fun z hz =>
    evaluationClauseAt_ev_injOn G F hFb (F.pow_mem hz _) hz (by
      rw [evaluationClauseAt_ev_pow G (hFb z hz)]
      exact ev_pow_eq_self_of_frobenius_smul_eq G hF (hFb z hz) (hfix z (hFL z hz)))
  have hn : 1 ≤ n := hF.1
  have hpn : 1 < p ^ n := Nat.one_lt_pow (by omega) hp.one_lt
  have hcu : Nat.card Fˣ = Qb l D b - 1 := Nat.card_units F
  have hdvd : Qb l D b - 1 ∣ p ^ n - 1 := by
    rw [← hcu, ← IsCyclic.exponent_eq_card]
    apply Monoid.exponent_dvd_of_forall_pow_eq_one
    intro x
    have hx0 : ((x : F) : D.Om) ≠ 0 := by simp
    have hx : ((x : F) : D.Om) ^ (p ^ n - 1) = 1 := by
      have h := hpow _ (x : F).2
      have : ((x : F) : D.Om) ^ (p ^ n - 1) * (x : F) = 1 * (x : F) := by
        rw [← pow_succ, Nat.sub_add_cancel hpn.le, h, one_mul]
      exact mul_right_cancel₀ hx0 this
    ext
    simpa using hx
  refine ⟨hdvd, ?_⟩
  set q := Qb l D b - 1 with hq
  have hq0 : 0 < q := by
    rw [← hcu]; exact Nat.card_pos
  have he0 : 0 < (p ^ n - 1) / q := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hq0
  have hexist : ∃ z, z ∈ F ∧ D.ev i u z = D.ev i u be ^ ((p ^ n - 1) / q) := by
    by_cases h0 : D.ev i u be = 0
    · refine ⟨0, F.zero_mem, ?_⟩
      rw [h0, zero_pow he0.ne', evaluationClauseAt_ev_zero G]
    · have hbp := ev_pow_eq_self_of_frobenius_smul_eq G hF hbi (hfix be hbe)
      have hy : (D.ev i u be ^ ((p ^ n - 1) / q)) ^ q = 1 := by
        rw [← pow_mul, Nat.div_mul_cancel hdvd]
        have : D.ev i u be ^ (p ^ n - 1) * D.ev i u be = 1 * D.ev i u be := by
          rw [← pow_succ, Nat.sub_add_cancel hpn.le, hbp, one_mul]
        exact mul_right_cancel₀ h0 this
      let φ : Fˣ → Cl K := fun x => D.ev i u ((x : F) : D.Om)
      have hφ : Function.Injective φ := by
        intro x y hxy
        have := evaluationClauseAt_ev_injOn G F hFb (x : F).2 (y : F).2 hxy
        exact Units.ext (Subtype.ext this)
      have hsub : Finset.univ.image φ ⊆ Polynomial.nthRootsFinset q (1 : Cl K) := by
        intro w hw
        obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hw
        rw [Polynomial.mem_nthRootsFinset hq0]
        have h1 : (((x : F) : D.Om)) ^ q = 1 := by
          have h2 : x ^ q = 1 := by rw [← hcu]; exact pow_card_eq_one'
          have := congrArg (fun y : Fˣ => ((y : F) : D.Om)) h2
          simpa using this
        show D.ev i u _ ^ q = 1
        rw [← evaluationClauseAt_ev_pow G (hFb _ (x : F).2), h1, G.1]
      have hcard : (Polynomial.nthRootsFinset q (1 : Cl K)).card ≤ (Finset.univ.image φ).card := by
        rw [Finset.card_image_of_injective _ hφ, Finset.card_univ, ← Nat.card_eq_fintype_card, hcu]
        exact card_nthRootsFinset_le q 1
      have heq := Finset.eq_of_subset_of_card_le hsub hcard
      have hmem : D.ev i u be ^ ((p ^ n - 1) / q) ∈ Finset.univ.image φ := by
        rw [heq, Polynomial.mem_nthRootsFinset hq0]; exact hy
      obtain ⟨x, -, hx⟩ := Finset.mem_image.mp hmem
      exact ⟨_, (x : F).2, hx⟩
  obtain ⟨z, hz, hze⟩ := hexist
  refine ⟨z, ⟨hz, hze⟩, fun z' hz' => ?_⟩
  exact evaluationClauseAt_ev_injOn G F hFb hz'.1 hz (hz'.2.trans hze.symm)

end HE
end G
end PadicSections
