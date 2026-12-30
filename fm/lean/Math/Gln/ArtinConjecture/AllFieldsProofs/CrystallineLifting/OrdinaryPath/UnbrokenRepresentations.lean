import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.OrdinaryPath.LinearFrobenius
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.ResiduallyTrivialTowers
open ArtinAllFieldsProofs.CrystallinePath ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal
open Polynomial
variable {p : ℕ} [Fact p.Prime]

theorem exists_le_map {α β : Type} [DecidableEq α] [DecidableEq β] (g : α → β) :
    ∀ (R : Multiset α) (s : Multiset β), s ≤ R.map g → ∃ t ≤ R, t.map g = s := by
  intro R
  induction R using Multiset.induction_on with
  | empty =>
    intro s hs
    refine ⟨0, le_rfl, ?_⟩
    simp only [Multiset.map_zero, Multiset.le_zero] at hs ⊢
    exact hs.symm
  | cons a R ih =>
    intro s hs
    rw [Multiset.map_cons] at hs
    by_cases ha : g a ∈ s
    · have hle : s.erase (g a) ≤ R.map g := by
        rw [← Multiset.erase_cons_head (g a) (R.map g)]
        exact Multiset.erase_le_erase _ hs
      obtain ⟨t, ht, hts⟩ := ih _ hle
      refine ⟨a ::ₘ t, Multiset.cons_le_cons a ht, ?_⟩
      rw [Multiset.map_cons, hts, Multiset.cons_erase ha]
    · have hle : s ≤ R.map g := (Multiset.le_cons_of_notMem ha).1 hs
      obtain ⟨t, ht, hts⟩ := ih _ hle
      exact ⟨t, ht.trans (Multiset.le_cons_self _ _), hts⟩

theorem charpoly_eq_prod_roots {N : ℕ} (A : Matrix (Fin N) (Fin N) (PadicAlgCl p)) :
    A.charpoly = (A.charpoly.roots.map fun r => X - C r).prod :=
  (prod_multiset_X_sub_C_of_monic_of_roots_card_eq (Matrix.charpoly_monic A)
    IsAlgClosed.card_roots_eq_natDegree).symm

theorem roots_charpoly_pow {N : ℕ} (A : Matrix (Fin N) (Fin N) (PadicAlgCl p)) (k : ℕ) :
    (A ^ k).charpoly.roots = A.charpoly.roots.map fun r => r ^ k := by
  rw [charpoly_pow_of_roots A _ (charpoly_eq_prod_roots A) k]
  have : (A.charpoly.roots.map fun r => X - C (r ^ k)) =
      ((A.charpoly.roots.map fun r => r ^ k).map fun r => X - C r) := by
    rw [Multiset.map_map]; rfl
  rw [this, roots_multiset_prod_X_sub_C]

theorem slope_pow {N : ℕ} {A : Matrix (Fin N) (Fin N) (PadicAlgCl p)} {f k : ℕ} (hk : 0 < k) (e : ℕ → ℤ)
    (hs : ∀ s ≤ A.charpoly.roots, 0 < s.card → s.card < N →
      ‖s.prod‖ ^ 2 < (p : ℝ) ^ ((f : ℤ) * e s.card)) :
    ∀ s ≤ (A ^ k).charpoly.roots, 0 < s.card → s.card < N →
      ‖s.prod‖ ^ 2 < (p : ℝ) ^ (((f * k : ℕ) : ℤ) * e s.card) := by
  classical
  intro s hsle h0 hN
  rw [roots_charpoly_pow] at hsle
  obtain ⟨t, ht, rfl⟩ := exists_le_map (fun r => r ^ k) _ _ hsle
  rw [Multiset.card_map] at h0 hN ⊢
  have h := hs t ht h0 hN
  rw [Multiset.prod_map_pow, Multiset.map_id', norm_pow, ← pow_mul, mul_comm k 2, pow_mul]
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  calc (‖t.prod‖ ^ 2) ^ k < ((p : ℝ) ^ ((f : ℤ) * e t.card)) ^ k :=
        pow_lt_pow_left₀ h (sq_nonneg _) hk.ne'
    _ = (p : ℝ) ^ (((f * k : ℕ) : ℤ) * e t.card) := by
        rw [← zpow_natCast, ← zpow_mul]
        congr 1
        push_cast
        ring

theorem unbroken_mono {C : Const p} {w : ℕ} {K K' : PField p} [FiniteDimensional ℚ_[p] K'] {V : PadicHodge.LRep p C.N}
    (h : Unbroken C w K V) (le : K ≤ K') : Unbroken C w K' V := by
  have hle : K'.fixingSubgroup ≤ K.fixingSubgroup := IntermediateField.fixingSubgroup_antitone le
  have ho := BreuilKisin.GaloisInvariantsOfPeriods.K_open K'
  refine ⟨le h.root, ⟨PeriodModule.CrystallineRepresentationCongr.crys_res h.crys.1 hle ho, fun γ => hasHodgeTate_restrict_open_subgroup h.crys.1 (h.crys.2 γ) hle ho⟩, ?_⟩
  obtain ⟨f, A, hRD, hFm, hs⟩ := h.slope
  have hb := residueDegreeDvd_resDeg K'
  refine ⟨f * resDeg K', A ^ resDeg K', ?_, frobeniusMatrix_pow (frobeniusMatrix_restrict₂ hle hFm) _, ?_⟩
  · rw [mul_comm]; exact residueDegreeDvd_mul hb f hRD.1
  · exact slope_pow hb.1 (fun c => (w : ℤ) + 2 * ∑ i : Fin C.N with i.val < c, C.h i) hs

end ArtinAllFieldsProofs.ResiduallyTrivialTowers
