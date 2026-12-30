import Gln.ArtinConjecture.AllFieldsProofs.EveryField.NewtonIteration.Limit
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.AdicLimitsAndRoots
open ArtinSoluble ArtinSoluble.L ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFieldsProofs.NewtonLifting
open ArtinAllFields.EF.RankInduction₂ (WildPrime TamePrime)
open IsLocalRing (maximalIdeal)
variable {p : ℕ} [Fact p.Prime] {E₁ : ImagQuad p} {F : Fld E₁} {n : ℕ} {R : Type} [CommRing R]

theorem isUnit_natCast [IsLocalRing R] (hp : ¬ IsUnit (p : R)) {N : ℕ} (hN : ¬ p ∣ N) : IsUnit (N : R) := by
  refine IsLocalRing.notMem_maximalIdeal.1 fun hm => ?_
  have hc : Nat.gcd p N = 1 := ((Fact.out : p.Prime).coprime_iff_not_dvd).2 hN
  have h := congrArg (Int.cast (R := R)) (Nat.gcd_eq_gcd_ab p N)
  rw [hc] at h
  push_cast at h
  exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).2 (h ▸ add_mem
    (Ideal.mul_mem_right _ _ ((IsLocalRing.mem_maximalIdeal _).2 hp)) (Ideal.mul_mem_right _ _ hm)))

theorem exists_of_step [CA.IsCNL R] (hp : ¬ IsUnit (p : R)) (hN : ¬ p ∣ n + 1) {u : R} (hu : ¬ IsUnit u) {𝔟 I₀ : Ideal R}
    {T : F.Lev} {P : Sol F n R} (hP : IsSolMod T (Ideal.span {u ^ 7} * 𝔟 ⊔ I₀) P) {δ : F.G → R}
    (hδ : ∀ g, (P.x g).det = δ g)
    (step : ∀ (m : ℕ) (Q : Sol F n R), 7 ≤ m → IsSolMod T (Ideal.span {u ^ m} * 𝔟 ⊔ I₀) Q → (∀ g, (Q.x g).det = δ g) →
      SolCong (Ideal.span {u ^ 4} * 𝔟 ⊔ I₀) Q P → ∃ Q' : Sol F n R, IsSolMod T (Ideal.span {u ^ (m + 1)} * 𝔟 ⊔ I₀) Q' ∧
        (∀ g, (Q'.x g).det = δ g) ∧ SolCong (Ideal.span {u ^ (m - 3)} * 𝔟 ⊔ I₀) Q' Q) :
    ∃ P' : Sol F n R, IsSolMod T I₀ P' ∧ (∀ g, (P'.x g).det = δ g) ∧ SolCong (Ideal.span {u ^ 4} * 𝔟 ⊔ I₀) P' P := by
  by_cases hI : I₀ = ⊤
  · exact ⟨P, isSolMod_mono subset_rfl subset_rfl (hI ▸ le_top) hP, hδ, solCong_refl _ _⟩
  have hI' := IsLocalRing.le_maximalIdeal hI
  let Ok : ℕ → Sol F n R → Prop := fun k Q => IsSolMod T (Ideal.span {u ^ (7 + k)} * 𝔟 ⊔ I₀) Q ∧
    (∀ g, (Q.x g).det = δ g) ∧ SolCong (Ideal.span {u ^ 4} * 𝔟 ⊔ I₀) Q P
  have next' : ∀ k Q, ∃ Q', Ok k Q → Ok (k + 1) Q' ∧ SolCong (Ideal.span {u ^ (4 + k)} * 𝔟 ⊔ I₀) Q' Q := fun k Q => by
    by_cases h : Ok k Q
    · obtain ⟨Q', a, b, c⟩ := step (7 + k) Q (Nat.le_add_right _ _) h.1 h.2.1 h.2.2
      rw [show 7 + k - 3 = 4 + k by omega] at c
      refine ⟨Q', fun _ => ⟨⟨a, b, solCong_trans (solCong_mono (sup_le_sup_right (Ideal.mul_mono_left
        (Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ (Nat.le_add_right _ _)))) _) c) h.2.2⟩, c⟩⟩
    · exact ⟨Q, fun h' => absurd h' h⟩
  choose nx hnx using next'
  let Q : ℕ → Sol F n R := fun k => Nat.rec P nx k
  have ok : ∀ k, Ok k (Q k) := fun k => by
    induction k with
    | zero => exact ⟨hP, hδ, solCong_refl _ _⟩
    | succ k ih => exact (hnx k _ ih).1
  have le : ∀ a k, k ≤ a → Ideal.span {u ^ a} * 𝔟 ⊔ I₀ ≤ I₀ ⊔ maximalIdeal R ^ k := fun a k h =>
    sup_le (le_sup_of_le_right (Ideal.mul_le_left.trans ((Ideal.span_singleton_le_iff_mem _).2
      (Ideal.pow_le_pow_right h (Ideal.pow_mem_pow ((IsLocalRing.mem_maximalIdeal _).2 hu) a))))) le_sup_left
  obtain ⟨P', hP', hd, hc⟩ := exists_limit_sol (T := T) (isUnit_natCast hp hN) hI' (Q := Q)
    (fun k => isSolMod_mono subset_rfl subset_rfl (le _ _ (by omega)) (ok k).1) (fun k => (ok k).2.1)
    fun k => solCong_mono (le _ _ (by omega)) (hnx k _ (ok k)).2
  refine ⟨P', hP', hd, ?_⟩
  have h : ∀ k, SolCong (Ideal.span {u ^ 4} * 𝔟 ⊔ I₀ ⊔ maximalIdeal R ^ k) P' P := fun k =>
    solCong_trans (solCong_mono (sup_le_sup_right le_sup_right _) (hc k)) (solCong_mono le_sup_left (ok k).2.2)
  exact ⟨fun g => matrixCongruent_of_forall_sup_maximalIdeal_pow fun k => (h k).x g, fun v i => mem_of_forall_sup _ fun k => (h k).η v i,
    fun v => matrixCongruent_of_forall_sup_maximalIdeal_pow fun k => (h k).j v, (h 0).c⟩

end ArtinAllFieldsProofs.AdicLimitsAndRoots
