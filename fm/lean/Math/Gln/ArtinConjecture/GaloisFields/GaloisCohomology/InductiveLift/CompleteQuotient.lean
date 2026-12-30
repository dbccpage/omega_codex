import Gln.ArtinConjecture.GaloisFields.Statements.GaloisDeformations.TwistedGroupLifts
set_option autoImplicit false
open ArtinGalois.Lift
namespace ArtinGaloisProofs.LiftingIterationStep

theorem jac_quot {R : Type} [CommRing R] [IsLocalRing R] (I : Ideal R) (hI : I ≠ ⊤) :
    (Ring.jacobson R).map (Ideal.Quotient.mk I) = Ring.jacobson (R ⧸ I) := by
  rw [← Ideal.jacobson_bot, ← Ideal.jacobson_bot, ← Ideal.map_quotient_self I,
    ← Ideal.map_jacobson_of_surjective Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]),
    IsLocalRing.jacobson_eq_maximalIdeal I hI, IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]

theorem smod_iff {R : Type} [CommRing R] (J : Ideal R) (n : ℕ) (x y : R) :
    x ≡ y [SMOD (J ^ n • ⊤ : Submodule R R)] ↔ x - y ∈ J ^ n := by
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]

theorem completeLocal_quotient {p : ℕ} {R : Type} [CommRing R] (h : IsCompleteNoetherianLocal₅ p R) (I : Ideal R) (hI : I ≠ ⊤) :
    IsCompleteNoetherianLocal₅ p (R ⧸ I) := by
  have := h.noeth; have := h.loc
  have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.2 hI
  have hl : IsLocalRing (R ⧸ I) := IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  have hJ := jac_quot I hI
  have hc := h.isAdicComplete₂
  refine ⟨inferInstance, hl, ?_, ?_, ?_⟩
  · refine { haus' := ?_, prec' := ?_ }
    · intro x hx
      have hne : Ring.jacobson (R ⧸ I) ≠ ⊤ := by
        rw [IsLocalRing.ringJacobson_eq_maximalIdeal]; exact Ideal.IsMaximal.ne_top inferInstance
      have := Ideal.iInf_pow_eq_bot_of_isLocalRing _ hne
      have hm : x ∈ ⨅ i, Ring.jacobson (R ⧸ I) ^ i := by
        rw [Submodule.mem_iInf]; intro i
        have := (smod_iff _ i x 0).1 (hx i); simpa using this
      rw [this] at hm; simpa using hm
    · intro f hf
      have hd : ∀ n, ∃ d ∈ Ring.jacobson R ^ n, Ideal.Quotient.mk I d = f (n + 1) - f n := by
        intro n
        have h1 := (smod_iff _ n (f (n + 1)) (f n)).1 ((hf (Nat.le_succ n)).symm)
        rw [← hJ, ← Ideal.map_pow] at h1
        exact (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 h1
      choose d hd1 hd2 using hd
      obtain ⟨a0, ha0⟩ := Ideal.Quotient.mk_surjective (f 0)
      let g : ℕ → R := fun n => a0 + ∑ k ∈ Finset.range n, d k
      have hg : ∀ n, Ideal.Quotient.mk I (g n) = f n := by
        intro n; induction n with
        | zero => simp [g, ha0]
        | succ n ih =>
          simp only [g, Finset.sum_range_succ, map_add] at ih ⊢
          rw [← add_assoc, ih, hd2]; ring
      have hgc : ∀ {m n : ℕ}, m ≤ n → g m ≡ g n [SMOD (Ring.jacobson R ^ m • ⊤ : Submodule R R)] := by
        intro m n hmn
        rw [smod_iff]
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
        have : g m - g (m + k) = -∑ j ∈ Finset.range k, d (m + j) := by
          simp only [g, Finset.sum_range_add]; ring
        rw [this]
        refine (Ideal.neg_mem_iff _).2 (Ideal.sum_mem _ fun j _ => ?_)
        exact Ideal.pow_le_pow_right (Nat.le_add_right m j) (hd1 (m + j))
      obtain ⟨L, hL⟩ := hc.prec hgc
      refine ⟨Ideal.Quotient.mk I L, fun n => ?_⟩
      rw [smod_iff, ← hg, ← map_sub, ← hJ, ← Ideal.map_pow]
      exact Ideal.mem_map_of_mem _ ((smod_iff _ n _ _).1 (hL n))
  · have := h.fin
    refine Finite.of_surjective (Ideal.quotientMap (Ring.jacobson (R ⧸ I)) (Ideal.Quotient.mk I) (I := Ring.jacobson R) ?_) ?_
    · rw [← hJ]; exact Ideal.le_comap_map
    · exact Ideal.quotientMap_surjective Ideal.Quotient.mk_surjective
  · rw [← hJ]; simpa using Ideal.mem_map_of_mem (Ideal.Quotient.mk I) h.ch

end ArtinGaloisProofs.LiftingIterationStep
