import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.MarkingStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.Counting.Homomorphisms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.LineInertia.Topology

namespace AbsoluteGrothendieck.PuncturedLineGroup.CanonicalGenerators
open Polynomial
open AbsoluteGrothendieck.LocalLinesDensityOne (Kb Eps)
noncomputable section

theorem primitiveRootSystem_complex_exp : Sys eC := by
  refine ⟨fun M => Complex.isPrimitiveRoot_exp M M.ne_zero, fun M N => ?_⟩
  have h1 : ((M : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M.ne_zero
  have h2 : ((N : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 N.ne_zero
  unfold eC
  rw [← Complex.exp_nat_mul, PNat.mul_coe, Nat.cast_mul]
  congr 1
  field_simp

theorem galois_exists_algEquiv_map_primitiveRootSystem {A : Type} [Field A] [CharZero A] [i : Algebra ℚ A] [IsGalois ℚ A] {e e' : ℕ+ → A}
    (h : Sys e) (h' : Sys e') : ∃ σ : A ≃ₐ[ℚ] A, ∀ M : ℕ+, σ (e M) = e' M := by
  obtain rfl : i = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  let S : ℕ+ → Set (A ≃ₐ[ℚ] A) := fun M => {σ | σ (e M) = e' M}
  have hcl : ∀ M : ℕ+, IsClosed (S M) := fun M => (LocalLinesDensityOne.LineInertia.ge_ev_lc (F := ℚ) (e M)).isClosed_fiber (e' M)
  have hm : ∀ M N : ℕ+, S (M * N) ⊆ S M := fun M N σ hσ => by
    show σ (e M) = e' M
    rw [← h.2 M N, ← h'.2 M N, map_pow, show σ (e (M * N)) = e' (M * N) from hσ]
  obtain ⟨σ, hσ⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed S
    (fun M N => ⟨M * N, hm M N, by rw [mul_comm]; exact hm N M⟩)
    (fun M => minpoly.exists_algEquiv_of_root (K := ℚ) (x := e M) (y := e' M)
      (Algebra.IsAlgebraic.isAlgebraic _) (by
        rw [← cyclotomic_eq_minpoly_rat (h'.1 M) M.pos, cyclotomic_eq_minpoly_rat (h.1 M) M.pos]
        exact minpoly.aeval ℚ _))
    (fun M => (hcl M).isCompact) hcl
  exact ⟨σ, Set.mem_iInter.1 hσ⟩

theorem exists_complex_ringEquiv_extends {A : Type} [Field A] [Algebra A ℂ] (σ : A ≃+* A) :
    ∃ τ : ℂ ≃+* ℂ, ∀ a : A, τ (algebraMap A ℂ a) = algebraMap A ℂ (σ a) := by
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis A ℂ
  have := IsAlgClosed.isAlgClosure_of_transcendence_basis _ ht
  let e := (ht.1.aevalEquiv.symm.toRingEquiv.trans (MvPolynomial.mapEquiv t σ)).trans ht.1.aevalEquiv.toRingEquiv
  have key : ∀ q : MvPolynomial t A, IsAlgClosure.equivOfEquiv ℂ ℂ e
      (MvPolynomial.aeval ((↑) : t → ℂ) q) = MvPolynomial.aeval ((↑) : t → ℂ) (MvPolynomial.mapEquiv t σ q) := by
    intro q
    rw [← ht.1.algebraMap_aevalEquiv, IsAlgClosure.equivOfEquiv_algebraMap, ← ht.1.algebraMap_aevalEquiv]
    congr 1
    simp [e]
  refine ⟨IsAlgClosure.equivOfEquiv ℂ ℂ e, fun a => ?_⟩
  have h := key (MvPolynomial.C a)
  simpa only [MvPolynomial.mapEquiv_apply, MvPolynomial.map_C, MvPolynomial.aeval_C, RingHom.coe_coe] using h

theorem exists_complex_ringEquiv_map_rootSystem {e e' : ℕ+ → ℂ} (h : Sys e) (h' : Sys e') : ∃ τ : ℂ ≃+* ℂ, ∀ M : ℕ+, τ (e M) = e' M := by
  let A := algebraicClosure ℚ ℂ
  have hA : ∀ f : ℕ+ → ℂ, Sys f → ∃ g : ℕ+ → A, Sys g ∧ ∀ M : ℕ+, algebraMap A ℂ (g M) = f M := fun f hf => by
    have h1 : ∀ M : ℕ+, f M ∈ A := fun M => mem_algebraicClosure_iff'.2 ((hf.1 M).isIntegral M.pos).tower_top
    refine ⟨fun M => ⟨f M, h1 M⟩, ⟨fun M => ?_, fun M N => Subtype.ext (hf.2 M N)⟩, fun _ => rfl⟩
    exact IsPrimitiveRoot.of_map_of_injective (f := algebraMap A ℂ) (hf.1 M) (algebraMap A ℂ).injective
  obtain ⟨g, hg, e1⟩ := hA e h
  obtain ⟨g', hg', e2⟩ := hA e' h'
  have h1 : IsAlgClosure ℚ A := algebraicClosure.isAlgClosure ℚ ℂ
  have h2 : IsGalois ℚ A := IsAlgClosure.isGalois ℚ A
  obtain ⟨σ, hσ⟩ := galois_exists_algEquiv_map_primitiveRootSystem hg hg'
  obtain ⟨τ, hτ⟩ := exists_complex_ringEquiv_extends σ.toRingEquiv
  exact ⟨τ, fun M => by rw [← e1, hτ, ← e2, ← hσ]; rfl⟩

theorem primitiveRootSystems_transitive : Trans_Cut := by
  intro k _ _ ε hk hε
  obtain ⟨j⟩ := LineHomomorphismCount.embedding_into_complex (Kb k)
    ((Algebra.IsAlgebraic.cardinalMk_le_max k (Kb k)).trans (max_le hk Cardinal.aleph0_le_continuum))
  obtain ⟨τ, hτ⟩ := exists_complex_ringEquiv_map_rootSystem (e := fun M => j (ε M))
    ⟨fun M => (hε.1 M).map_of_injective j.injective, fun M N => by rw [← map_pow, hε.2]⟩ primitiveRootSystem_complex_exp
  exact ⟨τ.toRingHom.comp j, hτ⟩

end
end AbsoluteGrothendieck.PuncturedLineGroup.CanonicalGenerators
