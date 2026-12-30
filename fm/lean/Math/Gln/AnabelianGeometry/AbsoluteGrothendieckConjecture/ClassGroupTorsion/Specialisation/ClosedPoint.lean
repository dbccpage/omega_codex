import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.IntermediateStatements
import Gln.ForMathlib.Compatibility.MemLp

namespace AbsoluteGrothendieck.ClassGroupPTorsion
noncomputable section

theorem isJacobsonRing_int₂ : IsJacobsonRing ℤ := by
  rw [isJacobsonRing_iff_prime_eq]
  intro P hP
  refine le_antisymm ?_ Ideal.le_jacobson
  by_cases h0 : P = ⊥
  · subst h0
    intro n hn
    by_contra hne
    have hn0 : n ≠ 0 := fun h => hne (by simp [h])
    obtain ⟨q, hq1, hq2⟩ := Nat.exists_infinite_primes (n.natAbs + 1)
    have hpr : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq2
    have hmax : (Ideal.span {(q : ℤ)}).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible hpr.irreducible
    have hmem : n ∈ Ideal.span {(q : ℤ)} := Ideal.mem_sInf.mp hn ⟨bot_le, hmax⟩
    rw [Ideal.mem_span_singleton] at hmem
    have := Int.natAbs_dvd_natAbs.mpr hmem
    simp only [Int.natAbs_natCast] at this
    have := Nat.le_of_dvd (Int.natAbs_pos.mpr hn0) this
    omega
  · haveI := hP.isMaximal h0
    exact (Ideal.jacobson_eq_self_of_isMaximal).le

theorem exists_ringHom_algClosure_primeField_of_finiteType (A : Type) [CommRing A] [Nontrivial A] [Algebra.FiniteType ℤ A] :
    ∃ (l : ℕ) (_ : Fact l.Prime), Nonempty (A →+* Fb l) := by
  haveI := isJacobsonRing_int₂
  obtain ⟨m, hm⟩ := Ideal.exists_maximal A
  letI := Ideal.Quotient.field m
  haveI : Algebra.FiniteType ℤ (A ⧸ m) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℤ m)
      (Ideal.Quotient.mkₐ_surjective ℤ m)
  haveI := finite_of_finite_type_of_isJacobsonRing ℤ (A ⧸ m)
  haveI : Algebra.IsIntegral ℤ (A ⧸ m) := Algebra.IsIntegral.of_finite ℤ _
  have hmx := CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R := ℤ) (⊥ : Ideal (A ⧸ m))
  obtain ⟨l, hl⟩ := CharP.exists (A ⧸ m)
  rcases CharP.char_is_prime_or_zero (A ⧸ m) l with hp | h0
  · haveI : Fact l.Prime := ⟨hp⟩
    letI : Algebra (ZMod l) (A ⧸ m) := ZMod.algebra _ l
    haveI : Module.Finite (ZMod l) (A ⧸ m) := Module.Finite.of_restrictScalars_finite ℤ _ _
    haveI : Algebra.IsAlgebraic (ZMod l) (A ⧸ m) := Algebra.IsAlgebraic.of_finite _ _
    exact ⟨l, ‹_›, ⟨(IsAlgClosed.lift (R := ZMod l) (M := Fb l) (S := A ⧸ m)).toRingHom.comp
      (Ideal.Quotient.mk m)⟩⟩
  · exfalso
    subst h0
    haveI : CharZero (A ⧸ m) := CharP.charP_to_charZero _
    have hb : (⊥ : Ideal (A ⧸ m)).comap (algebraMap ℤ (A ⧸ m)) = ⊥ := by
      ext n
      simp only [Ideal.mem_comap, Ideal.mem_bot, eq_intCast, Int.cast_eq_zero]
    rw [hb] at hmx
    have h2 : Ideal.span {(2 : ℤ)} ≠ ⊤ := by
      rw [Ne, Ideal.span_singleton_eq_top]
      rw [Int.isUnit_iff]; omega
    have := hmx.eq_of_le h2 bot_le
    have h2m : (2 : ℤ) ∈ (⊥ : Ideal ℤ) := this ▸ Ideal.mem_span_singleton_self 2
    simp at h2m

theorem exists_ringHom_closure_algClosure_primeField {k : Type} [Field k] (C : Finset k) :
    ∃ (l : ℕ) (_ : Fact l.Prime), Nonempty (Subring.closure (C : Set k) →+* Fb l) := by
  haveI : Algebra.FiniteType ℤ (Algebra.adjoin ℤ (C : Set k)) :=
    Subalgebra.fg_iff_finiteType _ |>.mp (Subalgebra.fg_adjoin_finset C)
  obtain ⟨l, hl, ⟨φ⟩⟩ := exists_ringHom_algClosure_primeField_of_finiteType (Algebra.adjoin ℤ (C : Set k))
  have hle : Subring.closure (C : Set k) ≤ (Algebra.adjoin ℤ (C : Set k)).toSubring :=
    Subring.closure_le.mpr Algebra.subset_adjoin
  let ι : Subring.closure (C : Set k) →+* Algebra.adjoin ℤ (C : Set k) :=
    { toFun := fun x => ⟨x.1, hle x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  exact ⟨l, hl, ⟨φ.comp ι⟩⟩

end
end AbsoluteGrothendieck.ClassGroupPTorsion
