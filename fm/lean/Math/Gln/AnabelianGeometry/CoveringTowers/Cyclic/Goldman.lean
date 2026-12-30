import Mathlib

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Cyclic

variable {S O : Type} [CommRing S] [Ring O] [Algebra S O]

def goldmanIdeal (tr : O →ₗ[S] S) : Ideal S where
  carrier := {s | ∃ (ι : Type) (_ : Fintype ι) (z z' : ι → O), ∀ w,
    ∑ i, z i * w * z' i = (s * tr w) • (1 : O) ∧ ∑ i, tr (z' i * w) • z i = s • w}
  zero_mem' := ⟨Empty, inferInstance, Empty.elim, Empty.elim, by simp⟩
  add_mem' := by
    rintro s t ⟨ι, _, z, z', h⟩ ⟨κ, _, y, y', k⟩
    exact ⟨ι ⊕ κ, inferInstance, Sum.elim z y, Sum.elim z' y', fun w => by
      simp [(h w).1, (h w).2, (k w).1, (k w).2, add_mul, add_smul]⟩
  smul_mem' := by
    rintro a s ⟨ι, _, z, z', h⟩
    exact ⟨ι, inferInstance, z, fun i => a • z' i, fun w => by
      simp [mul_smul, ← Finset.smul_sum, (h w).1, (h w).2]⟩

def IsSplitAt (tr : O →ₗ[S] S) (P : Ideal S) : Prop :=
  ∃ e : O, tr e ∉ P ∧ ∀ w, e * w * e - tr (e * w) • e ∈ P • (⊤ : Submodule S O)

def AuslanderGoldman : Prop :=
  ∀ (S O M : Type) [CommRing S] [IsDomain S] [CharZero S] [IsRegularLocalRing S] [Ring O] [Algebra S O]
    [Module.Finite S O] [AddCommGroup M] [Module S M] [Module.Finite S M] [Module.IsReflexive S M]
    (tr : O →ₗ[S] S) (_ : O →ₐ[S] Module.End S M), (∀ a b, tr (a * b) = tr (b * a)) →
    tr 1 = Module.finrank S M → ∀ (q : Ideal S) [q.IsPrime], ¬ goldmanIdeal tr ≤ q →
      Module.Free (Localization.AtPrime q) (LocalizedModule q.primeCompl M)

def BrauerLefschetz : Prop :=
  ∀ (S O : Type) [CommRing S] [IsDomain S] [IsRegularLocalRing S]
    [IsAdicComplete (IsLocalRing.maximalIdeal S) S] [Ring O] [Algebra S O] [Module.Finite S O]
    (tr : O →ₗ[S] S) (P : Ideal S) [P.IsPrime] [IsRegularLocalRing (S ⧸ P)] [CharZero (S ⧸ P)],
    (∀ a b, tr (a * b) = tr (b * a)) → 4 ≤ ((goldmanIdeal tr).map (Ideal.Quotient.mk P)).height →
    IsSplitAt tr P → IsSplitAt tr ⊥

end MainClauses.AnabelianReciprocity.Tower.Cyclic
