import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.GaloisAutomorphisms.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.TraceDecomposition.Embeddings.Isometry

noncomputable section

namespace AbsoluteGrothendieck.PadicGaloisTowers.Gal

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal IntermediateField

variable {p : ℕ} [hp : Fact p.Prime]

variable (p) in
abbrev algebraicOverUnramifiedClosure : IntermediateField (completedMaxUnramified p) ℂ_[p] :=
  adjoin (completedMaxUnramified p) (algebraicClosure (completedMaxUnramified p) ℂ_[p] : Set ℂ_[p])

theorem mem_algebraicOverUnramifiedClosure_iff {x : ℂ_[p]} : x ∈ algebraicOverUnramifiedClosure p ↔ IsIntegral (completedMaxUnramified p) x := by
  constructor
  · intro hx
    have h : algebraicOverUnramifiedClosure p ≤ algebraicClosure (completedMaxUnramified p) ℂ_[p] := adjoin_le_iff.2 le_rfl
    exact (mem_algebraicClosure_iff' (F := completedMaxUnramified p)).1 (h hx)
  · intro hx
    exact subset_adjoin _ _ ((mem_algebraicClosure_iff' (F := completedMaxUnramified p)).2 hx)

theorem exists_algHom_extend_algebraicOverUnramifiedClosure (E : IntermediateField (completedMaxUnramified p) ℂ_[p])
    (hE : ∀ y : E, IsIntegral (completedMaxUnramified p) (y : ℂ_[p])) (φ : E →ₐ[completedMaxUnramified p] ℂ_[p]) :
    ∃ (hL : E ≤ algebraicOverUnramifiedClosure p) (ψ : algebraicOverUnramifiedClosure p →ₐ[completedMaxUnramified p] ℂ_[p]), ψ.comp (inclusion hL) = φ := by
  have hL : E ≤ algebraicOverUnramifiedClosure p := fun y hy => mem_algebraicOverUnramifiedClosure_iff.2 (hE ⟨y, hy⟩)
  obtain ⟨ψ, hψ⟩ := exists_algHom_adjoin_of_splits
    (S := (algebraicClosure (completedMaxUnramified p) ℂ_[p] : Set ℂ_[p]))
    (fun s hs => ⟨(mem_algebraicClosure_iff' (F := completedMaxUnramified p)).1 hs, IsAlgClosed.splits _⟩) φ hL
  exact ⟨hL, ψ, hψ⟩

theorem inv_prime_mem_completedMaxUnramified : (p : ℂ_[p])⁻¹ ∈ completedMaxUnramified p := inv_mem (natCast_mem _ p)

theorem one_lt_norm_inv_prime : 1 < ‖(p : ℂ_[p])⁻¹‖ := by
  rw [norm_inv, padicComplex_norm_prime₄, inv_inv]
  exact_mod_cast hp.out.one_lt

theorem norm_algHom_algebraicOverUnramifiedClosure (ψ : algebraicOverUnramifiedClosure p →ₐ[completedMaxUnramified p] ℂ_[p]) (z : algebraicOverUnramifiedClosure p) :
    ‖ψ z‖ = ‖(z : ℂ_[p])‖ := by
  have hz : IsIntegral (completedMaxUnramified p) (z : ℂ_[p]) := mem_algebraicOverUnramifiedClosure_iff.1 z.2
  have : FiniteDimensional (completedMaxUnramified p) (completedMaxUnramified p)⟮(z : ℂ_[p])⟯ := adjoin.finiteDimensional hz
  have hle : (completedMaxUnramified p)⟮(z : ℂ_[p])⟯ ≤ algebraicOverUnramifiedClosure p := adjoin_simple_le_iff.2 z.2
  have h := AbsoluteGrothendieck.LeafBundles.TraceDecomposition.norm_algHom_eq_of_isClosed (completedMaxUnramified p) _ inv_prime_mem_completedMaxUnramified one_lt_norm_inv_prime (completedMaxUnramified_closed p)
    (completedMaxUnramified p)⟮(z : ℂ_[p])⟯ (ψ.comp (inclusion hle)) (AdjoinSimple.gen _ _)
  have heq : inclusion hle (AdjoinSimple.gen (completedMaxUnramified p) (z : ℂ_[p])) = z := Subtype.ext rfl
  rw [AlgHom.comp_apply, heq, AdjoinSimple.coe_gen] at h
  exact h

end AbsoluteGrothendieck.PadicGaloisTowers.Gal
