import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.DecompositionGroup.FiniteSubfield

noncomputable section

namespace PadicSections
namespace G
namespace FamCut

open Polynomial

variable {K : Type} [Field K] (p : ℕ) [hp : Fact p.Prime] [CharP (HE.Cl K) p]

theorem exists_acts_as_frobenius_pow_on_roots {d : ℕ} (hd : 1 ≤ d) (g : HE.GK K)
    (hfix : ∀ x : HE.Cl K, x ^ (p ^ d) = x → g x = x) {m : ℕ} (hm : 1 ≤ m) :
    ∃ i : ℕ, ∀ c : HE.Cl K, c ^ (p ^ (d * m)) = c → g c = c ^ ((p ^ d) ^ i) := by
  classical
  set S1 := FrobeniusFixedSubfield (K := K) p d
  set Sm := FrobeniusFixedSubfield (K := K) p (d * m)
  have hle : S1 ≤ Sm := by
    intro x hx
    rw [mem_frobeniusFixedSubfield] at hx ⊢
    exact ConstantSubfieldAlgClosed.iter p hx m
  have : Finite S1 := finite_frobeniusFixedSubfield p hd
  have : Finite Sm := finite_frobeniusFixedSubfield p (by nlinarith)
  let : Fintype S1 := Fintype.ofFinite _
  let _ : Algebra S1 Sm := (Subfield.inclusion hle).toAlgebra
  have hcard : Fintype.card S1 = p ^ d := by
    rw [← Nat.card_eq_fintype_card]; exact card_frobeniusFixedSubfield p hd
  have hmap : ∀ x : HE.Cl K, x ∈ Sm → g x ∈ Sm := by
    intro x hx
    rw [mem_frobeniusFixedSubfield] at hx ⊢
    rw [← map_pow, hx]
  have hmap' : ∀ x : HE.Cl K, x ∈ Sm → g.symm x ∈ Sm := by
    intro x hx
    rw [mem_frobeniusFixedSubfield] at hx ⊢
    rw [← map_pow, hx]
  let gm : Sm ≃ₐ[S1] Sm :=
    { toFun := fun x => ⟨g x, hmap x x.2⟩
      invFun := fun x => ⟨g.symm x, hmap' x x.2⟩
      left_inv := fun x => Subtype.ext (g.symm_apply_apply (x : HE.Cl K))
      right_inv := fun x => Subtype.ext (g.apply_symm_apply (x : HE.Cl K))
      map_mul' := fun x y => Subtype.ext (map_mul g (x : HE.Cl K) y)
      map_add' := fun x y => Subtype.ext (map_add g (x : HE.Cl K) y)
      commutes' := fun s => Subtype.ext (hfix s s.2) }
  obtain ⟨n, hn⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow S1 Sm).2 gm
  refine ⟨n.1, fun c hc => ?_⟩
  have h1 : g c = ((gm ⟨c, hc⟩ : Sm) : HE.Cl K) := rfl
  rw [h1, ← hn]
  simp only [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate, hcard]
  rfl

end FamCut
end G
end PadicSections
