import Gln.AnabelianGeometry.Foundations.Curves.PicardFrobenius.ActionOnConstants
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.CompatibleCharacters.FirstClauseFromFrobenius

noncomputable section

namespace PadicSections
namespace G

open HE

variable {K : Type} [Field K]

theorem frobenius_preserves_subfield (p : ℕ) [Fact p.Prime] [CharP (Cl K) p] (L : Subfield (Cl K))
    (hL : ClosureConstantField (K := K) p ≤ L) (T : Set (Cl K))
    (hLeq : L = Subfield.closure (Set.range (algebraMap K (Cl K)) ∪
      (ClosureConstantField (K := K) p : Set (Cl K)) ∪ T))
    (g : GK K) (hT : ∀ x ∈ T, g x = x) (hKb : ∀ x ∈ ClosureConstantField (K := K) p, g x ∈ ClosureConstantField (K := K) p) :
    ∀ x ∈ L, g x ∈ L := by
  have hle : L ≤ L.comap (g : Cl K →+* Cl K) := by
    conv_lhs => rw [hLeq]
    rw [Subfield.closure_le]
    intro x hx
    rw [SetLike.mem_coe, Subfield.mem_comap]
    rcases hx with (⟨a, rfl⟩ | hx) | hx
    · show g (algebraMap K (Cl K) a) ∈ L
      rw [AlgEquiv.commutes, hLeq]
      exact Subfield.subset_closure (Or.inl (Or.inl ⟨a, rfl⟩))
    · exact hL (hKb x hx)
    · show g x ∈ L
      rw [hT x hx, hLeq]
      exact Subfield.subset_closure (Or.inr hx)
  intro x hx
  exact Subfield.mem_comap.mp (hle hx)


def RestrictToInvariantSubfield (L : Subfield (Cl K)) (g : GK K) (h1 : ∀ x ∈ L, g x ∈ L)
    (h2 : ∀ x ∈ L, g⁻¹ x ∈ L) : L ≃+* L where
  toFun x := ⟨g x, h1 x x.2⟩
  invFun x := ⟨g⁻¹ x, h2 x x.2⟩
  left_inv x := Subtype.ext (g.symm_apply_apply x.1)
  right_inv x := Subtype.ext (g.apply_symm_apply x.1)
  map_mul' x y := Subtype.ext (map_mul g x.1 y.1)
  map_add' x y := Subtype.ext (map_add g x.1 y.1)

theorem frobeniusOverConstantsExists_of_fixingFiniteExtension (hF : FrobeniusFixingFiniteExtension) : FrobeniusOverConstantsExists := by
  intro p hp ka K _ _ _ _ _ hKf L hL hK hTT
  obtain ⟨T, hTf, hLeq⟩ := hTT
  have : Fact p.Prime := ⟨hp⟩
  have : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  have : CharP (Cl K) p := charP_of_injective_algebraMap (algebraMap K (Cl K)).injective p
  have : Finite T := hTf.to_subtype
  have hE : FiniteDimensional K (IntermediateField.adjoin K T) :=
    IntermediateField.finiteDimensional_adjoin
      (fun x _ => (Algebra.IsAlgebraic.isAlgebraic (R := K) x).isIntegral)
  obtain ⟨g, hgE, d, hd1, hd⟩ := hF p hp ka K hKf _ hE
  have hgT : ∀ x ∈ T, g x = x := fun x hx =>
    (IntermediateField.mem_fixingSubgroup_iff _ g).mp hgE x (IntermediateField.subset_adjoin K T hx)
  have hginvT : ∀ x ∈ T, g⁻¹ x = x := fun x hx => by
    have e := hgT x hx
    calc g⁻¹ x = g⁻¹ (g x) := by rw [e]
      _ = x := g.symm_apply_apply x
  have hKbg := frobenius_on_closureConstantField p g d hd
  have h1 := frobenius_preserves_subfield p L hL T hLeq g hgT (fun x hx => by
    rw [hKbg x hx]; exact pow_mem hx _)
  have h2 := frobenius_preserves_subfield p L hL T hLeq g⁻¹ hginvT (inv_action_on_closureConstants p g d hd)
  let σL := RestrictToInvariantSubfield L g h1 h2
  let _ := SubfieldInclusionAlgebra hL
  refine ⟨p ^ d, ⟨σL, fun c => ⟨⟨(c : Cl K) ^ (p ^ d), pow_mem c.2 _⟩,
    Subtype.ext (hKbg c c.2)⟩, fun c => ⟨⟨g⁻¹ c, inv_action_on_closureConstants p g d hd c c.2⟩, rfl⟩⟩,
    ⟨d, hd1, rfl⟩, ?_, ?_, ?_⟩
  · intro c
    apply Subtype.ext
    rw [SubmonoidClass.coe_pow]
    exact hKbg c c.2
  · intro x
    have hit : ∀ m : ℕ, (((⇑σL)^[m] x : L) : Cl K) = (g ^ m) (x : Cl K) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Function.iterate_succ_apply', pow_succ', AlgEquiv.mul_apply, ← ih]
        rfl
    have hint : IsIntegral K (x : Cl K) := (Algebra.IsAlgebraic.isAlgebraic (R := K) _).isIntegral
    apply Set.Finite.of_finite_image _ Subtype.val_injective.injOn
    apply ((minpoly K (x : Cl K)).rootSet_finite (Cl K)).subset
    rintro _ ⟨y, ⟨m, rfl⟩, rfl⟩
    rw [hit, Polynomial.mem_rootSet]
    exact ⟨minpoly.ne_zero hint, by
      rw [Polynomial.aeval_algEquiv, AlgHom.comp_apply, minpoly.aeval, map_zero]⟩
  · rintro z ⟨a, ha⟩
    apply Subtype.ext
    show g z = z
    rw [← ha, AlgEquiv.commutes]

end G
end PadicSections

end
