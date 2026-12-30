import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZero.Defs

namespace AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open AbsoluteGrothendieck.L0
noncomputable section

theorem exists_galois_eigenvector {L M C : Type} [Field L] [Field M] [Algebra L M] [IsGalois L M] [CommGroup C] [Finite C]
    (χ : (M ≃ₐ[L] M) →* C) (hχ : IsOpen (χ.ker : Set (M ≃ₐ[L] M))) (e : C → L) (he0 : ∀ c, e c ≠ 0)
    (he : ∀ c d, e (c * d) = e c * e d) :
    ∃ r : M, r ≠ 0 ∧ ∀ γ : M ≃ₐ[L] M, γ r = algebraMap L M (e (χ γ)) * r := by
  classical
  have := Fintype.ofFinite χ.range
  choose s hs using fun c : χ.range => c.2
  let E := IntermediateField.fixedField χ.ker
  have hE : E.fixingSubgroup = χ.ker :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨χ.ker, χ.ker.isClosed_of_isOpen hχ⟩
  have hact : ∀ (a b : M ≃ₐ[L] M), χ a = χ b ↔ ∀ x : E, a x = b x := by
    intro a b
    have h1 : χ a = χ b ↔ b⁻¹ * a ∈ χ.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one, eq_comm]
    rw [h1, ← hE, IntermediateField.mem_fixingSubgroup_iff]
    constructor
    · intro h x
      have h2 : b.symm (a x) = x := h x x.2
      rw [AlgEquiv.symm_apply_eq] at h2
      exact h2
    · intro h x hx
      show b.symm (a x) = x
      rw [AlgEquiv.symm_apply_eq]
      exact h ⟨x, hx⟩
  let m : χ.range → E →* M := fun c => ((s c : M →+* M).comp (algebraMap E M)).toMonoidHom
  have hm : Function.Injective m := by
    intro c d h
    apply Subtype.ext
    rw [← hs c, ← hs d, hact]
    exact fun x => DFunLike.congr_fun h x
  have hli := (linearIndependent_monoidHom E M).comp m hm
  have hex : ∃ x : E, ∑ c : χ.range, (algebraMap L M (e c))⁻¹ * s c x ≠ 0 := by
    by_contra hn
    push Not at hn
    have h1 := Fintype.linearIndependent_iff.mp hli (fun c => (algebraMap L M (e c))⁻¹) (by
      funext x
      rw [Finset.sum_apply]
      exact hn x) 1
    exact inv_ne_zero ((map_ne_zero _).mpr (he0 _)) h1
  obtain ⟨x, hx⟩ := hex
  refine ⟨_, hx, fun γ => ?_⟩
  rw [map_sum, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft (⟨χ γ, γ, rfl⟩ : χ.range)) _ _ fun c => ?_
  have h1 : γ (s c x) = s (⟨χ γ, γ, rfl⟩ * c) x :=
    (hact (γ * s c) _).1 (by rw [map_mul, hs, hs]; rfl) x
  have h2 : algebraMap L M (e (χ γ)) ≠ 0 := (map_ne_zero _).mpr (he0 _)
  rw [map_mul, map_inv₀, γ.commutes, h1, Equiv.coe_mulLeft, Subgroup.coe_mul, he, map_mul, mul_inv,
    mul_assoc, mul_inv_cancel_left₀ h2]

variable (p : ℕ) [Fact p.Prime]

theorem exists_eigenvector_of_character_order_p (χ : RatFuncAbsGaloisGroup p →* Multiplicative (ZMod p)) (hχ : IsOpen (χ.ker : Set (RatFuncAbsGaloisGroup p))) (ζ : Qb p)
    (hζ : IsPrimitiveRoot ζ p) :
    ∃ r : RatFuncAlgClosure p, r ≠ 0 ∧ ∀ γ : RatFuncAbsGaloisGroup p, γ r = cst p ζ ^ (Multiplicative.toAdd (χ γ)).val * r := by
  have hp : p.Prime := Fact.out
  obtain ⟨r, hr, h⟩ := exists_galois_eigenvector χ hχ (fun c => RatFunc.C ζ ^ (Multiplicative.toAdd c).val)
    (fun c => pow_ne_zero _ ((map_ne_zero _).mpr (hζ.ne_zero hp.ne_zero))) (fun c d => by
      have h1 : (RatFunc.C ζ : RatFunc (Qb p)) ^ p = 1 := by rw [← map_pow, hζ.pow_eq_one, map_one]
      rw [toAdd_mul, ZMod.val_add, ← pow_add, ← pow_eq_pow_mod _ h1])
  exact ⟨r, hr, fun γ => by rw [h γ, map_pow]; rfl⟩

end
end AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
