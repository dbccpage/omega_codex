import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Defs

namespace AbsoluteGrothendieck.W71.Ex
open AbsoluteGrothendieck.FreeProPHodgeTateWeights
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem isPGroup_multiplicative_zmod₄ : IsPGroup p (Multiplicative (ZMod p)) :=
  IsPGroup.of_card (n := 1) (by show Nat.card (ZMod p) = p ^ 1; simp)

theorem ofAdd_one_zmod_ne_one : (Multiplicative.ofAdd (1 : ZMod p)) ≠ 1 := by
  rw [Ne, ofAdd_eq_one]; exact one_ne_zero

theorem two_le_rank_of_independent_homs {F : Type} [Group F] [TopologicalSpace F] (V : Subgroup F) (R : ℕ) (b : Fin R → V)
    (hb : IsFreeProPBasis p V R b) (t1 t2 : V →* Multiplicative (ZMod p)) (z1 z2 : V)
    (h1 : IsLocallyConstant t1) (h2 : IsLocallyConstant t2) (e1 : t1 z1 = Multiplicative.ofAdd 1)
    (e2 : t1 z2 = 1) (e3 : t2 z2 = Multiplicative.ofAdd 1) : 2 ≤ R := by
  by_contra hR
  have U : ∀ f1 f2 : V →* Multiplicative (ZMod p), IsLocallyConstant f1 → IsLocallyConstant f2 →
      (∀ i, f1 (b i) = f2 (b i)) → f1 = f2 := by
    intro f1 f2 hf1 hf2 he
    obtain ⟨f, -, hu⟩ := hb (Multiplicative (ZMod p)) (isPGroup_multiplicative_zmod₄ p) (fun i => f1 (b i))
    exact (hu f1 ⟨hf1, fun i => rfl⟩).trans (hu f2 ⟨hf2, fun i => (he i).symm⟩).symm
  have hc : IsLocallyConstant (1 : V →* Multiplicative (ZMod p)) := IsLocallyConstant.const 1
  have hz : ∀ i, t1 (b i) = 1 → t1 = 1 := by
    intro i hi
    refine U t1 1 h1 hc fun j => ?_
    have : j = i := by have := j.2; have := i.2; ext; omega
    rw [this, hi]; rfl
  rcases (by omega : R = 0 ∨ R = 1) with rfl | rfl
  · have := U t1 1 h1 hc fun j => j.elim0
    rw [this] at e1
    exact ofAdd_one_zmod_ne_one p e1.symm
  · set u := Multiplicative.toAdd (t1 (b 0)) with hu
    set v := Multiplicative.toAdd (t2 (b 0)) with hv
    by_cases hu0 : u = 0
    · have h0 := hz 0 (by rw [← ofAdd_toAdd (t1 (b 0)), ← hu, hu0]; rfl)
      rw [h0] at e1
      exact ofAdd_one_zmod_ne_one p e1.symm
    let μ : Multiplicative (ZMod p) →* Multiplicative (ZMod p) :=
      AddMonoidHom.toMultiplicative (AddMonoidHom.mulRight (u⁻¹ * v))
    have hμ : IsLocallyConstant (μ.comp t1) := h1.comp μ
    have heq := U t2 (μ.comp t1) h2 hμ fun i => by
      have : i = 0 := Subsingleton.elim _ _
      subst this
      show t2 (b 0) = Multiplicative.ofAdd (Multiplicative.toAdd (t1 (b 0)) * (u⁻¹ * v))
      rw [← hu, ← mul_assoc, mul_inv_cancel₀ hu0, one_mul, hv, ofAdd_toAdd]
    have := congrArg (fun f => f z2) heq
    simp only [MonoidHom.comp_apply, e2, map_one, e3] at this
    exact ofAdd_one_zmod_ne_one p this

end
end AbsoluteGrothendieck.W71.Ex
