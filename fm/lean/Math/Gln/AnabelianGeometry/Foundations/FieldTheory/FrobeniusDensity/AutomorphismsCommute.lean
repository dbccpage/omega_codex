import Mathlib

namespace PadicSections.G.ConstantActionCommutes

open Polynomial

theorem ringAut_comm_of_pow_char_pow_eq {Ω : Type} [Field Ω] [IsAlgClosed Ω] (p : ℕ) [hp : Fact p.Prime]
    [CharP Ω p] (a b : Ω ≃+* Ω) (n : ℕ) (hn : 1 ≤ n) (x : Ω) (hx : x ^ (p ^ n) = x) :
    a (b x) = b (a x) := by
  let : Algebra (ZMod p) Ω := ZMod.algebra Ω p
  have hcomm : ∀ f : Ω ≃+* Ω, ∀ c : ZMod p, f (algebraMap (ZMod p) Ω c) = algebraMap (ZMod p) Ω c :=
    fun f c => RingHom.congr_fun
      (RingHom.ext_zmod (f.toRingHom.comp (algebraMap (ZMod p) Ω)) (algebraMap (ZMod p) Ω)) c
  let a' : Ω ≃ₐ[ZMod p] Ω := AlgEquiv.ofRingEquiv (f := a) (hcomm a)
  let b' : Ω ≃ₐ[ZMod p] Ω := AlgEquiv.ofRingEquiv (f := b) (hcomm b)
  have hq : 1 < p ^ n := Nat.one_lt_pow (by omega) hp.out.one_lt
  let P : (ZMod p)[X] := X ^ (p ^ n) - X
  have hP : P ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero (ZMod p) hq
  let E : IntermediateField (ZMod p) Ω := IntermediateField.adjoin (ZMod p) (P.rootSet Ω)
  have hsp : IsSplittingField (ZMod p) E P :=
    IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  have : Normal (ZMod p) E := Normal.of_isSplittingField P
  have : FiniteDimensional (ZMod p) E := IsSplittingField.finiteDimensional E P
  have : Finite E := Module.finite_of_finite (ZMod p)
  have hxE : x ∈ E := IntermediateField.subset_adjoin _ _ (by
    rw [mem_rootSet]
    exact ⟨hP, by simp [P, hx]⟩)
  let ra := a'.restrictNormal E
  let rb := b'.restrictNormal E
  have hab : ra * rb = rb * ra := by
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := E ≃ₐ[ZMod p] E)
    obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.1 (hg ra)
    obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.1 (hg rb)
    rw [← hi, ← hj]
    exact ((Commute.refl g).zpow_zpow i j).eq
  have hr : ∀ (f : Ω ≃ₐ[ZMod p] Ω) (y : E), ((f.restrictNormal E y : E) : Ω) = f y :=
    fun f y => AlgEquiv.restrictNormal_commutes f E y
  have h1 : a (b x) = ((ra (rb ⟨x, hxE⟩) : E) : Ω) := by
    rw [hr, hr]; rfl
  have h2 : b (a x) = ((rb (ra ⟨x, hxE⟩) : E) : Ω) := by
    rw [hr, hr]; rfl
  rw [h1, h2, ← AlgEquiv.mul_apply, hab, AlgEquiv.mul_apply]

end PadicSections.G.ConstantActionCommutes
