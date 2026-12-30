import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.Algebra.Group.Basic
set_option autoImplicit false
set_option linter.style.haveILetI false
namespace ArtinGaloisProofs.GrunwaldWangTheorem

theorem ext_lin (p : ℕ) [Fact p.Prime] {Q T : Type*} [AddCommGroup Q] [AddCommGroup T] [Module (ZMod p) Q]
    [Module (ZMod p) T] (R : AddSubgroup Q) (f : R →+ T) : ∃ g : Q →+ T, ∀ x : R, g x = f x := by
  let S : Submodule (ZMod p) Q := AddSubgroup.toZModSubmodule p R
  let f' : S →+ T := { toFun := fun x => f ⟨x.1, x.2⟩, map_zero' := f.map_zero, map_add' := fun x y => f.map_add _ _ }
  obtain ⟨g, hg⟩ := LinearMap.exists_extend (K := ZMod p) (p := S) (f'.toZModLinearMap p)
  exact ⟨g.toAddMonoidHom, fun x => LinearMap.congr_fun hg ⟨x.1, x.2⟩⟩

theorem ext_char {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] (p : ℕ) [Fact p.Prime]
    (B P U : Subgroup G) (hU : IsOpen (U : Set G)) (ξ : B →* Circle)
    (hker : ∀ y : B, (y : G) ∈ P ⊔ (powMonoidHom p : G →* G).range ⊔ U → ξ y = 1) :
    ∃ χ : G →* Circle, Continuous χ ∧ (∀ y ∈ P, χ y = 1) ∧ (∀ y ∈ U, χ y = 1) ∧ (∀ y, χ y ^ p = 1) ∧
      ∀ y : B, χ y.1 = ξ y := by
  set H : Subgroup G := P ⊔ (powMonoidHom p : G →* G).range ⊔ U with hH
  let T : Subgroup Circle := (powMonoidHom p : Circle →* Circle).ker
  have hQ : ∀ q : G ⧸ H, q ^ p = 1 := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H g =>
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
      exact Subgroup.mem_sup_left (Subgroup.mem_sup_right ⟨g, rfl⟩)
  have hT : ∀ t : T, t ^ p = 1 := fun t => Subtype.ext t.2
  letI iQ : Module (ZMod p) (Additive (G ⧸ H)) := AddCommGroup.zmodModule fun x => hQ (Additive.toMul x)
  letI iT : Module (ZMod p) (Additive T) := AddCommGroup.zmodModule fun x => hT (Additive.toMul x)
  let φ : B →* G ⧸ H := (QuotientGroup.mk' H).comp B.subtype
  have hξT : ∀ y : B, ξ y ∈ T := fun y => by
    show ξ y ^ p = 1
    rw [← map_pow]
    exact hker _ (Subgroup.mem_sup_left (Subgroup.mem_sup_right ⟨y, rfl⟩))
  let ξ' : B →* T := ξ.codRestrict T hξT
  have hle : φ.ker ≤ ξ'.ker := fun y hy => by
    apply Subtype.ext
    show ξ y = 1
    exact hker y ((QuotientGroup.eq_one_iff _).1 hy)
  let ξ₁ : φ.range →* T := (QuotientGroup.lift φ.ker ξ' hle).comp (QuotientGroup.quotientKerEquivRange φ).symm.toMonoidHom
  have hξ₁ : ∀ y : B, ξ₁ ⟨φ y, y, rfl⟩ = ξ' y := fun y => by
    have e : (QuotientGroup.quotientKerEquivRange φ).symm ⟨φ y, y, rfl⟩ = (y : B ⧸ φ.ker) := by
      rw [MulEquiv.symm_apply_eq]; rfl
    show QuotientGroup.lift φ.ker ξ' hle ((QuotientGroup.quotientKerEquivRange φ).symm ⟨φ y, y, rfl⟩) = _
    rw [e]; rfl
  let f₀ : Subgroup.toAddSubgroup φ.range →+ Additive T :=
    { toFun := fun x => Additive.ofMul (ξ₁ ⟨Additive.toMul x.1, x.2⟩)
      map_zero' := by
        show Additive.ofMul (ξ₁ 1) = 0
        rw [map_one]; rfl
      map_add' := fun x y => by
        show Additive.ofMul (ξ₁ (⟨Additive.toMul x.1, x.2⟩ * ⟨Additive.toMul y.1, y.2⟩)) = _
        rw [map_mul]; rfl }
  obtain ⟨g, hg⟩ := ext_lin p _ f₀
  let χQ : G ⧸ H →* T :=
    { toFun := fun q => Additive.toMul (g (Additive.ofMul q))
      map_one' := by
        show Additive.toMul (g 0) = 1
        rw [map_zero]; rfl
      map_mul' := fun a b => by
        show Additive.toMul (g (Additive.ofMul a + Additive.ofMul b)) = _
        rw [map_add]; rfl }
  let χ : G →* Circle := T.subtype.comp (χQ.comp (QuotientGroup.mk' H))
  have hχH : ∀ y ∈ H, χ y = 1 := fun y hy => by
    show ((χQ (QuotientGroup.mk' H y) : T) : Circle) = 1
    have e : QuotientGroup.mk' H y = 1 := (QuotientGroup.eq_one_iff _).2 hy
    rw [e, map_one]; rfl
  refine ⟨χ, ?_, fun y hy => hχH y (Subgroup.mem_sup_left (Subgroup.mem_sup_left hy)),
    fun y hy => hχH y (Subgroup.mem_sup_right hy), fun y => (χQ _).2, fun y => ?_⟩
  · refine continuous_of_continuousAt_one χ ?_
    refine ContinuousAt.congr (continuousAt_const (y := (1 : Circle))) ?_
    filter_upwards [hU.mem_nhds U.one_mem] with y hy
    exact (hχH y (Subgroup.mem_sup_right hy)).symm
  · have e1 := hg ⟨Additive.ofMul (φ y), y, rfl⟩
    show ((Additive.toMul (g (Additive.ofMul (φ y))) : T) : Circle) = ξ y
    have e2 : g (Additive.ofMul (φ y)) = Additive.ofMul (ξ₁ ⟨φ y, y, rfl⟩) := e1
    rw [e2, hξ₁]; rfl

end ArtinGaloisProofs.GrunwaldWangTheorem
