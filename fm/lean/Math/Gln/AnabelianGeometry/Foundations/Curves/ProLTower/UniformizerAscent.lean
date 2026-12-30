import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ProLTower.PlaceBelow

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.B

namespace UniformizerAscent

open GenusNonIsotrivialAscent PlaceBelowLevel

variable {k F A : Type} [Field k] [Field F] [Algebra k F] [Field A] [Algebra F A] {l : ℕ}

local instance instAlgT' : Algebra k (TT k A F l) := towerConstAlgebra l

local instance instTowT' : IsScalarTower k F (TT k A F l) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

theorem param_at (hU : PadicSections.G.TowerUnramifiedOutside) (hb : PadicSections.G.twBase k F A l)
    (E : IntermediateField F (TT k A F l)) [FiniteDimensional F E]
    (W : HPlace k (E.restrictScalars k)) (V₀ : HPlace k F)
    (hV : W.1.comap (aE (k := k) E).toRingHom = V₀.1) (t₀ : F) (ht₀ : IsUnif V₀ t₀) :
    IsUnif W (aE (k := k) E t₀) := by
  let f := (PadicSections.G.twT k F A l ∅).val
  let E' : IntermediateField F A := E.map f
  have hE'le : E' ≤ PadicSections.G.twT k F A l ∅ := by
    rintro _ ⟨x, -, rfl⟩
    exact x.2
  let e1 : E ≃ₐ[F] E' := IntermediateField.equivMap E f
  have hfdE : FiniteDimensional F E' := LinearEquiv.finiteDimensional e1.toLinearEquiv
  let e0 : (E.restrictScalars k) ≃+* E :=
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun x => ⟨x.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  let eF : (E.restrictScalars k) ≃+* E' := e0.trans e1.toRingEquiv
  letI : Algebra k E' := ((algebraMap F E').comp (algebraMap k F)).toAlgebra
  have hcomp : ∀ c : k, eF (algebraMap k (E.restrictScalars k) c) =
      algebraMap k E' (RingEquiv.refl k c) := fun c => Subtype.ext rfl
  have hj : ∀ y : F, eF (aE (k := k) E y) = algebraMap F E' y := fun y => Subtype.ext rfl
  let W' := UnivB.pmap (RingEquiv.refl k) eF hcomp W
  have hpar := ((hU k F A l ∅ hb).1 E' hE'le hfdE).2
  have hc : W'.1.comap (algebraMap F E') = V₀.1 := by
    ext y
    show eF.symm (algebraMap F E' y) ∈ W.1 ↔ y ∈ V₀.1
    rw [← hj y, RingEquiv.symm_apply_apply, ← hV]
    rfl
  have h1 : IsUnif W' (algebraMap F E' t₀) :=
    hpar W'.1 W'.2.2 (fun c => W'.2.1 c) (by rintro ⟨V, hV, -⟩; simp at hV) V₀ hc t₀ ht₀
  have h2 := (UnivB.isUnif_iff (RingEquiv.refl k) eF hcomp W _).1 h1
  rw [← hj t₀, RingEquiv.symm_apply_apply] at h2
  exact h2

theorem unif_up {K X Y : Type} [Field K] [Field X] [Field Y] [Algebra K X] [Algebra K Y]
    (ι : X →+* Y) (V : HPlace K X) (W : HPlace K Y) (hWV : W.1.comap ι = V.1) (t s : X)
    (ht : IsUnif V t) (hs : IsUnif V s) (hWs : IsUnif W (ι s)) : IsUnif W (ι t) := by
  have hle1 : V.1.valuation t ≤ V.1.valuation s := hs.2 t ht.1
  have hle2 : V.1.valuation s ≤ V.1.valuation t := ht.2 s hs.1
  have up : ∀ a b : X, V.1.valuation a ≤ V.1.valuation b →
      W.1.valuation (ι a) ≤ W.1.valuation (ι b) := by
    intro a b hab
    rw [ValuationSubring.valuation_le_iff] at hab ⊢
    obtain ⟨c, hc⟩ := hab
    have hcW : ι c ∈ W.1 := by
      have : (c : X) ∈ W.1.comap ι := by rw [hWV]; exact c.2
      exact this
    exact ⟨⟨ι c, hcW⟩, by rw [← hc, map_mul]⟩
  have heq : W.1.valuation (ι t) = W.1.valuation (ι s) := le_antisymm (up _ _ hle1) (up _ _ hle2)
  refine ⟨heq ▸ hWs.1, fun a ha => heq ▸ hWs.2 a ha⟩

end UniformizerAscent

end PadicSections.G.Mv
