import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.HyperellipticInvolution.GenusAscent
import Gln.AnabelianGeometry.Foundations.Curves.ProLTower.FiniteExtensionFunctionField
import Gln.AnabelianGeometry.Foundations.Curves.ProLTower.GaloisStepDown

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.B

namespace GenusNonIsotrivialAscent

open LevelFunctionFieldAlgebraic TowerStepDown

variable {k F T : Type} [Field k] [Field F] [Field T] [Algebra k F] [Algebra F T] [Algebra k T]
  [IsScalarTower k F T]

def aE (E : IntermediateField F T) : F →ₐ[k] E.restrictScalars k where
  toFun x := ⟨algebraMap F T x, E.algebraMap_mem x⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' x y := Subtype.ext (map_mul _ x y)
  map_zero' := Subtype.ext (map_zero _)
  map_add' x y := Subtype.ext (map_add _ x y)
  commutes' c := Subtype.ext (IsScalarTower.algebraMap_apply k F T c).symm

theorem gen_up [Algebra.IsAlgebraic F T] (hHw : FunctionFieldRiemannHurwitz) (hGE : NonHyperellipticDiagonalPair.GenEx) (hk : IsAlgClosed k)
    (hF : IsFunField k F) (g : ℕ) (hg : IsGenus k F g) (hg2 : 2 ≤ g)
    (E : IntermediateField F T) [FiniteDimensional F E] :
    ∃ g' : ℕ, 2 ≤ g' ∧ IsGenus k (E.restrictScalars k) g' := by
  obtain ⟨g', hg'⟩ := hGE k (E.restrictScalars k) hk (isFunField_of_finiteDimensional₂ hk hF E)
  have h2 := GenusAscent.hGenUp hHw hGE k F (E.restrictScalars k) hk hF (isFunField_of_finiteDimensional₂ hk hF E) (aE E)
    g g' hg hg' (by exact_mod_cast hg2)
  exact ⟨g', by exact_mod_cast h2, hg'⟩

theorem isNonIsotrivial_of_finite_extension [IsGalois F T] (p l : ℕ) [Fact l.Prime] [CharP k p] (hp : p.Prime)
    (hl : ∀ N : Subgroup (T ≃ₐ[F] T), N.Normal → IsOpen (N : Set (T ≃ₐ[F] T)) →
      ∃ a : ℕ, N.index = l ^ a)
    (hMoU : MoU) (hHw : FunctionFieldRiemannHurwitz) (hGE : NonHyperellipticDiagonalPair.GenEx) (hk : IsAlgClosed k) (hF : IsFunField k F)
    (g : ℕ) (hg : IsGenus k F g) (hg2 : 2 ≤ g) (hMo : IsNonIsotrivial k F) :
    ∀ n, ∀ E : IntermediateField F T, FiniteDimensional F E → Module.finrank F E = n →
      IsNonIsotrivial k (E.restrictScalars k) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro E hfd hn
    by_cases hE : E = ⊥
    · subst hE
      let a := aE (k := k) (⊥ : IntermediateField F T)
      have hbij : Function.Bijective a := by
        refine ⟨a.injective, ?_⟩
        rintro ⟨y, hy⟩
        obtain ⟨x, rfl⟩ := IntermediateField.mem_bot.1 hy
        exact ⟨x, rfl⟩
      let ge : F ≃+* (⊥ : IntermediateField F T).restrictScalars k :=
        RingEquiv.ofBijective a.toRingHom hbij
      letI : Algebra F ((⊥ : IntermediateField F T).restrictScalars k) := a.toRingHom.toAlgebra
      haveI : IsScalarTower k F ((⊥ : IntermediateField F T).restrictScalars k) :=
        IsScalarTower.of_algebraMap_eq (fun c => (a.commutes c).symm)
      haveI : IsGalois F ((⊥ : IntermediateField F T).restrictScalars k) :=
        IsGalois.of_equiv_equiv (F := F) (E := F) (f := RingEquiv.refl F) (g := ge)
          (RingHom.ext fun _ => rfl)
      exact hMoU p k F _ hp hk hF (isFunField_of_finiteDimensional₂ hk hF ⊥) g hg hg2 hMo
    · obtain ⟨E₁, h, hne, hgal⟩ := step_down l hl E hE
      have hfd1 : FiniteDimensional F E₁ :=
        Module.Finite.of_injective (IntermediateField.inclusion h).toLinearMap
          (IntermediateField.inclusion h).injective
      have hlt : Module.finrank F E₁ < n := by
        rw [← hn]
        refine lt_of_le_of_ne (LinearMap.finrank_le_finrank_of_injective
          (f := (IntermediateField.inclusion h).toLinearMap) (IntermediateField.inclusion h).injective) ?_
        intro heq
        exact hne (IntermediateField.eq_of_le_of_finrank_eq h heq)
      have hMo1 := ih _ hlt E₁ hfd1 rfl
      obtain ⟨g₁, hg₁2, hg₁⟩ := gen_up hHw hGE hk hF g hg hg2 E₁
      let ι : E₁.restrictScalars k →+* E.restrictScalars k :=
        (IntermediateField.inclusion (show E₁.restrictScalars k ≤ E.restrictScalars k from
          fun x hx => h hx)).toRingHom
      letI : Algebra (E₁.restrictScalars k) (E.restrictScalars k) := ι.toAlgebra
      haveI : IsScalarTower k (E₁.restrictScalars k) (E.restrictScalars k) :=
        IsScalarTower.of_algebraMap_eq (fun _ => rfl)
      let f1 : E₁ ≃+* E₁.restrictScalars k :=
        { toFun := fun x => ⟨x.1, x.2⟩
          invFun := fun x => ⟨x.1, x.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_mul' := fun _ _ => rfl
          map_add' := fun _ _ => rfl }
      let g1 : IntermediateField.extendScalars h ≃+* E.restrictScalars k :=
        { toFun := fun x => ⟨x.1, x.2⟩
          invFun := fun x => ⟨x.1, x.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_mul' := fun _ _ => rfl
          map_add' := fun _ _ => rfl }
      haveI : IsGalois (E₁.restrictScalars k) (E.restrictScalars k) :=
        IsGalois.of_equiv_equiv (F := E₁) (E := IntermediateField.extendScalars h) (f := f1) (g := g1)
          (RingHom.ext fun _ => rfl)
      exact hMoU p k _ _ hp hk (isFunField_of_finiteDimensional₂ hk hF E₁) (isFunField_of_finiteDimensional₂ hk hF E) g₁ hg₁ hg₁2 hMo1

end GenusNonIsotrivialAscent

end PadicSections.G.Mv
