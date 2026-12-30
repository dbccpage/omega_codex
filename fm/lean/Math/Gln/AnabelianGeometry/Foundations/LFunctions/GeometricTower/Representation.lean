import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.GeometricTower.Defs

noncomputable section

namespace PadicSections
namespace G
namespace IntegralMatrixRepresentationTower

open GeometricTowerFields

private theorem mapMatrix_inj {O E : Type} [CommRing O] [Field E] {ι : O →+* E}
    (hι : Function.Injective ι) {n : ℕ} :
    Function.Injective (ι.mapMatrix : Matrix (Fin n) (Fin n) O →+* Matrix (Fin n) (Fin n) E) := by
  intro M N h
  ext i j
  apply hι
  have := congrFun (congrFun h i) j
  simpa using this

private theorem liftM_ex {O E : Type} [CommRing O] [Field E] (ι : O →+* E) {n : ℕ}
    (M : Matrix (Fin n) (Fin n) E) (hM : ∀ i j, M i j ∈ Set.range ι) :
    ∃ A : Matrix (Fin n) (Fin n) O, ι.mapMatrix A = M := by
  choose A hA using hM
  exact ⟨A, by ext i j; exact hA i j⟩

private theorem cmp_of {O E : Type} [CommRing O] [Field E] (ι : O →+* E) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) O) (M : Matrix (Fin n) (Fin n) E) (h : ι.mapMatrix A = M) :
    Cmp ι M (fun v => A.mulVec v) := by
  intro v
  funext i
  rw [← h, RingHom.mapMatrix_apply]
  exact RingHom.map_mulVec ι A v i

theorem exists_representation_compatible_of_rel {G H O E : Type} [Group G] [Group H] [CommRing O] [Field E]
    (ι : O →+* E) (hι : Function.Injective ι) {n : ℕ}
    (R : H →* Matrix.GeneralLinearGroup (Fin n) E)
    (hR : ∀ h i j, (R h : Matrix (Fin n) (Fin n) E) i j ∈ Set.range ι)
    (rel : G → H → Prop) (hlift : ∀ g, ∃ σ, rel g σ)
    (hwd : ∀ g σ σ', rel g σ → rel g σ' → R σ = R σ') (h1 : rel 1 1)
    (hmul : ∀ g g' σ σ', rel g σ → rel g' σ' → rel (g * g') (σ * σ')) :
    ∃ ρ : Representation O G (Fin n → O),
      ∀ g σ, rel g σ → Cmp ι (R σ : Matrix (Fin n) (Fin n) E) (ρ g) := by
  choose s hs using hlift
  choose A hA using fun h : H => liftM_ex ι (R h : Matrix (Fin n) (Fin n) E) (hR h)
  let B : G →* Matrix (Fin n) (Fin n) O :=
    { toFun := fun g => A (s g)
      map_one' := by
        apply mapMatrix_inj hι
        rw [hA, map_one, hwd 1 (s 1) 1 (hs 1) h1, map_one]
        rfl
      map_mul' := by
        intro g g'
        apply mapMatrix_inj hι
        rw [map_mul, hA, hA, hA,
          hwd (g * g') (s (g * g')) (s g * s g') (hs _) (hmul _ _ _ _ (hs g) (hs g')),
          map_mul, Units.val_mul] }
  refine ⟨(MonoidHomClass.toMonoidHom (Matrix.toLinAlgEquiv' :
      Matrix (Fin n) (Fin n) O ≃ₐ[O] Module.End O (Fin n → O))).comp B, ?_⟩
  intro g σ hgσ
  have hc := cmp_of ι (A (s g)) (R σ : Matrix (Fin n) (Fin n) E)
    (by rw [hA, hwd g (s g) σ (hs g) hgσ])
  intro v
  have := hc v
  simpa [B, Matrix.toLinAlgEquiv'_apply, Matrix.toLin'_apply] using this

theorem exists_linearEquiv_compatible {H O E : Type} [Group H] [CommRing O] [Field E]
    (ι : O →+* E) (hι : Function.Injective ι) {n : ℕ}
    (R : H →* Matrix.GeneralLinearGroup (Fin n) E)
    (hR : ∀ h i j, (R h : Matrix (Fin n) (Fin n) E) i j ∈ Set.range ι) (h : H) :
    ∃ Φ : (Fin n → O) ≃ₗ[O] (Fin n → O), Cmp ι (R h : Matrix (Fin n) (Fin n) E) Φ := by
  obtain ⟨A, hA⟩ := liftM_ex ι (R h : Matrix (Fin n) (Fin n) E) (hR h)
  obtain ⟨C, hC⟩ := liftM_ex ι (R h⁻¹ : Matrix (Fin n) (Fin n) E) (hR h⁻¹)
  have hAC : A * C = 1 := by
    apply mapMatrix_inj hι
    rw [map_mul, hA, hC, map_one, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one]
    rfl
  have hCA : C * A = 1 := by
    apply mapMatrix_inj hι
    rw [map_mul, hA, hC, map_one, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one]
    rfl
  refine ⟨LinearEquiv.ofLinear (Matrix.mulVecLin A) (Matrix.mulVecLin C) ?_ ?_, ?_⟩
  · rw [← Matrix.mulVecLin_mul, hAC, Matrix.mulVecLin_one]
  · rw [← Matrix.mulVecLin_mul, hCA, Matrix.mulVecLin_one]
  · have hc := cmp_of ι A (R h : Matrix (Fin n) (Fin n) E) hA
    intro v
    simpa using hc v

end IntegralMatrixRepresentationTower
end G
end PadicSections

namespace PadicSections
namespace G
namespace IntegralMatrixRepresentationTower

open GeometricTowerFields

theorem integralTowerRepresentation_holds : GeometricTowerFields.IntegralTowerRepresentation := by
  intro l p _ hp hlp E _ _ _ _ _ ka K _ _ _ _ _ hFF n R hcont hInt hL2 S hS htop h3 hram
    O _ _ _ _ _ ι hι hrange ph0 ph hph hfrob hlift hker
  have hR : ∀ h i j, (R h : Matrix (Fin n) (Fin n) E) i j ∈ Set.range ι :=
    fun h i j => hrange _ (hInt h i j)
  have hwd : ∀ (g : towerGaloisGroup₂ (kk p K) (LL p K) (HE.Cl K) l (SL p K S)) (σ σ' : HE.GK K),
      IsRestrictionToTower σ g → IsRestrictionToTower σ' g → R σ = R σ' := by
    intro g σ σ' h h'
    have hτ : R (σ⁻¹ * σ') = 1 := by
      apply hker
      intro x
      rw [AlgEquiv.mul_apply, ← h' x, h x, AlgEquiv.aut_inv]
      exact σ.symm_apply_apply _
    calc R σ = R σ * R (σ⁻¹ * σ') := by rw [hτ, mul_one]
      _ = R σ' := by rw [← map_mul, mul_inv_cancel_left]
  have h1 : IsRestrictionToTower (1 : HE.GK K) (1 : towerGaloisGroup₂ (kk p K) (LL p K) (HE.Cl K) l (SL p K S)) :=
    fun x => rfl
  have hmul : ∀ (g g' : towerGaloisGroup₂ (kk p K) (LL p K) (HE.Cl K) l (SL p K S)) (σ σ' : HE.GK K),
      IsRestrictionToTower σ g → IsRestrictionToTower σ' g' → IsRestrictionToTower (σ * σ') (g * g') := by
    intro g g' σ σ' h h' x
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, h (g' x), h' x]
  obtain ⟨ρ, hρ⟩ := exists_representation_compatible_of_rel ι hι R hR (fun g σ => IsRestrictionToTower σ g) hlift hwd h1 hmul
  obtain ⟨Φ, hΦ⟩ := exists_linearEquiv_compatible ι hι R hR ph0
  exact ⟨ρ, Φ, fun g σ h => hρ g σ h, hΦ⟩

end IntegralMatrixRepresentationTower
end G
end PadicSections
