import Gln.ArtinConjecture.GaloisFields.Statements.FreeQuotients.FiniteModel
set_option autoImplicit false
open CategoryTheory
noncomputable section
namespace ArtinGaloisProofs.RetractDataFinite

variable {A : Type} [CommRing A]

theorem finite_mor {X Y : ModuleCat A} [Finite X] [Finite Y] : Finite (X ⟶ Y) :=
  Finite.of_injective (fun φ : X ⟶ Y => ((φ.hom : X →ₗ[A] Y) : X → Y)) fun _ _ h =>
    ModuleCat.hom_ext (DFunLike.coe_injective h)

theorem finite_from {X Y : CochainComplex (ModuleCat A) ℕ} {m : ℕ} (hX : ∀ q, Finite (X.X q)) (hY : ∀ q, Finite (Y.X q))
    (hb : ∀ q, m < q → Subsingleton (X.X q)) : Finite (X ⟶ Y) := by
  have : ∀ q : Fin (m + 1), Finite (X.X q ⟶ Y.X q) := fun q => by
    have := hX q; have := hY q; exact finite_mor
  refine Finite.of_injective (fun f : X ⟶ Y => fun q : Fin (m + 1) => f.f q) fun f g h => ?_
  refine HomologicalComplex.hom_ext f g fun q => ?_
  rcases Nat.lt_or_ge m q with hq | hq
  · have := hb q hq
    ext x
    rw [Subsingleton.elim x 0, map_zero, map_zero]
  · exact congrFun h ⟨q, by omega⟩

theorem finite_to {X Y : CochainComplex (ModuleCat A) ℕ} {m : ℕ} (hX : ∀ q, Finite (X.X q)) (hY : ∀ q, Finite (Y.X q))
    (hb : ∀ q, m < q → Subsingleton (Y.X q)) : Finite (X ⟶ Y) := by
  have : ∀ q : Fin (m + 1), Finite (X.X q ⟶ Y.X q) := fun q => by
    have := hX q; have := hY q; exact finite_mor
  refine Finite.of_injective (fun f : X ⟶ Y => fun q : Fin (m + 1) => f.f q) fun f g h => ?_
  refine HomologicalComplex.hom_ext f g fun q => ?_
  rcases Nat.lt_or_ge m q with hq | hq
  · have := hb q hq
    ext x
    exact Subsingleton.elim _ _
  · exact congrFun h ⟨q, by omega⟩

theorem finite_htpy {X Y : CochainComplex (ModuleCat A) ℕ} {m : ℕ} (hX : ∀ q, Finite (X.X q)) (hY : ∀ q, Finite (Y.X q))
    (hb : ∀ q, m < q → Subsingleton (X.X q)) (f g : X ⟶ Y) : Finite (Homotopy f g) := by
  have : ∀ q q' : Fin (m + 1), Finite (X.X q ⟶ Y.X q') := fun q q' => by
    have := hX q; have := hY q'; exact finite_mor
  refine Finite.of_injective (fun H : Homotopy f g => fun q q' : Fin (m + 1) => H.hom q q') fun H H' h => ?_
  apply Homotopy.ext
  funext q q'
  by_cases hr : (ComplexShape.up ℕ).Rel q' q
  · rcases Nat.lt_or_ge m q with hq | hq
    · have := hb q hq
      ext x
      rw [Subsingleton.elim x 0, map_zero, map_zero]
    · have hr' : q' + 1 = q := hr
      exact congrFun (congrFun h ⟨q, by omega⟩) ⟨q', by omega⟩
  · rw [H.zero q q' hr, H'.zero q q' hr]

open ArtinGalois.Fam in
theorem main : RetFFin := by
  intro B D c W0 C n j cc F 𝔞 h hfin
  have := hfin
  obtain ⟨m, hm⟩ := C.bnd
  have hX : ∀ q, Finite ((C.base n (Ideal.Quotient.mk 𝔞)).X q) := fun q => by
    show Finite (Fin (C.rk n q) → LevelWeightDiamondAlgebra D c n ⧸ 𝔞)
    infer_instance
  have hY : ∀ q, Finite ((F.cx 𝔞 h).X q) := fun q => by
    show Finite (Fin (F.rk q) → LevelWeightDiamondAlgebra D c n ⧸ 𝔞)
    infer_instance
  have hb : ∀ q, m < q → Subsingleton ((C.base n (Ideal.Quotient.mk 𝔞)).X q) := fun q hq => by
    have : IsEmpty (Fin (C.rk n q)) := by rw [hm n q hq]; infer_instance
    show Subsingleton (Fin (C.rk n q) → LevelWeightDiamondAlgebra D c n ⧸ 𝔞)
    infer_instance
  refine ⟨?_, fun f g => finite_htpy hX hY hb f g⟩
  have := finite_from hX hY hb
  have := finite_to hY hX hb
  have : ∀ i : C.base n (Ideal.Quotient.mk 𝔞) ⟶ F.cx 𝔞 h, ∀ r : F.cx 𝔞 h ⟶ C.base n (Ideal.Quotient.mk 𝔞),
      Finite (Homotopy (i ≫ r) (𝟙 _)) := fun i r => finite_htpy hX hX hb _ _
  refine Finite.of_injective (fun e : FiniteModelRetractData F C 𝔞 h =>
    (⟨e.i, e.r, e.h⟩ : Σ i : C.base n (Ideal.Quotient.mk 𝔞) ⟶ F.cx 𝔞 h, Σ r : F.cx 𝔞 h ⟶ C.base n (Ideal.Quotient.mk 𝔞),
      Homotopy (i ≫ r) (𝟙 _))) ?_
  rintro ⟨i, r, H⟩ ⟨i', r', H'⟩ he
  cases he
  rfl

end ArtinGaloisProofs.RetractDataFinite

theorem ArtinGalois.Fam.retFFin_holds : ArtinGalois.Fam.RetFFin := ArtinGaloisProofs.RetractDataFinite.main
