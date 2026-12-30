import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.TotalComplex
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.ThinOperatorCompressionProduct.ThinHeckeCommutation
open CategoryTheory ArtinAllFields.EF ArtinAllFields.EF.Sh

section
variable {R : Type} [CommRing R] {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞] {Φ Ψ : 𝒞 ⥤ ArtinAllFields.OperatorCalculus.Cx R} [Φ.Additive] [Ψ.Additive]

omit [Φ.Additive] in
theorem hom_totOf_eq {V : CochainComplex 𝒞 ℤ} {a x j c c' : ℤ} (f : ∀ c, (Φ.obj (V.X a)).X x ⟶ (Ψ.obj (V.X a)).X c) (e : c = c') :
    f c ≫ totOf Ψ V a c j = f c' ≫ totOf Ψ V a c' j := by
  subst e; rfl

theorem totMap_htpy {T T' : Φ ⟶ Ψ} (h : NaturallyHomotopic T T') (V : CochainComplex 𝒞 ℤ) : ArtinAllFields.OperatorCalculus.Htpy ((totMap T).app V) ((totMap T').app V) := by
  obtain ⟨H, nat⟩ := h
  refine Tot.htpy_iff.2 ⟨fun i j => totDesc Φ i (fun a b => a.negOnePow • ((H (V.X a)).hom b (j - a) ≫ totOf Ψ V a (j - a) j)), ?_⟩
  intro i j k hij hjk
  refine tot_ext fun a b hab => ?_
  have cm := (H (V.X a)).comm b
  rw [dNext_eq (H (V.X a)).hom (show (ComplexShape.up ℤ).Rel b (b + 1) from rfl),
    prevD_eq (H (V.X a)).hom (show (ComplexShape.up ℤ).Rel (i - a) b from by simp; omega)] at cm
  have nt := nat (V.X a) (V.X (a + 1)) (V.d a (a + 1)) b (i - a)
  simp only [Preadditive.comp_add, totOf_totMap]
  rw [← Category.assoc, totOf_d hab rfl rfl hjk, ← Category.assoc, totOf_desc hab]
  simp only [Units.smul_def, Preadditive.zsmul_comp, Preadditive.comp_zsmul, Preadditive.add_comp, Category.assoc,
    totOf_desc (show a + 1 + b = k by omega), totOf_desc (show a + (b + 1) = k by omega),
    totOf_d (show a + (i - a) = i by omega) (rfl : a + 1 = a + 1) (show i - a + 1 = b by omega) hij, Preadditive.comp_add]
  rw [hom_totOf_eq ((H (V.X a)).hom (b + 1)) (show j - a = b by omega),
    hom_totOf_eq ((H (V.X (a + 1))).hom b) (show j - (a + 1) = i - a by omega), ← Category.assoc ((Φ.map _).f b), nt, cm]
  have hu : ((a.negOnePow : ℤˣ) : ℤ) * (a.negOnePow : ℤ) = 1 := by rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  simp only [Preadditive.add_comp, Category.assoc, smul_smul, hu, one_smul, Int.negOnePow_succ, Units.val_neg, neg_smul, smul_add]
  abel
end
