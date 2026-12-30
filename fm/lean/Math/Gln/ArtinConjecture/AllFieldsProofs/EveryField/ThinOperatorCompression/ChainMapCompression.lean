import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Complexes.EigenvectorBaseChange
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.ThinOperatorCompressionProduct.ThinHeckeCommutation
open CategoryTheory ArtinAllFields.EF.RankInduction₂

variable {R : Type} [CommRing R] {Y : ArtinAllFields.OperatorCalculus.Cx R} {j : ℤ}

theorem cyc_map (c : Vec Y j) (f : Y ⟶ Y) : (Y.d j (j + 1)).hom ((f.f j).hom c.v) = 0 := InductionComplexes.cyc c f

theorem val_comp (c : Vec Y j) (f g : Y ⟶ Y) : c.val (f ≫ g) = c.ℓ ((g.f j).hom ((f.f j).hom c.v)) := by
  simp [Vec.val]

theorem ell_d (c : Vec Y j) (y : Y.X (j - 1)) : c.ℓ ((Y.d (j - 1) j).hom y) = 0 :=
  LinearMap.congr_fun c.cocyc y

theorem ell_map_d (c : Vec Y j) (Z : Y ⟶ Y) (y : Y.X (j - 1)) : c.ℓ ((Z.f j).hom ((Y.d (j - 1) j).hom y)) = 0 := by
  have e := congrArg (fun f => (ModuleCat.Hom.hom f) y) (Z.comm (j - 1) j)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at e
  rw [← e]; exact ell_d c _

theorem val_htpy (c : Vec Y j) (X H Z : Y ⟶ Y) (h : Homotopy H 0) : c.val (X ≫ H ≫ Z) = 0 := by
  have k := h.comm j
  rw [dNext_eq h.hom (show (ComplexShape.up ℤ).Rel j (j + 1) from rfl),
    prevD_eq h.hom (show (ComplexShape.up ℤ).Rel (j - 1) j from by simp)] at k
  simp only [HomologicalComplex.zero_f, add_zero] at k
  simp only [Vec.val, HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply, k, ModuleCat.hom_add,
    LinearMap.add_apply, cyc_map, map_zero, zero_add]
  exact ell_map_d c Z _

def compress (c : Vec Y j) (G : Y ⟶ Y) (u : Rˣ) (hu : (u : R) = c.val (G ≫ G)) : Vec Y j where
  v := (G.f j).hom c.v
  ℓ := (↑u⁻¹ : R) • (c.ℓ ∘ₗ (G.f j).hom)
  cyc := cyc_map c G
  cocyc := by
    have := InductionComplexes.cocyc c G
    ext y
    simpa using congrArg ((↑u⁻¹ : R) • ·) (LinearMap.congr_fun this y)
  one := by
    have : c.ℓ ((G.f j).hom ((G.f j).hom c.v)) = u := by rw [hu, val_comp]
    simp [this]

theorem compress_val (c : Vec Y j) (G : Y ⟶ Y) (u : Rˣ) (hu : (u : R) = c.val (G ≫ G)) (f : Y ⟶ Y) :
    (compress c G u hu).val f = (↑u⁻¹ : R) * c.val (G ≫ f ≫ G) := by
  simp [compress, Vec.val]

theorem rankAt_sandwich {e : Y ⟶ Y} (G : Y ⟶ Y) (r : R) {i : ℤ} (h : ArtinAllFields.OperatorCalculus.RankAt (RingHom.id R) e i 0) :
    ArtinAllFields.OperatorCalculus.RankAt (RingHom.id R) (r • (G ≫ e ≫ G)) i 0 := by
  obtain ⟨h0, hu, a, b, s, t, k⟩ := h
  rw [show RingHom.ker (RingHom.id R) = ⊥ from rfl, Submodule.bot_smul, Submodule.mem_bot, sub_sub, sub_sub, sub_eq_zero] at k
  refine ⟨h0, hu, r • (G.f i ≫ a ≫ G.f (i - 1)), r • (G.f (i + 1) ≫ b ≫ G.f i), r • (G.f i ≫ s), t ≫ G.f i, ?_⟩
  rw [show RingHom.ker (RingHom.id R) = ⊥ from rfl, Submodule.bot_smul, Submodule.mem_bot, sub_sub, sub_sub, sub_eq_zero]
  have c1 := G.comm (i - 1) i
  have c2 := G.comm i (i + 1)
  have key : h0 • (r • (G ≫ e ≫ G)).f i = r • (G.f i ≫ (h0 • e.f i) ≫ G.f i) := by
    simp only [HomologicalComplex.smul_f_apply, HomologicalComplex.comp_f, Linear.smul_comp, Linear.comp_smul, smul_comm h0 r]
  rw [key, k]
  simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc, c1, reassoc_of% c2, smul_add, Linear.smul_comp,
    Linear.comp_smul]

theorem compress_isProj (c : Vec Y j) (G : Y ⟶ Y) (u : Rˣ) (hu : (u : R) = c.val (G ≫ G)) {e : Y ⟶ Y} (h : c.IsProj e) :
    (compress c G u hu).IsProj ((↑u⁻¹ : R) • (G ≫ e ≫ G)) where
  above i l := rankAt_sandwich G _ (h.above i l)
  eq := by
    obtain ⟨a, b, k⟩ := h.eq
    refine ⟨(↑u⁻¹ : R) • (G.f j ≫ a ≫ G.f (j - 1)), (↑u⁻¹ : R) • (G.f (j + 1) ≫ b ≫ G.f j), ?_⟩
    have c1 := G.comm (j - 1) j
    have c2 := G.comm j (j + 1)
    simp only [HomologicalComplex.smul_f_apply, HomologicalComplex.comp_f, k, Preadditive.comp_add, Preadditive.add_comp,
      Category.assoc, c1, reassoc_of% c2, smul_add, Linear.smul_comp]
    congr 2
    ext x
    simp [compress, smul_smul]

theorem val_add' (c : Vec Y j) (f f' : Y ⟶ Y) : c.val (f + f') = c.val f + c.val f' := by simp [Vec.val]
theorem val_smul' (c : Vec Y j) (r : R) (f : Y ⟶ Y) : c.val (r • f) = r * c.val f := by simp [Vec.val]
theorem val_zero' (c : Vec Y j) : c.val 0 = 0 := by simp [Vec.val]

section
variable {B : Type} {M : Type*} [CommRing B] (κ : B →+* R) (φ : M → (Y ⟶ Y))

def monoidAlgebraChainMap (F : MonoidAlgebra B M) : Y ⟶ Y := F.coeff.sum fun T a => κ a • φ T

theorem monoidAlgebraChainMap_add (F G : MonoidAlgebra B M) : monoidAlgebraChainMap κ φ (F + G) = monoidAlgebraChainMap κ φ F + monoidAlgebraChainMap κ φ G := by
  simp only [monoidAlgebraChainMap, MonoidAlgebra.coeff_add]
  exact Finsupp.sum_add_index' (by simp) (by simp [add_smul])

theorem monoidAlgebraChainMap_single (T : M) (a : B) : monoidAlgebraChainMap κ φ (MonoidAlgebra.single T a) = κ a • φ T := by
  simp [monoidAlgebraChainMap, MonoidAlgebra.coeff_single]

theorem monoidAlgebraChainMap_smul (r : B) (F : MonoidAlgebra B M) : monoidAlgebraChainMap κ φ (r • F) = κ r • monoidAlgebraChainMap κ φ F := by
  simp only [monoidAlgebraChainMap, MonoidAlgebra.coeff_smul]
  rw [Finsupp.sum_smul_index' (by simp), Finsupp.smul_sum]
  simp [smul_smul]

theorem monoidAlgebraChainMap_zero : monoidAlgebraChainMap κ φ (0 : MonoidAlgebra B M) = 0 := by simp [monoidAlgebraChainMap]

theorem val_monoidAlgebraChainMap (c : Vec Y j) (F : MonoidAlgebra B M) : c.val (monoidAlgebraChainMap κ φ F) = F.coeff.sum fun T a => κ a * c.val (φ T) := by
  simp only [monoidAlgebraChainMap, Finsupp.sum]
  rw [show ∀ (s : Finset M) (f : M → (Y ⟶ Y)), c.val (∑ T ∈ s, f T) = ∑ T ∈ s, c.val (f T) from fun s f => by
    induction s using Finset.cons_induction with
    | empty => simp [val_zero']
    | cons a s h ih => simp [Finset.sum_cons, val_add', ih]]
  simp [val_smul']

theorem monoidAlgebraChainMap_mul [Monoid M] (hφ : ∀ T T', φ (T * T') = φ T' ≫ φ T) (F G : MonoidAlgebra B M) :
    monoidAlgebraChainMap κ φ (F * G) = monoidAlgebraChainMap κ φ G ≫ monoidAlgebraChainMap κ φ F := by
  induction F using MonoidAlgebra.induction_on with
  | of T =>
    induction G using MonoidAlgebra.induction_on with
    | of T' => simp [MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single, monoidAlgebraChainMap_single, hφ]
    | add G G' a b => rw [mul_add, monoidAlgebraChainMap_add, a, b, monoidAlgebraChainMap_add, Preadditive.add_comp]
    | smul r G a => rw [mul_smul_comm, monoidAlgebraChainMap_smul, a, monoidAlgebraChainMap_smul, Linear.smul_comp]
  | add F F' a b => rw [add_mul, monoidAlgebraChainMap_add, a, b, monoidAlgebraChainMap_add, Preadditive.comp_add]
  | smul r F a => rw [smul_mul_assoc, monoidAlgebraChainMap_smul, a, monoidAlgebraChainMap_smul, Linear.comp_smul]
end
