import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.TensorLattice.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.EfAuto.S1OffLatP
open CategoryTheory ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy

theorem lift_comm {A 𝕋 : Type} [CommRing A] {C C' : ArtinAllFields.OperatorCalculus.Cx A} (e : C ⟶ C') (f : 𝕋 → End C) (f' : 𝕋 → End C')
    (h : ∀ t, e ≫ f' t = f t ≫ e) (T : FreeAlgebra A 𝕋) :
    e ≫ FreeAlgebra.lift A f' T = FreeAlgebra.lift A f T ≫ e := by
  induction T using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes, AlgHom.commutes]
    show e ≫ (r • (𝟙 C') : C' ⟶ C') = (r • (𝟙 C) : C ⟶ C) ≫ e
    rw [Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.id_comp]
  | grade1 t => simpa only [FreeAlgebra.lift_ι_apply] using h t
  | add a b ha hb =>
    rw [map_add, map_add]
    exact (Preadditive.comp_add _ _ _ _ _ _).trans ((congrArg₂ (· + ·) ha hb).trans (Preadditive.add_comp _ _ _ _ _ _).symm)
  | mul a b ha hb =>
    rw [map_mul, map_mul, End.mul_def, End.mul_def]
    simp only [Category.assoc]
    rw [reassoc_of% hb, ha]

theorem absent_iso {A 𝕋 K : Type} [CommRing A] [Zero K] {C C' : ArtinAllFields.OperatorCalculus.Cx A} (e : C ≅ C')
    (act : 𝕋 → End C) (act' : 𝕋 → End C') (θ : 𝕋 → K) (h : ∀ T, e.hom ≫ act' T = act T ≫ e.hom) :
    ArtinAllFieldsProofs.EfAuto.Absent C act θ → ArtinAllFieldsProofs.EfAuto.Absent C' act' θ := by
  intro H n
  obtain ⟨T, hT, hz⟩ := H n
  refine ⟨T, hT, ?_⟩
  have k : act' T = e.inv ≫ act T ≫ e.hom := by rw [← h T, Iso.inv_hom_id_assoc]
  rw [k, HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp, hz]
  simp only [Limits.zero_comp, Limits.comp_zero]

def towerIso {K : Type} [Field K] [NumberField K] {N : ℕ} {R : ℕ → Type} [∀ j, CommRing (R j)]
    {Tw Tw' : Sh.Tower N K R} (e : ∀ i, Tw i ≅ Tw' i) : Tw ≅ Tw' where
  hom := fun i => (e i).hom
  inv := fun i => (e i).inv
  hom_inv_id := by funext i; exact (e i).hom_inv_id
  inv_hom_id := by funext i; exact (e i).inv_hom_id

theorem isAbsentAtWildLevel_of_iso {p : ℕ} [Fact p.Prime] {D : Setting p} (𝔫 : Sh.Num D.K) (S : D.K.Lev) {R : ℕ → Type}
    [∀ j, CommRing (R j)] (x : Sh.StageRingProduct R →+* PadicAlgCl p) {Tw Tw' : Sh.Tower D.N 𝔫.K R} (E : Tw ≅ Tw')
    (ρ : D.K.G → Matrix (Fin D.N) (Fin D.N) (PadicAlgCl p)) :
    ArtinAllFieldsProofs.EfAuto.AlgebraicModule.IsAbsentAtWildLevel 𝔫 S x Tw ρ → ArtinAllFieldsProofs.EfAuto.AlgebraicModule.IsAbsentAtWildLevel 𝔫 S x Tw' ρ :=
  absent_iso ((ArtinAllFieldsProofs.EfAuto.AlgebraicModule.wildPatchedComplex 𝔫 x).mapIso E) _ _ _
    (lift_comm _ _ _ fun _ => by
      simp only [Functor.mapIso_hom, ArtinAllFieldsProofs.EfAuto.AlgebraicModule.heckeW]
      exact NatTrans.naturality _ _)

end ArtinAllFieldsProofs.EfAuto.S1OffLatP
