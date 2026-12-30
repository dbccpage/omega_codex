import Gln.Functoriality.SmallRank.EtaleCohomology.Duality.ConstructibleSheavesPerfectPairings
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.EtaleCohomology.CupProduct.TensorProduct
import Gln.Functoriality.SmallRank.EtaleCohomology.Cech.ExtraDegeneracy
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.DerivedAdjunction
import Gln.Functoriality.SmallRank.EtaleCohomology.Pushforward.FiniteMorphisms
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory MonoidalCategory
noncomputable section
namespace EtaleDuality.B
variable (Λ : Type) [Field Λ]
attribute [local instance] EtaleCohomologyTheory.shMon
def sT (X : SmallScheme₂) : Sh Λ X ⥤ Sh Λ X ⥤ Sh Λ X := curriedTensor (Sh Λ X)
def SheafTensorBilinearExact₂ : Prop := Bil Λ (sT Λ) ∧ IsExactCocontinuousBifunctor (sT Λ)
def SheafTensorStructureExists : Prop := Nonempty (TS (psS Λ) (sT Λ))
def bs (h : SheafTensorBilinearExact₂ Λ) : BilinearSheafBifunctors Λ := ⟨sT Λ, h.1⟩
def HasTotalComplexes : Prop := ∀ h : SheafTensorBilinearExact₂ Λ, HasTC (bs Λ h)
def SheafTensorEtaleProjectionFormula : Prop := ∀ t : TS (psS Λ) (sT Λ), EtaleProjectionFormula t
def SheafTensorFiniteProjectionFormula : Prop := ∀ t : TS (psS Λ) (sT Λ), FiniteProjectionFormula t
def ComplexTensorStructureExists : Prop := ∀ (h : SheafTensorBilinearExact₂ Λ) [HasTC (bs Λ h)] (t : TS (psS Λ) (sT Λ)), ∃ c : TS (psC Λ) (bs Λ h).BilinearTotalComplex,
  MuSpec (bs Λ h) t c ∧ Nonempty (TensorShiftSystem (pcC (Λ := Λ)) c)
def TotalComplexBifunctorProperties : Prop := ∀ (h : SheafTensorBilinearExact₂ Λ) [HasTC (bs Λ h)], ComplexBifunctorProperties (bs Λ h).BilinearTotalComplex
def TotalTensorPreservesQuasiIso : Prop := ∀ (h : SheafTensorBilinearExact₂ Λ) [HasTC (bs Λ h)] (_ : TS (psS Λ) (sT Λ)), PreservesQuasiIsoEachVariable (bs Λ h).BilinearTotalComplex
def ComplexTensorProjectionFormulas : Prop := ∀ (h : SheafTensorBilinearExact₂ Λ) [HasTC (bs Λ h)] (t : TS (psS Λ) (sT Λ)) (c : TS (psC Λ) (bs Λ h).BilinearTotalComplex), MuSpec (bs Λ h) t c →
  (EtaleProjectionFormula t → EtaleProjectionFormula c) ∧ (FiniteProjectionFormula t → FiniteProjectionFormula c)
def DerivedTensorLiftExists : Prop := ∀ (T : ∀ X, Ch Λ X ⥤ Ch Λ X ⥤ Ch Λ X), ComplexBifunctorProperties T → PreservesQuasiIsoEachVariable T → ∃ e : DerivedBifunctorLift T, Bil Λ e.E
def DerivedTensorStructureExists : Prop := ∀ (T : ∀ X, Ch Λ X ⥤ Ch Λ X ⥤ Ch Λ X) (c : TS (psC Λ) T) (_ : TensorShiftSystem (pcC (Λ := Λ)) c), ComplexBifunctorProperties T → PreservesQuasiIsoEachVariable T →
  ∀ e : DerivedBifunctorLift T, ∃ d : TS (psD Λ) e.E, MuD c e d ∧ Nonempty (TensorShiftSystem (pcD (Λ := Λ)) d)
def DerivedTensorDualsAndAmplitudes : Prop := ∀ (T : ∀ X, Ch Λ X ⥤ Ch Λ X ⥤ Ch Λ X) (c : TS (psC Λ) T) (_ : TensorShiftSystem (pcC (Λ := Λ)) c), ComplexBifunctorProperties T → PreservesQuasiIsoEachVariable T →
  ∀ e : DerivedBifunctorLift T, DualsAndAmplitudes e.E
def DerivedTensorProjectionFormulas : Prop := ∀ (T : ∀ X, Ch Λ X ⥤ Ch Λ X ⥤ Ch Λ X) (c : TS (psC Λ) T), ComplexBifunctorProperties T → PreservesQuasiIsoEachVariable T →
  ∀ (e : DerivedBifunctorLift T) (d : TS (psD Λ) e.E), MuD c e d → (EtaleProjectionFormula c → EtaleProjectionFormula d) ∧ (FiniteProjectionFormula c → FiniteProjectionFormula d)
def TensorProductAssembly : Prop := ∀ (E : ∀ X, D Λ X ⥤ D Λ X ⥤ D Λ X) (d : TS (psD Λ) E) (_ : TensorShiftSystem (pcD (Λ := Λ)) d), Bil Λ E → DualsAndAmplitudes E →
  EtaleProjectionFormula d → FiniteProjectionFormula d → Nonempty (DerivedTensorData Λ)
end EtaleDuality.B
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory MonoidalCategory
noncomputable section
namespace EtaleDuality.B
namespace SheafTensorBilinearExact
attribute [local instance] EtaleCohomologyTheory.shMon
section ring
variable {Λ : Type} [CommRing Λ] {X : SmallScheme₂}

lemma preservesColimits_of_jointly_conservative {A B M : Type*} [Category* A] [Category* B] [Category* M] [HasColimitsOfSize.{0, 0} A]
    [HasColimitsOfSize.{0, 0} B] [HasColimitsOfSize.{0, 0} M] {ι : Type*} (F : ι → B ⥤ M)
    (hF : JointlyReflectIsomorphisms F) [∀ i, PreservesColimitsOfSize.{0, 0} (F i)]
    (G : A ⥤ B) (hG : ∀ i, PreservesColimitsOfSize.{0, 0} (G ⋙ F i)) : PreservesColimitsOfSize.{0, 0} G := by
  constructor; intro J _; constructor; intro K
  have : IsIso (colimit.post K G) := by
    refine @JointlyReflectIsomorphisms.isIso _ _ _ _ _ _ hF _ _ _ (fun i => ?_)
    have := hG i
    have : IsIso (colimit.post (K ⋙ G) (F i) ≫ (F i).map (colimit.post K G)) := by
      rw [colimit.post_post]; infer_instance
    exact IsIso.of_isIso_comp_left (colimit.post (K ⋙ G) (F i)) _
  exact preservesColimit_of_isIso_post G K

theorem preservesColimits_tensorLeft_sheaf (A : Sh Λ X) : PreservesColimitsOfSize.{0, 0} (tensorLeft A) :=
  preservesColimits_of_jointly_conservative _ (pts_jointly Λ X) _ (fun Φ =>
    preservesColimits_of_natIso (Functor.Monoidal.commTensorLeft Φ.obj.sheafFiber A))

theorem sheaf_tensorRight_preservesColimits (A : Sh Λ X) : PreservesColimitsOfSize.{0, 0} (tensorRight A) :=
  preservesColimits_of_jointly_conservative _ (pts_jointly Λ X) _ (fun Φ =>
    preservesColimits_of_natIso (Functor.Monoidal.commTensorRight Φ.obj.sheafFiber A))

theorem fiber_smul (Φ : geometricPointFamily X) {A B : Sh Λ X} (r : Λ) (f : A ⟶ B) :
    Φ.obj.sheafFiber.map (r • f) = r • Φ.obj.sheafFiber.map f := by
  change Φ.obj.presheafFiber.map (r • f).hom = r • Φ.obj.presheafFiber.map f.hom
  refine GrothendieckTopology.Point.presheafFiber_hom_ext _ fun U x => ?_
  rw [GrothendieckTopology.Point.toPresheafFiber_naturality, Linear.comp_smul,
    GrothendieckTopology.Point.toPresheafFiber_naturality, ← Linear.smul_comp]
  rfl

theorem fiber_faithful {A B : Sh Λ X} {f g : A ⟶ B} (h : ∀ Φ : geometricPointFamily X, Φ.obj.sheafFiber.map f = Φ.obj.sheafFiber.map g) :
    f = g := (pts_jointly Λ X).jointlyFaithful.map_injective h

theorem whiskerRight_smul {A B : Sh Λ X} (r : Λ) (f : A ⟶ B) (L : Sh Λ X) :
    (r • f) ▷ L = r • (f ▷ L) := by
  refine fiber_faithful fun Φ => ?_
  rw [fiber_smul, Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_whiskerRight, fiber_smul,
    MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul]

theorem whiskerLeft_smul (K : Sh Λ X) {A B : Sh Λ X} (r : Λ) (f : A ⟶ B) :
    K ◁ (r • f) = r • (K ◁ f) := by
  refine fiber_faithful fun Φ => ?_
  rw [fiber_smul, Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_whiskerLeft, fiber_smul,
    MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul]

end ring

variable (Λ : Type) [Field Λ]

theorem shFlat_all {X : SmallScheme₂} (A : Sh Λ X) : ShFlat Λ A := fun _ => inferInstance

theorem bil_sT : Bil Λ (sT Λ) := by
  have hr : ∀ (X : SmallScheme₂) (L : Sh Λ X), ((sT Λ X).flip.obj L).Additive := fun X L =>
    Cup.additive_of_preservesFiniteColimits (tensorRight L) (preservesFiniteColimits_sheaf_tensorRight L)
  have hl : ∀ (X : SmallScheme₂) (K : Sh Λ X), ((sT Λ X).obj K).Additive := fun X K =>
    Cup.additive_of_preservesFiniteColimits (tensorLeft K) (preservesFiniteColimits_sheaf_tensorLeft K)
  refine ⟨fun X => ⟨fun {A B f g} => ?_⟩, hr, hl, fun X L => ⟨fun {A B} f r => ?_⟩, fun X K => ⟨fun {A B} f r => ?_⟩⟩
  · refine NatTrans.ext (funext fun L => ?_)
    exact (hr X L).map_add
  · exact whiskerRight_smul r f L
  · exact whiskerLeft_smul K r f

theorem exa_sT_holds : IsExactCocontinuousBifunctor (sT Λ) where
  f₁ _ L := preservesFiniteLimits_tensorRight_of_shFlat (shFlat_all Λ L)
  f₂ _ K := preservesFiniteLimits_tensorLeft_of_shFlat (shFlat_all Λ K)
  c₁ _ L := sheaf_tensorRight_preservesColimits L
  c₂ _ K := preservesColimits_tensorLeft_sheaf K

end SheafTensorBilinearExact

theorem sheafTensorBilinearExact_holds (Λ : Type) [Field Λ] : SheafTensorBilinearExact₂ Λ := ⟨SheafTensorBilinearExact.bil_sT Λ, SheafTensorBilinearExact.exa_sT_holds Λ⟩

end EtaleDuality.B
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality.B
variable (Λ : Type) [Field Λ]
namespace SheafColimitsCoproducts
theorem hasCol (X : SmallScheme₂) : HasColimitsOfSize.{0, 0} (Sh Λ X) :=
  IsGrothendieckAbelian.hasColimits (Sh Λ X)
theorem hasCop (X : SmallScheme₂) {J : Type} (f : J → Sh Λ X) : HasCoproduct f :=
  @HasColimitsOfShape.has_colimit _ _ _ _
    (@HasColimitsOfSize.has_colimits_of_shape _ _ (hasCol Λ X) (Discrete J) _) (Discrete.functor f)
end SheafColimitsCoproducts
theorem hasTotalComplexes_holds : HasTotalComplexes Λ := by
  intro h
  refine ⟨fun X K L => ?_⟩
  intro j
  exact SheafColimitsCoproducts.hasCop Λ X _
end EtaleDuality.B
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory MonoidalCategory
noncomputable section
namespace EtaleDuality.B.SheafTensorSymmetric
variable (Λ : Type) [Field Λ]
attribute [local instance] EtaleCohomologyTheory.shMon
abbrev shSym (X : SmallScheme₂) : SymmetricCategory (Sh Λ X) := Sheaf.symmetricCategory _ _
attribute [local instance] shSym
example (X : SmallScheme₂) (K L : Sh Λ X) : (β_ K L).hom ≫ (β_ L K).hom = 𝟙 _ := by simp
example (X : SmallScheme₂) : ((sT Λ X).obj (one Λ X)).obj (one Λ X) = one Λ X ⊗ one Λ X := rfl
end EtaleDuality.B.SheafTensorSymmetric
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
noncomputable section
namespace EtaleDuality.B.SheafificationMonoidal
variable (Λ : Type) [Field Λ]
attribute [local instance] EtaleCohomologyTheory.shMon
variable {X Y : SmallScheme₂}
abbrev etaleSheafify (X : SmallScheme₂) := presheafToSheaf X.smallEtaleTopology (ModuleCat.{0} Λ)
abbrev etaleUnderlyingPresheaf (X : SmallScheme₂) := sheafToPresheaf X.smallEtaleTopology (ModuleCat.{0} Λ)
abbrev etaleSheafificationAdj (X : SmallScheme₂) := sheafificationAdjunction X.smallEtaleTopology (ModuleCat.{0} Λ)
instance (X : SmallScheme₂) : (etaleSheafify Λ X).Monoidal := inferInstance
abbrev underlyingPresheafLax (X : SmallScheme₂) : (etaleUnderlyingPresheaf Λ X).LaxMonoidal := (etaleSheafificationAdj Λ X).rightAdjointLaxMonoidal
attribute [local instance] underlyingPresheafLax
instance (X : SmallScheme₂) (P : Sh Λ X) : IsIso ((etaleSheafificationAdj Λ X).counit.app P) := isIso_sheafificationAdjunction_counit P
example (f : X ⟶ Y) (F : Sh Λ X) : (etaleUnderlyingPresheaf Λ Y).obj ((push Λ f).obj F) = (bcE f).op ⋙ (etaleUnderlyingPresheaf Λ X).obj F := rfl
example (f : X ⟶ Y) (F G : Sh Λ X) : (etaleUnderlyingPresheaf Λ Y).obj ((push Λ f).obj F) ⊗ (etaleUnderlyingPresheaf Λ Y).obj ((push Λ f).obj G) =
  (bcE f).op ⋙ ((etaleUnderlyingPresheaf Λ X).obj F ⊗ (etaleUnderlyingPresheaf Λ X).obj G) := rfl
def preLax (f : X ⟶ Y) (F G : Sh Λ X) : (etaleUnderlyingPresheaf Λ Y).obj ((push Λ f).obj F) ⊗ (etaleUnderlyingPresheaf Λ Y).obj ((push Λ f).obj G) ⟶
    (etaleUnderlyingPresheaf Λ Y).obj ((push Λ f).obj (F ⊗ G)) :=
  Functor.whiskerLeft (bcE f).op (μ (etaleUnderlyingPresheaf Λ X) F G)
def laxPush (f : X ⟶ Y) (F G : Sh Λ X) : (push Λ f).obj F ⊗ (push Λ f).obj G ⟶ (push Λ f).obj (F ⊗ G) :=
  (inv ((etaleSheafificationAdj Λ Y).counit.app ((push Λ f).obj F)) ⊗ₘ inv ((etaleSheafificationAdj Λ Y).counit.app ((push Λ f).obj G))) ≫ μ (etaleSheafify Λ Y) _ _ ≫ (etaleSheafify Λ Y).map (preLax Λ f F G) ≫
    (etaleSheafificationAdj Λ Y).counit.app _

theorem τ_nat₁ (f : X ⟶ Y) {F F' : Sh Λ X} (a : F ⟶ F') (G : Sh Λ X) :
    ((etaleUnderlyingPresheaf Λ Y).map ((push Λ f).map a) ▷ _) ≫ preLax Λ f F' G = preLax Λ f F G ≫ (etaleUnderlyingPresheaf Λ Y).map ((push Λ f).map (a ▷ G)) := by
  ext U : 2
  exact congr_app (μ_natural_left (etaleUnderlyingPresheaf Λ X) a G) (op ((bcE f).obj U.unop))
theorem τ_nat₂ (f : X ⟶ Y) (F : Sh Λ X) {G G' : Sh Λ X} (b : G ⟶ G') :
    (_ ◁ (etaleUnderlyingPresheaf Λ Y).map ((push Λ f).map b)) ≫ preLax Λ f F G' = preLax Λ f F G ≫ (etaleUnderlyingPresheaf Λ Y).map ((push Λ f).map (F ◁ b)) := by
  ext U : 2
  exact congr_app (μ_natural_right (etaleUnderlyingPresheaf Λ X) F b) (op ((bcE f).obj U.unop))
def pullbackTensorComparison (f : X ⟶ Y) (K L : Sh Λ Y) : (pb Λ f).obj (K ⊗ L) ⟶ (pb Λ f).obj K ⊗ (pb Λ f).obj L :=
  ((etalePullbackPushAdj Λ f).homEquiv _ _).symm (((etalePullbackPushAdj Λ f).unit.app K ⊗ₘ (etalePullbackPushAdj Λ f).unit.app L) ≫ laxPush Λ f _ _)

theorem inv_sheafification_counit_naturality {P Q : Sh Λ Y} (p : P ⟶ Q) : p ≫ inv ((etaleSheafificationAdj Λ Y).counit.app Q) =
    inv ((etaleSheafificationAdj Λ Y).counit.app P) ≫ (etaleSheafify Λ Y).map ((etaleUnderlyingPresheaf Λ Y).map p) := by
  rw [IsIso.eq_inv_comp, ← Category.assoc, IsIso.comp_inv_eq]; exact ((etaleSheafificationAdj Λ Y).counit.naturality p).symm
theorem c_nat {P Q : Sh Λ Y} (p : P ⟶ Q) : (etaleSheafify Λ Y).map ((etaleUnderlyingPresheaf Λ Y).map p) ≫ (etaleSheafificationAdj Λ Y).counit.app Q =
    (etaleSheafificationAdj Λ Y).counit.app P ≫ p := (etaleSheafificationAdj Λ Y).counit.naturality p
theorem m_nat₁ (f : X ⟶ Y) {F F' : Sh Λ X} (a : F ⟶ F') (G : Sh Λ X) :
    ((push Λ f).map a ▷ _) ≫ laxPush Λ f F' G = laxPush Λ f F G ≫ (push Λ f).map (a ▷ G) := by
  have e2 := congrArg (etaleSheafify Λ Y).map (τ_nat₁ Λ f a G)
  simp only [Functor.map_comp] at e2
  simp only [laxPush, Category.assoc]
  rw [← c_nat, ← reassoc_of% e2, ← μ_natural_left_assoc, ← tensorHom_id, ← tensorHom_id,
    tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc]
  simp only [inv_sheafification_counit_naturality, Category.id_comp]
  all_goals congr 2
theorem m_nat₂ (f : X ⟶ Y) (F : Sh Λ X) {G G' : Sh Λ X} (b : G ⟶ G') :
    (_ ◁ (push Λ f).map b) ≫ laxPush Λ f F G' = laxPush Λ f F G ≫ (push Λ f).map (F ◁ b) := by
  have e2 := congrArg (etaleSheafify Λ Y).map (τ_nat₂ Λ f F b)
  simp only [Functor.map_comp] at e2
  simp only [laxPush, Category.assoc]
  rw [← c_nat, ← reassoc_of% e2, ← μ_natural_right_assoc, ← id_tensorHom, ← id_tensorHom,
    tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc]
  simp only [inv_sheafification_counit_naturality, Category.id_comp]
  all_goals congr 2

theorem δ_nat₁ (f : X ⟶ Y) {K K' : Sh Λ Y} (a : K ⟶ K') (L : Sh Λ Y) :
    (pb Λ f).map (a ▷ L) ≫ pullbackTensorComparison Λ f K' L = pullbackTensorComparison Λ f K L ≫ ((pb Λ f).map a ▷ _) := by
  simp only [pullbackTensorComparison]
  rw [← Adjunction.homEquiv_naturality_left_symm, ← Adjunction.homEquiv_naturality_right_symm]
  congr 1
  rw [Category.assoc, ← m_nat₁, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, ← tensorHom_id, tensorHom_comp_tensorHom_assoc]
  simp only [Adjunction.unit_naturality, Category.id_comp]
  rfl
theorem δ_nat₂ (f : X ⟶ Y) (K : Sh Λ Y) {L L' : Sh Λ Y} (b : L ⟶ L') :
    (pb Λ f).map (K ◁ b) ≫ pullbackTensorComparison Λ f K L' = pullbackTensorComparison Λ f K L ≫ (_ ◁ (pb Λ f).map b) := by
  simp only [pullbackTensorComparison]
  rw [← Adjunction.homEquiv_naturality_left_symm, ← Adjunction.homEquiv_naturality_right_symm]
  congr 1
  rw [Category.assoc, ← m_nat₂, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, ← id_tensorHom, tensorHom_comp_tensorHom_assoc]
  simp only [Adjunction.unit_naturality, Category.id_comp]
  rfl
end EtaleDuality.B.SheafificationMonoidal
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open EtaleDuality.B.SheafTensorSymmetric EtaleDuality.B.SheafificationMonoidal
noncomputable section
namespace EtaleDuality.B.PushforwardPullbackBraiding
variable (Λ : Type) [Field Λ]
attribute [local instance] EtaleCohomologyTheory.shMon shSym underlyingPresheafLax
variable {X Y : SmallScheme₂}
instance etaleSheafify_braided (X : SmallScheme₂) : (etaleSheafify Λ X).Braided := by
  letI := Sheaf.braidedCategory X.smallEtaleTopology (ModuleCat.{0} Λ)
  exact (inferInstance : (presheafToSheaf X.smallEtaleTopology (ModuleCat.{0} Λ)).Braided)
theorem etaleSheafify_oplax_braiding (P Q : (X.Etale)ᵒᵖ ⥤ ModuleCat.{0} Λ) : δ (etaleSheafify Λ X) P Q ≫ (β_ _ _).hom =
    (etaleSheafify Λ X).map (β_ P Q).hom ≫ δ (etaleSheafify Λ X) Q P := by
  rw [Functor.map_braiding]; simp
theorem underlyingPresheaf_mu_braiding (F G : Sh Λ X) : μ (etaleUnderlyingPresheaf Λ X) F G ≫ (etaleUnderlyingPresheaf Λ X).map (β_ F G).hom =
    (β_ ((etaleUnderlyingPresheaf Λ X).obj F) ((etaleUnderlyingPresheaf Λ X).obj G)).hom ≫ μ (etaleUnderlyingPresheaf Λ X) G F := by
  simp only [Adjunction.rightAdjointLaxMonoidal_μ, Adjunction.homEquiv_unit, Category.assoc, ← Functor.map_comp]
  rw [BraidedCategory.braiding_naturality, ← Category.assoc, etaleSheafify_oplax_braiding, Category.assoc, Functor.map_comp,
    Adjunction.unit_naturality_assoc]
theorem τ_β (f : X ⟶ Y) (F G : Sh Λ X) : preLax Λ f F G ≫ (etaleUnderlyingPresheaf Λ Y).map ((push Λ f).map (β_ F G).hom) =
    (β_ _ _).hom ≫ preLax Λ f G F := by
  ext U : 2
  exact congr_app (underlyingPresheaf_mu_braiding Λ F G) (op ((bcE f).obj U.unop))
theorem m_β (f : X ⟶ Y) (F G : Sh Λ X) : laxPush Λ f F G ≫ (push Λ f).map (β_ F G).hom =
    (β_ _ _).hom ≫ laxPush Λ f G F := by
  simp only [laxPush, Category.assoc]
  rw [← c_nat, ← Functor.map_comp_assoc, τ_β, Functor.map_comp_assoc, Functor.LaxBraided.braided_assoc]
  erw [BraidedCategory.braiding_naturality_assoc]
theorem δ_β (f : X ⟶ Y) (K L : Sh Λ Y) : (pb Λ f).map (β_ K L).hom ≫ SheafificationMonoidal.pullbackTensorComparison Λ f L K = SheafificationMonoidal.pullbackTensorComparison Λ f K L ≫ (β_ _ _).hom := by
  simp only [SheafificationMonoidal.pullbackTensorComparison]
  rw [← Adjunction.homEquiv_naturality_left_symm, ← Adjunction.homEquiv_naturality_right_symm]
  congr 1
  rw [Category.assoc, m_β, ← BraidedCategory.braiding_naturality_assoc]
  rfl
end EtaleDuality.B.PushforwardPullbackBraiding
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open EtaleDuality.B.SheafificationMonoidal
noncomputable section
namespace EtaleDuality.B.PushforwardLaxMonoidal
variable (Λ : Type) [Field Λ]
attribute [local instance] EtaleCohomologyTheory.shMon underlyingPresheafLax
variable {X Y : SmallScheme₂}
theorem etaleUnderlyingPresheaf_tensorator_eq (A B : Sh Λ X) : μ (etaleUnderlyingPresheaf Λ X) A B =
    (etaleSheafificationAdj Λ X).unit.app _ ≫ (etaleUnderlyingPresheaf Λ X).map (δ (etaleSheafify Λ X) _ _ ≫ ((etaleSheafificationAdj Λ X).counit.app A ⊗ₘ (etaleSheafificationAdj Λ X).counit.app B)) := by
  rw [Adjunction.rightAdjointLaxMonoidal_μ, Adjunction.homEquiv_unit]
theorem ext_tensor {A B S : Sh Λ X} (u v : A ⊗ B ⟶ S)
    (h : μ (etaleUnderlyingPresheaf Λ X) A B ≫ (etaleUnderlyingPresheaf Λ X).map u = μ (etaleUnderlyingPresheaf Λ X) A B ≫ (etaleUnderlyingPresheaf Λ X).map v) : u = v := by
  rw [etaleUnderlyingPresheaf_tensorator_eq, Category.assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp,
    ← Adjunction.homEquiv_unit, ← Adjunction.homEquiv_unit] at h
  have h2 := ((etaleSheafificationAdj Λ X).homEquiv _ _).injective h
  simp only [Category.assoc] at h2
  rwa [cancel_epi, cancel_epi] at h2
theorem underlyingPresheaf_mu_laxPush (f : X ⟶ Y) (F G : Sh Λ X) :
    μ (etaleUnderlyingPresheaf Λ Y) ((push Λ f).obj F) ((push Λ f).obj G) ≫ (etaleUnderlyingPresheaf Λ Y).map (laxPush Λ f F G) = preLax Λ f F G := by
  rw [etaleUnderlyingPresheaf_tensorator_eq, Category.assoc, ← Functor.map_comp]
  unfold laxPush
  simp only [ Category.assoc, IsIso.hom_inv_id_assoc, tensorHom_comp_tensorHom_assoc, IsIso.hom_inv_id,
    tensorHom_id, id_whiskerRight, Category.id_comp, Functor.Monoidal.δ_μ_assoc]
  rw [Functor.map_comp, Adjunction.unit_naturality_assoc, Adjunction.right_triangle_components]
  exact Category.comp_id _

theorem m_cmp {Z : SmallScheme₂} (f : X ⟶ Y) (g : Y ⟶ Z) (fg : X ⟶ Z) (h : f ≫ g = fg) (F G : Sh Λ X) :
    laxPush Λ g ((push Λ f).obj F) ((push Λ f).obj G) ≫ (push Λ g).map (laxPush Λ f F G) ≫
      (pushComp Λ f g fg h).hom.app (F ⊗ G) =
    ((pushComp Λ f g fg h).hom.app F ⊗ₘ (pushComp Λ f g fg h).hom.app G) ≫ laxPush Λ fg F G := by
  apply ext_tensor
  simp only [Functor.map_comp]
  rw [← μ_natural_assoc, underlyingPresheaf_mu_laxPush, ← Category.assoc, underlyingPresheaf_mu_laxPush]
  ext U : 2
  have e1 := NatTrans.congr_app (underlyingPresheaf_mu_laxPush Λ f F G) (op ((bcE g).obj U.unop))
  have e2 := (μ (etaleUnderlyingPresheaf Λ X) F G).naturality (((etaleBaseChangeCompIso f g fg h).inv.app U.unop).op)
  simp only [NatTrans.comp_app] at e1 ⊢
  simp only [preLax, Functor.whiskerLeft_app] at e1 ⊢
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) e1)).trans e2.symm

theorem m_id (F G : Sh Λ X) :
    laxPush Λ (𝟙 X) F G ≫ (pushId Λ X).hom.app (F ⊗ G) = ((pushId Λ X).hom.app F ⊗ₘ (pushId Λ X).hom.app G) := by
  apply ext_tensor
  simp only [Functor.map_comp]
  rw [← μ_natural, ← Category.assoc, underlyingPresheaf_mu_laxPush]
  ext U : 2
  have e2 := (μ (etaleUnderlyingPresheaf Λ X) F G).naturality (((etaleBaseChangeIdIso X).inv.app U.unop).op)
  simp only [NatTrans.comp_app, preLax, Functor.whiskerLeft_app] at e2 ⊢
  exact e2.symm
end EtaleDuality.B.PushforwardLaxMonoidal
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open EtaleDuality.B.SheafificationMonoidal EtaleDuality.B.PushforwardLaxMonoidal
noncomputable section
namespace EtaleDuality.B.PullbackOplaxMonoidal
variable (Λ : Type) [Field Λ]
attribute [local instance] EtaleCohomologyTheory.shMon underlyingPresheafLax
variable {X Y Z : SmallScheme₂}
theorem δ_spec (f : X ⟶ Y) (K L : Sh Λ Y) : (etalePullbackPushAdj Λ f).unit.app (K ⊗ L) ≫ (push Λ f).map (SheafificationMonoidal.pullbackTensorComparison Λ f K L) =
    ((etalePullbackPushAdj Λ f).unit.app K ⊗ₘ (etalePullbackPushAdj Λ f).unit.app L) ≫ laxPush Λ f _ _ := by
  exact ((etalePullbackPushAdj Λ f).homEquiv_unit _ _ _).symm.trans (((etalePullbackPushAdj Λ f).homEquiv _ _).apply_symm_apply _)
theorem m_nat (f : X ⟶ Y) {F F' G G' : Sh Λ X} (a : F ⟶ F') (b : G ⟶ G') :
    ((push Λ f).map a ⊗ₘ (push Λ f).map b) ≫ laxPush Λ f F' G' = laxPush Λ f F G ≫ (push Λ f).map (a ⊗ₘ b) := by
  rw [MonoidalCategory.tensorHom_def, Category.assoc, m_nat₂, ← Category.assoc, m_nat₁, Category.assoc, ← Functor.map_comp,
    ← MonoidalCategory.tensorHom_def]
theorem unit_pbComp (f : X ⟶ Y) (g : Y ⟶ Z) (fg : X ⟶ Z) (h : f ≫ g = fg) (K : Sh Λ Z) :
    (etalePullbackPushAdj Λ g).unit.app K ≫ (push Λ g).map ((etalePullbackPushAdj Λ f).unit.app _ ≫ (push Λ f).map ((pbComp Λ f g fg h).hom.app K)) =
    (etalePullbackPushAdj Λ fg).unit.app K ≫ (pushComp Λ f g fg h).inv.app _ := by
  have := unit_conjugateEquiv (etalePullbackPushAdj Λ fg) ((etalePullbackPushAdj Λ g).comp (etalePullbackPushAdj Λ f)) (pbComp Λ f g fg h).hom K
  rw [conj_pbComp] at this
  rw [this]; simp [Adjunction.comp_unit_app]

theorem m_cmp_inv (f : X ⟶ Y) (g : Y ⟶ Z) (fg : X ⟶ Z) (h : f ≫ g = fg) (F G : Sh Λ X) :
    laxPush Λ fg F G ≫ (pushComp Λ f g fg h).inv.app (F ⊗ G) =
    ((pushComp Λ f g fg h).inv.app F ⊗ₘ (pushComp Λ f g fg h).inv.app G) ≫
      laxPush Λ g ((push Λ f).obj F) ((push Λ f).obj G) ≫ (push Λ g).map (laxPush Λ f F G) := by
  rw [← cancel_epi ((pushComp Λ f g fg h).hom.app F ⊗ₘ (pushComp Λ f g fg h).hom.app G), ← Category.assoc,
    ← m_cmp, tensorHom_comp_tensorHom_assoc]
  simp
theorem δ_cmp (f : X ⟶ Y) (g : Y ⟶ Z) (fg : X ⟶ Z) (h : f ≫ g = fg) (K L : Sh Λ Z) :
    (pbComp Λ f g fg h).hom.app (K ⊗ L) ≫ SheafificationMonoidal.pullbackTensorComparison Λ fg K L =
    (pb Λ f).map (SheafificationMonoidal.pullbackTensorComparison Λ g K L) ≫ SheafificationMonoidal.pullbackTensorComparison Λ f _ _ ≫
      ((pbComp Λ f g fg h).hom.app K ⊗ₘ (pbComp Λ f g fg h).hom.app L) := by
  have U := fun M => (unit_pbComp Λ f g fg h M)
  simp only [Functor.map_comp] at U
  apply (((etalePullbackPushAdj Λ g).comp (etalePullbackPushAdj Λ f)).homEquiv _ _).injective
  simp only [Adjunction.homEquiv_unit, Adjunction.comp_unit_app, Functor.comp_map, Functor.map_comp,
    Category.assoc]
  rw [reassoc_of% (U (K ⊗ L))]
  erw [← (pushComp Λ f g fg h).inv.naturality (SheafificationMonoidal.pullbackTensorComparison Λ fg K L)]
  rw [← Category.assoc, δ_spec, Category.assoc, m_cmp_inv]
  rw [← Functor.map_comp_assoc (push Λ g) ((etalePullbackPushAdj Λ f).unit.app _)]
  erw [(etalePullbackPushAdj Λ f).unit_naturality (SheafificationMonoidal.pullbackTensorComparison Λ g K L)]
  rw [Functor.map_comp_assoc, reassoc_of% (δ_spec Λ g K L), ← Functor.map_comp_assoc (push Λ g),
    ← Functor.map_comp (push Λ g), δ_spec, Category.assoc, ← m_nat, tensorHom_comp_tensorHom_assoc,
    Functor.map_comp, Functor.map_comp, ← reassoc_of% (m_nat Λ g), ← reassoc_of% (m_nat Λ g),
    tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc]
  simp only [Functor.map_comp, Category.assoc, U]

theorem unit_comp_push_map_pbId_eq_pushId_inv (K : Sh Λ X) :
    (etalePullbackPushAdj Λ (𝟙 X)).unit.app K ≫ (push Λ (𝟙 X)).map ((etalePullbackIdIso Λ X).hom.app K) = (pushId Λ X).inv.app K := by
  have := unit_conjugateEquiv Adjunction.id (etalePullbackPushAdj Λ (𝟙 X)) (etalePullbackIdIso Λ X).hom K
  rw [conjugateEquiv_pbId_eq_pushId_inv] at this
  rw [← this]; simp
theorem δ_id (K L : Sh Λ X) : SheafificationMonoidal.pullbackTensorComparison Λ (𝟙 X) K L ≫ ((etalePullbackIdIso Λ X).hom.app K ⊗ₘ (etalePullbackIdIso Λ X).hom.app L) =
    (etalePullbackIdIso Λ X).hom.app (K ⊗ L) := by
  apply ((etalePullbackPushAdj Λ (𝟙 X)).homEquiv _ _).injective
  simp only [Adjunction.homEquiv_unit, Functor.map_comp]
  rw [reassoc_of% (δ_spec Λ (𝟙 X) K L), ← m_nat, tensorHom_comp_tensorHom_assoc, unit_comp_push_map_pbId_eq_pushId_inv, unit_comp_push_map_pbId_eq_pushId_inv, unit_comp_push_map_pbId_eq_pushId_inv]
  have e := m_id Λ K L
  calc _ = ((pushId Λ X).inv.app K ⊗ₘ (pushId Λ X).inv.app L) ≫ laxPush Λ (𝟙 X) K L ≫
        (pushId Λ X).hom.app (K ⊗ L) ≫ (pushId Λ X).inv.app (K ⊗ L) := by simp
    _ = _ := by rw [reassoc_of% e, tensorHom_comp_tensorHom_assoc]; simp
end EtaleDuality.B.PullbackOplaxMonoidal
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory MonoidalCategory
open EtaleDuality.B.SheafTensorSymmetric EtaleDuality.B.SheafificationMonoidal EtaleDuality.B.PushforwardPullbackBraiding EtaleDuality.B.PullbackOplaxMonoidal
noncomputable section
namespace EtaleDuality.B.SheafTensorSystem
variable (Λ : Type) [Field Λ]
attribute [local instance] EtaleCohomologyTheory.shMon shSym
def sheafRightUnitor {X : SmallScheme₂} (K : Sh Λ X) : K ⊗ one Λ X ≅ K := whiskerLeftIso K (shOne Λ X).symm ≪≫ ρ_ K
structure PullbackTensorComparisonHypotheses : Prop where
  iso : ∀ {X Y : SmallScheme₂} (f : X ⟶ Y) (K L : Sh Λ Y), IsIso (SheafificationMonoidal.pullbackTensorComparison Λ f K L)
  unit : ∀ {X Y : SmallScheme₂} (f : X ⟶ Y) (K : Sh Λ Y),
    SheafificationMonoidal.pullbackTensorComparison Λ f K (one Λ Y) ≫ ((pb Λ f).obj K ◁ (constantSheafPullbackIso Λ f).hom.app _) ≫ (sheafRightUnitor Λ _).hom = (pb Λ f).map (sheafRightUnitor Λ K).hom
def sheafTensorSystemOfHypotheses (H : PullbackTensorComparisonHypotheses Λ) : TS (psS Λ) (sT Λ) where
  β K L := (β_ K L).hom
  β_nat a b := by
    dsimp [sT]
    rw [← MonoidalCategory.tensorHom_def_assoc, BraidedCategory.braiding_naturality, MonoidalCategory.tensorHom_def']
    rw [whisker_exchange]
  β_β K L := SymmetricCategory.symmetry K L
  ρ K := sheafRightUnitor Λ K
  ρ_nat a := by
    dsimp [sT, sheafRightUnitor]
    rw [whiskerLeftIso_hom, ← whisker_exchange_assoc, MonoidalCategory.rightUnitor_naturality, Category.assoc]
    rfl
  μ f K L := @asIso _ _ _ _ (SheafificationMonoidal.pullbackTensorComparison Λ f K L) (H.iso f K L)
  μ_nat₁ f _ _ a L := δ_nat₁ Λ f a L
  μ_nat₂ f K _ _ b := δ_nat₂ Λ f K b
  μ_β f K L := δ_β Λ f K L
  μ_ρ f K := H.unit f K
  μ_cmp f g fg h K L := by
    dsimp [sT]
    rw [δ_cmp, MonoidalCategory.tensorHom_def]
  μ_id K L := by
    dsimp [sT]
    rw [← δ_id, MonoidalCategory.tensorHom_def]
    rfl
theorem sheafTensorStructureExists_of (H : PullbackTensorComparisonHypotheses Λ) : SheafTensorStructureExists Λ := ⟨sheafTensorSystemOfHypotheses Λ H⟩
end EtaleDuality.B.SheafTensorSystem
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open EtaleDuality.B.SheafificationMonoidal
noncomputable section
namespace EtaleDuality.B.EtalePointFiberMonoidal
variable (Λ : Type) [Field Λ]
attribute [local instance] EtaleCohomologyTheory.shMon underlyingPresheafLax
variable {X Y : SmallScheme₂}
abbrev PtEt (X : SmallScheme₂) := GrothendieckTopology.Point.{0} X.smallEtaleTopology
example (Φ : PtEt X) : (Φ.sheafFiber (A := ModuleCat.{0} Λ)).Monoidal := inferInstance
example (Φ : PtEt X) : (Φ.presheafFiber (A := ModuleCat.{0} Λ)).Monoidal := inferInstance
example (Φ : PtEt X) : NatTrans.IsMonoidal (Φ.presheafToSheafCompSheafFiberIso (ModuleCat.{0} Λ)).hom := inferInstance
theorem toSh_eq (P : _) : (etaleSheafificationAdj Λ X).unit.app P = CategoryTheory.toSheafify X.smallEtaleTopology P := rfl
theorem presheafFiber_mu (Φ : PtEt X) (P Q : (X.Etale)ᵒᵖ ⥤ ModuleCat.{0} Λ) :
    μ (Φ.presheafFiber (A := ModuleCat.{0} Λ)) P Q ≫ Φ.presheafFiber.map (CategoryTheory.toSheafify X.smallEtaleTopology (P ⊗ Q)) =
    (Φ.presheafFiber.map (CategoryTheory.toSheafify _ P) ⊗ₘ Φ.presheafFiber.map (CategoryTheory.toSheafify _ Q)) ≫
      μ Φ.sheafFiber ((etaleSheafify Λ X).obj P) ((etaleSheafify Λ X).obj Q) ≫ Φ.sheafFiber.map (μ (etaleSheafify Λ X) P Q) := by
  let I := Φ.presheafToSheafCompSheafFiberIso (ModuleCat.{0} Λ)
  have h := NatTrans.IsMonoidal.tensor (τ := I.hom) P Q
  have h2 : μ (Φ.presheafFiber (A := ModuleCat.{0} Λ)) P Q ≫ I.inv.app (P ⊗ Q) =
      (I.inv.app P ⊗ₘ I.inv.app Q) ≫ μ (presheafToSheaf X.smallEtaleTopology (ModuleCat.{0} Λ) ⋙ Φ.sheafFiber) P Q := by
    rw [← cancel_epi (I.hom.app P ⊗ₘ I.hom.app Q), ← reassoc_of% h]; simp
  rw [Functor.LaxMonoidal.comp_μ] at h2
  exact h2

set_option backward.isDefEq.respectTransparency false in
theorem toPresheafFiber_mu (Φ : PtEt X) (A B : Sh Λ X) (U : X.Etale) (x : Φ.fiber.obj U) :
    (Φ.toPresheafFiber U x A.obj ⊗ₘ Φ.toPresheafFiber U x B.obj) ≫ μ (Φ.sheafFiber (A := ModuleCat.{0} Λ)) A B =
    Φ.toPresheafFiber U x (A.obj ⊗ B.obj) ≫ Φ.presheafFiber.map (μ (etaleUnderlyingPresheaf Λ X) A B) := by
  have e1 := presheafFiber_mu Λ Φ A.obj B.obj
  have s1 := (Φ.tensorHom_comp_toPresheafFiber_μ U x A.obj B.obj).symm
  have s3 : ∀ S : Sh Λ X, Φ.presheafFiber.map (CategoryTheory.toSheafify X.smallEtaleTopology S.obj) ≫ Φ.sheafFiber.map ((etaleSheafificationAdj Λ X).counit.app S) = 𝟙 _ := by
    intro S
    rw [← toSh_eq]
    exact (Φ.presheafFiber.map_comp _ _).symm.trans ((congrArg Φ.presheafFiber.map ((etaleSheafificationAdj Λ X).right_triangle_components S)).trans (Φ.presheafFiber.map_id _))
  have t1 : Φ.toPresheafFiber U x (A.obj ⊗ B.obj) ≫ Φ.presheafFiber.map (μ (etaleUnderlyingPresheaf Λ X) A B) =
      (Φ.toPresheafFiber U x A.obj ⊗ₘ Φ.toPresheafFiber U x B.obj) ≫ (μ Φ.presheafFiber A.obj B.obj ≫
      Φ.presheafFiber.map (CategoryTheory.toSheafify X.smallEtaleTopology (A.obj ⊗ B.obj)) ≫
      Φ.sheafFiber.map (δ (etaleSheafify Λ X) A.obj B.obj ≫ ((etaleSheafificationAdj Λ X).counit.app A ⊗ₘ (etaleSheafificationAdj Λ X).counit.app B))) := by
    rw [PushforwardLaxMonoidal.etaleUnderlyingPresheaf_tensorator_eq, Functor.map_comp, s1, Category.assoc]; rfl
  have t2 : μ Φ.presheafFiber A.obj B.obj ≫
      Φ.presheafFiber.map (CategoryTheory.toSheafify X.smallEtaleTopology (A.obj ⊗ B.obj)) ≫
      Φ.sheafFiber.map (δ (etaleSheafify Λ X) A.obj B.obj ≫ ((etaleSheafificationAdj Λ X).counit.app A ⊗ₘ (etaleSheafificationAdj Λ X).counit.app B)) =
      (Φ.presheafFiber.map (CategoryTheory.toSheafify _ A.obj) ⊗ₘ Φ.presheafFiber.map (CategoryTheory.toSheafify _ B.obj)) ≫
      μ Φ.sheafFiber ((etaleSheafify Λ X).obj A.obj) ((etaleSheafify Λ X).obj B.obj) ≫ Φ.sheafFiber.map ((etaleSheafificationAdj Λ X).counit.app A ⊗ₘ (etaleSheafificationAdj Λ X).counit.app B) := by
    rw [reassoc_of% e1]; simp only [Functor.map_comp]; rw [← Functor.map_comp_assoc, Functor.Monoidal.μ_δ]; erw [CategoryTheory.Functor.map_id, Category.id_comp]
  have t3 : (Φ.presheafFiber.map (CategoryTheory.toSheafify _ A.obj) ⊗ₘ Φ.presheafFiber.map (CategoryTheory.toSheafify _ B.obj)) ≫
      μ Φ.sheafFiber ((etaleSheafify Λ X).obj A.obj) ((etaleSheafify Λ X).obj B.obj) ≫ Φ.sheafFiber.map ((etaleSheafificationAdj Λ X).counit.app A ⊗ₘ (etaleSheafificationAdj Λ X).counit.app B) =
      μ (Φ.sheafFiber (A := ModuleCat.{0} Λ)) A B := by
    rw [← μ_natural, tensorHom_comp_tensorHom_assoc, s3, s3, id_tensorHom_id, Category.id_comp]; rfl
  exact (t1.trans (congrArg _ (t2.trans t3))).symm
end EtaleDuality.B.EtalePointFiberMonoidal
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open EtaleDuality.B.SheafificationMonoidal
noncomputable section
namespace EtaleDuality.B.StalkMapComparison
variable (Λ : Type) [Field Λ]
attribute [local instance] EtaleCohomologyTheory.shMon underlyingPresheafLax
variable {X Y : SmallScheme₂}
open EtalePointFiberMonoidal
abbrev stalkMap (Φ : PtEt X) (U : X.Etale) (y : Φ.fiber.obj U) (F : Sh Λ X) :
    F.obj.obj (op U) ⟶ (Φ.sheafFiber (A := ModuleCat.{0} Λ)).obj F := Φ.toPresheafFiber U y F.obj
set_option backward.isDefEq.respectTransparency false in
theorem stalkMap_counit (Φ : PtEt X) (U : X.Etale) (y : Φ.fiber.obj U) {F : Sh Λ X} {M : ModuleCat.{0} Λ} (g : F ⟶ Φ.skyscraperSheaf M) :
    stalkMap Λ Φ U y F ≫ Φ.sheafFiber.map g ≫ Φ.skyscraperSheafAdjunction.counit.app M = g.hom.app (op U) ≫ Pi.π _ y := by
  have e := (Φ.skyscraperSheafAdjunction.homEquiv_counit (g := g)).symm
  have e2 := Φ.skyscraperSheafAdjunction_homEquiv_symm_apply g
  have e3 := Φ.toPresheafFiber_skyscraperPresheafHomEquiv_symm g.hom U y
  exact (congrArg (fun t : Φ.presheafFiber.obj F.obj ⟶ M => Φ.toPresheafFiber U y F.obj ≫ t) (e.trans e2)).trans e3
set_option backward.isDefEq.respectTransparency false in
theorem unit_π (Φ : PtEt X) (N : Sh Λ X) (V : X.Etale) (y : Φ.fiber.obj V) :
    (Φ.skyscraperSheafAdjunction.unit.app N).hom.app (op V) ≫ Pi.π _ y = stalkMap Λ Φ V y N := by
  have e := Φ.skyscraperSheafAdjunction.homEquiv_id N
  have e2 := Φ.skyscraperSheafAdjunction_homEquiv_apply_hom (𝟙 (Φ.presheafFiber.obj N.obj))
  have e3 := Φ.skyscraperPresheafHomEquiv_app_π (𝟙 (Φ.presheafFiber.obj N.obj)) V y
  rw [← e]
  exact (congrArg (fun t => t.app (op V) ≫ Pi.π _ y) e2).trans (e3.trans (Category.comp_id _))

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem comap_germ_eq_unit_comp_stalkMap (f : X ⟶ Y) (Φ : PtEt X) [InitiallySmall.{0} (bcE f ⋙ Φ.fiber).Elements] (K : Sh Λ Y) (U : Y.Etale)
    (x : (Φ.comap (bcE f) (etaleBaseChange_coverPreserving f)).fiber.obj U) :
    stalkMap Λ (Φ.comap (bcE f) (etaleBaseChange_coverPreserving f)) U x K ≫ (Φ.sheafFiberComapIso (bcE f) (etaleBaseChange_coverPreserving f) (ModuleCat.{0} Λ)).hom.app K =
    ((etalePullbackPushAdj Λ f).unit.app K).hom.app (op U) ≫ stalkMap Λ Φ ((bcE f).obj U) x ((pb Λ f).obj K) := by
  rw [GrothendieckTopology.Point.sheafFiberComapIso_hom_app, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, stalkMap_counit]
  show ((etalePullbackPushAdj Λ f).unit.app K).hom.app (op U) ≫ ((Φ.skyscraperSheafAdjunction.unit.app ((pb Λ f).obj K)).hom.app (op ((bcE f).obj U)) ≫ 𝟙 _) ≫ Pi.π _ x = _
  rw [Category.comp_id, unit_π]

@[reassoc]
theorem cmp_app (f : X ⟶ Y) (K L : Sh Λ Y) (U : Y.Etale) :
    (μ (etaleUnderlyingPresheaf Λ Y) K L).app (op U) ≫ ((etalePullbackPushAdj Λ f).unit.app (K ⊗ L)).hom.app (op U) ≫
      (pullbackTensorComparison Λ f K L).hom.app (op ((bcE f).obj U)) =
    (((etalePullbackPushAdj Λ f).unit.app K).hom.app (op U) ⊗ₘ ((etalePullbackPushAdj Λ f).unit.app L).hom.app (op U)) ≫
      (μ (etaleUnderlyingPresheaf Λ X) ((pb Λ f).obj K) ((pb Λ f).obj L)).app (op ((bcE f).obj U)) := by
  have h1 : (etalePullbackPushAdj Λ f).unit.app (K ⊗ L) ≫ (push Λ f).map (pullbackTensorComparison Λ f K L) =
      ((etalePullbackPushAdj Λ f).unit.app K ⊗ₘ (etalePullbackPushAdj Λ f).unit.app L) ≫ laxPush Λ f _ _ := by
    exact ((etalePullbackPushAdj Λ f).homEquiv_unit _ _ _).symm.trans (((etalePullbackPushAdj Λ f).homEquiv _ _).apply_symm_apply _)
  have h2 := congrArg (fun t => μ (etaleUnderlyingPresheaf Λ Y) K L ≫ (etaleUnderlyingPresheaf Λ Y).map t) h1
  simp only [Functor.map_comp] at h2
  have h4 := PushforwardLaxMonoidal.underlyingPresheaf_mu_laxPush Λ f ((pb Λ f).obj K) ((pb Λ f).obj L)
  rw [← μ_natural_assoc] at h2
  erw [h4] at h2
  exact NatTrans.congr_app h2 (op U)
end EtaleDuality.B.StalkMapComparison
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open EtaleDuality.B.SheafificationMonoidal
noncomputable section
namespace EtaleDuality.B.NVFBS2g3
variable (Λ : Type) [Field Λ]
attribute [local instance] EtaleCohomologyTheory.shMon underlyingPresheafLax
variable {X Y : SmallScheme₂}
open EtalePointFiberMonoidal StalkMapComparison
@[reassoc]
theorem stalkMap_nat (Φ : PtEt X) (U : X.Etale) (y : Φ.fiber.obj U) {A B : Sh Λ X} (g : A ⟶ B) :
    stalkMap Λ Φ U y A ≫ Φ.sheafFiber.map g = g.hom.app (op U) ≫ stalkMap Λ Φ U y B :=
  Φ.toPresheafFiber_naturality g.hom U y
@[reassoc]
theorem stalkMap_μ (Φ : PtEt X) (U : X.Etale) (y : Φ.fiber.obj U) (A B : Sh Λ X) :
    (stalkMap Λ Φ U y A ⊗ₘ stalkMap Λ Φ U y B) ≫ μ (Φ.sheafFiber (A := ModuleCat.{0} Λ)) A B =
    (μ (etaleUnderlyingPresheaf Λ X) A B).app (op U) ≫ stalkMap Λ Φ U y (A ⊗ B) :=
  (toPresheafFiber_mu Λ Φ A B U y).trans (Φ.toPresheafFiber_naturality _ U y)
theorem ext_fib (Φ : PtEt X) {A B : Sh Λ X} {T : ModuleCat.{0} Λ}
    (u v : (Φ.sheafFiber (A := ModuleCat.{0} Λ)).obj A ⊗ Φ.sheafFiber.obj B ⟶ T)
    (h : ∀ U y, (stalkMap Λ Φ U y A ⊗ₘ stalkMap Λ Φ U y B) ≫ u = (stalkMap Λ Φ U y A ⊗ₘ stalkMap Λ Φ U y B) ≫ v) : u = v := by
  have e0 : ∀ U y, Φ.toPresheafFiber U y (A.obj ⊗ B.obj) ≫ inv (μ Φ.presheafFiber A.obj B.obj) =
      Φ.toPresheafFiber U y A.obj ⊗ₘ Φ.toPresheafFiber U y B.obj := by
    intro U y; exact (IsIso.comp_inv_eq _).2 (Φ.tensorHom_comp_toPresheafFiber_μ U y A.obj B.obj).symm
  have k : inv (μ (Φ.presheafFiber (A := ModuleCat.{0} Λ)) A.obj B.obj) ≫ u = inv (μ Φ.presheafFiber A.obj B.obj) ≫ v := by
    apply Φ.presheafFiber_hom_ext
    intro U y
    exact ((reassoc_of% (e0 U y)) u).trans ((h U y).trans ((reassoc_of% (e0 U y)) v).symm)
  have k2 := congrArg (fun t => μ (Φ.presheafFiber (A := ModuleCat.{0} Λ)) A.obj B.obj ≫ t) k
  exact (IsIso.hom_inv_id_assoc (μ (Φ.presheafFiber (A := ModuleCat.{0} Λ)) A.obj B.obj) u).symm.trans
    (k2.trans (IsIso.hom_inv_id_assoc (μ (Φ.presheafFiber (A := ModuleCat.{0} Λ)) A.obj B.obj) v))

abbrev comapPt (f : X ⟶ Y) (Φ : PtEt X) [InitiallySmall.{0} (bcE f ⋙ Φ.fiber).Elements] : PtEt Y :=
  Φ.comap (bcE f) (etaleBaseChange_coverPreserving f)
abbrev comapIso (f : X ⟶ Y) (Φ : PtEt X) [InitiallySmall.{0} (bcE f ⋙ Φ.fiber).Elements] :=
  Φ.sheafFiberComapIso (bcE f) (etaleBaseChange_coverPreserving f) (ModuleCat.{0} Λ)
set_option backward.isDefEq.respectTransparency false in
theorem keyEq (f : X ⟶ Y) (Φ : PtEt X) [InitiallySmall.{0} (bcE f ⋙ Φ.fiber).Elements] (K L : Sh Λ Y) :
    μ ((comapPt f Φ).sheafFiber (A := ModuleCat.{0} Λ)) K L ≫ (comapIso Λ f Φ).hom.app (K ⊗ L) ≫
      Φ.sheafFiber.map (pullbackTensorComparison Λ f K L) =
    ((comapIso Λ f Φ).hom.app K ⊗ₘ (comapIso Λ f Φ).hom.app L) ≫ μ Φ.sheafFiber ((pb Λ f).obj K) ((pb Λ f).obj L) := by
  apply ext_fib Λ (comapPt f Φ)
  intro U y
  calc _ = (μ (etaleUnderlyingPresheaf Λ Y) K L).app (op U) ≫ stalkMap Λ (comapPt f Φ) U y (K ⊗ L) ≫ (comapIso Λ f Φ).hom.app (K ⊗ L) ≫
          Φ.sheafFiber.map (pullbackTensorComparison Λ f K L) := stalkMap_μ_assoc Λ (comapPt f Φ) U y K L _
    _ = (μ (etaleUnderlyingPresheaf Λ Y) K L).app (op U) ≫ ((etalePullbackPushAdj Λ f).unit.app (K ⊗ L)).hom.app (op U) ≫
          stalkMap Λ Φ ((bcE f).obj U) y ((pb Λ f).obj (K ⊗ L)) ≫ Φ.sheafFiber.map (pullbackTensorComparison Λ f K L) :=
        congrArg _ (comap_germ_eq_unit_comp_stalkMap_assoc Λ f Φ (K ⊗ L) U y _)
    _ = (μ (etaleUnderlyingPresheaf Λ Y) K L).app (op U) ≫ ((etalePullbackPushAdj Λ f).unit.app (K ⊗ L)).hom.app (op U) ≫
          (pullbackTensorComparison Λ f K L).hom.app (op ((bcE f).obj U)) ≫ stalkMap Λ Φ ((bcE f).obj U) y ((pb Λ f).obj K ⊗ (pb Λ f).obj L) :=
        congrArg _ (congrArg _ (stalkMap_nat Λ Φ ((bcE f).obj U) y (pullbackTensorComparison Λ f K L)))
    _ = (((etalePullbackPushAdj Λ f).unit.app K).hom.app (op U) ⊗ₘ ((etalePullbackPushAdj Λ f).unit.app L).hom.app (op U)) ≫
          (μ (etaleUnderlyingPresheaf Λ X) ((pb Λ f).obj K) ((pb Λ f).obj L)).app (op ((bcE f).obj U)) ≫
          stalkMap Λ Φ ((bcE f).obj U) y ((pb Λ f).obj K ⊗ (pb Λ f).obj L) := cmp_app_assoc Λ f K L U _
    _ = (((etalePullbackPushAdj Λ f).unit.app K).hom.app (op U) ⊗ₘ ((etalePullbackPushAdj Λ f).unit.app L).hom.app (op U)) ≫
          (stalkMap Λ Φ ((bcE f).obj U) y ((pb Λ f).obj K) ⊗ₘ stalkMap Λ Φ ((bcE f).obj U) y ((pb Λ f).obj L)) ≫
          μ Φ.sheafFiber ((pb Λ f).obj K) ((pb Λ f).obj L) :=
        congrArg _ (stalkMap_μ Λ Φ ((bcE f).obj U) y _ _).symm
    _ = ((((etalePullbackPushAdj Λ f).unit.app K).hom.app (op U) ≫ stalkMap Λ Φ ((bcE f).obj U) y ((pb Λ f).obj K)) ⊗ₘ
          (((etalePullbackPushAdj Λ f).unit.app L).hom.app (op U) ≫ stalkMap Λ Φ ((bcE f).obj U) y ((pb Λ f).obj L))) ≫
          μ Φ.sheafFiber ((pb Λ f).obj K) ((pb Λ f).obj L) := tensorHom_comp_tensorHom_assoc _ _ _ _ _
    _ = ((stalkMap Λ (comapPt f Φ) U y K ≫ (comapIso Λ f Φ).hom.app K) ⊗ₘ (stalkMap Λ (comapPt f Φ) U y L ≫ (comapIso Λ f Φ).hom.app L)) ≫
          μ Φ.sheafFiber ((pb Λ f).obj K) ((pb Λ f).obj L) :=
        congrArg (· ≫ _) (congrArg₂ (· ⊗ₘ ·) (comap_germ_eq_unit_comp_stalkMap Λ f Φ K U y).symm (comap_germ_eq_unit_comp_stalkMap Λ f Φ L U y).symm)
    _ = _ := (tensorHom_comp_tensorHom_assoc _ _ _ _ _).symm
theorem fib_iso (f : X ⟶ Y) (Φ : PtEt X) [InitiallySmall.{0} (bcE f ⋙ Φ.fiber).Elements] (K L : Sh Λ Y) :
    IsIso ((Φ.sheafFiber (A := ModuleCat.{0} Λ)).map (pullbackTensorComparison Λ f K L)) := by
  have i1 : IsIso (μ (Φ.sheafFiber (A := ModuleCat.{0} Λ)) ((pb Λ f).obj K) ((pb Λ f).obj L)) :=
    (Functor.Monoidal.μIso Φ.sheafFiber _ _).isIso_hom
  have i2 : IsIso (μ ((comapPt f Φ).sheafFiber (A := ModuleCat.{0} Λ)) K L) :=
    (Functor.Monoidal.μIso (comapPt f Φ).sheafFiber _ _).isIso_hom
  have i3 : IsIso ((comapIso Λ f Φ).hom.app K) := inferInstance
  have i4 : IsIso ((comapIso Λ f Φ).hom.app L) := inferInstance
  have i5 : IsIso ((comapIso Λ f Φ).hom.app (K ⊗ L)) := inferInstance
  have i6 : IsIso ((comapIso Λ f Φ).hom.app K ⊗ₘ (comapIso Λ f Φ).hom.app L) := inferInstance
  have h := IsIso.comp_isIso' i6 i1
  rw [← keyEq Λ f Φ K L] at h
  have h2 := @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ i2 h
  exact @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ i5 h2
end EtaleDuality.B.NVFBS2g3
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory MonoidalCategory
noncomputable section
namespace EtaleDuality.B.PullbackTensorIso
attribute [local instance] EtaleCohomologyTheory.shMon
theorem iso (Λ : Type) [Field Λ] : ∀ {X Y : SmallScheme₂} (f : X ⟶ Y) (K L : Sh Λ Y), IsIso (SheafificationMonoidal.pullbackTensorComparison Λ f K L) := by
  intro X Y f K L
  refine @JointlyReflectIsomorphisms.isIso _ _ _ _ _ _ (pts_jointly Λ X) _ _ _ (fun Φ => ?_)
  obtain ⟨_, ⟨s⟩⟩ := Φ
  exact NVFBS2g3.fib_iso Λ f _ K L
end EtaleDuality.B.PullbackTensorIso
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open EtaleDuality.B.SheafTensorSymmetric EtaleDuality.B.SheafificationMonoidal EtaleDuality.B.PushforwardLaxMonoidal EtaleDuality.B.PullbackOplaxMonoidal EtaleDuality.B.SheafTensorSystem
noncomputable section
namespace EtaleDuality.B.PullbackUnitComparison
variable (Λ : Type) [Field Λ]
attribute [local instance] EtaleCohomologyTheory.shMon underlyingPresheafLax
variable {X Y : SmallScheme₂}
theorem ext_one {A S : Sh Λ X} (u v : A ⊗ 𝟙_ _ ⟶ S)
    (h : ((etaleUnderlyingPresheaf Λ X).obj A ◁ ε (etaleUnderlyingPresheaf Λ X)) ≫ μ (etaleUnderlyingPresheaf Λ X) A (𝟙_ _) ≫ (etaleUnderlyingPresheaf Λ X).map u =
      ((etaleUnderlyingPresheaf Λ X).obj A ◁ ε (etaleUnderlyingPresheaf Λ X)) ≫ μ (etaleUnderlyingPresheaf Λ X) A (𝟙_ _) ≫ (etaleUnderlyingPresheaf Λ X).map v) : u = v := by
  have k : ∀ w : A ⊗ 𝟙_ _ ⟶ S, (ρ_ ((etaleUnderlyingPresheaf Λ X).obj A)).hom ≫ (etaleUnderlyingPresheaf Λ X).map ((ρ_ A).inv ≫ w) =
      ((etaleUnderlyingPresheaf Λ X).obj A ◁ ε (etaleUnderlyingPresheaf Λ X)) ≫ μ (etaleUnderlyingPresheaf Λ X) A (𝟙_ _) ≫ (etaleUnderlyingPresheaf Λ X).map w := fun w => by
    rw [Functor.LaxMonoidal.right_unitality, Functor.map_comp]; simp only [Category.assoc, ← Functor.map_comp_assoc, Iso.hom_inv_id]
    simp
  rw [← k, ← k, cancel_epi] at h
  have h2 := (etaleUnderlyingPresheaf Λ X).map_injective h
  rwa [cancel_epi] at h2
theorem eps_one : ε (etaleUnderlyingPresheaf Λ X) ≫ (etaleUnderlyingPresheaf Λ X).map (EtaleCohomologyTheory.shOne Λ X).hom = (etaleSheafificationAdj Λ X).unit.app (𝟙_ _) := by
  have e : η (etaleSheafify Λ X) ≫ (EtaleCohomologyTheory.shOne Λ X).hom = 𝟙 _ := by
    show η (etaleSheafify Λ X) ≫ (Functor.Monoidal.εIso (etaleSheafify Λ X)).hom ≫ (etaleSheafify Λ X).map (𝟙 (𝟙_ ((X.Etale)ᵒᵖ ⥤ ModuleCat.{0} Λ))) = 𝟙 _
    rw [(etaleSheafify Λ X).map_id, Category.comp_id, Functor.Monoidal.εIso_hom, Functor.Monoidal.η_ε]
  rw [Adjunction.rightAdjointLaxMonoidal_ε, Adjunction.homEquiv_unit, Category.assoc, ← Functor.map_comp, e]
  exact Category.comp_id _
theorem laxPush_ρ (f : X ⟶ Y) (e : 𝟙_ (Sh Λ Y) ⟶ (push Λ f).obj (𝟙_ _))
    (he : ε (etaleUnderlyingPresheaf Λ Y) ≫ (etaleUnderlyingPresheaf Λ Y).map e = Functor.whiskerLeft (bcE f).op (ε (etaleUnderlyingPresheaf Λ X))) (F : Sh Λ X) :
    ((push Λ f).obj F ◁ e) ≫ laxPush Λ f F (𝟙_ _) ≫ (push Λ f).map (ρ_ F).hom = (ρ_ _).hom := by
  apply ext_one
  rw [← Functor.LaxMonoidal.right_unitality (etaleUnderlyingPresheaf Λ Y)]
  simp only [Functor.map_comp]
  rw [← μ_natural_right_assoc (etaleUnderlyingPresheaf Λ Y), reassoc_of% (underlyingPresheaf_mu_laxPush Λ f F (𝟙_ _)), ← MonoidalCategory.whiskerLeft_comp_assoc, he]
  ext U : 2
  have := NatTrans.congr_app (Functor.LaxMonoidal.right_unitality (etaleUnderlyingPresheaf Λ X) F) (op ((bcE f).obj U.unop))
  exact this.symm
theorem const_ext {M : ModuleCat.{0} Λ} {P : (X.Etale)ᵒᵖ ⥤ ModuleCat.{0} Λ} (α β : (Functor.const _).obj M ⟶ P)
    (h : α.app (op (top X)) = β.app (op (top X))) : α = β := by
  ext ⟨V⟩ : 2
  have ha := α.naturality ((topTerm X).from V).op
  have hb := β.naturality ((topTerm X).from V).op
  simp only [Functor.const_obj_map] at ha hb
  rw [h] at ha
  exact (Category.id_comp _).symm.trans (ha.trans (hb.symm.trans (Category.id_comp _)))
theorem cstAdj_unit (M : ModuleCat.{0} Λ) :
    (cstAdj Λ X).unit.app M = ((etaleSheafificationAdj Λ X).unit.app ((Functor.const _).obj M)).app (op (top X)) := by
  simp [cstAdj, constantSheafAdj, Adjunction.comp_unit_app]
  rfl
theorem unit_cst (f : X ⟶ Y) : (etaleSheafificationAdj Λ Y).unit.app ((Functor.const _).obj (ModuleCat.of Λ Λ)) ≫
    (etaleUnderlyingPresheaf Λ Y).map ((etalePullbackPushAdj Λ f).unit.app (one Λ Y) ≫ (push Λ f).map ((constantSheafPullbackIso Λ f).hom.app (ModuleCat.of Λ Λ))) =
    Functor.whiskerLeft (bcE f).op ((etaleSheafificationAdj Λ X).unit.app ((Functor.const _).obj (ModuleCat.of Λ Λ))) := by
  apply const_ext
  have h := unit_conjugateEquiv (cstAdj Λ X) ((cstAdj Λ Y).comp (etalePullbackPushAdj Λ f)) (constantSheafPullbackIso Λ f).hom (ModuleCat.of Λ Λ)
  rw [conj_constantSheafPullbackIso, pushΓ_inv_app] at h
  have n := ((etaleSheafificationAdj Λ X).unit.app ((Functor.const _).obj (ModuleCat.of Λ Λ))).naturality (etaleBaseChangeTopIso f).hom.op
  rw [cstAdj_unit] at h
  calc _ = ((cstAdj Λ Y).comp (etalePullbackPushAdj Λ f)).unit.app (ModuleCat.of Λ Λ) ≫
      (push Λ f ⋙ Γ' Λ Y).map ((constantSheafPullbackIso Λ f).hom.app (ModuleCat.of Λ Λ)) := by
        rw [Adjunction.comp_unit_app, cstAdj_unit]; rfl
    _ = _ := h.symm
    _ = _ := by
        refine n.symm.trans ?_
        exact Category.id_comp _
def unitCmp (f : X ⟶ Y) : 𝟙_ (Sh Λ Y) ⟶ (push Λ f).obj (𝟙_ _) :=
  (EtaleCohomologyTheory.shOne Λ Y).hom ≫ (etalePullbackPushAdj Λ f).unit.app (one Λ Y) ≫
    (push Λ f).map ((constantSheafPullbackIso Λ f).hom.app (ModuleCat.of Λ Λ) ≫ (EtaleCohomologyTheory.shOne Λ X).inv)
theorem unitCmp_spec (f : X ⟶ Y) :
    ε (etaleUnderlyingPresheaf Λ Y) ≫ (etaleUnderlyingPresheaf Λ Y).map (unitCmp Λ f) = Functor.whiskerLeft (bcE f).op (ε (etaleUnderlyingPresheaf Λ X)) := by
  have e1 : ε (etaleUnderlyingPresheaf Λ X) = (etaleSheafificationAdj Λ X).unit.app (𝟙_ _) ≫ (etaleUnderlyingPresheaf Λ X).map (EtaleCohomologyTheory.shOne Λ X).inv :=
    (Iso.eq_comp_inv ((etaleUnderlyingPresheaf Λ X).mapIso (EtaleCohomologyTheory.shOne Λ X))).2 (eps_one Λ)
  rw [unitCmp, Functor.map_comp, reassoc_of% (eps_one Λ (X := Y)), e1, Functor.whiskerLeft_comp,
    Functor.map_comp (push Λ f), ← Category.assoc ((etalePullbackPushAdj Λ f).unit.app (one Λ Y)), Functor.map_comp (etaleUnderlyingPresheaf Λ Y) (_ ≫ _)]
  have h2 := unit_cst Λ f
  exact (reassoc_of% h2) ((etaleUnderlyingPresheaf Λ Y).map ((push Λ f).map (EtaleCohomologyTheory.shOne Λ X).inv))
theorem unit : ∀ {X Y : SmallScheme₂} (f : X ⟶ Y) (K : Sh Λ Y),
    SheafificationMonoidal.pullbackTensorComparison Λ f K (one Λ Y) ≫ ((pb Λ f).obj K ◁ (constantSheafPullbackIso Λ f).hom.app _) ≫ (sheafRightUnitor Λ _).hom =
      (pb Λ f).map (sheafRightUnitor Λ K).hom := by
  intro X Y f K
  apply ((etalePullbackPushAdj Λ f).homEquiv _ _).injective
  simp only [Adjunction.homEquiv_unit, Functor.map_comp]
  rw [reassoc_of% (δ_spec Λ f K (one Λ Y)), Adjunction.unit_naturality]
  simp only [sheafRightUnitor, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, Functor.map_comp]
  rw [← reassoc_of% (m_nat₂ Λ f _ ((constantSheafPullbackIso Λ f).hom.app (ModuleCat.of Λ Λ))), ← reassoc_of% (m_nat₂ Λ f _ (EtaleCohomologyTheory.shOne Λ X).inv)]
  have k : ((etalePullbackPushAdj Λ f).unit.app K ⊗ₘ (etalePullbackPushAdj Λ f).unit.app (one Λ Y)) ≫
      (_ ◁ (push Λ f).map ((constantSheafPullbackIso Λ f).hom.app (ModuleCat.of Λ Λ))) ≫ (_ ◁ (push Λ f).map (EtaleCohomologyTheory.shOne Λ X).inv) =
      (K ◁ (EtaleCohomologyTheory.shOne Λ Y).inv) ≫ ((etalePullbackPushAdj Λ f).unit.app K ▷ _) ≫ (_ ◁ unitCmp Λ f) := by
    simp only [unitCmp, MonoidalCategory.tensorHom_def, MonoidalCategory.whiskerLeft_comp, Category.assoc, Functor.map_comp]
    rw [whisker_exchange_assoc]
    simp
  rw [reassoc_of% k, laxPush_ρ Λ f (unitCmp Λ f) (unitCmp_spec Λ f), MonoidalCategory.rightUnitor_naturality, Category.assoc]
end EtaleDuality.B.PullbackUnitComparison
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality.B
theorem sheafTensorStructureExists_holds (Λ : Type) [Field Λ] : SheafTensorStructureExists Λ := SheafTensorSystem.sheafTensorStructureExists_of Λ ⟨PullbackTensorIso.iso Λ, PullbackUnitComparison.unit Λ⟩
end EtaleDuality.B
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality.B.SkyscraperRestriction
variable {Λ : Type} [CommRing Λ] {X Y : SmallScheme₂} {Ω : Type} [Field Ω] [IsSepClosed Ω]

omit [Field Ω] [IsSepClosed Ω] in
lemma aux1 {A B C D : ModuleCat.{0} Λ} (a : A ⟶ B) (b : B ≅ C) (c : C ≅ D) : (a ≫ b.hom ≫ c.hom) ≫ c.inv ≫ b.inv = a := by simp
omit [Field Ω] [IsSepClosed Ω] in
lemma aux2 {A B C : ModuleCat.{0} Λ} (e : A ≅ B) (Q : A ⟶ C) (z : A) : (e.inv ≫ Q) (e.hom z) = Q z := by simp

lemma etaleBaseChangeFiberIso_left (f : X ⟶ Y) (x : Spec (.of Ω) ⟶ X) (V : Y.Etale)
    (e : (Scheme.pointSmallEtale x).fiber.obj ((bcE f).obj V)) :
    (((etaleBaseChangeFiberIso f x).hom.app V) e).left = e.left ≫ etaleBaseChangeFst f V := by
  have : ((etaleBaseChangeFiberIso f x).hom.app V) e = ((Over.mapPullbackAdj f).homEquiv (Over.mk x) ((Scheme.Etale.forget Y).obj V)).symm (𝟙 _ ≫ e ≫ 𝟙 _) := rfl
  rw [this]
  simp [Adjunction.homEquiv_counit]
  erw [Category.comp_id]
  rfl

theorem exists_T (s s' : Sp Ω ⟶ X) (hs : 𝟙 _ ≫ s = s') (G : Sh Λ X) :
    ∃ T : (stalk Λ s').obj G ≅ (Γ' Λ (Sp Ω)).obj ((pb Λ s).obj G),
      ∀ (V : X.Etale) (v : (Scheme.pointSmallEtale s').fiber.obj V) (h : v.left ≫ eh V = eh (top (Sp Ω)) ≫ s),
        (Scheme.pointSmallEtale s').toPresheafFiber V v G.obj ≫ T.hom = sec (𝟙 ((pb Λ s).obj G)) (W := top (Sp Ω)) v.left h := by
  subst hs
  refine ⟨(stalkPullbackIso₂ Λ s (𝟙 _)).symm.app G ≪≫ ((gammaStalk_3a Λ Ω).app _).symm, fun V v h => ?_⟩
  have key : sec (𝟙 ((pb Λ s).obj G)) (W := top (Sp Ω)) v.left h ≫ (gammaStalk_3a Λ Ω).hom.app _ ≫ (stalkPullbackIso₂ Λ s (𝟙 _)).hom.app G =
      (Scheme.pointSmallEtale (𝟙 _ ≫ s)).toPresheafFiber V v G.obj := by
    ext t
    have h1 := lb_germ_sec (Λ := Λ) s G (W := top (Sp Ω)) v.left h (𝟙 _) (Over.homMk (𝟙 _) rfl) t
    have h2 : ((gammaStalk_3a Λ Ω).hom.app ((pb Λ s).obj G)) (sec (𝟙 ((pb Λ s).obj G)) (W := top (Sp Ω)) v.left h t) =
      (Scheme.pointSmallEtale (𝟙 _)).toPresheafFiber (top (Sp Ω)) (Over.homMk (𝟙 _) rfl) ((pb Λ s).obj G).obj
        (sec (𝟙 _) (W := top (Sp Ω)) v.left h t) := rfl
    have h3 : (stalkPullbackIso₂ Λ s (𝟙 _)).hom.app G =
      ((Scheme.pointSmallEtale (𝟙 (Sp Ω))).sheafFiberComapIso (bcE s) (etaleBaseChange_coverPreserving s) (ModuleCat.{0} Λ)).inv.app G ≫
        ((comapIso s (𝟙 (Sp Ω))).inv.sheafFiber).app G := rfl
    set c := (Scheme.pointSmallEtale (𝟙 (Sp Ω))).fiber.map (etaleBaseChangeLift s (W := top (Sp Ω)) v.left h) (Over.homMk (𝟙 _) rfl) with hc
    have h4 : (comapIso s (𝟙 (Sp Ω))).inv.hom.app V c = v := by
      apply Over.OverMorphism.ext
      refine (etaleBaseChangeFiberIso_left s (𝟙 _) V c).trans ?_
      refine (Category.assoc _ _ _).trans ?_
      refine (Category.id_comp _).trans (etaleBaseChangeLift_fst s _ _)
    have h5 : ((Scheme.pointSmallEtale (𝟙 (Sp Ω))).comap (bcE s) (etaleBaseChange_coverPreserving s)).toPresheafFiber V c G.obj ≫
        ((comapIso s (𝟙 (Sp Ω))).inv.sheafFiber).app G =
        (Scheme.pointSmallEtale (𝟙 _ ≫ s)).toPresheafFiber V v G.obj := by
      rw [← h4]
      simp only [GrothendieckTopology.Point.Hom.presheafFiber, Functor.whiskerLeft_app]
      apply GrothendieckTopology.Point.toPresheafFiber_presheafFiberDesc
    have h8 := ConcreteCategory.congr_hom h5 t
    have h9 := aux2 (((Scheme.pointSmallEtale (𝟙 (Sp Ω))).sheafFiberComapIso (bcE s) (etaleBaseChange_coverPreserving s) (ModuleCat.{0} Λ)).app G)
      (((comapIso s (𝟙 (Sp Ω))).inv.sheafFiber).app G)
      (((Scheme.pointSmallEtale (𝟙 (Sp Ω))).comap (bcE s) (etaleBaseChange_coverPreserving s)).toPresheafFiber V c G.obj t)
    exact (congrArg ((stalkPullbackIso₂ Λ s (𝟙 _)).hom.app G) (h2.trans h1)).trans (h9.trans h8)
  rw [← key]
  exact aux1 _ ((gammaStalk_3a Λ Ω).app _) ((stalkPullbackIso₂ Λ s (𝟙 _)).app G)

section sky
variable {U : SmallScheme₂} (h : U ⟶ X) [Etale h] (Λ) (x : Spec (.of Ω) ⟶ X) (M : ModuleCat.{0} Λ)

lemma section_comp_pi_lift_eq_id : bY h Λ x M ≫ Pi.lift (aY h Λ x M) = 𝟙 _ := by
  apply Pi.hom_ext; intro y
  rw [Category.assoc, CompatibilityTheory.CategoryTheory.Limits.Pi.lift_π, Category.id_comp]
  apply Sheaf.hom_ext; ext W : 2
  apply Pi.hom_ext; intro s
  refine (Category.assoc _ _ _).trans ?_
  erw [CompatibilityTheory.CategoryTheory.Limits.Pi.lift_π]
  erw [CompatibilityTheory.CategoryTheory.Limits.Pi.lift_π]
  refine piπ_transport h Λ x M ?_ W.unop _ _ rfl
  exact Subtype.ext (Over.w s)

def skyscraperRestrictIso : RS h Λ x M ≅ EtaleCohomologyTheory.PS h Λ x M := ⟨Pi.lift (aY h Λ x M), bY h Λ x M, lift_aY_comp_bY_eq_id h Λ x M, section_comp_pi_lift_eq_id Λ h x M⟩
end sky
end EtaleDuality.B.SkyscraperRestriction
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality.B.SkyscraperGermAdjunction
open EtaleDuality.B.SkyscraperRestriction
variable {Λ : Type} [CommRing Λ] {U X : SmallScheme₂} {Ω : Type} [Field Ω] [IsSepClosed Ω]

section germ
variable {x : Spec (.of Ω) ⟶ X}
abbrev adj (Λ : Type) [CommRing Λ] (x : Spec (.of Ω) ⟶ X) :=
  (Scheme.pointSmallEtale x).skyscraperSheafAdjunction (A := ModuleCat.{0} Λ)

lemma germ_symm {F : Sh Λ X} {M : ModuleCat.{0} Λ} (g : F ⟶ (Scheme.pointSmallEtale x).skyscraperSheaf M)
    (W : X.Etale) (s : (Scheme.pointSmallEtale x).fiber.obj W) :
    (Scheme.pointSmallEtale x).toPresheafFiber W s F.obj ≫ ((adj Λ x).homEquiv F M).symm g =
      g.hom.app (op W) ≫ Pi.π _ s := by
  simp only [GrothendieckTopology.Point.skyscraperSheafAdjunction, Functor.FullyFaithful.homEquiv,
    Adjunction.mkOfHomEquiv_homEquiv]
  exact (Scheme.pointSmallEtale x).toPresheafFiber_skyscraperPresheafHomEquiv_symm g.hom W s

lemma germ_eqv {F : Sh Λ X} {M : ModuleCat.{0} Λ} (a : (Scheme.pointSmallEtale x).sheafFiber.obj F ⟶ M)
    (W : X.Etale) (s : (Scheme.pointSmallEtale x).fiber.obj W) :
    (((adj Λ x).homEquiv F M) a).hom.app (op W) ≫ Pi.π _ s =
      (Scheme.pointSmallEtale x).toPresheafFiber W s F.obj ≫ a := by
  simp only [GrothendieckTopology.Point.skyscraperSheafAdjunction, Functor.FullyFaithful.homEquiv,
    Adjunction.mkOfHomEquiv_homEquiv]
  exact (Scheme.pointSmallEtale x).skyscraperPresheafHomEquiv_app_π a W s
end germ

section iota
variable {h : U ⟶ X} [Etale h] {x : Spec (.of Ω) ⟶ X} {F : Sh Λ U} {N : Sh Λ X}

def liftStalkMap (d : F ⟶ (restr h Λ).obj N) (y : GeometricPointLift h x) :
    (Scheme.pointSmallEtale y.1).sheafFiber.obj F ⟶ (Scheme.pointSmallEtale x).sheafFiber.obj N :=
  ((adj Λ y.1).homEquiv _ _).symm (d ≫ (restr h Λ).map ((adj Λ x).unit.app N) ≫ aY h Λ x _ y)

lemma aY_hom_app_comp_pi {M : ModuleCat.{0} Λ} (y : GeometricPointLift h x) (W : U.Etale) (s : (Scheme.pointSmallEtale y.1).fiber.obj W) :
    (aY h Λ x M y).hom.app (op W) ≫ Pi.π _ s = Pi.π _ (fibUp s) :=
  CompatibilityTheory.CategoryTheory.Limits.Pi.lift_π _ _

lemma comp_π {M : ModuleCat.{0} Λ} (d : F ⟶ (restr h Λ).obj N) (b : N ⟶ (Scheme.pointSmallEtale x).skyscraperSheaf M)
    (y : GeometricPointLift h x) (W : U.Etale) (s : (Scheme.pointSmallEtale y.1).fiber.obj W) :
    (d ≫ (restr h Λ).map b ≫ aY h Λ x M y).hom.app (op W) ≫ Pi.π _ s =
      d.hom.app (op W) ≫ b.hom.app (op ((etMap h).obj W)) ≫ Pi.π _ (fibUp s) := by
  have e := aY_hom_app_comp_pi (Λ := Λ) (M := M) y W s
  change (d.hom.app (op W) ≫ b.hom.app (op ((etMap h).obj W)) ≫ (aY h Λ x M y).hom.app (op W)) ≫ Pi.π _ s = _
  exact (Category.assoc _ _ _).trans (congrArg (d.hom.app (op W) ≫ ·)
    ((Category.assoc _ _ _).trans (congrArg (b.hom.app (op ((etMap h).obj W)) ≫ ·) e)))

lemma germ_liftStalkMap (d : F ⟶ (restr h Λ).obj N) (y : GeometricPointLift h x) (W : U.Etale)
    (s : (Scheme.pointSmallEtale y.1).fiber.obj W) :
    (Scheme.pointSmallEtale y.1).toPresheafFiber W s F.obj ≫ liftStalkMap d y =
      d.hom.app (op W) ≫ (Scheme.pointSmallEtale x).toPresheafFiber ((etMap h).obj W) (fibUp s) N.obj := by
  rw [liftStalkMap, germ_symm, comp_π]
  have e := germ_eqv (Λ := Λ) (F := N) (𝟙 _) ((etMap h).obj W) (fibUp s)
  rw [Adjunction.homEquiv_id] at e
  exact congrArg (d.hom.app (op W) ≫ ·) (e.trans (Category.comp_id _))

lemma liftStalkMap_comp (d : F ⟶ (restr h Λ).obj N) (y : GeometricPointLift h x) {M : ModuleCat.{0} Λ}
    (a : (Scheme.pointSmallEtale x).sheafFiber.obj N ⟶ M) :
    liftStalkMap d y ≫ a = ((adj Λ y.1).homEquiv _ _).symm
      (d ≫ (restr h Λ).map ((adj Λ x).homEquiv _ _ a) ≫ aY h Λ x _ y) := by
  refine GrothendieckTopology.Point.presheafFiber_hom_ext _ fun W s => ?_
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ a) (germ_liftStalkMap d y W s))).trans ?_
  refine Eq.trans ?_ (germ_symm _ W s).symm
  rw [comp_π]
  exact (Category.assoc _ _ _).trans (congrArg (d.hom.app (op W) ≫ ·) (germ_eqv a _ (fibUp s)).symm)

theorem liftStalkMap_comp_bijective (d : F ⟶ (restr h Λ).obj N)
    (hd : ∀ G : Sh Λ X, Function.Bijective fun b : N ⟶ G => d ≫ (restr h Λ).map b) (M : ModuleCat.{0} Λ) :
    Function.Bijective fun a : (Scheme.pointSmallEtale x).sheafFiber.obj N ⟶ M => fun y : GeometricPointLift h x => liftStalkMap d y ≫ a := by
  constructor
  · intro a a' e
    have e1 : ∀ y : GeometricPointLift h x, (d ≫ (restr h Λ).map ((adj Λ x).homEquiv _ _ a)) ≫ aY h Λ x M y =
        (d ≫ (restr h Λ).map ((adj Λ x).homEquiv _ _ a')) ≫ aY h Λ x M y := fun y => by
      have := congrFun e y
      simp only [liftStalkMap_comp] at this
      simpa using ((adj Λ y.1).homEquiv _ _).symm.injective this
    have e2 : (d ≫ (restr h Λ).map ((adj Λ x).homEquiv _ _ a)) ≫ (skyscraperRestrictIso Λ h x M).hom =
        (d ≫ (restr h Λ).map ((adj Λ x).homEquiv _ _ a')) ≫ (skyscraperRestrictIso Λ h x M).hom := by
      refine Pi.hom_ext _ _ fun y => ?_
      simpa [skyscraperRestrictIso] using e1 y
    exact ((adj Λ x).homEquiv _ _).injective ((hd _).1 ((Iso.cancel_iso_hom_right _ _ (skyscraperRestrictIso Λ h x M)).1 e2))
  · intro g
    obtain ⟨b, hb⟩ := (hd _).2 (Pi.lift (fun y : GeometricPointLift h x => (adj Λ y.1).homEquiv _ _ (g y)) ≫ (skyscraperRestrictIso Λ h x M).inv)
    refine ⟨((adj Λ x).homEquiv _ _).symm b, funext fun y => ?_⟩
    simp only [liftStalkMap_comp, Equiv.apply_symm_apply]
    have hb' : d ≫ (restr h Λ).map b = _ := hb
    rw [← Category.assoc, hb', Equiv.symm_apply_eq, Category.assoc]
    have : (skyscraperRestrictIso Λ h x M).inv ≫ aY h Λ x M y = Pi.π _ y := by
      rw [Iso.inv_comp_eq]; simp [skyscraperRestrictIso]
    rw [this]; simp
end iota
end EtaleDuality.B.SkyscraperGermAdjunction
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality.B.StalkCoproductOverLifts
open EtaleDuality.B.SkyscraperRestriction EtaleDuality.B.SkyscraperGermAdjunction
variable {Λ : Type} [CommRing Λ] {U X : SmallScheme₂} {Ω : Type} [Field Ω] [IsSepClosed Ω]

omit [Field Ω] [IsSepClosed Ω] in
lemma aux3 {A B C : ModuleCat.{0} Λ} (ε : A ⟶ B) (g : B ⟶ A) (g' : A ⟶ B) (h0 : g ≫ g' = 𝟙 _) (h3 : ε ≫ g = 𝟙 _)
    (S : B ⟶ C) (S' : A ⟶ C) (h1 : ε ≫ S = S') : S = g ≫ S' := by
  have : ε = g' := by
    calc ε = ε ≫ g ≫ g' := by rw [h0, Category.comp_id]
      _ = g' := by rw [← Category.assoc, h3, Category.id_comp]
  subst this
  rw [← h1, ← Category.assoc, h0, Category.id_comp]

lemma aux4 {C : Type*} [Category* C] {A B : C} (e : A ≅ B) : e.inv ≫ 𝟙 _ ≫ e.hom = 𝟙 _ := by simp

omit [Field Ω] [IsSepClosed Ω] in
lemma aux5 {A B C D E : ModuleCat.{0} Λ} (a : A ⟶ B) (b : B ⟶ C) (c : C ⟶ D) (e : D ⟶ E) :
    a ≫ b ≫ c ≫ e = ((a ≫ b) ≫ c) ≫ e := by simp

lemma aux6 {C : Type*} [Category* C] {A B D E Z : C} (t : A ⟶ B) (i : B ⟶ E) (j : A ⟶ D) (w : D ⟶ E)
    (hs : t ≫ i = j ≫ w) (a b : E ⟶ Z) (hab : i ≫ a = i ≫ b) : j ≫ w ≫ a = j ≫ w ≫ b := by
  rw [← Category.assoc, ← hs, Category.assoc, hab, ← Category.assoc, hs, Category.assoc]

lemma aux7 {C : Type*} [Category* C] {A B D E Z : C} (t : A ≅ B) (i : B ⟶ E) (j : A ⟶ D) (w : D ≅ E)
    (hs : t.hom ≫ i = j ≫ w.hom) (a : D ⟶ Z) (g : B ⟶ Z) (ha : j ≫ a = t.hom ≫ g) : i ≫ w.inv ≫ a = g := by
  have : i = t.inv ≫ j ≫ w.hom := by rw [Iso.eq_inv_comp]; exact hs
  rw [this]; simp [ha]

section et
variable (h : U ⟶ X) [Etale h]

lemma etalePullbackIsoRestrict_unit (N : Sh Λ X) :
    (etalePullbackPushAdj Λ h).homEquiv _ _ ((etalePullbackIsoRestrict h Λ).hom.app N) = (restrAdj h Λ).unit.app N := by
  rw [Adjunction.homEquiv_unit]
  exact Adjunction.unit_leftAdjointUniq_hom_app _ _ _

lemma sec_etalePullbackIsoRestrict (N : Sh Λ X) (W : U.Etale) (e : 𝟙 W.left ≫ eh ((etMap h).obj W) = eh W ≫ h) :
    sec (𝟙 ((pb Λ h).obj N)) (W := W) (V := (etMap h).obj W) (𝟙 _) e ≫ ((etalePullbackIsoRestrict h Λ).hom.app N).hom.app (op W) = 𝟙 _ := by
  have hp := sec_post (f := h) (W := W) (V := (etMap h).obj W) (G := N) (F := (pb Λ h).obj N) (F' := (restr h Λ).obj N)
    (𝟙 _) ((etalePullbackIsoRestrict h Λ).hom.app N) (𝟙 _) e
  rw [Category.id_comp] at hp
  refine hp.symm.trans ?_
  have hq := congrArg (fun t => t.hom.app (op ((etMap h).obj W))) (etalePullbackIsoRestrict_unit (Λ := Λ) h N)
  refine (congrArg (· ≫ ((restr h Λ).obj N).obj.map (etaleBaseChangeLift h (W := W) (V := (etMap h).obj W) (𝟙 _) e).op) hq).trans ?_
  change N.obj.map ((etAdj h).counit.app ((etMap h).obj W)).op ≫ N.obj.map ((etMap h).map (etaleBaseChangeLift h (W := W) (V := (etMap h).obj W) (𝟙 _) e)).op = _
  rw [← N.obj.map_comp, ← op_comp]
  have : (etMap h).map (etaleBaseChangeLift h (W := W) (V := (etMap h).obj W) (𝟙 _) e) ≫ (etAdj h).counit.app ((etMap h).obj W) = 𝟙 _ := by
    apply e_ext
    change (etaleBaseChangeLift h (W := W) (V := (etMap h).obj W) (𝟙 _) e).left ≫ (𝟙 _ ≫ etaleBaseChangeFst h ((etMap h).obj W)) = 𝟙 _
    rw [Category.id_comp]
    exact etaleBaseChangeLift_fst h _ _
  rw [this]; simp

omit [IsSepClosed Ω] in
lemma sec_cmp {y : Sp Ω ⟶ U} {x : Sp Ω ⟶ X} (hy : y ≫ h = x) (N : Sh Λ X) (W : U.Etale) (b : Sp Ω ⟶ W.left)
    (hb : b ≫ eh W = eh (top (Sp Ω)) ≫ y) (hb' : b ≫ eh ((etMap h).obj W) = eh (top (Sp Ω)) ≫ x) :
    sec ((pbComp Λ y h x hy).hom.app N) (W := top (Sp Ω)) (V := W) b hb =
      ((etalePullbackIsoRestrict h Λ).hom.app N).hom.app (op W) ≫ sec (𝟙 ((pb Λ x).obj N)) (W := top (Sp Ω)) (V := (etMap h).obj W) b hb' := by
  have e : 𝟙 W.left ≫ eh ((etMap h).obj W) = eh W ≫ h := Category.id_comp _
  have h1 := sec_comp (f := y) (g := h) (H := N) (G := (pb Λ h).obj N) (F := (pb Λ x).obj N) (W := top (Sp Ω)) (V := W)
    (U := (etMap h).obj W) ((pbComp Λ y h x hy).hom.app N) (𝟙 _) hy b hb (𝟙 _) e b hb' (Category.comp_id _)
  have h2 : (pbComp Λ y h x hy).inv.app N ≫ (pb Λ y).map (𝟙 _) ≫ (pbComp Λ y h x hy).hom.app N = 𝟙 _ := by
    rw [CategoryTheory.Functor.map_id]
    exact aux4 ((pbComp Λ y h x hy).app N)
  rw [h2] at h1
  have h3 := sec_etalePullbackIsoRestrict (Λ := Λ) h N W e
  have h0 := congrArg (fun t => t.hom.app (op W)) ((etalePullbackIsoRestrict h Λ).hom_inv_id_app N)
  exact aux3 _ _ ((((etalePullbackIsoRestrict h Λ).inv.app N).hom.app (op W))) h0 h3 _ _ h1
end et

section sq
variable {h : U ⟶ X} [Etale h] {x : Sp Ω ⟶ X} {F : Sh Λ U} {N : Sh Λ X}

theorem square (u : F ⟶ (pb Λ h).obj N) (y : GeometricPointLift h x)
    (Ty : (stalk Λ y.1).obj F ≅ (Γ' Λ (Sp Ω)).obj ((pb Λ y.1).obj F))
    (hTy : ∀ (V : U.Etale) (v : (Scheme.pointSmallEtale y.1).fiber.obj V) (e : v.left ≫ eh V = eh (top (Sp Ω)) ≫ y.1),
      (Scheme.pointSmallEtale y.1).toPresheafFiber V v F.obj ≫ Ty.hom = sec (𝟙 ((pb Λ y.1).obj F)) (W := top (Sp Ω)) v.left e)
    (Tx : (stalk Λ x).obj N ≅ (Γ' Λ (Sp Ω)).obj ((pb Λ x).obj N))
    (hTx : ∀ (V : X.Etale) (v : (Scheme.pointSmallEtale x).fiber.obj V) (e : v.left ≫ eh V = eh (top (Sp Ω)) ≫ x),
      (Scheme.pointSmallEtale x).toPresheafFiber V v N.obj ≫ Tx.hom = sec (𝟙 ((pb Λ x).obj N)) (W := top (Sp Ω)) v.left e) :
    Ty.hom ≫ (Γ' Λ (Sp Ω)).map ((pb Λ y.1).map u ≫ (pbComp Λ y.1 h x y.2).hom.app N) =
      liftStalkMap (u ≫ (etalePullbackIsoRestrict h Λ).hom.app N) y ≫ Tx.hom := by
  refine GrothendieckTopology.Point.presheafFiber_hom_ext _ fun W s => ?_
  have e : s.left ≫ eh W = eh (top (Sp Ω)) ≫ y.1 := (Over.w s).trans (Category.id_comp _).symm
  have e' : (fibUp s).left ≫ eh ((etMap h).obj W) = eh (top (Sp Ω)) ≫ x := (Over.w (fibUp s)).trans (Category.id_comp _).symm
  have a1 := hTy W s e
  have a2 := sec_post (f := y.1) (W := top (Sp Ω)) (V := W) (G := F) (F := (pb Λ y.1).obj F) (F' := (pb Λ x).obj N)
    (𝟙 _) ((pb Λ y.1).map u ≫ (pbComp Λ y.1 h x y.2).hom.app N) s.left e
  rw [Category.id_comp] at a2
  have a3 := sec_pre (f := y.1) (W := top (Sp Ω)) (V := W) (G := (pb Λ h).obj N) (G' := F) (F := (pb Λ x).obj N)
    ((pbComp Λ y.1 h x y.2).hom.app N) u s.left e
  have a4 := sec_cmp (Λ := Λ) h y.2 N W s.left e e'
  have a5 := hTx ((etMap h).obj W) (fibUp s) e'
  have a6 := germ_liftStalkMap (u ≫ (etalePullbackIsoRestrict h Λ).hom.app N) y W s
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ ((pb Λ y.1).map u ≫ (pbComp Λ y.1 h x y.2).hom.app N).hom.app (op (top (Sp Ω)))) a1)).trans ?_
  refine (a2.symm.trans a3).trans ?_
  refine Eq.trans ?_ (congrArg (· ≫ Tx.hom) a6.symm |>.trans (Category.assoc _ _ _))
  refine (congrArg (u.hom.app (op W) ≫ ·) a4).trans ?_
  refine (congrArg (fun t => u.hom.app (op W) ≫ ((etalePullbackIsoRestrict h Λ).hom.app N).hom.app (op W) ≫ t) a5.symm).trans ?_
  exact aux5 _ _ _ _

theorem bijective_restrict_of_couniversal (u : F ⟶ (pb Λ h).obj N) (hu : CoUniv (pb Λ h) u) (G : Sh Λ X) :
    Function.Bijective fun b : N ⟶ G => (u ≫ (etalePullbackIsoRestrict h Λ).hom.app N) ≫ (restr h Λ).map b := by
  have e : (fun b : N ⟶ G => (u ≫ (etalePullbackIsoRestrict h Λ).hom.app N) ≫ (restr h Λ).map b) =
      (fun c => c ≫ (etalePullbackIsoRestrict h Λ).hom.app G) ∘ fun b : N ⟶ G => u ≫ (pb Λ h).map b := by
    funext b
    simp only [Function.comp, Category.assoc]
    rw [(etalePullbackIsoRestrict h Λ).hom.naturality b]
  rw [e]
  refine Function.Bijective.comp ?_ (hu G)
  refine ⟨fun a b e => (Iso.cancel_iso_hom_right _ _ ((etalePullbackIsoRestrict h Λ).app G)).1 e, fun c => ⟨c ≫ (etalePullbackIsoRestrict h Λ).inv.app G, ?_⟩⟩
  simp
end sq

theorem cofan_of_bij {C : Type*} [Category* C] {ι : Type*} {A : ι → C} {P : C} (c : ∀ i, A i ⟶ P)
    (H : ∀ Z : C, Function.Bijective fun a : P ⟶ Z => fun i => c i ≫ a) : Nonempty (IsColimit (Cofan.mk P c)) := by
  refine ⟨Cofan.IsColimit.mk _ (fun t => ((H t.pt).2 t.inj).choose) (fun t j => ?_) (fun t m hm => ?_)⟩
  · exact congrFun ((H t.pt).2 t.inj).choose_spec j
  · exact (H t.pt).1 ((funext hm).trans ((H t.pt).2 t.inj).choose_spec.symm)

instance gammaEquiv : (Γ' Λ (Sp Ω)).IsEquivalence := by
  have := cst_isEquivalence_3a Λ (Ω := Ω)
  exact Functor.isEquivalence_of_iso (((cst Λ (Sp Ω)).asEquivalence.toAdjunction).rightAdjointUniq (cstAdj Λ (Sp Ω)))

theorem colim {h : U ⟶ X} [Etale h] (x : Sp Ω ⟶ X) {F : Sh Λ U} {N : Sh Λ X} (u : F ⟶ (pb Λ h).obj N)
    (hu : CoUniv (pb Λ h) u) :
    Nonempty (IsColimit (Cofan.mk ((pb Λ x).obj N)
      (fun y : GeometricPointLift h x => (pb Λ y.1).map u ≫ (pbComp Λ y.1 h x y.2).hom.app N))) := by
  obtain ⟨Tx, hTx⟩ := exists_T (Λ := Λ) x x (Category.id_comp _) N
  choose Ty hTy using fun y : GeometricPointLift h x => exists_T (Λ := Λ) y.1 y.1 (Category.id_comp _) F
  have sq := fun y : GeometricPointLift h x => square u y (Ty y) (hTy y) Tx hTx
  have hb := fun M => liftStalkMap_comp_bijective (x := x) (u ≫ (etalePullbackIsoRestrict h Λ).hom.app N) (bijective_restrict_of_couniversal u hu) M
  obtain ⟨c⟩ := cofan_of_bij (fun y : GeometricPointLift h x => (Γ' Λ (Sp Ω)).map ((pb Λ y.1).map u ≫ (pbComp Λ y.1 h x y.2).hom.app N)) (fun M => by
    constructor
    · intro a b e
      have e1 : (Tx.hom ≫ a) = Tx.hom ≫ b := (hb M).1 (funext fun y => aux6 _ _ _ _ (sq y) a b (congrFun e y))
      exact (cancel_epi Tx.hom).1 e1
    · intro g
      obtain ⟨a, ha⟩ := (hb M).2 (fun y => (Ty y).hom ≫ g y)
      exact ⟨Tx.inv ≫ a, funext fun y => aux7 (Ty y) _ _ Tx (sq y) a (g y) (congrFun ha y)⟩)
  exact ⟨isColimitOfReflects (Γ' Λ (Sp Ω)) ((isColimitMapCoconeCofanMkEquiv _ _ _).symm c)⟩
end EtaleDuality.B.StalkCoproductOverLifts
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory MonoidalCategory
noncomputable section
namespace EtaleDuality.B
namespace SheafProjectionFormula
attribute [local instance] EtaleCohomologyTheory.shMon

theorem iso_of_cofans {C : Type*} [Category* C] {ι : Type*} {A B : ι → C} {P Q : C} (c : ∀ i, A i ⟶ P) (c' : ∀ i, B i ⟶ Q)
    (hc : IsColimit (Cofan.mk P c)) (hc' : IsColimit (Cofan.mk Q c')) (e : ∀ i, A i ≅ B i) (w : P ⟶ Q)
    (hw : ∀ i, c i ≫ w = (e i).hom ≫ c' i) : IsIso w := by
  have h1 : ∀ i, c' i ≫ Cofan.IsColimit.desc hc' (fun i => (e i).inv ≫ c i) = (e i).inv ≫ c i :=
    fun i => Cofan.IsColimit.fac hc' _ i
  refine ⟨Cofan.IsColimit.desc hc' (fun i => (e i).inv ≫ c i), ?_, ?_⟩
  · refine Cofan.IsColimit.hom_ext hc _ _ fun i => ?_
    change c i ≫ _ = c i ≫ _
    rw [reassoc_of% (hw i), h1]; simp
  · refine Cofan.IsColimit.hom_ext hc' _ _ fun i => ?_
    change c' i ≫ _ = c' i ≫ _
    rw [reassoc_of% (h1 i), hw i]; simp

lemma aux8 {C D : Type*} [Category* C] [Category* D] (P : C ⥤ D) {A B E G : C} {Z : D} (u : A ⟶ B) (f : B ⟶ E) (m : E ⟶ G)
    (R : P.obj G ⟶ Z) : P.map u ≫ P.map f ≫ P.map m ≫ R = P.map (u ≫ f ≫ m) ≫ R := by simp

lemma aux9 {C : Type*} [Category* C] {A B E G H : C} (a : A ⟶ B) (b : B ⟶ E) (c : E ⟶ G) (d : G ⟶ H) {D : C} (e : B ⟶ D)
    (f : D ⟶ G) (h : e ≫ f = b ≫ c) : (a ≫ b) ≫ c ≫ d = a ≫ e ≫ f ≫ d := by
  rw [Category.assoc, reassoc_of% h]

lemma whiskerRight_whiskerLeft_exchange_assoc {C : Type*} [Category* C] [MonoidalCategory C] {A A' A'' B' R Z : C} (m : Z ⟶ A ⊗ B') (f : A ⟶ A') (g : A' ⟶ A'')
    (k : B' ⟶ R) : m ≫ (f ▷ B') ≫ (g ▷ B') ≫ (A'' ◁ k) = (m ≫ (A ◁ k)) ≫ ((f ≫ g) ▷ R) := by
  simp only [comp_whiskerRight, Category.assoc]
  rw [whisker_exchange_assoc, whisker_exchange]

lemma comp_comp_hom_eq_of_eq_comp_inv {C : Type*} [Category* C] {A B D E : C} (u : A ⟶ B) (p : B ⟶ D) (e : D ≅ E) (c : A ⟶ E)
    (h : u ≫ p = c ≫ e.inv) : u ≫ p ≫ e.hom = c := by
  rw [← Category.assoc, h]; simp

variable {Λ : Type} [Field Λ]

theorem isIso_at (t : TS (psS Λ) (sT Λ)) {X Y : SmallScheme₂} (h : X ⟶ Y) [Etale h] {K : Sh Λ X} {L : Sh Λ Y}
    (η : K ⟶ (pb Λ h).obj L) (hη : CoUniv (pb Λ h) η) (B : Sh Λ Y) {N : Sh Λ Y}
    (u : K ⊗ (pb Λ h).obj B ⟶ (pb Λ h).obj N) (hu : CoUniv (pb Λ h) u) (Φ : N ⟶ L ⊗ B)
    (hΦ : u ≫ (pb Λ h).map Φ = (η ▷ (pb Λ h).obj B) ≫ (t.μ h L B).inv)
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (x : Sp Ω ⟶ Y) : IsIso ((pb Λ x).map Φ) := by
  obtain ⟨c1⟩ := StalkCoproductOverLifts.colim (Λ := Λ) x u hu
  obtain ⟨c2⟩ := StalkCoproductOverLifts.colim (Λ := Λ) x η hη
  have := SheafTensorBilinearExact.sheaf_tensorRight_preservesColimits ((pb Λ x).obj B)
  have c3 := (isColimitMapCoconeCofanMkEquiv (tensorRight ((pb Λ x).obj B)) _ _) (isColimitOfPreserves (tensorRight ((pb Λ x).obj B)) c2)
  have hw : ∀ y : GeometricPointLift h x, ((pb Λ y.1).map u ≫ (pbComp Λ y.1 h x y.2).hom.app N) ≫ (pb Λ x).map Φ ≫ (t.μ x L B).hom =
      ((t.μ y.1 K ((pb Λ h).obj B)) ≪≫ whiskerLeftIso ((pb Λ y.1).obj K) ((pbComp Λ y.1 h x y.2).app B)).hom ≫
        (((pb Λ y.1).map η ≫ (pbComp Λ y.1 h x y.2).hom.app L) ▷ (pb Λ x).obj B) := by
    intro y
    have n1 : (pb Λ y.1).map ((pb Λ h).map Φ) ≫ (pbComp Λ y.1 h x y.2).hom.app (L ⊗ B) =
        (pbComp Λ y.1 h x y.2).hom.app N ≫ (pb Λ x).map Φ := (pbComp Λ y.1 h x y.2).hom.naturality Φ
    have m1 : (pbComp Λ y.1 h x y.2).hom.app (L ⊗ B) ≫ (t.μ x L B).hom =
        (pb Λ y.1).map (t.μ h L B).hom ≫ (t.μ y.1 _ _).hom ≫ ((pbComp Λ y.1 h x y.2).hom.app L ▷ _) ≫
          (_ ◁ (pbComp Λ y.1 h x y.2).hom.app B) := t.μ_cmp y.1 h x y.2 L B
    have m2 : (pb Λ y.1).map (η ▷ (pb Λ h).obj B) ≫ (t.μ y.1 ((pb Λ h).obj L) ((pb Λ h).obj B)).hom =
        (t.μ y.1 K ((pb Λ h).obj B)).hom ≫ ((pb Λ y.1).map η ▷ _) := t.μ_nat₁ y.1 η ((pb Λ h).obj B)
    have s1 : u ≫ (pb Λ h).map Φ ≫ (t.μ h L B).hom = η ▷ (pb Λ h).obj B := comp_comp_hom_eq_of_eq_comp_inv _ _ (t.μ h L B) _ hΦ
    have st1 := aux9 ((pb Λ y.1).map u) ((pbComp Λ y.1 h x y.2).hom.app N) ((pb Λ x).map Φ) (t.μ x L B).hom _ _ n1
    have st2 := (congrArg (fun r => (pb Λ y.1).map u ≫ (pb Λ y.1).map ((pb Λ h).map Φ) ≫ r) m1).trans
      (aux8 (pb Λ y.1) u ((pb Λ h).map Φ) (t.μ h L B).hom _)
    have st3 := congrArg (fun r => (pb Λ y.1).map r ≫ (t.μ y.1 ((pb Λ h).obj L) ((pb Λ h).obj B)).hom ≫
      ((pbComp Λ y.1 h x y.2).hom.app L ▷ (pb Λ y.1).obj ((pb Λ h).obj B)) ≫
          ((pb Λ x).obj L ◁ (pbComp Λ y.1 h x y.2).hom.app B)) s1
    have st4 := ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ ((pbComp Λ y.1 h x y.2).hom.app L ▷ (pb Λ y.1).obj ((pb Λ h).obj B)) ≫
          ((pb Λ x).obj L ◁ (pbComp Λ y.1 h x y.2).hom.app B)) m2)).trans (Category.assoc _ _ _)
    have st5 := whiskerRight_whiskerLeft_exchange_assoc (t.μ y.1 K ((pb Λ h).obj B)).hom ((pb Λ y.1).map η) ((pbComp Λ y.1 h x y.2).hom.app L)
      ((pbComp Λ y.1 h x y.2).hom.app B)
    exact st1.trans (st2.trans (st3.trans (st4.trans st5)))
  let e : (pb Λ x).obj (L ⊗ B) ≅ (pb Λ x).obj L ⊗ (pb Λ x).obj B := t.μ x L B
  have hi : IsIso ((pb Λ x).map Φ ≫ e.hom) := iso_of_cofans _ _ c1 c3 _ _ hw
  exact IsIso.of_isIso_comp_right _ e.hom

theorem proj (t : TS (psS Λ) (sT Λ)) {X Y : SmallScheme₂} (h : X ⟶ Y) [Etale h] {K : Sh Λ X} {L : Sh Λ Y}
    (η : K ⟶ (pb Λ h).obj L) (hη : CoUniv (pb Λ h) η) (B : Sh Λ Y) :
    CoUniv (pb Λ h) ((η ▷ (pb Λ h).obj B) ≫ (t.μ h L B).inv) := by
  have hu : CoUniv (pb Λ h) ((shriekPullbackAdj h Λ).unit.app (K ⊗ (pb Λ h).obj B)) := fun G => by
    have e : (fun a => (shriekPullbackAdj h Λ).unit.app (K ⊗ (pb Λ h).obj B) ≫ (pb Λ h).map a) = (shriekPullbackAdj h Λ).homEquiv _ G := by
      funext a; rw [Adjunction.homEquiv_unit]
    rw [e]; exact ((shriekPullbackAdj h Λ).homEquiv _ G).bijective
  obtain ⟨Φ, hΦ⟩ := (hu (L ⊗ B)).2 ((η ▷ (pb Λ h).obj B) ≫ (t.μ h L B).inv)
  have hx : ∀ x : GPt Y, IsIso ((pb Λ x.x).map Φ) := fun x =>
    isIso_at t h η hη B _ hu Φ hΦ x.x
  have : Mono Φ := mono_of_small Φ fun x _ => by have := hx x; exact IsIso.mono_of_iso _
  have : Epi Φ := epi_of_small Φ fun x _ => by have := hx x; exact IsIso.epi_of_iso _
  have : IsIso Φ := isIso_of_mono_of_epi Φ
  intro G
  have e : (fun a : L ⊗ B ⟶ G => ((η ▷ (pb Λ h).obj B) ≫ (t.μ h L B).inv) ≫ (pb Λ h).map a) =
      (fun b => (shriekPullbackAdj h Λ).unit.app (K ⊗ (pb Λ h).obj B) ≫ (pb Λ h).map b) ∘ fun a => Φ ≫ a := by
    funext a
    have hΦ' : _ ≫ (pb Λ h).map Φ = _ := hΦ
    simp only [Function.comp, Functor.map_comp]
    rw [← Category.assoc, hΦ']
    rfl
  change Function.Bijective (fun a : L ⊗ B ⟶ G => ((η ▷ (pb Λ h).obj B) ≫ (t.μ h L B).inv) ≫ (pb Λ h).map a)
  rw [e]
  refine Function.Bijective.comp (hu G) ⟨fun a b e => (cancel_epi Φ).1 e, fun c => ⟨inv Φ ≫ c, by simp⟩⟩
end SheafProjectionFormula

theorem sheafTensorEtaleProjectionFormula_holds (Λ : Type) [Field Λ] : SheafTensorEtaleProjectionFormula Λ :=
  fun t _ _ h _ _ _ η hη B => SheafProjectionFormula.proj t h η hη B
end EtaleDuality.B
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality.B.JointProductFamily
def IsProductFamily {C : Type*} [Category* C] {I : Type} {G : C} {E : I → C} (e : ∀ i, G ⟶ E i) : Prop :=
  ∀ W : C, Function.Bijective fun (a : W ⟶ G) (i : I) => a ≫ e i
section gen
variable {C D : Type*} [Category* C] [Category* D] {I : Type} {G : C} {E : I → C} {e : ∀ i, G ⟶ E i}
theorem IsProductFamily.pre (h : IsProductFamily e) {G' : C} (u : G' ⟶ G) [IsIso u] : IsProductFamily fun i => u ≫ e i := fun W => by
  have : (fun (a : W ⟶ G') (i : I) => a ≫ u ≫ e i) = (fun (a : W ⟶ G) (i : I) => a ≫ e i) ∘ fun a => a ≫ u := by
    funext a i; simp
  rw [this]
  refine (h W).comp ?_
  exact ⟨fun a b hab => by simpa using congrArg (· ≫ inv u) hab, fun b => ⟨b ≫ inv u, by simp⟩⟩
theorem IsProductFamily.post (h : IsProductFamily e) {E' : I → C} (v : ∀ i, E i ⟶ E' i) [∀ i, IsIso (v i)] : IsProductFamily fun i => e i ≫ v i := fun W => by
  have : (fun (a : W ⟶ G) (i : I) => a ≫ e i ≫ v i) = (fun (b : ∀ i, W ⟶ E i) (i : I) => b i ≫ v i) ∘
      fun (a : W ⟶ G) (i : I) => a ≫ e i := by
    funext a i; simp
  rw [this]
  refine Function.Bijective.comp ?_ (h W)
  exact ⟨fun a b hab => funext fun i => by simpa using congrArg (· ≫ inv (v i)) (congrFun hab i),
    fun b => ⟨fun i => b i ≫ inv (v i), by funext i; simp⟩⟩
theorem IsProductFamily.of_postcomp_isIso {E' : I → C} (v : ∀ i, E i ⟶ E' i) [∀ i, IsIso (v i)] (h : IsProductFamily fun i => e i ≫ v i) : IsProductFamily e := by
  have := IsProductFamily.post h (fun i => inv (v i))
  simpa using this
theorem IsProductFamily.isIso (h : IsProductFamily e) {G' : C} {e' : ∀ i, G' ⟶ E i} (h' : IsProductFamily e') (u : G' ⟶ G) (w : ∀ i, u ≫ e i = e' i) : IsIso u := by
  obtain ⟨r, hr⟩ := (h' G).2 e
  have hr' : ∀ i, r ≫ e' i = e i := fun i => congrFun hr i
  refine ⟨r, (h' G').1 (funext fun i => ?_), (h G).1 (funext fun i => ?_)⟩
  · simp [w, hr']
  · simp [w, hr']
theorem IsProductFamily.map [Finite I] (h : IsProductFamily e) (F : C ⥤ D) [PreservesFiniteLimits F] : IsProductFamily fun i => F.map (e i) := by
  have := Fintype.ofFinite I
  let L : IsLimit (Fan.mk G e) := Fan.IsLimit.mk _ (fun s => Function.surjInv (h s.pt).2 s.proj)
    (fun s i => congrFun (Function.surjInv_eq (h s.pt).2 s.proj) i)
    (fun s m hm => (h s.pt).1 (by
      funext i; exact (hm i).trans (congrFun (Function.surjInv_eq (h s.pt).2 s.proj) i).symm))
  have : PreservesLimitsOfShape (Discrete I) F := PreservesFiniteLimits.preservesFiniteLimits _
  let L' : IsLimit (Fan.mk (F.obj G) fun i => F.map (e i)) := isLimitFanMkObjOfIsLimit F _ _ L
  intro W
  refine ⟨fun a b hab => Fan.IsLimit.hom_ext L' _ _ fun i => congrFun hab i, fun b => ⟨Fan.IsLimit.lift L' b, ?_⟩⟩
  funext i
  exact Fan.IsLimit.fac L' b i
end gen
variable {Λ : Type} [CommRing Λ] {Ω : Type} [Field Ω] [IsSepClosed Ω]
theorem isProductFamily_of_globalSections {I : Type} {G : Sh Λ (Sp Ω)} {E : I → Sh Λ (Sp Ω)} (e : ∀ i, G ⟶ E i)
    (h : Function.Bijective fun (w : (Γ' Λ (Sp Ω)).obj G) (i : I) => (Γ' Λ (Sp Ω)).map (e i) w) : IsProductFamily e := by
  have : ∀ M, IsIso ((cstAdj Λ (Sp Ω)).unit.app M) := cst_unit_isIso_3a Λ
  have : ∀ F, IsIso ((cstAdj Λ (Sp Ω)).counit.app F) := cst_counit_isIso_3a Λ
  let q := (cstAdj Λ (Sp Ω)).toEquivalence
  have : (Γ' Λ (Sp Ω)).IsEquivalence := q.isEquivalence_inverse
  intro W
  constructor
  · intro a b hab
    refine (Γ' Λ (Sp Ω)).map_injective ?_
    ext w
    refine h.1 (funext fun i => ?_)
    have := congrArg (fun k => (Γ' Λ (Sp Ω)).map k w) (congrFun hab i)
    simpa using this
  · intro b
    let Φ : (Γ' Λ (Sp Ω)).obj G →ₗ[Λ] ∀ i, (Γ' Λ (Sp Ω)).obj (E i) :=
      LinearMap.pi fun i => ((Γ' Λ (Sp Ω)).map (e i)).hom
    let Φe := LinearEquiv.ofBijective Φ h
    let l : (Γ' Λ (Sp Ω)).obj W →ₗ[Λ] (Γ' Λ (Sp Ω)).obj G :=
      Φe.symm.toLinearMap ∘ₗ LinearMap.pi fun i => ((Γ' Λ (Sp Ω)).map (b i)).hom
    let m : (Γ' Λ (Sp Ω)).obj W ⟶ (Γ' Λ (Sp Ω)).obj G := ModuleCat.ofHom l
    refine ⟨(Γ' Λ (Sp Ω)).preimage m, funext fun i => (Γ' Λ (Sp Ω)).map_injective ?_⟩
    rw [Functor.map_comp, Functor.map_preimage]
    ext w
    exact congrFun (Φe.apply_symm_apply fun i => (Γ' Λ (Sp Ω)).map (b i) w) i
end EtaleDuality.B.JointProductFamily
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality.B.SheafBaseChangeCounit
open JointProductFamily
variable {Λ : Type} [CommRing Λ] {X Y T : SmallScheme₂} {Ω : Type} [Field Ω] [IsAlgClosed Ω]
theorem counit_univ (ν : X ⟶ Y) (N : Sh Λ X) : Univ (pb Λ ν) ((etalePullbackPushAdj Λ ν).counit.app N) := fun M => by
  have e : (fun b : M ⟶ (push Λ ν).obj N => (pb Λ ν).map b ≫ (etalePullbackPushAdj Λ ν).counit.app N) =
      ((etalePullbackPushAdj Λ ν).homEquiv M N).symm := by
    funext b; rw [Adjunction.homEquiv_counit]
  rw [e]; exact Equiv.bijective _
theorem ofSh_isPush (ν : X ⟶ Y) [IsIntegralHom ν] {B : Sh Λ Y} {B' : Sh Λ X} (c : (pb Λ ν).obj B ⟶ B')
    (hc : Univ (pb Λ ν) c) : (DerivedArrowOver.ofSh c).IsPush := by
  have hp := counit_isPush_of_isIntegralHom (Λ := Λ) ν B'
  obtain ⟨u, hu⟩ := (hc ((push Λ ν).obj B')).2 ((etalePullbackPushAdj Λ ν).counit.app B')
  have hu' : (pb Λ ν).map u ≫ c = (etalePullbackPushAdj Λ ν).counit.app B' := hu
  let a := (etalePullbackPushAdj Λ ν).homEquiv _ _ c
  have ha : (pb Λ ν).map a ≫ (etalePullbackPushAdj Λ ν).counit.app B' = c := by
    simp [a, Adjunction.homEquiv_unit]
  have e : DerivedArrowOver.ofSh c = (DerivedArrowOver.ofSh ((etalePullbackPushAdj Λ ν).counit.app B')).comp (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ Y).map a)) ν 0 (by simp) (by simp) := by
    rw [DerivedArrowOver.ofD_degreeZero_single_map, DerivedArrowOver.ofSh_comp _ _ (Category.comp_id ν), pbComp_id_right_inv_app, Functor.map_comp,
      Category.assoc, ha, ← Functor.map_comp_assoc, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.id_comp]
  have hi : IsIso a := by
    refine ⟨u, (hc B).1 ?_, (counit_univ ν B' _).1 ?_⟩
    · show (pb Λ ν).map (a ≫ u) ≫ c = (pb Λ ν).map (𝟙 _) ≫ c
      rw [Functor.map_comp, Category.assoc, hu', ha, CategoryTheory.Functor.map_id, Category.id_comp]
    · show (pb Λ ν).map (u ≫ a) ≫ _ = (pb Λ ν).map (𝟙 _) ≫ _
      rw [Functor.map_comp, Category.assoc, ha, hu', CategoryTheory.Functor.map_id, Category.id_comp]
  rw [e]
  refine hp.comp ?_ _ _
  rw [DerivedArrowOver.isPush_iff_isCartesianOfDegree, DerivedArrowOver.ofD₀_isCartesianOfDegree]
  infer_instance
theorem sections_finite_scheme_prod_points (q : T ⟶ Sp Ω) [IsFinite q] (F : Sh Λ T) :
    Finite {x : Sp Ω ⟶ T // x ≫ q = 𝟙 _} ∧
    Function.Bijective fun (c : EtaleHypercohomology ((singleTerm₂ Λ T).obj F) 0) (x : {x : Sp Ω ⟶ T // x ≫ q = 𝟙 _}) =>
      (DerivedArrowOver.ofSh (𝟙 ((pb Λ x.1).obj F))).act c 0 := by
  obtain ⟨hf, hb⟩ := HH_finite_scheme_bijective_points q ((singleTerm₂ Λ T).obj F) 0
  refine ⟨hf, ?_⟩
  have key : ∀ x : {x : Sp Ω ⟶ T // x ≫ q = 𝟙 _}, ∃ α : DerivedArrowOver (𝟙 _) 0 ((singleTerm₂ Λ _).obj ((pb Λ x.1).obj F))
      ((derivedEtalePullback Λ x.1).obj ((singleTerm₂ Λ T).obj F)), (Function.Bijective fun c : EtaleHypercohomology ((derivedEtalePullback Λ x.1).obj ((singleTerm₂ Λ T).obj F)) 0 => α.act c 0) ∧
      ∀ c : EtaleHypercohomology ((singleTerm₂ Λ T).obj F) 0, (DerivedArrowOver.ofSh (𝟙 ((pb Λ x.1).obj F))).act c 0 = α.act ((DerivedArrowOver.cartesianArrow x.1 ((singleTerm₂ Λ T).obj F)).act c 0) 0 := fun x => by
    obtain ⟨α, hα⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree x.1 ((singleTerm₂ Λ T).obj F)).bij (𝟙 _) x.1 (Category.id_comp _) 0 0 (by simp)
      ((singleTerm₂ Λ _).obj ((pb Λ x.1).obj F))).2 (DerivedArrowOver.ofSh (𝟙 _))
    have hα' : α.comp (DerivedArrowOver.cartesianArrow x.1 ((singleTerm₂ Λ T).obj F)) x.1 0 (Category.id_comp _) (by simp) = DerivedArrowOver.ofSh (𝟙 _) := hα
    have hc : α.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp (fg := x.1) (k := 0) (Category.id_comp _) (by simp)
      (by rw [hα', DerivedArrowOver.ofSh_isCartesianOfDegree]; infer_instance) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
    refine ⟨α, ?_, fun c => ?_⟩
    · exact ((DerivedArrowOver.isPush_iff_isCartesianOfDegree α).2 hc).acyc 0 0 (by simp)
    · rw [DerivedArrowOver.act_act α _ c (a := 0) (b := 0) (d := 0) (Category.id_comp _) (by simp) (by simp) (by simp), hα']
  choose α h1 h2 using key
  have e : (fun (c : EtaleHypercohomology ((singleTerm₂ Λ T).obj F) 0) (x : {x : Sp Ω ⟶ T // x ≫ q = 𝟙 _}) =>
      (DerivedArrowOver.ofSh (𝟙 ((pb Λ x.1).obj F))).act c 0) =
      (fun (d : ∀ x : {x : Sp Ω ⟶ T // x ≫ q = 𝟙 _}, EtaleHypercohomology ((derivedEtalePullback Λ x.1).obj ((singleTerm₂ Λ T).obj F)) 0) x => (α x).act (d x) 0) ∘
      fun c x => (DerivedArrowOver.cartesianArrow x.1 ((singleTerm₂ Λ T).obj F)).act c 0 := by
    funext c x; exact h2 x c
  rw [e]
  refine Function.Bijective.comp ?_ hb
  exact ⟨fun a b h => funext fun x => (h1 x).1 (congrFun h x),
    fun b => ⟨fun x => Function.surjInv (h1 x).2 (b x), funext fun x => Function.surjInv_eq (h1 x).2 (b x)⟩⟩
def bcc {ν : X ⟶ Y} {s : Sp Ω ⟶ Y} {g : T ⟶ X} {q : T ⟶ Sp Ω} (sq : IsPullback g q ν s) {B : Sh Λ Y} {B' : Sh Λ X}
    (c : (pb Λ ν).obj B ⟶ B') : (pb Λ q).obj ((pb Λ s).obj B) ⟶ (pb Λ g).obj B' :=
  (pbComp Λ q s (g ≫ ν) sq.w.symm).hom.app B ≫ (pbComp Λ g ν (g ≫ ν) rfl).inv.app B ≫ (pb Λ g).map c
theorem baseChangeArrow_isBaseChange₂ {ν : X ⟶ Y} {s : Sp Ω ⟶ Y} {g : T ⟶ X} {q : T ⟶ Sp Ω} (sq : IsPullback g q ν s) {B : Sh Λ Y} {B' : Sh Λ X}
    (c : (pb Λ ν).obj B ⟶ B') : IsBC (DerivedArrowOver.ofSh (bcc sq c)) (DerivedArrowOver.ofSh c) (DerivedArrowOver.ofSh (𝟙 ((pb Λ g).obj B')))
      (DerivedArrowOver.ofSh (𝟙 ((pb Λ s).obj B))) where
  sq := sq
  c₁ := by rw [DerivedArrowOver.ofSh_isCartesianOfDegree]; infer_instance
  c₂ := by rw [DerivedArrowOver.ofSh_isCartesianOfDegree]; infer_instance
  w := by
    rw [DerivedArrowOver.ofSh_comp _ _ sq.w.symm, DerivedArrowOver.ofSh_comp _ _ rfl]
    simp [bcc]
theorem baseChangeArrow_isPush (ν : X ⟶ Y) [IsFinite ν] {s : Sp Ω ⟶ Y} {g : T ⟶ X} {q : T ⟶ Sp Ω} (sq : IsPullback g q ν s)
    {B : Sh Λ Y} {B' : Sh Λ X} (c : (pb Λ ν).obj B ⟶ B') (hc : Univ (pb Λ ν) c) : (DerivedArrowOver.ofSh (bcc sq c)).IsPush :=
  baseChangeAlong_integral ν s _ _ _ _ (baseChangeArrow_isBaseChange₂ sq c) (bounded_single₂ _) (ofSh_isPush ν c hc)
end EtaleDuality.B.SheafBaseChangeCounit
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality.B.StalkJointProduct
open JointProductFamily SheafBaseChangeCounit
variable {Λ : Type} [CommRing Λ] {X Y T : SmallScheme₂} {Ω : Type} [Field Ω] [IsAlgClosed Ω]
theorem hx {ν : X ⟶ Y} {s : Sp Ω ⟶ Y} {g : T ⟶ X} {q : T ⟶ Sp Ω} (sq : IsPullback g q ν s)
    (x : {x : Sp Ω ⟶ T // x ≫ q = 𝟙 _}) : (x.1 ≫ g) ≫ ν = s := by
  rw [Category.assoc, sq.w, ← Category.assoc, x.2, Category.id_comp]
def ee {ν : X ⟶ Y} {s : Sp Ω ⟶ Y} {g : T ⟶ X} {q : T ⟶ Sp Ω} (sq : IsPullback g q ν s) {B : Sh Λ Y} {B' : Sh Λ X}
    (c : (pb Λ ν).obj B ⟶ B') (x : {x : Sp Ω ⟶ T // x ≫ q = 𝟙 _}) : (pb Λ s).obj B ⟶ (pb Λ (x.1 ≫ g)).obj B' :=
  (pbComp Λ (x.1 ≫ g) ν s (hx sq x)).inv.app B ≫ (pb Λ (x.1 ≫ g)).map c
def ee' {ν : X ⟶ Y} {s : Sp Ω ⟶ Y} {g : T ⟶ X} {q : T ⟶ Sp Ω} (sq : IsPullback g q ν s) {B : Sh Λ Y} {B' : Sh Λ X}
    (c : (pb Λ ν).obj B ⟶ B') (x : {x : Sp Ω ⟶ T // x ≫ q = 𝟙 _}) : (pb Λ s).obj B ⟶ (pb Λ x.1).obj ((pb Λ g).obj B') :=
  (etalePullbackIdIso Λ _).inv.app _ ≫ (pbComp Λ x.1 q (𝟙 _) x.2).inv.app _ ≫ (pb Λ x.1).map (bcc sq c)
theorem ee'_comp {ν : X ⟶ Y} {s : Sp Ω ⟶ Y} {g : T ⟶ X} {q : T ⟶ Sp Ω} (sq : IsPullback g q ν s) {B : Sh Λ Y} {B' : Sh Λ X}
    (c : (pb Λ ν).obj B ⟶ B') (x : {x : Sp Ω ⟶ T // x ≫ q = 𝟙 _}) :
    ee' sq c x ≫ (pbComp Λ x.1 g (x.1 ≫ g) rfl).hom.app B' = ee sq c x := by
  have hxs : x.1 ≫ g ≫ ν = s := by rw [← Category.assoc]; exact hx sq x
  have A1 := pbComp_assoc_app (Λ := Λ) x.1 q s (𝟙 _) (g ≫ ν) s sq.w.symm hxs x.2 (Category.id_comp s) B
  have A2 := pbComp_assoc_app (Λ := Λ) x.1 g ν (x.1 ≫ g) (g ≫ ν) s rfl hxs rfl (hx sq x) B
  have N : (pb Λ x.1).map ((pb Λ g).map c) ≫ (pbComp Λ x.1 g (x.1 ≫ g) rfl).hom.app B' =
      (pbComp Λ x.1 g (x.1 ≫ g) rfl).hom.app _ ≫ (pb Λ (x.1 ≫ g)).map c :=
    (pbComp Λ x.1 g (x.1 ≫ g) rfl).hom.naturality c
  have K : (etalePullbackIdIso Λ _).inv.app _ ≫ (pbComp Λ x.1 q (𝟙 _) x.2).inv.app _ ≫
      (pb Λ x.1).map ((pbComp Λ q s (g ≫ ν) sq.w.symm).hom.app B) ≫
      (pb Λ x.1).map ((pbComp Λ g ν (g ≫ ν) rfl).inv.app B) ≫ (pbComp Λ x.1 g (x.1 ≫ g) rfl).hom.app _ =
      (pbComp Λ (x.1 ≫ g) ν s (hx sq x)).inv.app B := by
    have hm : Mono ((pbComp Λ (x.1 ≫ g) ν s (hx sq x)).hom.app B) :=
      @IsIso.mono_of_iso _ _ _ _ _ (Iso.isIso_hom ((pbComp Λ (x.1 ≫ g) ν s (hx sq x)).app B))
    rw [← cancel_mono ((pbComp Λ (x.1 ≫ g) ν s (hx sq x)).hom.app B)]
    have hP : (pb Λ x.1).map ((pbComp Λ g ν (g ≫ ν) rfl).inv.app B) ≫
        (pb Λ x.1).map ((pbComp Λ g ν (g ≫ ν) rfl).hom.app B) = 𝟙 _ := by
      rw [← Functor.map_comp, Iso.inv_hom_id_app]; exact CategoryTheory.Functor.map_id _ _
    simp only [Category.assoc, Iso.inv_hom_id_app]
    rw [← A2, reassoc_of% hP, A1, Iso.inv_hom_id_app_assoc, ← pbComp_id_left_inv_app s (Category.id_comp s) B, Iso.inv_hom_id_app]
  simp only [ee', ee, bcc, Functor.map_comp, Category.assoc]
  rw [N, ← K]
  simp only [Category.assoc]
theorem stalk_pushforward_prod_points (ν : X ⟶ Y) [IsFinite ν] {s : Sp Ω ⟶ Y} {g : T ⟶ X} {q : T ⟶ Sp Ω} (sq : IsPullback g q ν s)
    {B : Sh Λ Y} {B' : Sh Λ X} (c : (pb Λ ν).obj B ⟶ B') (hc : Univ (pb Λ ν) c) :
    Finite {x : Sp Ω ⟶ T // x ≫ q = 𝟙 _} ∧ IsProductFamily (ee sq c) := by
  have : IsFinite q := MorphismProperty.of_isPullback (P := @IsFinite) sq ‹_›
  obtain ⟨hf, hb⟩ := sections_finite_scheme_prod_points (Λ := Λ) q ((pb Λ g).obj B')
  refine ⟨hf, ?_⟩
  have hp := (baseChangeArrow_isPush ν sq c hc).acyc 0 0 (by simp)
  have E1 : ∀ x : {x : Sp Ω ⟶ T // x ≫ q = 𝟙 _}, (DerivedArrowOver.ofSh (𝟙 ((pb Λ x.1).obj ((pb Λ g).obj B')))).comp
      (DerivedArrowOver.ofSh (bcc sq c)) (𝟙 _) 0 x.2 (by simp) = DerivedArrowOver.ofD₀ ((singleTerm₂ Λ _).map (ee' sq c x)) := fun x => by
    rw [DerivedArrowOver.ofSh_comp _ _ x.2, DerivedArrowOver.ofD_degreeZero_single_map]
    simp [ee']
  have H1 : Function.Bijective fun (z : EtaleHypercohomology ((singleTerm₂ Λ _).obj ((pb Λ s).obj B)) 0) (x : {x : Sp Ω ⟶ T // x ≫ q = 𝟙 _}) =>
      (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ _).map (ee' sq c x))).act z 0 := by
    have e : (fun (z : EtaleHypercohomology ((singleTerm₂ Λ _).obj ((pb Λ s).obj B)) 0) (x : {x : Sp Ω ⟶ T // x ≫ q = 𝟙 _}) =>
        (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ _).map (ee' sq c x))).act z 0) = (fun (z : EtaleHypercohomology ((singleTerm₂ Λ T).obj ((pb Λ g).obj B')) 0)
          (x : {x : Sp Ω ⟶ T // x ≫ q = 𝟙 _}) => (DerivedArrowOver.ofSh (𝟙 ((pb Λ x.1).obj ((pb Λ g).obj B')))).act z 0) ∘
        fun z => (DerivedArrowOver.ofSh (bcc sq c)).act z 0 := by
      funext z x
      simp only [Function.comp]
      rw [DerivedArrowOver.act_act _ _ z (a := 0) (b := 0) (d := 0) x.2 (by simp) (by simp) (by simp), E1]
    rw [e]; exact hb.comp hp
  have H2 : Function.Bijective fun (w : (Γ' Λ (Sp Ω)).obj ((pb Λ s).obj B)) (x : {x : Sp Ω ⟶ T // x ≫ q = 𝟙 _}) =>
      (Γ' Λ (Sp Ω)).map (ee' sq c x) w := by
    have e : (fun (w : (Γ' Λ (Sp Ω)).obj ((pb Λ s).obj B)) (x : {x : Sp Ω ⟶ T // x ≫ q = 𝟙 _}) =>
        (Γ' Λ (Sp Ω)).map (ee' sq c x) w) = (fun (d : ∀ x : {x : Sp Ω ⟶ T // x ≫ q = 𝟙 _},
          EtaleHypercohomology ((singleTerm₂ Λ _).obj ((pb Λ x.1).obj ((pb Λ g).obj B'))) 0) x => h0Equiv _ (d x)) ∘
        (fun (z : EtaleHypercohomology ((singleTerm₂ Λ _).obj ((pb Λ s).obj B)) 0) (x : {x : Sp Ω ⟶ T // x ≫ q = 𝟙 _}) =>
          (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ _).map (ee' sq c x))).act z 0) ∘ (h0Equiv _).symm := by
      funext w x
      simp only [Function.comp]
      rw [h0Equiv_map, LinearEquiv.apply_symm_apply]
    rw [e]
    refine Function.Bijective.comp ?_ (H1.comp (LinearEquiv.bijective _))
    exact ⟨fun a b h => funext fun x => (h0Equiv _).injective (congrFun h x),
      fun b => ⟨fun x => (h0Equiv _).symm (b x), funext fun x => by simp⟩⟩
  have H3 := (isProductFamily_of_globalSections _ H2).post fun x => (pbComp Λ x.1 g (x.1 ≫ g) rfl).hom.app B'
  have e : ee sq c = fun x => ee' sq c x ≫ (pbComp Λ x.1 g (x.1 ≫ g) rfl).hom.app B' :=
    funext fun x => (ee'_comp sq c x).symm
  rw [e]; exact H3
end EtaleDuality.B.StalkJointProduct
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality.B
namespace QuasiIsoLocalizationExt
variable {Λ : Type} [CommRing Λ]

abbrev SheafQuasiIso (X : SmallScheme₂) : MorphismProperty (Ch Λ X) := HomologicalComplex.quasiIso (Sh Λ X) (ComplexShape.up ℤ)

theorem ext₂ {X : SmallScheme₂} {C : Type*} [Category* C] {F G : D Λ X ⥤ D Λ X ⥤ C}
    (φ ψ : ∀ K L, (F.obj K).obj L ⟶ (G.obj K).obj L)
    (hp₁ : ∀ {K K'} (a : K ⟶ K') L, (F.map a).app L ≫ φ K' L = φ K L ≫ (G.map a).app L)
    (hp₂ : ∀ K {L L'} (b : L ⟶ L'), (F.obj K).map b ≫ φ K L' = φ K L ≫ (G.obj K).map b)
    (hq₁ : ∀ {K K'} (a : K ⟶ K') L, (F.map a).app L ≫ ψ K' L = ψ K L ≫ (G.map a).app L)
    (hq₂ : ∀ K {L L'} (b : L ⟶ L'), (F.obj K).map b ≫ ψ K L' = ψ K L ≫ (G.obj K).map b)
    (h : ∀ K L : Ch Λ X, φ ((SheafDerivedLocalization Λ X).obj K) ((SheafDerivedLocalization Λ X).obj L) = ψ ((SheafDerivedLocalization Λ X).obj K) ((SheafDerivedLocalization Λ X).obj L))
    (K L : D Λ X) : φ K L = ψ K L := by
  let τ : F ⟶ G := NatTrans.mk (fun K => NatTrans.mk (fun L => φ K L) (fun _ _ b => hp₂ K b))
    (fun _ _ a => by ext L; exact hp₁ a L)
  let τb : F ⟶ G := NatTrans.mk (fun K => NatTrans.mk (fun L => ψ K L) (fun _ _ b => hq₂ K b))
    (fun _ _ a => by ext L; exact hq₁ a L)
  have e : τ = τb := Localization.natTrans₂_ext (SheafDerivedLocalization Λ X) (SheafDerivedLocalization Λ X) (SheafQuasiIso X) (SheafQuasiIso X) (fun K L => h K L)
  exact congr_app (congr_app e K) L

theorem ext₁ {X : SmallScheme₂} {C : Type*} [Category* C] {F G : D Λ X ⥤ C} (φ ψ : ∀ K, F.obj K ⟶ G.obj K)
    (hp : ∀ {K K'} (a : K ⟶ K'), F.map a ≫ φ K' = φ K ≫ G.map a)
    (hq : ∀ {K K'} (a : K ⟶ K'), F.map a ≫ ψ K' = ψ K ≫ G.map a)
    (h : ∀ K : Ch Λ X, φ ((SheafDerivedLocalization Λ X).obj K) = ψ ((SheafDerivedLocalization Λ X).obj K)) (K : D Λ X) : φ K = ψ K := by
  let τ : F ⟶ G := NatTrans.mk φ (fun _ _ a => hp a)
  let τb : F ⟶ G := NatTrans.mk ψ (fun _ _ a => hq a)
  have e : τ = τb := Localization.natTrans_ext (SheafDerivedLocalization Λ X) (SheafQuasiIso X) (fun K => h K)
  exact congr_app e K

example (X : SmallScheme₂) : done Λ X = (SheafDerivedLocalization Λ X).obj ((psC Λ).o X) := rfl
end QuasiIsoLocalizationExt
end EtaleDuality.B
end
end
