import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.Koszul.SimplicialTensor
import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.Spaces.CyclicTowerDefs
noncomputable section
namespace ArtinAllFields.Tr.SimplicialKoszul
open CategoryTheory Limits Opposite AlgebraicTopology
set_option backward.isDefEq.respectTransparency false

variable {A R Λ : Type} [CommGroup A] [CommRing R] [CommGroup Λ]

theorem smul_of_single {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module (MonoidAlgebra R Λ) M] [Module (MonoidAlgebra R Λ) N]
    (f : M →+ N) (h : ∀ (t : Λ) (c : R) x, f (MonoidAlgebra.single t c • x) = MonoidAlgebra.single t c • f x) (s : MonoidAlgebra R Λ) (x) :
    f (s • x) = s • f x := by
  induction s using MonoidAlgebra.induction_linear <;> simp [add_smul, *]

theorem single_smul {M : Type} [AddCommGroup M] [Module R M] (τ : Representation R Λ M) (t : Λ) (c : R) (x : τ.asModule) :
    MonoidAlgebra.single t c • x = (c • τ t) x := LinearMap.congr_fun (τ.asAlgebraHom_single t c) x

def forgetIso (R : Type) [CommRing R] (i : ℕ) :
    Hh i ⋙ forget₂ (ModuleCat.{0} R) Ab ≅ (SimplicialObject.whiskering _ _).obj (forget₂ (ModuleCat.{0} R) Ab) ⋙ Hh i :=
  Functor.isoWhiskerLeft (alternatingFaceMapComplex _ ⋙ HomologicalComplex.shortComplexFunctor _ _ i)
      (ShortComplex.homologyFunctorIso (forget₂ (ModuleCat.{0} R) Ab)).symm ≪≫
    Functor.isoWhiskerRight (eqToIso (map_alternatingFaceMapComplex (forget₂ (ModuleCat.{0} R) Ab))) (HomologicalComplex.homologyFunctor _ _ i)

theorem exists_addEquiv {S : Type} [CommRing S] {U : SimplicialModule S} {L : SimplicialModule R} (e : U ⋙ forget₂ _ Ab ≅ L ⋙ forget₂ _ Ab) (i : ℕ) :
    ∃ E : ((Hh i).obj U).carrier ≃+ ((Hh i).obj L).carrier, ∀ (f : U ⟶ U) (g : L ⟶ L), (∀ n x, e.hom.app n (f.app n x) = g.app n (e.hom.app n x)) →
      ∀ x, E ((Hh i).map f x) = (Hh i).map g (E x) := by
  have a := forgetIso S i
  have b := (forgetIso R i).symm
  let E := a.app U ≪≫ (Hh i).mapIso e ≪≫ b.app L
  refine ⟨E.addCommGroupIsoToAddEquiv, fun f g h x => ?_⟩
  have H : CommSq (Functor.whiskerRight f (forget₂ _ Ab)) e.hom e.hom (Functor.whiskerRight g _) := ⟨by ext n x; exact h n x⟩
  exact ConcreteCategory.congr_hom ((CommSq.mk (a.hom.naturality f)).vert_comp ((H.map (Hh i)).vert_comp ⟨b.hom.naturality g⟩)).w x

section
variable {L : SimplicialModule R} (τ : Λ →* End L)

def levelRep (n) : Representation R Λ (L.obj n) :=
  (ModuleCat.endRingEquiv _).toMonoidHom.comp ((((evaluation _ _).obj n).mapEnd L).comp τ)

def asMod : SimplicialModule (MonoidAlgebra R Λ) where
  obj n := .of _ (levelRep τ n).asModule
  map {m n} φ := ModuleCat.ofHom ⟨(L.map φ).hom.toAddHom,
    smul_of_single (M := (levelRep τ m).asModule) (N := (levelRep τ n).asModule) (L.map φ).hom.toAddMonoidHom fun t c x => by
      rw [single_smul, single_smul]
      exact (NatTrans.naturality_apply (c • (τ t).asHom) φ x).symm⟩
  map_id n := ModuleCat.hom_ext (LinearMap.ext (ConcreteCategory.congr_hom (L.map_id n) :))
  map_comp φ ψ := ModuleCat.hom_ext (LinearMap.ext (ConcreteCategory.congr_hom (L.map_comp φ ψ) :))

theorem asMod_homology (i : ℕ) (π : Representation R Λ ((Hh i).obj L).carrier) (h : ∀ t, π t = ((Hh i).map (τ t)).hom) :
    Nonempty (((Hh i).obj (asMod τ)).carrier ≃ₗ[MonoidAlgebra R Λ] π.asModule) := by
  obtain ⟨E, hE⟩ := exists_addEquiv (U := asMod τ) (L := L) (Iso.refl _) i
  refine ⟨{ E with map_smul' := smul_of_single (N := π.asModule) E.toAddMonoidHom fun t c x => ?_ }⟩
  have := hE (MonoidAlgebra.single t c • 𝟙 (asMod τ)) (c • (τ t).asHom) (fun n => single_smul (levelRep τ n) t c) x
  rw [Hh_map_smul, Hh_map_smul, (Hh i).map_id] at this
  rw [single_smul, h]
  exact this
end

variable (χ : A →* R) {X Y : Space A} (ρ : Λ →* End X) (ρ' : Λ →* End Y) {m n : SimplexCategoryᵒᵖ} {N : ModuleCat.{0} (MonoidAlgebra R Λ)}

def lin : SimplicialModule (MonoidAlgebra R Λ) := asMod (((linearize χ).mapEnd X).comp ρ)

theorem lin_homology (i : ℕ) : Nonempty (((Hh i).obj (lin χ ρ)).carrier ≃ₗ[MonoidAlgebra R Λ] (homologyRep χ ρ i).asModule) :=
  asMod_homology _ i _ fun _ => rfl

def gen (x : X.V.obj n) : (lin χ ρ).obj n := TwistedCoefficientModule.of χ x

def move (c : A) (t : Λ) (x : X.V.obj n) : X.V.obj n := c • ((ρ t).hom.app n x : X.V.obj n)

theorem move_inv (c : A) (t : Λ) (x : X.V.obj n) : move ρ c⁻¹ t⁻¹ (move ρ c t x) = x := by
  rw [move, move, hom_smul, inv_smul_smul]
  show (ρ t⁻¹ * ρ t).hom.app n x = x
  rw [← map_mul, inv_mul_cancel, map_one]; rfl

theorem map_gen (φ : m ⟶ n) (x : X.V.obj m) : (lin χ ρ).map φ (gen χ ρ x) = gen χ ρ (X.V.map φ x) :=
  TwistedCoefficientModule.map_of χ (fun x => X.V.map φ x) (face_smul φ) x

theorem levelRep_of (t : Λ) (x : X.V.obj n) :
    levelRep (((linearize χ).mapEnd X).comp ρ) n t (TwistedCoefficientModule.of χ x) = TwistedCoefficientModule.of χ ((ρ t).hom.app n x : X.V.obj n) :=
  TwistedCoefficientModule.map_of χ (fun x => (ρ t).hom.app n x) (hom_smul (ρ t)) x

theorem gen_move (c : A) (t : Λ) (x : X.V.obj n) : gen χ ρ (move ρ c t x) = MonoidAlgebra.single t (χ c) • gen χ ρ x :=
  ((TwistedCoefficientModule.of_smul χ c _).trans (congrArg (fun y : TwistedCoefficientModule χ (X.V.obj n) => χ c • y) (levelRep_of χ ρ t x).symm)).trans
    (single_smul (levelRep (((linearize χ).mapEnd X).comp ρ) n) t (χ c) (gen χ ρ x)).symm

theorem lin_ext {f g : (lin χ ρ).obj n ⟶ N} (h : ∀ x, f (gen χ ρ x) = g (gen χ ρ x)) : f = g := by
  let := Module.compHom N (algebraMap R (MonoidAlgebra R Λ))
  let τ := levelRep (((linearize χ).mapEnd X).comp ρ) n
  let F (f : (lin χ ρ).obj n ⟶ N) : TwistedCoefficientModule χ (X.V.obj n) →ₗ[R] N :=
    ⟨f.hom.toAddHom, fun c x => (congrArg f.hom (τ.asModuleEquiv_symm_map_smul c x)).trans (f.hom.map_smul _ _)⟩
  exact ModuleCat.hom_ext (LinearMap.ext (LinearMap.congr_fun (TwistedCoefficientModule.hom_ext χ (f := F f) (g := F g) h) :))

theorem lin_desc (w : X.V.obj n → N) (h : ∀ c t x, w (move ρ c t x) = MonoidAlgebra.single t (χ c) • w x) :
    ∃ f : (lin χ ρ).obj n ⟶ N, ∀ x, f (gen χ ρ x) = w x := by
  let := Module.compHom N (algebraMap R (MonoidAlgebra R Λ))
  have : IsScalarTower R (MonoidAlgebra R Λ) N := .of_compHom ..
  let τ := levelRep (((linearize χ).mapEnd X).comp ρ) n
  obtain ⟨F, hF⟩ : ∃ F : TwistedCoefficientModule χ (X.V.obj n) →ₗ[R] N, ∀ x, F (TwistedCoefficientModule.of χ x) = w x :=
    ⟨_, TwistedCoefficientModule.lift_of χ w fun c x => by have := h c 1 x; rwa [move, map_one] at this⟩
  have H (t : Λ) : F ∘ₗ τ t = MonoidAlgebra.single t (1 : R) • F := TwistedCoefficientModule.hom_ext χ fun x =>
    (congrArg F (levelRep_of χ ρ t x)).trans (by simpa [hF, move] using h 1 t x)
  refine ⟨ModuleCat.ofHom (X := τ.asModule) ⟨F.toAddHom, smul_of_single (M := τ.asModule) F.toAddMonoidHom fun t c x => ?_⟩, hF⟩
  rw [single_smul]
  refine (F.map_smul c (τ t x)).trans ((congrArg (fun y : N => c • y) (LinearMap.congr_fun (H t) x)).trans ?_)
  exact (smul_assoc c (MonoidAlgebra.single t (1 : R)) (F x)).symm.trans (congrArg (· • F x) (by simp))

attribute [irreducible] gen lin

theorem nonempty_ten_lin_iso_lin (hχ : ∃ c, IsUnit (χ c - 1)) {D face} (P : Pres (MonoidAlgebra R Λ) D face) (ins : ∀ n, D n → X.V.obj n → Y.V.obj n)
    (nat : ∀ m n φ a x, Y.V.map φ (ins m a x) = ins n (face m n φ a) (X.V.map φ x))
    (eqv : ∀ n a c t x, ins n a (move ρ c t x) = move ρ' c t (ins n a x)) (hZ : ∀ n a x, P.Z a → ∀ c : A, c • ins n a x = ins n a x)
    (hR : ∀ n a s b, P.R a s b → ∃ c t, s = MonoidAlgebra.single t (χ c) ∧ ∀ x, ins n a x = ins n b (move ρ c t x))
    (surj : ∀ n (y : Y.V.obj n), (∀ c : A, c • y = y) ∨ ∃ a x, ins n a x = y)
    (inj : ∀ n a b x y, ins n a x = ins n b y → (P.Z a ∧ P.Z b) ∨ ∃ c t, P.R a (MonoidAlgebra.single t (χ c)) b ∧ y = move ρ c t x) :
    Nonempty (P.simplicialTensor (lin χ ρ) ≅ lin χ ρ') := by
  have dead {n} {y : Y.V.obj n} (h : ∀ c : A, c • y = y) : gen χ ρ' y = 0 := by
    obtain ⟨c, hc⟩ := hχ
    rw [← (hc.map (algebraMap R (MonoidAlgebra R Λ))).smul_eq_zero, map_sub, map_one, sub_smul, one_smul, sub_eq_zero]
    exact (gen_move χ ρ' c 1 y).symm.trans (congrArg _ (by rw [move, map_one]; exact h c))
  choose w hw using fun n a => lin_desc χ ρ (fun x => gen χ ρ' (ins n a x)) fun c t x => by rw [eqv, gen_move]
  obtain ⟨f, hf⟩ := P.desc (lin χ ρ) (lin χ ρ') w (fun n a h => lin_ext χ ρ fun x => (hw ..).trans (dead (hZ n a x h)))
    (fun n a s b h => lin_ext χ ρ fun x => by obtain ⟨c, t, rfl, e⟩ := hR n a s b h; simp [hw, e, eqv, gen_move])
    fun m n φ a => lin_ext χ ρ fun x => by simp [hw, map_gen, nat]
  suffices ∀ n, IsIso (f.app n) from have := NatIso.isIso_of_isIso_app f; ⟨asIso f⟩
  intro n
  have hf' (a x) : f.app n (P.ι _ n a (gen χ ρ x)) = gen χ ρ' (ins n a x) := by rw [← hw, ← hf]; rfl
  obtain ⟨v, h₁, h₂⟩ : ∃ v : Y.V.obj n → (P.simplicialTensor (lin χ ρ)).obj n, (∀ a x, v (ins n a x) = P.ι _ n a (gen χ ρ x)) ∧
      ∀ y, (¬ ∃ a x, ins n a x = y) → v y = 0 := by
    have : Function.FactorsThrough (fun z : D n × X.V.obj n => P.ι _ n z.1 (gen χ ρ z.2)) (ins n).uncurry := by
      rintro ⟨a, x⟩ ⟨b, y⟩ e
      obtain ⟨h, h'⟩ | ⟨c, t, h, rfl⟩ := inj n a b x y e
      · simp [P.ι_zero _ h, P.ι_zero _ h']
      · simp [P.ι_rel _ h, gen_move]
    exact ⟨_, fun a x => this.extend_apply 0 (a, x), fun y h => Function.extend_apply' _ _ _ (by simpa using h)⟩
  obtain ⟨g, hg⟩ := lin_desc χ ρ' v fun c t y => by
    by_cases h : ∃ a x, ins n a x = y
    · obtain ⟨a, x, rfl⟩ := h; rw [← eqv, h₁, h₁, gen_move, map_smul]
    · rw [h₂ y h, smul_zero]; exact h₂ _ fun ⟨a, x, e⟩ => h ⟨a, move ρ c⁻¹ t⁻¹ x, by rw [eqv, e, move_inv]⟩
  refine ⟨g, Pres.obj_ext fun a => lin_ext χ ρ fun x => by simp [hf', hg, h₁], lin_ext χ ρ' fun y => ?_⟩
  obtain h | ⟨a, x, rfl⟩ := surj n y
  · simp [dead h]
  · simp [hg, h₁, hf']

end ArtinAllFields.Tr.SimplicialKoszul
