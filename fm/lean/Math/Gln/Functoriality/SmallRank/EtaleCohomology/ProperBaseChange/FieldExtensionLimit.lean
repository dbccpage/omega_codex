import Gln.Functoriality.SmallRank.EtaleCohomology.Pushforward.IntegralSchemeVanishing
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.EtaleCohomology.Pushforward.FiniteMorphisms
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.Frobenius
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.LongExactSequence
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.Devissage
import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.AffineSpace
import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.ConstantSheafRestriction
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.CartesianVanishing
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.ProjectiveObjects
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory

section fg
variable (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω]
abbrev FGSubalgebra₂ := {R : Subalgebra k Ω // R.FG}
instance : IsDirected (FGSubalgebra₂ k Ω) (· ≤ ·) :=
  ⟨fun a b => ⟨⟨a.1 ⊔ b.1, a.2.sup b.2⟩, le_sup_left (a := a.1), le_sup_right (a := a.1)⟩⟩
instance : Nonempty (FGSubalgebra₂ k Ω) := ⟨⟨⊥, Subalgebra.fg_bot⟩⟩

def fgRing_c1 : FGSubalgebra₂ k Ω ⥤ CommRingCat.{0} where
  obj R := CommRingCat.of R.1
  map h := CommRingCat.ofHom (Subalgebra.inclusion (leOfHom h)).toRingHom

def fgCocone_c1 : Cocone (fgRing_c1 k Ω) where
  pt := CommRingCat.of Ω
  ι := { app R := CommRingCat.ofHom R.1.val.toRingHom }

def fgIsColimit_c1 : IsColimit (fgCocone_c1 k Ω) := by
  haveI := reflectsColimitsOfShape_of_reflectsIsomorphisms (J := FGSubalgebra₂ k Ω) (G := forget CommRingCat.{0})
  refine isColimitOfReflects (forget CommRingCat) (Types.FilteredColimit.isColimitOf _ _ ?_ ?_)
  · intro x
    let y : Ω := x
    refine ⟨⟨Algebra.adjoin k {y}, ⟨{y}, by rw [Finset.coe_singleton]⟩⟩,
      ⟨y, Algebra.subset_adjoin rfl⟩, rfl⟩
  · intro i j xi xj h
    exact ⟨⟨i.1 ⊔ j.1, i.2.sup j.2⟩, homOfLE (show i.1 ≤ i.1 ⊔ j.1 from le_sup_left),
      homOfLE (show j.1 ≤ i.1 ⊔ j.1 from le_sup_right), Subtype.ext h⟩

theorem spm_comp_spm {R S T : Type} [CommRing R] [CommRing S] [CommRing T] (a : R →+* S) (b : S →+* T) :
    specMapOfRingHom₂ b ≫ specMapOfRingHom₂ a = specMapOfRingHom₂ (b.comp a) := by
  rw [specMapOfRingHom₂, specMapOfRingHom₂, specMapOfRingHom₂, ← Spec.map_comp, CommRingCat.ofHom_comp]

instance : IsFiltered (FGSubalgebra₂ k Ω) := inferInstance

def fgOver_c1 : (FGSubalgebra₂ k Ω)ᵒᵖ ⥤ Over (Sp k) where
  obj R := Over.mk (specMapOfRingHom₂ (algebraMap k R.unop.1))
  map h := Over.homMk (specMapOfRingHom₂ (Subalgebra.inclusion (leOfHom h.unop)).toRingHom) (by
    show specMapOfRingHom₂ _ ≫ specMapOfRingHom₂ _ = specMapOfRingHom₂ _
    rw [spm_comp_spm]; congr 1)
  map_id R := by
    ext1
    show specMapOfRingHom₂ _ = 𝟙 (Sp _)
    rw [show (Subalgebra.inclusion (leOfHom (𝟙 R).unop)).toRingHom = RingHom.id _ from RingHom.ext fun _ => rfl]
    simp [specMapOfRingHom₂]
  map_comp f g := by
    ext1; show specMapOfRingHom₂ _ = specMapOfRingHom₂ _ ≫ specMapOfRingHom₂ _; rw [spm_comp_spm]; rfl

def fgCone_c1 : Cone (fgOver_c1 k Ω) where
  pt := Over.mk (specMapOfRingHom₂ (algebraMap k Ω))
  π := { app R := Over.homMk (specMapOfRingHom₂ R.unop.1.val.toRingHom) (by
          show specMapOfRingHom₂ _ ≫ specMapOfRingHom₂ _ = specMapOfRingHom₂ _
          rw [spm_comp_spm]; congr 1)
         naturality R R' h := by
          ext1
          show 𝟙 (Sp Ω) ≫ specMapOfRingHom₂ _ = specMapOfRingHom₂ _ ≫ specMapOfRingHom₂ _
          rw [spm_comp_spm, Category.id_comp]; rfl }

def fgSc_c1 (s : Cone (fgOver_c1 k Ω)) : Cone ((fgRing_c1 k Ω).op ⋙ Scheme.Spec) where
  pt := s.pt.left
  π :=
    { app := fun i => (s.π.app i).left
      naturality := fun i j a => by
        exact (Category.id_comp _).trans (congrArg (fun m => m.left) (s.w a)).symm }

theorem fgIsLimit_c1 : Nonempty (IsLimit (fgCone_c1 k Ω)) := by
  have := ΓSpec.adjunction.{0}.rightAdjoint_preservesLimits.{0, 0}
  have hL : IsLimit (Scheme.Spec.mapCone (fgCocone_c1 k Ω).op) := isLimitOfPreserves Scheme.Spec (fgIsColimit_c1 k Ω).op
  have hfac : ∀ (s : Cone (fgOver_c1 k Ω)) (i : (FGSubalgebra₂ k Ω)ᵒᵖ),
      (hL.lift (fgSc_c1 k Ω s) : s.pt.left ⟶ Sp Ω) ≫ specMapOfRingHom₂ i.unop.1.val.toRingHom = (s.π.app i).left :=
    fun s i => hL.fac (fgSc_c1 k Ω s) i
  have hw : ∀ s : Cone (fgOver_c1 k Ω), (hL.lift (fgSc_c1 k Ω s) : s.pt.left ⟶ Sp Ω) ≫ specMapOfRingHom₂ (algebraMap k Ω) =
      s.pt.hom := by
    intro s
    let i : FGSubalgebra₂ k Ω := ⟨⊥, Subalgebra.fg_bot⟩
    have key : ∀ {T : SmallScheme₂} (L : T ⟶ Sp Ω) (m : T ⟶ Sp i.1), L ≫ specMapOfRingHom₂ i.1.val.toRingHom = m →
        L ≫ specMapOfRingHom₂ (algebraMap k Ω) = m ≫ specMapOfRingHom₂ (algebraMap k i.1) := by
      intro _ L m h
      rw [← h, Category.assoc, spm_comp_spm]; rfl
    exact (key _ _ (hfac s (op i))).trans (Over.w (s.π.app (op i)))
  refine ⟨{ lift := fun s => Over.homMk (hL.lift (fgSc_c1 k Ω s)) (hw s), fac := ?_, uniq := ?_ }⟩
  · intro s i
    apply Over.OverMorphism.ext
    exact hfac s i
  · intro s m hm
    apply Over.OverMorphism.ext
    refine hL.uniq (fgSc_c1 k Ω s) m.left fun i => ?_
    exact congrArg (fun u => u.left) (hm i)

end fg
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z S : SmallScheme₂}

theorem acycMap_comp {g : X ⟶ Y} {h : Y ⟶ Z} (hg : AcycMap Λ g) (hh : AcycMap Λ h) :
    AcycMap Λ (g ≫ h) := by
  intro K hK
  rw [← DerivedArrowOver.tr_comp_cart_eq_cart K g h (g ≫ h) rfl]
  exact (hg.acyc (DerivedArrowOver.tr_isCartesianOfDegree K g h (g ≫ h) rfl) ((DerivedArrowOver.cart_isCartesianOfDegree h K).bdd hK)).comp (hh K hK) rfl (by omega)

theorem acycMap_of_universalHomeomorph (f : X ⟶ Y) [IsIntegralHom f] [UniversallyInjective f] [Surjective f] :
    AcycMap Λ f :=
  fun K _ => (DerivedArrowOver.IsCartesianOfDegree.isPush_of_homeo (DerivedArrowOver.cart_isCartesianOfDegree f K)).acyc

section field
variable (k k' : Type) [Field k] [Field k'] [Algebra k k'] [IsPurelyInseparable k k']

theorem universallyInjective_spm_algebraMap : UniversallyInjective (specMapOfRingHom₂ (algebraMap k k')) := by
  refine ((tfae_universallyInjective (specMapOfRingHom₂ (algebraMap k k'))).out 1 2).2 ?_
  intro K _ g₁ g₂ h
  obtain ⟨φ₁, rfl⟩ := Spec.map_surjective g₁
  obtain ⟨φ₂, rfl⟩ := Spec.map_surjective g₂
  simp only [← Spec.map_comp] at h
  have h' := Spec.map_injective h
  congr 1
  ext1
  apply IsPurelyInseparable.injective_comp_algebraMap k k' K
  have := congrArg CommRingCat.Hom.hom h'
  simpa using this

omit [IsPurelyInseparable k k'] in
theorem isIntegralHom_spm_algebraMap [Algebra.IsAlgebraic k k'] : IsIntegralHom (specMapOfRingHom₂ (algebraMap k k')) :=
  IsIntegralHom.SpecMap_iff.2 fun x => Algebra.IsIntegral.isIntegral x

omit [IsPurelyInseparable k k'] in
theorem surjective_spm_algebraMap : Surjective (specMapOfRingHom₂ (algebraMap k k')) := by
  constructor
  intro y
  refine ⟨IsLocalRing.closedPoint k', ?_⟩
  exact Subsingleton.elim (α := PrimeSpectrum k) _ _

end field
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X Z : SmallScheme₂}
namespace Tri
variable {K₁ K₂ K₃ : D Λ X} (T : Tri K₁ K₂ K₃)

theorem zero_arrow_act_eq_zero {K K' : D Λ X} {m n k : ℤ} (c : EtaleHypercohomology K' n) (h : m + n = k) : (0 : DerivedArrowOver (𝟙 X) m K K').act c k h = 0 := by
  rw [DerivedArrowOver.act_id_map]; exact DerivedArrowOver.zero_comp _ _ _

theorem b_act_a_act_eq_zero {n : ℤ} (c : EtaleHypercohomology K₁ n) : T.b.act (T.a.act c n) n = 0 := by
  rw [DerivedArrowOver.act_act T.b T.a c (a := n) (b := n) (d := 0) (Category.comp_id _) (by omega) (by omega) (by omega), T.b_a]; exact zero_arrow_act_eq_zero _ _

theorem hc_b {n : ℤ} (c : EtaleHypercohomology K₂ n) : T.c.act (T.b.act c n) (n + 1) = 0 := by
  rw [DerivedArrowOver.act_act T.c T.b c (a := n) (b := n + 1) (d := 1) (Category.comp_id _) (by omega) (by omega) (by omega), T.c_b]; exact zero_arrow_act_eq_zero _ _

theorem cohomology_exact_fst {n : ℤ} (x : EtaleHypercohomology K₁ (n + 1)) (h : T.a.act x (n + 1) = 0) : ∃ y : EtaleHypercohomology K₃ n, T.c.act y (n + 1) = x := by
  rw [DerivedArrowOver.act_id_map] at h
  obtain ⟨y, hy⟩ := T.ex₁ n (n + 1) (by omega) _ x h
  exact ⟨y, by rw [DerivedArrowOver.act_id_map]; exact hy⟩

theorem cohomology_exact_snd {n : ℤ} (x : EtaleHypercohomology K₂ n) (h : T.b.act x n = 0) : ∃ y : EtaleHypercohomology K₁ n, T.a.act y n = x := by
  rw [DerivedArrowOver.act_id_map] at h
  obtain ⟨y, hy⟩ := T.ex₂ n _ x h
  exact ⟨y, by rw [DerivedArrowOver.act_id_map]; exact hy⟩

theorem cohomology_exact_thd {n : ℤ} (x : EtaleHypercohomology K₃ n) (h : T.c.act x (n + 1) = 0) : ∃ y : EtaleHypercohomology K₂ n, T.b.act y n = x := by
  rw [DerivedArrowOver.act_id_map] at h
  obtain ⟨y, hy⟩ := T.ex₃ n (n + 1) (by omega) _ x h
  exact ⟨y, by rw [DerivedArrowOver.act_id_map]; exact hy⟩

variable {a : Z ⟶ X} {K₁ K₂ K₃ : D Λ Z} {L₁ L₂ L₃ : D Λ X} {T : Tri K₁ K₂ K₃} {T' : Tri L₁ L₂ L₃}
  {φ₁ : DerivedArrowOver a 0 K₁ L₁} {φ₂ : DerivedArrowOver a 0 K₂ L₂} {φ₃ : DerivedArrowOver a 0 K₃ L₃} (A : Arr T T' a φ₁ φ₂ φ₃)
include A

theorem Arr.nat_a {n : ℤ} (c : EtaleHypercohomology L₁ n) : φ₂.act (T'.a.act c n) n = T.a.act (φ₁.act c n) n := by
  rw [DerivedArrowOver.act_act φ₂ T'.a c (a := n) (b := n) (d := 0) (Category.comp_id _) (by omega) (by omega) (by omega),
    DerivedArrowOver.act_act T.a φ₁ c (a := n) (b := n) (d := 0) (Category.id_comp _) (by omega) (by omega) (by omega), A.a]

theorem Arr.nat_b {n : ℤ} (c : EtaleHypercohomology L₂ n) : φ₃.act (T'.b.act c n) n = T.b.act (φ₂.act c n) n := by
  rw [DerivedArrowOver.act_act φ₃ T'.b c (a := n) (b := n) (d := 0) (Category.comp_id _) (by omega) (by omega) (by omega),
    DerivedArrowOver.act_act T.b φ₂ c (a := n) (b := n) (d := 0) (Category.id_comp _) (by omega) (by omega) (by omega), A.b]

theorem Arr.nat_c {n : ℤ} (c : EtaleHypercohomology L₃ n) : φ₁.act (T'.c.act c (n + 1)) (n + 1) = T.c.act (φ₃.act c n) (n + 1) := by
  rw [DerivedArrowOver.act_act φ₁ T'.c c (a := n + 1) (b := n + 1) (d := 1) (Category.comp_id _) (by omega) (by omega) (by omega),
    DerivedArrowOver.act_act T.c φ₃ c (a := n) (b := n + 1) (d := 1) (Category.id_comp _) (by omega) (by omega) (by omega), A.c]

theorem Arr.inj₁ (n : ℤ) (h2 : Function.Injective (φ₂.actLinearMap (n + 1) (n + 1)))
    (s2 : Function.Surjective (φ₂.actLinearMap n n)) (i3 : Function.Injective (φ₃.actLinearMap n n)) :
    Function.Injective (φ₁.actLinearMap (n + 1) (n + 1)) := by
  rw [injective_iff_map_eq_zero] at h2 ⊢
  intro x hx
  change φ₁.act x (n + 1) = 0 at hx
  have h1 : T'.a.act x (n + 1) = 0 := h2 _ (by
    change φ₂.act _ _ = 0; rw [A.nat_a, hx]; exact map_zero (T.a.actLinearMap (n + 1) (n + 1)))
  obtain ⟨y, rfl⟩ := T'.cohomology_exact_fst x h1
  have h3 : T.c.act (φ₃.act y n) (n + 1) = 0 := by rw [← A.nat_c]; exact hx
  obtain ⟨z', hz'⟩ := T.cohomology_exact_thd _ h3
  obtain ⟨z, rfl⟩ := s2 z'
  have : T'.b.act z n = y := i3 (by
    change φ₃.act _ _ = φ₃.act _ _; rw [A.nat_b]; exact hz')
  subst this; exact T'.hc_b z

theorem Arr.surj₁ (n : ℤ) (s3 : Function.Surjective (φ₃.actLinearMap n n))
    (s2 : Function.Surjective (φ₂.actLinearMap (n + 1) (n + 1))) (i3 : Function.Injective (φ₃.actLinearMap (n + 1) (n + 1))) :
    Function.Surjective (φ₁.actLinearMap (n + 1) (n + 1)) := by
  intro x'
  obtain ⟨g, hg⟩ := s2 (T.a.act x' (n + 1))
  change φ₂.act g (n + 1) = _ at hg
  have hb : T'.b.act g (n + 1) = 0 := (injective_iff_map_eq_zero _).1 i3 _ (by
    change φ₃.act _ _ = 0; rw [A.nat_b, hg]; exact T.b_act_a_act_eq_zero x')
  obtain ⟨f0, rfl⟩ := T'.cohomology_exact_snd g hb
  have ha : T.a.act (φ₁.act f0 (n + 1) - x') (n + 1) = 0 := by
    have e := map_sub (T.a.actLinearMap (n + 1) (n + 1)) (φ₁.act f0 (n + 1)) x'
    change T.a.act _ _ = T.a.act _ _ - T.a.act _ _ at e
    rw [e, ← A.nat_a, hg, sub_self]
  obtain ⟨y', hy'⟩ := T.cohomology_exact_fst _ ha
  obtain ⟨y, rfl⟩ := s3 y'
  refine ⟨f0 - T'.c.act y (n + 1), ?_⟩
  rw [map_sub]
  change φ₁.act f0 (n + 1) - φ₁.act (T'.c.act y (n + 1)) (n + 1) = x'
  rw [A.nat_c, show T.c.act (φ₃.act y n) (n + 1) = _ from hy', sub_sub_cancel]

end Tri
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X Z : SmallScheme₂}

theorem subsingleton_hypercohomology_neg (K : D Λ X) [K.IsGE 0] {n : ℤ} (hn : n < 0) : Subsingleton (EtaleHypercohomology K n) :=
  ⟨fun x y => (DerivedArrowOver.eq_zero_of_le x 0 0 (by omega)).trans (DerivedArrowOver.eq_zero_of_le y 0 0 (by omega)).symm⟩

theorem cart_actL_bijective_of_neg (a : Z ⟶ X) (F : Sh Λ X) {n : ℤ} (hn : n < 0) :
    Function.Bijective ((DerivedArrowOver.cartesianArrow a ((singleTerm₂ Λ X).obj F)).actLinearMap n n) := by
  have : ((derivedEtalePullback Λ a).obj ((singleTerm₂ Λ X).obj F)).IsGE 0 := IsCartesianOfDegree.isGE (DerivedArrowOver.cart_isCartesianOfDegree a _) 0 0 rfl
  have h1 := subsingleton_hypercohomology_neg ((singleTerm₂ Λ X).obj F) hn
  have h2 := subsingleton_hypercohomology_neg ((derivedEtalePullback Λ a).obj ((singleTerm₂ Λ X).obj F)) hn
  exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun y => ⟨0, Subsingleton.elim _ _⟩⟩

theorem exists_shortExact_cart_acyc (a : Z ⟶ X) (h : ∀ F : Sh Λ X, ∃ (G : Sh Λ X) (u : F ⟶ G), Mono u ∧
    (DerivedArrowOver.cartesianArrow a ((singleTerm₂ Λ X).obj G)).Acyc) (F : Sh Λ X) : ∃ (S : ShortComplex (Sh Λ X)) (_ : S.ShortExact),
    S.X₁ = F ∧ (DerivedArrowOver.cartesianArrow a ((singleTerm₂ Λ X).obj S.X₂)).Acyc := by
  obtain ⟨G, u, hu, hG⟩ := h F
  obtain ⟨S, h1, h2, hS⟩ : ∃ S : ShortComplex (Sh Λ X), S.X₁ = F ∧ S.X₂ = G ∧ S.ShortExact :=
    ⟨ShortComplex.mk u (cokernel.π u) (cokernel.condition u), rfl, rfl,
      ShortComplex.ShortExact.mk' (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel u)) hu inferInstance⟩
  subst h2
  exact ⟨S, hS, h1, hG⟩

theorem acycMap_of_embed' (a : Z ⟶ X) (h : ∀ F : Sh Λ X, ∃ (G : Sh Λ X) (u : F ⟶ G), Mono u ∧
    (DerivedArrowOver.cartesianArrow a ((singleTerm₂ Λ X).obj G)).Acyc) : AcycMap Λ a := by
  have key : ∀ n : ℤ, -1 ≤ n → ∀ F : Sh Λ X, Function.Bijective ((DerivedArrowOver.cartesianArrow a ((singleTerm₂ Λ X).obj F)).actLinearMap n n) := by
    intro n hn
    induction n, hn using Int.le_induction with
    | base => exact fun F => cart_actL_bijective_of_neg a F (by omega)
    | succ k hk ih =>
      have inj : ∀ F : Sh Λ X, Function.Injective ((DerivedArrowOver.cartesianArrow a ((singleTerm₂ Λ X).obj F)).actLinearMap (k + 1) (k + 1)) := by
        intro F
        obtain ⟨S, hS, rfl, hG⟩ := exists_shortExact_cart_acyc a h F
        obtain ⟨T, A⟩ := Tri.exists_pull (T' := Tri.ofSES hS) a (DerivedArrowOver.cartesianArrow a _) (DerivedArrowOver.cartesianArrow a _) (DerivedArrowOver.cartesianArrow a _)
          (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
        exact A.inj₁ k (hG (k + 1) (k + 1) (by omega)).1 (ih S.X₂).2 (ih S.X₃).1
      intro F
      obtain ⟨S, hS, rfl, hG⟩ := exists_shortExact_cart_acyc a h F
      obtain ⟨T, A⟩ := Tri.exists_pull (T' := Tri.ofSES hS) a (DerivedArrowOver.cartesianArrow a _) (DerivedArrowOver.cartesianArrow a _) (DerivedArrowOver.cartesianArrow a _)
        (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
      exact ⟨inj S.X₁, A.surj₁ k (ih S.X₃).2 (hG (k + 1) (k + 1) (by omega)).2 (inj S.X₃)⟩
  refine acycMap_of_sheaf a fun F n k hk => ?_
  obtain rfl : n = k := by omega
  rcases lt_or_ge n (-1) with hn | hn
  · exact cart_actL_bijective_of_neg a F (by omega)
  · exact key n hn F

end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z S : SmallScheme₂}

theorem properBaseChange_baseChangeAlong {p : X ⟶ S} (h : UniversalPushforwardBaseChange Λ p) [IsQuasiCompactSeparated S] {S' : SmallScheme₂} [IsQuasiCompactSeparated S'] (g : S' ⟶ S) : BCAlong Λ p g :=
  h p (𝟙 X) (𝟙 S) (IsPullback.id_horiz p) g

theorem PBC_of_isPullback {p : X ⟶ S} (h : UniversalPushforwardBaseChange Λ p) {X' S' : SmallScheme₂} {p' : X' ⟶ S'} {g' : X' ⟶ X} {g : S' ⟶ S}
    (sq : IsPullback g' p' p g) : UniversalPushforwardBaseChange Λ p' := by
  intro X₁ S₁ S₂ _ _ p₁ a b hab g₂
  exact h p₁ (a ≫ g') (b ≫ g) (hab.paste_horiz sq) g₂

theorem universalPushforwardBaseChange_of_isIntegralHom (p : X ⟶ S) [IsIntegralHom p] : UniversalPushforwardBaseChange Λ p := by
  intro X₁ S₁ S₂ _ _ p₁ a b hab g₂
  have : IsIntegralHom p₁ := MorphismProperty.of_isPullback (P := @IsIntegralHom) hab inferInstance
  exact baseChangeAlong_integral p₁ g₂

def HasStalkProperBaseChange (Λ : Type) [CommRing Λ] (p : X ⟶ S) : Prop :=
  ∀ (A : Type) [CommRing A] [SH A] (g : Sp A ⟶ S) ⦃XA X₀ : SmallScheme₂⦄ (pA : XA ⟶ Sp A) (gA : XA ⟶ X) (i : X₀ ⟶ XA)
    (p₀ : X₀ ⟶ Sp (IsLocalRing.ResidueField A)), IsPullback gA pA p g →
    IsPullback i p₀ pA (specMapOfRingHom₂ (IsLocalRing.residue A)) → AcycMap Λ i

theorem HasStalkProperBaseChange.bc {p : X ⟶ S} (h : HasStalkProperBaseChange Λ p) {X' S' : SmallScheme₂} {p' : X' ⟶ S'} {g' : X' ⟶ X} {g : S' ⟶ S}
    (sq : IsPullback g' p' p g) : HasStalkProperBaseChange Λ p' := by
  intro A _ _ gA' XA X₀ pA gA i p₀ h₁ h₂
  exact h A (gA' ≫ g) pA (gA ≫ g') i p₀ (h₁.paste_horiz sq) h₂

theorem properBaseChange_stalkForm {p : X ⟶ S} (h : UniversalPushforwardBaseChange Λ p) : HasStalkProperBaseChange Λ p := by
  intro A _ _ g XA X₀ pA gA i p₀ h₁ h₂
  have hpA : UniversalPushforwardBaseChange Λ pA := PBC_of_isPullback h h₁
  intro K hK
  obtain ⟨a, ha⟩ := hK
  obtain ⟨L, φ, hLa, hφ⟩ := DerivedArrowOver.exists_push pA K a
  obtain ⟨φ₀, hbc⟩ := exists_isBC h₂ φ (DerivedArrowOver.cartesianArrow i K) (DerivedArrowOver.cartesianArrow (specMapOfRingHom₂ (IsLocalRing.residue A)) L)
    (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have hφ₀ : φ₀.IsPush := properBaseChange_baseChangeAlong hpA _ φ₀ φ _ _ hbc ⟨a, ha⟩ hφ
  have hχ : (DerivedArrowOver.cartesianArrow (specMapOfRingHom₂ (IsLocalRing.residue A)) L).Acyc := by
    have : IsSepClosed (IsLocalRing.ResidueField A) := SH.sep
    have H := acycMap_sh (Λ := Λ) A (RingHom.id (IsLocalRing.ResidueField A))
    rw [RingHom.id_comp] at H
    exact H L ⟨a, hLa⟩
  have h3 : ((DerivedArrowOver.cartesianArrow i K).comp φ (i ≫ pA) 0).Acyc := by
    rw [← hbc.w]
    exact hφ₀.acyc.comp hχ _ _
  exact h3.of_comp_right _ _ hφ.acyc

end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z S : SmallScheme₂}

theorem IsBC.trans_c1 {X₁ S₁ X₂ S₂ : SmallScheme₂} {p : X ⟶ S} {p₁ : X₁ ⟶ S₁} {p₂ : X₂ ⟶ S₂} {g₁' : X₁ ⟶ X}
    {g₁ : S₁ ⟶ S} {g₂' : X₂ ⟶ X₁} {g₂ : S₂ ⟶ S₁} {n : ℤ} {K : D Λ X} {L : D Λ S} {K₁ : D Λ X₁} {L₁ : D Λ S₁}
    {K₂ : D Λ X₂} {L₂ : D Λ S₂} {φ : DerivedArrowOver p n K L} {φ₁ : DerivedArrowOver p₁ n K₁ L₁} {φ₂ : DerivedArrowOver p₂ n K₂ L₂}
    {ψ₁ : DerivedArrowOver g₁' 0 K₁ K} {χ₁ : DerivedArrowOver g₁ 0 L₁ L} {ψ₂ : DerivedArrowOver g₂' 0 K₂ K₁} {χ₂ : DerivedArrowOver g₂ 0 L₂ L₁}
    (h₁ : IsBC φ₁ φ ψ₁ χ₁) (h₂ : IsBC φ₂ φ₁ ψ₂ χ₂) :
    IsBC φ₂ φ (ψ₂.comp ψ₁ (g₂' ≫ g₁') 0) (χ₂.comp χ₁ (g₂ ≫ g₁) 0) where
  sq := h₂.sq.paste_horiz h₁.sq
  c₁ := h₂.c₁.comp h₁.c₁ _ _
  c₂ := h₂.c₂.comp h₁.c₂ _ _
  w := by
    have e1 : (g₂' ≫ p₁) ≫ g₁ = (g₂' ≫ g₁') ≫ p := by simp [h₁.sq.w]
    rw [← DerivedArrowOver.comp_assoc φ₂ χ₂ χ₁ (ef := g₂' ≫ p₁) (fg := g₂ ≫ g₁) (efg := (g₂' ≫ g₁') ≫ p) (a := n) (b := 0) (c := n)
      h₂.sq.w.symm rfl e1 (by omega) (by omega) (by omega), h₂.w,
      DerivedArrowOver.comp_assoc ψ₂ φ₁ χ₁ (ef := g₂' ≫ p₁) (fg := g₁' ≫ p) (efg := (g₂' ≫ g₁') ≫ p) (a := n) (b := n) (c := n)
      rfl h₁.sq.w.symm e1 (by omega) (by omega) (by omega), h₁.w,
      ← DerivedArrowOver.comp_assoc ψ₂ ψ₁ φ (ef := g₂' ≫ g₁') (fg := g₁' ≫ p) (efg := (g₂' ≫ g₁') ≫ p) (a := 0) (b := n) (c := n)
      rfl rfl (by simp) (by omega) (by omega) (by omega)]

theorem IsBC.acyc_iff {X₁ X₂ S' : SmallScheme₂} {p : X ⟶ S} {g : S' ⟶ S} {p₁ : X₁ ⟶ S'} {p₂ : X₂ ⟶ S'}
    {g₁' : X₁ ⟶ X} {g₂' : X₂ ⟶ X} {n : ℤ} {K : D Λ X} {L : D Λ S} {K₁ : D Λ X₁} {L₁ : D Λ S'}
    {K₂ : D Λ X₂} {L₂ : D Λ S'} {φ : DerivedArrowOver p n K L} {φ₁ : DerivedArrowOver p₁ n K₁ L₁} {φ₂ : DerivedArrowOver p₂ n K₂ L₂}
    {ψ₁ : DerivedArrowOver g₁' 0 K₁ K} {χ₁ : DerivedArrowOver g 0 L₁ L} {ψ₂ : DerivedArrowOver g₂' 0 K₂ K} {χ₂ : DerivedArrowOver g 0 L₂ L}
    (h₁ : IsBC φ₁ φ ψ₁ χ₁) (h₂ : IsBC φ₂ φ ψ₂ χ₂) : φ₁.Acyc ↔ φ₂.Acyc := by
  have w1 : p₁ ≫ g = g₁' ≫ p := h₁.sq.w.symm
  have w2 : p₂ ≫ g = g₂' ≫ p := h₂.sq.w.symm
  have hw₁ := h₁.w
  have hw₂ := h₂.w
  let e := (h₁.sq.isoIsPullback _ _ h₂.sq).hom
  have he₁ : e ≫ g₂' = g₁' := IsPullback.isoIsPullback_hom_fst _ _ _ _
  have he₂ : e ≫ p₂ = p₁ := IsPullback.isoIsPullback_hom_snd _ _ _ _
  obtain ⟨α, hα⟩ := (h₂.c₁.bij e g₁' he₁ 0 0 (by omega) K₁).2 ψ₁
  obtain ⟨β, hβ⟩ := (h₂.c₂.bij (𝟙 S') g (by simp) 0 0 (by omega) L₁).2 χ₁
  simp only at hα hβ
  have hα' : α.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ (by rw [hα]; exact h₁.c₁) h₂.c₁
  have hβ' : β.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ (by rw [hβ]; exact h₁.c₂) h₂.c₂
  have aA : α.Acyc := ((DerivedArrowOver.isPush_iff_isCartesianOfDegree α).2 hα').acyc
  have bA : β.Acyc := ((DerivedArrowOver.isPush_iff_isCartesianOfDegree β).2 hβ').acyc
  have key : φ₁.comp β p₁ n = α.comp φ₂ p₁ n := by
    apply (h₂.c₂.bij p₁ (g₁' ≫ p) w1 n n (by omega) K₁).1
    simp only
    rw [DerivedArrowOver.comp_assoc φ₁ β χ₂ (ef := p₁) (fg := g) (efg := g₁' ≫ p) (a := n) (b := 0) (c := n) (by simp) (by simp) w1
      (by omega) (by omega) (by omega), hβ, hw₁, ← hα,
      DerivedArrowOver.comp_assoc α ψ₂ φ (ef := g₁') (fg := g₂' ≫ p) (efg := g₁' ≫ p) (a := 0) (b := n) (c := n) he₁ rfl rfl
      (by omega) (by omega) (by omega), ← hw₂,
      ← DerivedArrowOver.comp_assoc α φ₂ χ₂ (ef := p₁) (fg := g₂' ≫ p) (efg := g₁' ≫ p) (a := n) (b := n) (c := n) he₂ w2 w1
      (by omega) (by omega) (by omega)]
  constructor
  · intro h
    have : (α.comp φ₂ p₁ n).Acyc := key ▸ h.comp bA _ _
    exact this.of_comp_left _ _ aA
  · intro h
    have : (φ₁.comp β p₁ n).Acyc := key ▸ aA.comp h _ _
    exact this.of_comp_right _ _ bA

theorem acyc_iff_residue {p : X ⟶ S} (hp : HasStalkProperBaseChange Λ p) {A : Type} [CommRing A] [SH A] {g : Sp A ⟶ S}
    {XA X₀ : SmallScheme₂} {pA : XA ⟶ Sp A} {gA : XA ⟶ X} {i : X₀ ⟶ XA} {p₀ : X₀ ⟶ Sp (IsLocalRing.ResidueField A)}
    (h₁ : IsPullback gA pA p g) {n : ℤ} {K' : D Λ XA} {L' : D Λ (Sp A)} {K₀ : D Λ X₀}
    {L₀ : D Λ (Sp (IsLocalRing.ResidueField A))} {φA : DerivedArrowOver pA n K' L'} {φ₀ : DerivedArrowOver p₀ n K₀ L₀}
    {ψ : DerivedArrowOver i 0 K₀ K'} {χ : DerivedArrowOver (specMapOfRingHom₂ (IsLocalRing.residue A)) 0 L₀ L'} (hb : IsBC φ₀ φA ψ χ)
    (hK : Bdd K') (hL : Bdd L') : φA.Acyc ↔ φ₀.Acyc := by
  have aψ : ψ.Acyc := (hp A g pA gA i p₀ h₁ hb.sq).acyc hb.c₁ hK
  have aχ : χ.Acyc := by
    have : IsSepClosed (IsLocalRing.ResidueField A) := SH.sep
    have H := acycMap_sh (Λ := Λ) A (RingHom.id (IsLocalRing.ResidueField A))
    rw [RingHom.id_comp] at H
    exact H.acyc hb.c₂ hL
  constructor
  · intro h
    have : (φ₀.comp χ (i ≫ pA) n hb.sq.w.symm).Acyc := by rw [hb.w]; exact aψ.comp h _ _
    exact this.of_comp_right _ _ aχ
  · intro h
    have : (ψ.comp φA (i ≫ pA) n rfl).Acyc := by rw [← hb.w]; exact h.comp aχ _ _
    exact this.of_comp_left _ _ aψ

end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z S : SmallScheme₂}

theorem DerivedArrowOver.act_zero_c1 {f : X ⟶ Y} {m n : ℤ} {K : D Λ X} {L : D Λ Y} (φ : DerivedArrowOver f m K L) (k : ℤ) (h : m + n = k) :
    φ.act (0 : EtaleHypercohomology L n) k h = 0 := (φ.actLinearMap n k h).map_zero

theorem DerivedArrowOver.act_sub_c1 {f : X ⟶ Y} {m n : ℤ} {K : D Λ X} {L : D Λ Y} (φ : DerivedArrowOver f m K L) (k : ℤ) (h : m + n = k)
    (a b : EtaleHypercohomology L n) : φ.act (a - b) k h = φ.act a k h - φ.act b k h := (φ.actLinearMap n k h).map_sub a b

theorem PullbackHypercohomologyAlong.res_zero_c1 {K : D Λ X} {T T' : SmallScheme₂} {a : T ⟶ X} {n : ℤ} (b : T' ⟶ T) (a' : T' ⟶ X) (h : b ≫ a = a') :
    (0 : PullbackHypercohomologyAlong K a n).res b a' h = 0 := DerivedArrowOver.act_zero_c1 _ _ _

theorem act_res_nat_c1 {p : X ⟶ S} {n : ℤ} {K : D Λ X} {L : D Λ S} (φ : DerivedArrowOver p n K L)
    {T T' XT XT' : SmallScheme₂} {t : T ⟶ S} {t' : T' ⟶ S} {xT : XT ⟶ X} {xT' : XT' ⟶ X} {pT : XT ⟶ T}
    {pT' : XT' ⟶ T'} (φT : DerivedArrowOver pT n ((derivedEtalePullback Λ xT).obj K) ((derivedEtalePullback Λ t).obj L))
    (φT' : DerivedArrowOver pT' n ((derivedEtalePullback Λ xT').obj K) ((derivedEtalePullback Λ t').obj L))
    (hT : pT ≫ t = xT ≫ p) (hT' : pT' ≫ t' = xT' ≫ p)
    (wT : φT.comp (DerivedArrowOver.cartesianArrow t L) (xT ≫ p) n hT = (DerivedArrowOver.cartesianArrow xT K).comp φ (xT ≫ p) n rfl)
    (wT' : φT'.comp (DerivedArrowOver.cartesianArrow t' L) (xT' ≫ p) n hT' = (DerivedArrowOver.cartesianArrow xT' K).comp φ (xT' ≫ p) n rfl)
    (b : T' ⟶ T) (b' : XT' ⟶ XT) (hb : b ≫ t = t') (hb' : b' ≫ xT = xT') (hpb : b' ≫ pT = pT' ≫ b)
    (m k : ℤ) (hk : n + m = k) (c : PullbackHypercohomologyAlong L t m) :
    φT'.act (c.res b t' hb) k hk = PullbackHypercohomologyAlong.res (K := K) (φT.act c k hk) b' xT' hb' := by
  have e1 : (b' ≫ pT) ≫ t = xT' ≫ p := by rw [Category.assoc, hT, ← Category.assoc, hb']
  have key : (DerivedArrowOver.tr K b' xT xT' hb').comp φT (b' ≫ pT) n rfl =
      φT'.comp (DerivedArrowOver.tr L b t t' hb) (b' ≫ pT) n hpb.symm := by
    apply ((DerivedArrowOver.cart_isCartesianOfDegree t L).bij (b' ≫ pT) (xT' ≫ p) e1 n n (by omega) _).1
    simp only
    rw [DerivedArrowOver.comp_assoc (DerivedArrowOver.tr K b' xT xT' hb') φT (DerivedArrowOver.cartesianArrow t L) (ef := b' ≫ pT) (fg := xT ≫ p)
      (efg := xT' ≫ p) (a := n) (b := n) (c := n) rfl hT e1 (by omega) (by omega) (by omega), wT,
      ← DerivedArrowOver.comp_assoc (DerivedArrowOver.tr K b' xT xT' hb') (DerivedArrowOver.cartesianArrow xT K) φ (ef := xT') (fg := xT ≫ p) (efg := xT' ≫ p)
      (a := 0) (b := n) (c := n) hb' rfl rfl (by omega) (by omega) (by omega), DerivedArrowOver.tr_comp_cart_eq_cart,
      DerivedArrowOver.comp_assoc φT' (DerivedArrowOver.tr L b t t' hb) (DerivedArrowOver.cartesianArrow t L) (ef := b' ≫ pT) (fg := t') (efg := xT' ≫ p)
      (a := n) (b := 0) (c := n) hpb.symm hb e1 (by omega) (by omega) (by omega), DerivedArrowOver.tr_comp_cart_eq_cart, wT']
  unfold PullbackHypercohomologyAlong.res
  rw [DerivedArrowOver.act_act φT' (DerivedArrowOver.tr L b t t' hb) c (ef := b' ≫ pT) (a := m) (b := k) (d := n) hpb.symm (by omega)
    hk (by omega), DerivedArrowOver.act_act (DerivedArrowOver.tr K b' xT xT' hb') φT c (ef := b' ≫ pT) (a := k) (b := k) (d := n) rfl
    hk (by omega) (by omega), key]

theorem acyc_baseChange_cofiltered_limit {I : Type} [SmallCategory I] [IsCofiltered I] (F : I ⥤ Over S) (c : Cone F) (hc : IsLimit c)
    [hQ : ∀ i, IsQuasiCompactSeparated (F.obj i).left] [hA : ∀ {i j} (a : i ⟶ j), IsAffineHom (F.map a).left]
    {p : X ⟶ S} [QuasiCompact p] [IsSeparated p] {n : ℤ} {K : D Λ X} {L : D Λ S} (φ : DerivedArrowOver p n K L)
    (hK : Bdd K) (hL : Bdd L)
    (H : ∀ (i : I) ⦃X' : SmallScheme₂⦄ ⦃p' : X' ⟶ (F.obj i).left⦄ ⦃g' : X' ⟶ X⦄ ⦃K' : D Λ X'⦄
      ⦃L' : D Λ (F.obj i).left⦄ (φ' : DerivedArrowOver p' n K' L') (ψ : DerivedArrowOver g' 0 K' K) (χ : DerivedArrowOver (F.obj i).hom 0 L' L),
      IsBC φ' φ ψ χ → φ'.Acyc)
    ⦃X' : SmallScheme₂⦄ ⦃p' : X' ⟶ c.pt.left⦄ ⦃g' : X' ⟶ X⦄ ⦃K' : D Λ X'⦄ ⦃L' : D Λ c.pt.left⦄
    (φ' : DerivedArrowOver p' n K' L') (ψ : DerivedArrowOver g' 0 K' K) (χ : DerivedArrowOver c.pt.hom 0 L' L) (hb : IsBC φ' φ ψ χ) : φ'.Acyc := by
  let G := F ⋙ Over.pullback p
  let cG := (Over.pullback p).mapCone c
  have hcG : IsLimit cG := isLimitOfPreserves (Over.pullback p) hc
  have sq : ∀ U : Over S, IsPullback ((Over.pullback p).obj U).hom (pullback.fst U.hom p) p U.hom :=
    fun U => (IsPullback.of_hasPullback U.hom p).flip
  have ex : ∀ (V : Over X) (U : Over S) (pr : V.left ⟶ U.left), IsPullback V.hom pr p U.hom →
      ∃ φU : DerivedArrowOver pr n ((derivedEtalePullback Λ V.hom).obj K) ((derivedEtalePullback Λ U.hom).obj L),
        IsBC φU φ (DerivedArrowOver.cartesianArrow V.hom K) (DerivedArrowOver.cartesianArrow U.hom L) :=
    fun V U pr s => exists_isBC s φ _ _ (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have sqi : ∀ i, IsPullback (G.obj i).hom (pullback.fst (F.obj i).hom p) p (F.obj i).hom := fun i => sq (F.obj i)
  have sqc : IsPullback cG.pt.hom (pullback.fst c.pt.hom p) p c.pt.hom := sq c.pt
  choose φi hφi using fun i => ex (G.obj i) (F.obj i) _ (sqi i)
  obtain ⟨φc, hφc⟩ := ex cG.pt c.pt _ sqc
  rw [IsBC.acyc_iff hb hφc]
  have hpbG : ∀ {i j : I} (a : j ⟶ i), (G.map a).left ≫ pullback.fst (F.obj i).hom p =
      pullback.fst (F.obj j).hom p ≫ (F.map a).left := fun a => by
    simp only [G, Functor.comp_map, Over.pullback_map_left]; exact pullback.lift_fst _ _ _
  have hpbc : ∀ i : I, (cG.π.app i).left ≫ pullback.fst (F.obj i).hom p =
      pullback.fst c.pt.hom p ≫ (c.π.app i).left := fun i => by
    simp only [cG, Functor.mapCone_π_app, Over.pullback_map_left]; exact pullback.lift_fst _ _ _
  haveI : ∀ i, IsQuasiCompactSeparated (G.obj i).left := fun i => IsQuasiCompactSeparated.of_hom (pullback.fst (F.obj i).hom p)
  haveI : ∀ {i j : I} (a : i ⟶ j), IsAffineHom (G.map a).left := fun {i j} a => by
    have hs : IsPullback (G.map a).left (pullback.fst (F.obj i).hom p) (pullback.fst (F.obj j).hom p)
        (F.map a).left := by
      refine IsPullback.of_right ?_ (hpbG a) (sqi j)
      rw [Over.w (G.map a), Over.w (F.map a)]; exact sqi i
    exact MorphismProperty.of_isPullback (P := @IsAffineHom) hs.flip (hA a)
  intro m k hk
  have Obj27 := fun i (z : PullbackHypercohomologyAlong L (F.obj i).hom m) => act_res_nat_c1 φ (φi i) φc (hφi i).sq.w.symm hφc.sq.w.symm
    (hφi i).w hφc.w (c.π.app i).left (cG.π.app i).left (Over.w _) (Over.w _) (hpbc i) m k hk z
  have Obj26 := fun {i j : I} (a : j ⟶ i) (z : PullbackHypercohomologyAlong L (F.obj i).hom m) => act_res_nat_c1 φ (φi i) (φi j)
    (hφi i).sq.w.symm (hφi j).sq.w.symm (hφi i).w (hφi j).w (F.map a).left (G.map a).left (Over.w _)
    (Over.w _) (hpbG a) m k hk z
  constructor
  · intro c₁ c₂ h12
    simp only at h12
    have h0 : φc.act (c₁ - c₂) k hk = 0 := by rw [DerivedArrowOver.act_sub_c1, h12, sub_self]
    rw [← sub_eq_zero]
    obtain ⟨i, z, hz⟩ := lim_surj F c hc L hL m (c₁ - c₂)
    have hz' : z.res (c.π.app i).left c.pt.hom (Over.w _) = c₁ - c₂ := hz
    rw [← hz'] at h0 ⊢
    rw [Obj27 i z] at h0
    obtain ⟨j, a, hja⟩ := lim_inj G cG hcG K hK k i _ h0
    rw [← Obj26 a z] at hja
    have hz0 : z.res (F.map a).left (F.obj j).hom (Over.w _) = 0 :=
      ((H j _ _ _ (hφi j)) m k hk).1 (hja.trans (DerivedArrowOver.act_zero_c1 _ _ _).symm)
    have hw : (c.π.app j).left ≫ (F.map a).left = (c.π.app i).left := by
      rw [← Over.comp_left, c.w a]
    have e := PullbackHypercohomologyAlong.res_res z (F.map a).left (F.obj j).hom (c.π.app j).left c.pt.hom (Over.w _) (Over.w _)
    rw [hz0, PullbackHypercohomologyAlong.res_zero_c1] at e
    simp only [hw] at e
    exact e.symm
  · intro x
    obtain ⟨i, y, hy⟩ := lim_surj G cG hcG K hK k x
    obtain ⟨z, hz⟩ := ((H i _ _ _ (hφi i)) m k hk).2 y
    simp only at hz
    refine ⟨PullbackHypercohomologyAlong.res (K := L) z (c.π.app i).left c.pt.hom (Over.w _), ?_⟩
    simp only
    rw [Obj27 i z, hz]; exact hy

end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
def FieldExtInvarianceSepClosed (Λ : Type) [CommRing Λ] : Prop := ∀ (k Ω : Type) [Field k] [IsSepClosed k] [Field Ω] [IsAlgClosed Ω]
  (r : k →+* Ω) ⦃Y Y' : SmallScheme₂⦄ (q : Y ⟶ Sp k) [QuasiCompact q] [IsSeparated q], HasStalkProperBaseChange Λ q →
  ∀ (g' : Y' ⟶ Y) (q' : Y' ⟶ Sp Ω), IsPullback g' q' q (specMapOfRingHom₂ r) → AcycMap Λ g'
def FieldExtInvarianceAlgClosed (Λ : Type) [CommRing Λ] : Prop := ∀ (k Ω : Type) [Field k] [IsAlgClosed k] [Field Ω] [IsAlgClosed Ω]
  (r : k →+* Ω) ⦃Y Y' : SmallScheme₂⦄ (q : Y ⟶ Sp k) [QuasiCompact q] [IsSeparated q], HasStalkProperBaseChange Λ q →
  ∀ (g' : Y' ⟶ Y) (q' : Y' ⟶ Sp Ω), IsPullback g' q' q (specMapOfRingHom₂ r) → AcycMap Λ g'
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z S : SmallScheme₂}

theorem IsBC.acyc_iff_of_isBC {X₁ X₂ S' : SmallScheme₂} {p : X ⟶ S} {g₁ g₂ : S' ⟶ S} (e : g₁ = g₂) {p₁ : X₁ ⟶ S'}
    {p₂ : X₂ ⟶ S'} {g₁' : X₁ ⟶ X} {g₂' : X₂ ⟶ X} {n : ℤ} {K : D Λ X} {L : D Λ S} {K₁ : D Λ X₁}
    {L₁ : D Λ S'} {K₂ : D Λ X₂} {L₂ : D Λ S'} {φ : DerivedArrowOver p n K L} {φ₁ : DerivedArrowOver p₁ n K₁ L₁} {φ₂ : DerivedArrowOver p₂ n K₂ L₂}
    {ψ₁ : DerivedArrowOver g₁' 0 K₁ K} {χ₁ : DerivedArrowOver g₁ 0 L₁ L} {ψ₂ : DerivedArrowOver g₂' 0 K₂ K} {χ₂ : DerivedArrowOver g₂ 0 L₂ L}
    (h₁ : IsBC φ₁ φ ψ₁ χ₁) (h₂ : IsBC φ₂ φ ψ₂ χ₂) : φ₁.Acyc ↔ φ₂.Acyc := by
  subst e
  exact h₁.acyc_iff h₂

theorem acyc_iff_of_isBC_algClosed (h : FieldExtInvarianceSepClosed Λ) {k Ω : Type} [Field k] [IsSepClosed k] [Field Ω] [IsAlgClosed Ω]
    (r : k →+* Ω) {X₀ XΩ : SmallScheme₂} {p₀ : X₀ ⟶ Sp k} [QuasiCompact p₀] [IsSeparated p₀] (hp : HasStalkProperBaseChange Λ p₀)
    {pΩ : XΩ ⟶ Sp Ω} {j : XΩ ⟶ X₀} {n : ℤ} {K₀ : D Λ X₀} {L₀ : D Λ (Sp k)} {KΩ : D Λ XΩ}
    {LΩ : D Λ (Sp Ω)} {φ₀ : DerivedArrowOver p₀ n K₀ L₀} {φΩ : DerivedArrowOver pΩ n KΩ LΩ} {ψ : DerivedArrowOver j 0 KΩ K₀}
    {χ : DerivedArrowOver (specMapOfRingHom₂ r) 0 LΩ L₀} (hb : IsBC φΩ φ₀ ψ χ) (hK : Bdd K₀) : φ₀.Acyc ↔ φΩ.Acyc := by
  have aψ : ψ.Acyc := (h k Ω r p₀ hp j pΩ hb.sq).acyc hb.c₁ hK
  have aχ : χ.Acyc := (DerivedArrowOver.isCartesianOfDegree_iff_acyc χ).1 hb.c₂
  constructor
  · intro h0
    have : (φΩ.comp χ (j ≫ p₀) n hb.sq.w.symm).Acyc := by rw [hb.w]; exact aψ.comp h0 _ _
    exact this.of_comp_right _ _ aχ
  · intro h1
    have : (ψ.comp φ₀ (j ≫ p₀) n rfl).Acyc := by rw [← hb.w]; exact h1.comp aχ _ _
    exact this.of_comp_left _ _ aψ

theorem exists_isBC_acyc_iff_geometricPoint (h : FieldExtInvarianceSepClosed Λ) {p : X ⟶ S} [QuasiCompact p] [IsSeparated p] (hp : HasStalkProperBaseChange Λ p) {A : Type}
    [CommRing A] [SH A] {Ω : Type} [Field Ω] [IsAlgClosed Ω] (gA : Sp A ⟶ S)
    (r : IsLocalRing.ResidueField A →+* Ω) {XA : SmallScheme₂} {pA : XA ⟶ Sp A} {gA' : XA ⟶ X}
    (sq : IsPullback gA' pA p gA) {n : ℤ} {K : D Λ X} {L : D Λ S} {K' : D Λ XA} {L' : D Λ (Sp A)}
    {φ : DerivedArrowOver p n K L} {φA : DerivedArrowOver pA n K' L'} {ψ : DerivedArrowOver gA' 0 K' K} {χ : DerivedArrowOver gA 0 L' L} (hb : IsBC φA φ ψ χ)
    (hK : Bdd K) (hL : Bdd L) :
    ∃ (XΩ : SmallScheme₂) (pΩ : XΩ ⟶ Sp Ω) (gΩ : XΩ ⟶ X) (KΩ : D Λ XΩ) (LΩ : D Λ (Sp Ω)) (φΩ : DerivedArrowOver pΩ n KΩ LΩ)
      (ψΩ : DerivedArrowOver gΩ 0 KΩ K) (χΩ : DerivedArrowOver (specMapOfRingHom₂ r ≫ specMapOfRingHom₂ (IsLocalRing.residue A) ≫ gA) 0 LΩ L),
      IsBC φΩ φ ψΩ χΩ ∧ (φA.Acyc ↔ φΩ.Acyc) := by
  have : IsSepClosed (IsLocalRing.ResidueField A) := SH.sep
  have hK' : Bdd K' := hb.c₁.bdd hK
  have hL' : Bdd L' := hb.c₂.bdd hL
  have : QuasiCompact pA := MorphismProperty.of_isPullback (P := @QuasiCompact) sq inferInstance
  have : IsSeparated pA := MorphismProperty.of_isPullback (P := @IsSeparated) sq inferInstance
  have sq0 := IsPullback.of_hasPullback pA (specMapOfRingHom₂ (IsLocalRing.residue A))
  obtain ⟨φ₀, hb0⟩ := exists_isBC sq0 φA (DerivedArrowOver.cartesianArrow _ K') (DerivedArrowOver.cartesianArrow _ L') (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have : QuasiCompact (pullback.snd pA (specMapOfRingHom₂ (IsLocalRing.residue A))) :=
    MorphismProperty.of_isPullback (P := @QuasiCompact) sq0 inferInstance
  have : IsSeparated (pullback.snd pA (specMapOfRingHom₂ (IsLocalRing.residue A))) :=
    MorphismProperty.of_isPullback (P := @IsSeparated) sq0 inferInstance
  have hp₀ : HasStalkProperBaseChange Λ (pullback.snd pA (specMapOfRingHom₂ (IsLocalRing.residue A))) := hp.bc (sq0.paste_horiz sq)
  have sq1 := IsPullback.of_hasPullback (pullback.snd pA (specMapOfRingHom₂ (IsLocalRing.residue A))) (specMapOfRingHom₂ r)
  obtain ⟨φΩ, hb1⟩ := exists_isBC sq1 φ₀ (DerivedArrowOver.cartesianArrow _ _) (DerivedArrowOver.cartesianArrow _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  refine ⟨_, _, _, _, _, φΩ, _, _, (hb.trans_c1 hb0).trans_c1 hb1, ?_⟩
  rw [acyc_iff_residue hp sq hb0 hK' hL']
  exact acyc_iff_of_isBC_algClosed h r hp₀ hb1 (hb0.c₁.bdd hK')

end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z S : SmallScheme₂}

theorem isIso_of_comp_c1 {k F Ω : Type} [Field k] [Field F] [Field Ω] (r : F →+* Ω) (c : Sp F ⟶ Sp k)
    (h : IsIso (specMapOfRingHom₂ r ≫ c)) : IsIso c := by
  obtain ⟨φc, rfl⟩ : ∃ φc : CommRingCat.of k ⟶ CommRingCat.of F, Spec.map φc = c :=
    ⟨Spec.preimage c, Spec.map_preimage c⟩
  rw [specMapOfRingHom₂, ← Spec.map_comp, isIso_SpecMap_iff] at h
  rw [isIso_SpecMap_iff]
  refine ⟨φc.hom.injective, fun y => ?_⟩
  obtain ⟨x, hx⟩ := h.2 (r y)
  exact ⟨x, r.injective (by simpa using hx)⟩

theorem fg_push_c1 {k : Type} [Field k] [IsAlgClosed k] {R : Type} [CommRing R] [Algebra k R]
    [Algebra.FiniteType k R] {Y : SmallScheme₂} (q : Y ⟶ Sp k) [QuasiCompact q] [IsSeparated q] (hq : HasStalkProperBaseChange Λ q)
    {K : D Λ Y} {L : D Λ (Sp k)} (φ : DerivedArrowOver q 0 K L) (hφ : φ.IsPush) (hK : Bdd K)
    ⦃X' : SmallScheme₂⦄ ⦃p' : X' ⟶ Sp R⦄ ⦃g' : X' ⟶ Y⦄ ⦃K' : D Λ X'⦄ ⦃L' : D Λ (Sp R)⦄ (φ' : DerivedArrowOver p' 0 K' L')
    (ψ : DerivedArrowOver g' 0 K' K) (χ : DerivedArrowOver (specMapOfRingHom₂ (algebraMap k R)) 0 L' L) (hb : IsBC φ' φ ψ χ) : φ'.IsPush := by
  have : QuasiCompact p' := MorphismProperty.of_isPullback (P := @QuasiCompact) hb.sq inferInstance
  have : IsSeparated p' := MorphismProperty.of_isPullback (P := @IsSeparated) hb.sq inferInstance
  have : IsQuasiCompactSeparated X' := IsQuasiCompactSeparated.of_hom p'
  have hL : Bdd L := hφ.bdd hK
  have : LocallyOfFiniteType (specMapOfRingHom₂ (algebraMap k R)) := by
    rw [specMapOfRingHom₂, HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.2 inferInstance
  refine DerivedArrowOver.isPush_of_strLoc φ' (hb.c₁.bdd hK) (hb.c₂.bdd hL)
    (fun x => ∃ (y : Sp k ⟶ Sp R) (e : Sp x.Ω ⟶ Sp k), y ≫ specMapOfRingHom₂ (algebraMap k R) = 𝟙 _ ∧ IsIso e ∧ x.x = e ≫ y)
    (fun M hM => isZero_of_closed (specMapOfRingHom₂ (algebraMap k R)) M fun y hy =>
      hM ⟨k, y⟩ ⟨y, 𝟙 _, hy, inferInstance, (Category.id_comp _).symm⟩) ?_
  rintro x ⟨y, e, hy, he, hxy⟩ A _ _ g₁ r₁ - hx - X'' p'' g'' K'' L'' φ'' ψ'' χ'' hb''
  have hb2 := hb.trans_c1 hb''
  obtain ⟨φ₀, hb0⟩ := exists_isBC (IsPullback.of_hasPullback p'' (specMapOfRingHom₂ (IsLocalRing.residue A))) φ''
    (DerivedArrowOver.cartesianArrow _ K'') (DerivedArrowOver.cartesianArrow (specMapOfRingHom₂ (IsLocalRing.residue A)) L'') (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have hK'' : Bdd K'' := hb''.c₁.bdd (hb.c₁.bdd hK)
  have hL'' : Bdd L'' := hb''.c₂.bdd (hb.c₂.bdd hL)
  rw [acyc_iff_residue hq hb2.sq hb0 hK'' hL'']
  have hb02 := hb2.trans_c1 hb0
  have hc : IsIso (specMapOfRingHom₂ (IsLocalRing.residue A) ≫ g₁ ≫ specMapOfRingHom₂ (algebraMap k R)) := by
    apply isIso_of_comp_c1 r₁
    have : specMapOfRingHom₂ r₁ ≫ specMapOfRingHom₂ (IsLocalRing.residue A) ≫ g₁ ≫ specMapOfRingHom₂ (algebraMap k R) = e := by
      rw [← Category.assoc, spm_comp_spm, ← Category.assoc, hx, hxy, Category.assoc, hy, Category.comp_id]
    rw [this]; exact he
  exact (baseChangeAlong_etale q _ φ₀ φ _ _ hb02 hK hφ).acyc

theorem fieldExtInvarianceAlgClosed_c1 : FieldExtInvarianceAlgClosed Λ := by
  intro k Ω _ _ _ _ r Y Y' q _ _ hq g' q' sq K hK
  let _ := r.toAlgebra
  obtain ⟨a, ha⟩ := hK
  obtain ⟨L, φ, hLa, hφ⟩ := DerivedArrowOver.exists_push q K a
  have hL : Bdd L := ⟨a, hLa⟩
  obtain ⟨φΩ, hbΩ⟩ := exists_isBC sq φ (DerivedArrowOver.cartesianArrow g' K) (DerivedArrowOver.cartesianArrow (specMapOfRingHom₂ r) L) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
    (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  obtain ⟨hc⟩ := fgIsLimit_c1 k Ω
  have hQ : ∀ i, IsQuasiCompactSeparated ((fgOver_c1 k Ω).obj i).left := fun i => inferInstanceAs (IsQuasiCompactSeparated (Spec (CommRingCat.of _)))
  have hAf : ∀ {i j : (FGSubalgebra₂ k Ω)ᵒᵖ} (a : i ⟶ j), IsAffineHom ((fgOver_c1 k Ω).map a).left :=
    fun a => inferInstanceAs (IsAffineHom (Spec.map _))
  have hA : φΩ.Acyc := by
    refine acyc_baseChange_cofiltered_limit (fgOver_c1 k Ω) (fgCone_c1 k Ω) hc φ ⟨a, ha⟩ hL ?_ φΩ _ _ hbΩ
    intro i X' p' g'' K' L' φ' ψ χ hb
    have : Algebra.FiniteType k i.unop.1 := (Subalgebra.fg_iff_finiteType _).1 i.unop.2
    exact (fg_push_c1 q hq φ hφ ⟨a, ha⟩ φ' ψ χ hb).acyc
  have aχ : (DerivedArrowOver.cartesianArrow (specMapOfRingHom₂ r) L).Acyc := (DerivedArrowOver.isCartesianOfDegree_iff_acyc _).1 (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have : ((DerivedArrowOver.cartesianArrow g' K).comp φ (g' ≫ q) 0 rfl).Acyc := by
    rw [← hbΩ.w]; exact hA.comp aχ _ _
  exact this.of_comp_right _ _ hφ.acyc

end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z S : SmallScheme₂}

theorem spm_ringHom_comp {R T U : Type} [CommRing R] [CommRing T] [CommRing U] (a : R →+* T) (b : T →+* U) :
    specMapOfRingHom₂ (b.comp a) = specMapOfRingHom₂ b ≫ specMapOfRingHom₂ a := by
  rw [← Spec.map_comp]; rfl

theorem fieldExtInvarianceSepClosed_of_algClosed (h : FieldExtInvarianceAlgClosed Λ) : FieldExtInvarianceSepClosed Λ := by
  intro k Ω _ _ _ _ r Y Y' q _ _ hq g' q' sq
  let _ : Algebra k Ω := r.toAlgebra
  let k' := algebraicClosure k Ω
  have : IsAlgClosed k' := IsAlgClosure.isAlgClosed k
  let ι := algebraMap k k'
  let ι' := algebraMap k' Ω
  have hr : specMapOfRingHom₂ r = specMapOfRingHom₂ ι' ≫ specMapOfRingHom₂ ι := by
    rw [← spm_ringHom_comp]; rfl
  have sq1 : IsPullback (pullback.fst q (specMapOfRingHom₂ ι)) (pullback.snd q (specMapOfRingHom₂ ι)) q (specMapOfRingHom₂ ι) :=
    IsPullback.of_hasPullback _ _
  let u : Y' ⟶ pullback q (specMapOfRingHom₂ ι) := pullback.lift g' (q' ≫ specMapOfRingHom₂ ι') (by rw [sq.w, hr, Category.assoc])
  have s : IsPullback (u ≫ pullback.fst q (specMapOfRingHom₂ ι)) q' q (specMapOfRingHom₂ ι' ≫ specMapOfRingHom₂ ι) := by
    rw [pullback.lift_fst, ← hr]; exact sq
  have sq2 : IsPullback u q' (pullback.snd q (specMapOfRingHom₂ ι)) (specMapOfRingHom₂ ι') :=
    IsPullback.of_right s (pullback.lift_snd _ _ _) sq1
  have : IsIntegralHom (specMapOfRingHom₂ ι) := isIntegralHom_spm_algebraMap k k'
  have : UniversallyInjective (specMapOfRingHom₂ ι) := universallyInjective_spm_algebraMap k k'
  have : Surjective (specMapOfRingHom₂ ι) := surjective_spm_algebraMap k k'
  have : IsIntegralHom (pullback.fst q (specMapOfRingHom₂ ι)) :=
    MorphismProperty.of_isPullback (P := @IsIntegralHom) sq1.flip inferInstance
  have : UniversallyInjective (pullback.fst q (specMapOfRingHom₂ ι)) :=
    MorphismProperty.of_isPullback (P := @UniversallyInjective) sq1.flip inferInstance
  have : Surjective (pullback.fst q (specMapOfRingHom₂ ι)) :=
    MorphismProperty.of_isPullback (P := @Surjective) sq1.flip inferInstance
  have : QuasiCompact (pullback.snd q (specMapOfRingHom₂ ι)) :=
    MorphismProperty.of_isPullback (P := @QuasiCompact) sq1 inferInstance
  have : IsSeparated (pullback.snd q (specMapOfRingHom₂ ι)) :=
    MorphismProperty.of_isPullback (P := @IsSeparated) sq1 inferInstance
  have hg : g' = u ≫ pullback.fst q (specMapOfRingHom₂ ι) := (pullback.lift_fst _ _ _).symm
  rw [hg]
  exact acycMap_comp (h k' Ω ι' (pullback.snd q (specMapOfRingHom₂ ι)) (hq.bc sq1) u q' sq2) (acycMap_of_universalHomeomorph _)

end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z S : SmallScheme₂}

theorem bcAlong_of_hasStalkProperBaseChange (h : FieldExtInvarianceSepClosed Λ) {p : X ⟶ S} [QuasiCompact p] [IsSeparated p] (hp : HasStalkProperBaseChange Λ p)
    [IsQuasiCompactSeparated S] {S' : SmallScheme₂} [IsQuasiCompactSeparated S'] (g : S' ⟶ S) : BCAlong Λ p g := by
  intro X' p' g' n K L K' L' φ' φ ψ χ hb hK hφ
  have : QuasiCompact p' := MorphismProperty.of_isPullback (P := @QuasiCompact) hb.sq inferInstance
  have : IsSeparated p' := MorphismProperty.of_isPullback (P := @IsSeparated) hb.sq inferInstance
  have : IsQuasiCompactSeparated X' := IsQuasiCompactSeparated.of_hom p'
  have : IsQuasiCompactSeparated X := IsQuasiCompactSeparated.of_hom p
  have hL : Bdd L := hφ.bdd hK
  have hK' : Bdd K' := hb.c₁.bdd hK
  have hL' : Bdd L' := hb.c₂.bdd hL
  have hp' : HasStalkProperBaseChange Λ p' := hp.bc hb.sq
  refine DerivedArrowOver.isPush_of_strLoc φ' hK' hL' (fun _ => True) (fun M hM => isZero_of_small M fun x _ => hM x trivial) ?_
  intro x _ A _ _ g₁ r _ hx _ X'' p'' g'' K'' L'' φ'' ψ'' χ'' hb''
  obtain ⟨_, _, _, _, _, φΩ, _, _, hbΩ, hiff⟩ := exists_isBC_acyc_iff_geometricPoint h hp' g₁ r hb''.sq hb'' hK' hL'
  rw [hiff]
  obtain ⟨B, _, _, s, rB, hs, hsx, _⟩ := exists_strLoc (x.map g)
  have sqB := IsPullback.of_hasPullback p s
  obtain ⟨φB, hbB⟩ := exists_isBC sqB φ (DerivedArrowOver.cartesianArrow _ K) (DerivedArrowOver.cartesianArrow _ L) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have hφB : φB.Acyc := (bcAlong_of_isProEt p s hs φB φ _ _ hbB hK hφ).acyc
  obtain ⟨_, _, _, _, _, φBΩ, _, _, hbBΩ, hiffB⟩ := exists_isBC_acyc_iff_geometricPoint h hp s rB sqB hbB hK hL
  have e1 : specMapOfRingHom₂ r ≫ specMapOfRingHom₂ (IsLocalRing.residue A) ≫ g₁ = x.x := by
    rw [← Category.assoc, ← spm_ringHom_comp, hx]
  have e2 : specMapOfRingHom₂ rB ≫ specMapOfRingHom₂ (IsLocalRing.residue B) ≫ s = x.x ≫ g := by
    rw [← Category.assoc, ← spm_ringHom_comp, hsx]; rfl
  have e : (specMapOfRingHom₂ r ≫ specMapOfRingHom₂ (IsLocalRing.residue A) ≫ g₁) ≫ g = specMapOfRingHom₂ rB ≫ specMapOfRingHom₂ (IsLocalRing.residue B) ≫ s := by
    rw [e1, e2]
  exact (IsBC.acyc_iff_of_isBC e (hb.trans_c1 hbΩ) hbBΩ).2 (hiffB.1 hφB)

theorem properBaseChange_of_stalkForm (h : FieldExtInvarianceSepClosed Λ) {p : X ⟶ S} [QuasiCompact p] [IsSeparated p] (hp : HasStalkProperBaseChange Λ p) : UniversalPushforwardBaseChange Λ p := by
  intro X₁ S₁ S' _ _ p₁ a b hab g
  have : QuasiCompact p₁ := MorphismProperty.of_isPullback (P := @QuasiCompact) hab inferInstance
  have : IsSeparated p₁ := MorphismProperty.of_isPullback (P := @IsSeparated) hab inferInstance
  exact bcAlong_of_hasStalkProperBaseChange h (hp.bc hab) g

end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z S : SmallScheme₂}
theorem UniversalPushforwardBaseChange.comp {p : X ⟶ Y} {q : Y ⟶ S} [QuasiCompact q] [IsSeparated q] (h₁ : UniversalPushforwardBaseChange Λ p) (h₂ : UniversalPushforwardBaseChange Λ q) :
    UniversalPushforwardBaseChange Λ (p ≫ q) := universalPushforwardBaseChange_comp h₁ h₂
theorem UniversalPushforwardBaseChange.bc {p : X ⟶ S} (h : UniversalPushforwardBaseChange Λ p) {X' S' : SmallScheme₂} {p' : X' ⟶ S'} {g' : X' ⟶ X} {g : S' ⟶ S}
    (sq : IsPullback g' p' p g) : UniversalPushforwardBaseChange Λ p' := PBC_of_isPullback h sq
theorem UniversalPushforwardBaseChange.baseChangeAlong_of_properBaseChange {p : X ⟶ S} (h : UniversalPushforwardBaseChange Λ p) [IsQuasiCompactSeparated S] {S' : SmallScheme₂} [IsQuasiCompactSeparated S'] (g : S' ⟶ S) : BCAlong Λ p g := properBaseChange_baseChangeAlong h g
theorem universalPushforwardBaseChange_integral (p : X ⟶ S) [IsIntegralHom p] : UniversalPushforwardBaseChange Λ p := universalPushforwardBaseChange_of_isIntegralHom p
def PStalk (Λ : Type) [CommRing Λ] (p : X ⟶ S) : Prop :=
  ∀ (A : Type) [CommRing A] [SH A] (g : Sp A ⟶ S) ⦃XA X₀ : SmallScheme₂⦄ (pA : XA ⟶ Sp A) (gA : XA ⟶ X) (i : X₀ ⟶ XA)
    (p₀ : X₀ ⟶ Sp (IsLocalRing.ResidueField A)), IsPullback gA pA p g →
    IsPullback i p₀ pA (specMapOfRingHom₂ (IsLocalRing.residue A)) → AcycMap Λ i
theorem UniversalPushforwardBaseChange.pstalk {p : X ⟶ S} (h : UniversalPushforwardBaseChange Λ p) : PStalk Λ p := properBaseChange_stalkForm h
theorem PStalk.pbc {p : X ⟶ S} [QuasiCompact p] [IsSeparated p] (h : PStalk Λ p) : UniversalPushforwardBaseChange Λ p :=
  properBaseChange_of_stalkForm (fieldExtInvarianceSepClosed_of_algClosed fieldExtInvarianceAlgClosed_c1) h
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ]
theorem isPullback_of_isDominant_of_universallyClosed {W Zb S V : SmallScheme₂} (j' : W ⟶ Zb) [IsOpenImmersion j'] [IsDominant j'] (a : W ⟶ V)
    [UniversallyClosed a] (r : Zb ⟶ S) [IsSeparated r] (v : V ⟶ S) [IsOpenImmersion v] (w : j' ≫ r = a ≫ v) :
    IsPullback j' a r v := by
  set l : W ⟶ pullback r v := pullback.lift j' a w with hl
  have h1 : l ≫ pullback.fst r v = j' := pullback.lift_fst _ _ _
  have h2 : l ≫ pullback.snd r v = a := pullback.lift_snd _ _ _
  have : IsOpenImmersion (l ≫ pullback.fst r v) := by rw [h1]; infer_instance
  have : IsOpenImmersion l := .of_comp l (pullback.fst r v)
  have : UniversallyClosed (l ≫ pullback.snd r v) := by rw [h2]; infer_instance
  have : UniversallyClosed l := .of_comp_of_isSeparated l (pullback.snd r v)
  have hcl : IsClosed (Set.range l) := l.isClosedMap.isClosed_range
  have hd : Dense (Set.range l) := by
    rw [dense_iff_inter_open]
    intro O hO hne
    have hop : IsOpen ((pullback.fst r v) '' O) := (pullback.fst r v).isOpenEmbedding.isOpenMap _ hO
    obtain ⟨y, hy⟩ := hne
    have hj : DenseRange j' := j'.denseRange
    obtain ⟨z, hz⟩ := hj.exists_mem_open hop ⟨_, y, hy, rfl⟩
    obtain ⟨o, ho, e⟩ := hz
    refine ⟨o, ho, z, ?_⟩
    apply (pullback.fst r v).isOpenEmbedding.injective
    rw [e, ← Scheme.Hom.comp_apply, h1]
  have hs : Function.Surjective l := by
    rw [← Set.range_eq_univ, ← hcl.closure_eq]; exact hd.closure_eq
  have : IsIso l := (isIso_iff_isOpenImmersion_and_epi_base l).2 ⟨inferInstance, (TopCat.epi_iff_surjective _).2 hs⟩
  exact IsPullback.of_iso_pullback ⟨w⟩ (asIso l) h1 h2
theorem exists_isPullback_isProper_closure {S Z Y W A : SmallScheme₂} {g : Z ⟶ S} {h : Y ⟶ S} [IsProper g] [IsProper h] (hg : UniversalPushforwardBaseChange Λ g)
    (hh : UniversalPushforwardBaseChange Λ h) (w : W ⟶ Z) [IsOpenImmersion w] [QuasiCompact w] (j : A ⟶ Y) [IsOpenImmersion j] (c : W ⟶ A)
    [UniversallyClosed c] (hw : w ≫ g = c ≫ j ≫ h) :
    ∃ (Zb : SmallScheme₂) (j' : W ⟶ Zb) (p : Zb ⟶ Z) (q : Zb ⟶ Y), IsOpenImmersion j' ∧ QuasiCompact j' ∧
      IsPullback j' (𝟙 W) p w ∧ IsPullback j' c q j ∧ UniversalPushforwardBaseChange Λ p ∧ UniversalPushforwardBaseChange Λ q ∧ IsProper p ∧ IsProper q := by
  set γ : W ⟶ pullback g h := pullback.lift w (c ≫ j) (by simpa using hw) with hγ
  have e1 : γ ≫ pullback.fst g h = w := pullback.lift_fst _ _ _
  have e2 : γ ≫ pullback.snd g h = c ≫ j := pullback.lift_snd _ _ _
  have : IsImmersion (γ ≫ pullback.fst g h) := by rw [e1]; infer_instance
  have : IsImmersion γ := .of_comp γ (pullback.fst g h)
  have : QuasiCompact (γ ≫ pullback.fst g h) := by rw [e1]; infer_instance
  have : QuasiCompact γ := .of_comp γ (pullback.fst g h)
  have hp : UniversalPushforwardBaseChange Λ (γ.imageι ≫ pullback.fst g h) :=
    UniversalPushforwardBaseChange.comp (universalPushforwardBaseChange_integral _) (hh.bc (IsPullback.of_hasPullback g h).flip)
  have hq : UniversalPushforwardBaseChange Λ (γ.imageι ≫ pullback.snd g h) :=
    UniversalPushforwardBaseChange.comp (universalPushforwardBaseChange_integral _) (hg.bc (IsPullback.of_hasPullback g h))
  refine ⟨γ.image, γ.toImage, γ.imageι ≫ pullback.fst g h, γ.imageι ≫ pullback.snd g h, inferInstance, inferInstance,
    ?_, ?_, hp, hq, inferInstance, inferInstance⟩
  · apply isPullback_of_isDominant_of_universallyClosed
    rw [Scheme.Hom.toImage_imageι_assoc, e1, Category.id_comp]
  · apply isPullback_of_isDominant_of_universallyClosed
    rw [Scheme.Hom.toImage_imageι_assoc, e2]
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Pretriangulated
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X Y Z : SmallScheme₂}
namespace DerivedArrowOver
variable {f : X ⟶ Y} {g : Y ⟶ Z} {n m : ℤ} {K : D Λ X} {L : D Λ Y} {M : D Λ Z}
theorem hm_neg_comp (φ : DerivedArrowOver f n K L) (ψ : DerivedArrowOver g m L M) {fg k} (h hk) :
    (-φ).comp ψ fg k h hk = -φ.comp ψ fg k h hk := by
  rw [eq_neg_iff_add_eq_zero, ← add_comp, neg_add_cancel, zero_comp]
theorem hm_comp_neg (φ : DerivedArrowOver f n K L) (ψ : DerivedArrowOver g m L M) {fg k} (h hk) :
    φ.comp (-ψ) fg k h hk = -φ.comp ψ fg k h hk := by
  rw [eq_neg_iff_add_eq_zero, ← comp_add, neg_add_cancel, comp_zero]
theorem hm_units_smul_comp (ε : ℤˣ) (φ : DerivedArrowOver f n K L) (ψ : DerivedArrowOver g m L M) {fg k} (h hk) :
    (ε • φ).comp ψ fg k h hk = ε • φ.comp ψ fg k h hk := by
  obtain rfl | rfl := Int.units_eq_one_or ε
  · simp
  · simp [hm_neg_comp]
theorem hm_comp_units_smul (ε : ℤˣ) (φ : DerivedArrowOver f n K L) (ψ : DerivedArrowOver g m L M) {fg k} (h hk) :
    φ.comp (ε • ψ) fg k h hk = ε • φ.comp ψ fg k h hk := by
  obtain rfl | rfl := Int.units_eq_one_or ε
  · simp
  · simp [hm_comp_neg]
theorem ofD_units_smul (ε : ℤˣ) {K L : D Λ X} (a : ShiftedHom L K n) : ofD (ε • a) = ε • ofD a := by
  obtain rfl | rfl := Int.units_eq_one_or ε
  · simp
  · rw [Units.neg_smul, one_smul, Units.neg_smul, one_smul]; exact map_neg (ofDEquiv K L n) a
theorem ofD_isCartesianOfDegree_of_isIso {K L : D Λ X} (a : L ⟶ K⟦n⟧) (h : IsIso a) : (ofD (n := n) a).IsCartesianOfDegree := by
  unfold IsCartesianOfDegree ofD hom mk
  rw [ShiftedHom.mk₀_comp]
  infer_instance
theorem comp_bijective_of_cartesian_over_id {K : D Λ X} {L : D Λ X} {s : DerivedArrowOver (𝟙 X) m K L} (hs : s.IsCartesianOfDegree) {g : X ⟶ Z} (a b : ℤ)
    (h : m + a = b) (M : D Λ Z) : Function.Bijective fun x : DerivedArrowOver g a L M => s.comp x g b := by
  obtain ⟨α, hα⟩ := (hs.bij (𝟙 X) (𝟙 X) (by simp) (-m) 0 (by omega) L).2 (id L)
  simp only at hα
  have h2 : s.comp α (𝟙 X) 0 = id K := (hs.bij (𝟙 X) (𝟙 X) (by simp) 0 m (by omega) K).1 (by
    simp only
    rw [comp_assoc s α s (ef := 𝟙 X) (fg := 𝟙 X) (efg := 𝟙 X) (a := 0) (b := 0) (c := m) (by simp) (by simp)
      (by simp) (by omega) (by omega) (by omega), hα, comp_id, id_comp])
  constructor
  · intro x y hxy
    simp only at hxy
    have e : ∀ x : DerivedArrowOver g a L M, α.comp (s.comp x g b) g a = x := fun x => by
      rw [← comp_assoc α s x (ef := 𝟙 X) (fg := g) (efg := g) (a := 0) (b := b) (c := a) (by simp) (by simp)
        (by simp) (by omega) (by omega) (by omega), hα, id_comp]
    rw [← e x, hxy, e]
  · intro y
    refine ⟨α.comp y g a (by simp) (by omega), ?_⟩
    simp only
    rw [← comp_assoc s α y (ef := 𝟙 X) (fg := g) (efg := g) (a := 0) (b := a) (c := b) (by simp) (by simp)
      (by simp) (by omega) (by omega) (by omega), h2, id_comp]
end DerivedArrowOver
namespace Tri
variable {K₁ K₂ K₃ : D Λ X}
theorem exists_triangle_shift_negOnePow (T : Tri K₁ K₂ K₃) (m : ℤ) : ∃ (L₁ L₂ L₃ : D Λ X) (S : Tri L₁ L₂ L₃) (s₁ : DerivedArrowOver (𝟙 X) m K₁ L₁)
    (s₂ : DerivedArrowOver (𝟙 X) m K₂ L₂) (s₃ : DerivedArrowOver (𝟙 X) m K₃ L₃), s₁.IsCartesianOfDegree ∧ s₂.IsCartesianOfDegree ∧ s₃.IsCartesianOfDegree ∧
    s₂.comp S.a (𝟙 X) m = T.a.comp s₁ (𝟙 X) m ∧ s₃.comp S.b (𝟙 X) m = T.b.comp s₂ (𝟙 X) m ∧
    s₁.comp S.c (𝟙 X) (m + 1) = m.negOnePow • T.c.comp s₃ (𝟙 X) (m + 1) := by
  obtain ⟨a, b, c, hd, ha, hb, hc⟩ := T.dist
  have hS := Triangle.shift_distinguished _ hd m
  let ε := m.negOnePow
  have hi : IsIso (ε • 𝟙 (K₂⟦m⟧)) := by
    obtain h | h := Int.units_eq_one_or ε <;> rw [h]
    · simp only [one_smul]; infer_instance
    · simp only [Units.neg_smul, one_smul]; exact ⟨-𝟙 _, by simp, by simp⟩
  refine ⟨K₁⟦m⟧, K₂⟦m⟧, K₃⟦m⟧, ⟨DerivedArrowOver.ofD₀ (ε • a⟦m⟧'), DerivedArrowOver.ofD₀ (ε • b⟦m⟧'),
    DerivedArrowOver.ofD (ε • c⟦m⟧' ≫ (shiftFunctorComm (D Λ X) 1 m).hom.app K₁), _, _, _, hS, rfl, rfl, rfl⟩,
    DerivedArrowOver.ofD (n := m) (𝟙 (K₁⟦m⟧)), DerivedArrowOver.ofD (n := m) (ε • 𝟙 (K₂⟦m⟧)), DerivedArrowOver.ofD (n := m) (𝟙 (K₃⟦m⟧)),
    DerivedArrowOver.ofD_isCartesianOfDegree_of_isIso _ inferInstance, DerivedArrowOver.ofD_isCartesianOfDegree_of_isIso _ hi, DerivedArrowOver.ofD_isCartesianOfDegree_of_isIso _ inferInstance, ?_, ?_, ?_⟩
  · simp only [ha]
    unfold DerivedArrowOver.ofD₀
    rw [DerivedArrowOver.ofD_comp _ _ (by omega), DerivedArrowOver.ofD_comp _ _ (by omega)]
    congr 1
    rw [ShiftedHom.mk₀_comp, ShiftedHom.comp_mk₀]
    simp [smul_smul, ε]
  · simp only [hb]
    unfold DerivedArrowOver.ofD₀
    rw [DerivedArrowOver.ofD_comp _ _ (by omega), DerivedArrowOver.ofD_comp _ _ (by omega)]
    congr 1
    rw [ShiftedHom.mk₀_comp, ShiftedHom.comp_mk₀]
    simp
  · simp only [hc]
    rw [DerivedArrowOver.ofD_comp _ _ (by omega), DerivedArrowOver.ofD_comp _ _ (by omega), ← DerivedArrowOver.ofD_units_smul]
    congr 1
    unfold ShiftedHom.comp
    rw [shiftFunctorComm_eq _ 1 m (m + 1) (by omega)]
    simp [ε]
end Tri
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Pretriangulated
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {Y Y' : SmallScheme₂}
theorem triangle_arrow_comm_negOnePow {g : Y' ⟶ Y} {m : ℤ} {J' K' P' : D Λ Y'} {J K P : D Λ Y} (R' : Tri J' K' P') (R : Tri J K P)
    (φ : DerivedArrowOver g m K' K) (ψ : DerivedArrowOver g m P' P) (w : ψ.comp R.b g m = R'.b.comp φ g m) :
    ∃ χ : DerivedArrowOver g m J' J, R'.a.comp χ g m = φ.comp R.a g m ∧
      R'.c.comp ψ g (m + 1) = m.negOnePow • χ.comp R.c g (m + 1) := by
  obtain ⟨L₁, L₂, L₃, S, s₁, s₂, s₃, c₁, c₂, c₃, ea, eb, ec⟩ := R'.exists_triangle_shift_negOnePow m
  obtain ⟨φ₀, h₀⟩ := (DerivedArrowOver.comp_bijective_of_cartesian_over_id c₂ (g := g) 0 m (by omega) K).2 φ
  obtain ⟨ψ₀, h₁⟩ := (DerivedArrowOver.comp_bijective_of_cartesian_over_id c₃ (g := g) 0 m (by omega) P).2 ψ
  simp only at h₀ h₁
  subst h₀ h₁
  have h : S.b.comp φ₀ g 0 = ψ₀.comp R.b g 0 := by
    apply (DerivedArrowOver.comp_bijective_of_cartesian_over_id c₃ (g := g) 0 m (by omega) K).1
    simp only
    calc s₃.comp (S.b.comp φ₀ g 0) g m = (s₃.comp S.b (𝟙 Y') m).comp φ₀ g m :=
          (DerivedArrowOver.comp_assoc _ _ _ _ _ _ _ _ _).symm
      _ = (R'.b.comp s₂ (𝟙 Y') m).comp φ₀ g m := by rw [eb]
      _ = R'.b.comp (s₂.comp φ₀ g m) g m := DerivedArrowOver.comp_assoc _ _ _ _ _ _ _ _ _
      _ = (s₃.comp ψ₀ g m).comp R.b g m := w.symm
      _ = s₃.comp (ψ₀.comp R.b g 0) g m := DerivedArrowOver.comp_assoc _ _ _ _ _ _ _ _ _
  obtain ⟨φ₁, A⟩ := Tri.complete₁ S R φ₀ ψ₀ h
  refine ⟨s₁.comp φ₁ g m, ?_, ?_⟩
  · calc R'.a.comp (s₁.comp φ₁ g m) g m = (R'.a.comp s₁ (𝟙 Y') m).comp φ₁ g m :=
          (DerivedArrowOver.comp_assoc _ _ _ _ _ _ _ _ _).symm
      _ = (s₂.comp S.a (𝟙 Y') m).comp φ₁ g m := by rw [ea]
      _ = s₂.comp (S.a.comp φ₁ g 0) g m := DerivedArrowOver.comp_assoc _ _ _ _ _ _ _ _ _
      _ = s₂.comp (φ₀.comp R.a g 0) g m := by rw [A.a]
      _ = (s₂.comp φ₀ g m).comp R.a g m := (DerivedArrowOver.comp_assoc _ _ _ _ _ _ _ _ _).symm
  · have ec' : R'.c.comp s₃ (𝟙 Y') (m + 1) = m.negOnePow • s₁.comp S.c (𝟙 Y') (m + 1) := by
      rw [ec, smul_smul, Int.units_mul_self, one_smul]
    calc R'.c.comp (s₃.comp ψ₀ g m) g (m + 1) = (R'.c.comp s₃ (𝟙 Y') (m + 1)).comp ψ₀ g (m + 1) :=
          (DerivedArrowOver.comp_assoc _ _ _ _ _ _ _ _ _).symm
      _ = m.negOnePow • (s₁.comp S.c (𝟙 Y') (m + 1)).comp ψ₀ g (m + 1) := by
          rw [ec', DerivedArrowOver.hm_units_smul_comp]
      _ = m.negOnePow • s₁.comp (S.c.comp ψ₀ g 1) g (m + 1) :=
          congrArg _ (DerivedArrowOver.comp_assoc _ _ _ _ _ _ _ _ _)
      _ = m.negOnePow • s₁.comp (φ₁.comp R.c g 1) g (m + 1) := by rw [A.c]
      _ = m.negOnePow • (s₁.comp φ₁ g m).comp R.c g (m + 1) :=
          congrArg _ (DerivedArrowOver.comp_assoc _ _ _ _ _ _ _ _ _).symm
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z S : SmallScheme₂}

theorem mono_homEquiv_id {C D : Type*} [Category* C] [Category* D] {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) (A : C)
    [Mono (adj.unit.app A)] : Mono (adj.homEquiv A (L.obj A) (𝟙 (L.obj A))) := by
  rw [Adjunction.homEquiv_id]; infer_instance

theorem cart_acyc_of_isPush_integral {XA X'A X₀ X'₀ : SmallScheme₂} {πA : X'A ⟶ XA} [IsIntegralHom πA] {i : X₀ ⟶ XA} {i' : X'₀ ⟶ X'A}
    {π₀ : X'₀ ⟶ X₀} (sq : IsPullback i' π₀ πA i) {K : D Λ X'A} {L : D Λ XA} (φ : DerivedArrowOver πA 0 K L) (hφ : φ.IsPush)
    (hK : Bdd K) (h : (DerivedArrowOver.cartesianArrow i' K).Acyc) : (DerivedArrowOver.cartesianArrow i L).Acyc := by
  obtain ⟨φ', hbc⟩ := exists_isBC sq φ (DerivedArrowOver.cartesianArrow i' K) (DerivedArrowOver.cartesianArrow i L) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have h1 : φ'.IsPush := baseChangeAlong_integral πA i φ' φ _ _ hbc hK hφ
  have h3 : (φ'.comp (DerivedArrowOver.cartesianArrow i L) (i' ≫ πA) 0 hbc.sq.w.symm).Acyc := by
    rw [hbc.w]; exact DerivedArrowOver.Acyc.comp h hφ.acyc _ _
  exact DerivedArrowOver.Acyc.of_comp_left _ _ h3 h1.acyc

theorem PStalk.of_cover' {X' : SmallScheme₂} (π : X' ⟶ X) [IsIntegralHom π] [Surjective π] {p : X ⟶ S}
    (h : PStalk Λ (π ≫ p)) : PStalk Λ p := by
  intro A _ _ g XA X₀ pA gA i p₀ sq1 sq2
  have hA : IsPullback (pullback.fst π gA) (pullback.snd π gA ≫ pA) (π ≫ p) g :=
    (IsPullback.of_hasPullback π gA).paste_vert sq1
  have h0 : IsPullback (pullback.fst (pullback.snd π gA) i) (pullback.snd (pullback.snd π gA) i ≫ p₀)
      (pullback.snd π gA ≫ pA) (specMapOfRingHom₂ (IsLocalRing.residue A)) :=
    (IsPullback.of_hasPullback (pullback.snd π gA) i).paste_vert sq2
  have hi' : AcycMap Λ (pullback.fst (pullback.snd π gA) i) := h A g _ _ _ _ hA h0
  have : IsIntegralHom (pullback.snd π gA) := inferInstance
  apply acycMap_of_embed' i
  intro F
  have := mono_unit (Λ := Λ) (pullback.snd π gA) F
  refine ⟨(push Λ (pullback.snd π gA)).obj ((pb Λ (pullback.snd π gA)).obj F),
    (etalePullbackPushAdj Λ _).homEquiv F _ (𝟙 _), mono_homEquiv_id (etalePullbackPushAdj Λ _) F, ?_⟩
  exact cart_acyc_of_isPush_integral (IsPullback.of_hasPullback (pullback.snd π gA) i) _
    (DerivedArrowOver.counit_isPush ((pb Λ (pullback.snd π gA)).obj F)) (bounded_single₂ _) (hi' _ (bounded_single₂ _))

end EtaleCohomologyTheory
end
end
