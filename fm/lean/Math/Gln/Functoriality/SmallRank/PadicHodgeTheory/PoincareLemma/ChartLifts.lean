import Gln.Functoriality.SmallRank.PadicHodgeTheory.PoincareLemma.Thickenings
import Gln.Functoriality.SmallRank.PadicHodgeTheory.ToricTower.RootSystems
import Gln.Functoriality.SmallRank.PadicHodgeTheory.CrystallineComparison.Statement
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PerfectRings.AdicCompletion
section

open CategoryTheory Ideal PadicHodge AlgebraicGeometry Function
set_option linter.unusedSectionVars false

namespace PerfectRingCohomology.CrystallinePoincareLemma
noncomputable section
variable {p : ℕ} [Fact p.Prime] {R₀ : Type} [CommRing R₀] {d : ℕ}
structure ResidueFieldData (ι : R₀ →+* PadicComplexIntegers₃ p) where
  k : Type
  [fk : Field k]
  [ch : CharP k p]
  [pf : PerfectRing k p]
  π : R₀ →+* k
  surj : Surjective π
  m : ℕ
  hm : 2 ≤ m
  κ : k →+* Fl p
  hκ : ∀ a (x : Fl p), (p : PadicComplexIntegers₃ p) ∣ x.untilt - ι a → pb p ∣ x ^ p ^ m - κ (π a)
  fix : ∀ g ∈ Fix ι, ∀ a, σF g (κ a) = κ a
attribute [instance] ResidueFieldData.fk ResidueFieldData.ch ResidueFieldData.pf
namespace ResidueFieldData
variable {ι : R₀ →+* PadicComplexIntegers₃ p} (D : ResidueFieldData ι)
def W : Type := WittVector p D.k
instance : CommRing D.W := inferInstanceAs (CommRing (WittVector p D.k))
def ν : R₀ →+* D.W ⧸ span {(p : D.W)} :=
  (WittVector.quotientPEquiv (p := p) (k := D.k)).symm.toRingHom.comp D.π
theorem ν_eq (a : R₀) (w : WittVector p D.k) (h : w.coeff 0 = D.π a) :
    D.ν a = Ideal.Quotient.mk (span {(p : D.W)}) w :=
  (WittVector.quotientPEquiv (p := p) (k := D.k)).symm_apply_eq.2 h.symm
def ω₀ : D.W →+* AmaxRing p := (algebraMap (Ainf p) (AmaxRing p)).comp (WittVector.map D.κ)
instance : Algebra D.W (AmaxRing p) := D.ω₀.toAlgebra
abbrev th : Pf p ⥤ Th p D.W := thM D.ω₀
theorem wittToAmaxModP_structureMap (B : Pf p) (a : R₀) (x : Ainf p) (h : (p : PadicComplexIntegers₃ p) ∣ (x.coeff 0).untilt - ι a) :
    wittToAmaxModP B D.m (WittVector.map B.s x) = (D.th.obj B).ω₁ (D.ν a) := by
  rw [D.ν_eq a (WittVector.teichmuller p (D.π a)) rfl]
  refine Eq.trans ?_ (congrArg (Ideal.Quotient.mk (span {(p : B.M)}))
    (mM_algebraMap_eq_algebraMap_map B.perfectStructureMap.f B.perfectStructureMap.tI (WittVector.map D.κ (WittVector.teichmuller p (D.π a)))).symm)
  refine Ideal.Quotient.eq.2 (mem_span_singleton.2 ?_)
  refine (alg_mem B (WittVector.map (B.frob.toRingHom ^ D.m) (WittVector.map B.s x) - _) ?_).trans
    (dvd_of_eq (map_sub _ _ _))
  rw [← WittVector.constantCoeff_apply, map_sub, B.htI, mem_span_singleton]
  have := map_dvd B.s (D.hκ a _ h)
  rw [map_sub, map_pow, ← frob_pow] at this
  exact this
theorem lam_κ (c : PerfectTestObject p) (a : R₀) : lam c D.m (c.o (ι a)) = (D.th.obj c.toPf).ω₁ (D.ν a) := by
  obtain ⟨x, hx⟩ := (fl1 (p := p)).surj (ι a)
  have e : θ p (tm x) = ι a := (WittVector.fontaineTheta_teichmuller x).trans hx
  rw [← D.wittToAmaxModP_structureMap c.toPf a (tm x) (by rw [WittVector.teichmuller_coeff_zero, hx, sub_self]; exact dvd_zero _),
    ← lam_θ, ← e]
  exact congrArg _ (RingHom.congr_fun c.ho _)
theorem lam_nat {c c' : PerfectTestObject p} (u : c ⟶ c') :
    (lam c' D.m).comp u.g = (D.th.map u.f).q.comp (lam c D.m) := RingHom.ext fun x => by
  obtain ⟨x, rfl⟩ := c.surj x
  exact ((congrArg _ (RingHom.congr_fun u.hθ x)).trans (lam_θ _ _ _)).trans
    ((wittToAmaxModP_map u.f _ x).trans (congrArg _ (lam_θ _ _ _).symm))
abbrev G : PerfectTestObject p ⥤ Th p D.W := PerfectTestObject.pf p ⋙ D.th
def a (n : ℕ) : (ab D.W).obj (D.G ⋙ ThickeningModPowModule p D.W n) ⟶ (ab (AmaxRing p)).obj (PerfectTestObject.pf p ⋙ AmaxModPowFunctor p n) :=
  Functor.whiskerLeft (PerfectTestObject.pf p) (aM D.ω₀ n)
theorem a_semi (n : ℕ) : Semi (algebraMap D.W (AmaxRing p)) (D.a n) := (aM_semi D.ω₀ n).wh _
variable (R : Type) [CommRing R] [Algebra R₀ R]
def up : ptR ι R ⟶ D.G ⋙ ptT D.ν R where
  app c := TypeCat.ofHom fun y => ⟨(lam c D.m).comp y.1, RingHom.ext fun a =>
    (congrArg (lam c D.m) (RingHom.congr_fun y.2 a)).trans (D.lam_κ c a)⟩
  naturality _ _ u := by
    ext y; exact Subtype.ext (congrArg (RingHom.comp · y.1) (D.lam_nat u))
abbrev TestObjectToThickening : TestObjectOver ι R ⥤ ThR D.ν R := elt D.G (D.up R)
end ResidueFieldData

variable {W : Type} [CommRing W] (ν : R₀ →+* W ⧸ span {(p : W)}) {R : Type} [CommRing R] [Algebra R₀ R]
structure Lift (T : Fin d → R) where
  A : Type
  [cr : CommRing A]
  [al : Algebra W A]
  t : Fin d → A
  et : (MvPolynomial.aeval (R := W) t).toRingHom.Etale
  π : R →+* A ⧸ span {(p : A)}
  surj : Surjective π
  ker : RingHom.ker π = (RingHom.ker ν).map (algebraMap R₀ R)
  π_t : ∀ j, π (T j) = Ideal.Quotient.mk _ (t j)
  π_ν : ∀ a w, ν a = Ideal.Quotient.mk _ w → π (algebraMap _ _ a) = Ideal.Quotient.mk _ (algebraMap W A w)
attribute [instance] Lift.cr Lift.al
variable {ν} {T : Fin d → R}
variable (T) in
def IsCoordinateLift (c : ThR ν R) (t : Fin d → c.1.B) : Prop := ∀ j, Ideal.Quotient.mk c.1.J (t j) = c.2.1 (T j)
structure Lift.IsPointLift (L : Lift ν T) (c : ThR ν R) (φ : L.A →+* c.1.B) : Prop where
  ω : φ.comp (algebraMap W L.A) = c.1.ω
  y : ∀ r a, L.π r = Ideal.Quotient.mk _ a → c.2.1 r = Ideal.Quotient.mk _ (φ a)
def wB {B : Type} [CommRing B] (r l : Fin d → B) (v : Fin d → ℕ) : B := ∏ j, dp (r j - l j) (v j)
structure Cop (L : Lift ν T) where
  D : ThR ν R
  i : L.A →+* D.1.B
  hi : L.IsPointLift D i
  surj : ∀ n, Surjective ((D.1.pr n).comp i)
  ker : ∀ n, RingHom.ker ((D.1.pr n).comp i) = span {(p : L.A) ^ n}
  out : ∀ c t, IsCoordinateLift T c t → ∃ g : D ⟶ c, ∀ j, g.1.f (i (L.t j)) = t j
  k : FunctorialCoproduct D
  bas : ∀ c t, IsCoordinateLift T c t → ∀ n, Bijective fun a : (Fin d → ℕ) →₀ c.1.Q n => a.sum fun v b =>
    (k.inl.app c).1.Q n b * (k.L.obj c).1.pr n
      (wB (fun j => (k.inr.app c).1.f (i (L.t j))) (fun j => (k.inl.app c).1.f (t j)) v)
namespace Cop
variable {L : Lift ν T} (K : Cop L)
abbrev B (c : ThR ν R) : Th p W := (K.k.L.obj c).1
def l (c : ThR ν R) : c.1 ⟶ K.B c := (K.k.inl.app c).1
def r (c : ThR ν R) : L.A →+* (K.B c).B := (K.k.inr.app c).1.f.comp K.i
def w (c : ThR ν R) (t : Fin d → c.1.B) (v : Fin d → ℕ) : (K.B c).B :=
  wB (fun j => K.r c (L.t j)) (fun j => (K.l c).f (t j)) v
abbrev F (n : ℕ) : ThR ν R ⥤ ModuleCat.{0} W := K.k.L ⋙ CategoryOfElements.π _ ⋙ ThickeningModPowModule p W n
structure Der where
  D : ∀ n (_ : Fin d) c, (K.B c).Q n →+ (K.B c).Q n
  lin : ∀ n j c b x, D n j c ((K.l c).Q n b * x) = (K.l c).Q n b * D n j c x
  nat : ∀ n j {c c'} (u : c ⟶ c') x, D n j c' ((K.k.L.map u).1.Q n x) = (K.k.L.map u).1.Q n (D n j c x)
  comm : ∀ n i j c x, D n i c (D n j c x) = D n j c (D n i c x)
  inj : ∀ n c, Injective ((K.l c).Q n)
  ker : ∀ n c x, (∀ j, D n j c x = 0) ↔ ∃ b, (K.l c).Q n b = x
  onto : ∀ n c k x, (∀ i < k, D n i c x = 0) → ∃ y, (∀ i < k, D n i c y = 0) ∧ D n k c y = x
theorem l_nat {c c' : ThR ν R} (u : c ⟶ c') : K.l c ≫ (K.k.L.map u).1 = u.1 ≫ K.l c' :=
  congrArg CategoryTheory.Functor.Elements.Hom.hom (K.k.inl.naturality u).symm
theorem r_nat {c c' : ThR ν R} (u : c ⟶ c') (a) : (K.k.L.map u).1.f (K.r c a) = K.r c' a :=
  congrArg (fun v => Th.Hom.f v.1 (K.i a)) ((K.k.inr.naturality u).symm.trans (Category.id_comp _))
end Cop
namespace Cop
variable {ι : R₀ →+* PadicComplexIntegers₃ p} {D : ResidueFieldData ι} {L : Lift D.ν T} (K : Cop L)
def s (n : ℕ) (c : TestObjectOver ι R) : AmaxRing p →+* (K.B ((D.TestObjectToThickening R).obj c)).Q n :=
  ((K.B _).pr n).comp ((K.l ((D.TestObjectToThickening R).obj c)).f.comp (algebraMap (AmaxRing p) c.1.M))
def AmaxCoproductModPow (n : ℕ) : TestObjectOver ι R ⥤ ModuleCat.{0} (AmaxRing p) :=
  ringFunctorToModule (D.TestObjectToThickening R ⋙ K.k.L ⋙ CategoryOfElements.π _ ⋙ ThickeningModPowFunctor p D.W n) (K.s n) fun {c c'} u a =>
    congrArg ((K.B ((D.TestObjectToThickening R).obj c')).pr n) ((congrArg (fun v => Th.Hom.f v (algebraMap (AmaxRing p) c.1.M a))
      (K.l_nat ((D.TestObjectToThickening R).map u))).trans (congrArg (K.l ((D.TestObjectToThickening R).obj c')).f ((Pf.AmaxAlgHom u.1.f).commutes a)))
end Cop
end
end PerfectRingCohomology.CrystallinePoincareLemma
end
section

open CategoryTheory Ideal PadicHodge Function
open scoped TensorProduct

namespace PerfectRingCohomology.CrystallinePoincareLemma
noncomputable section
universe u
structure IsRegularKernelSequence {C : Type 1} [Category.{0} C] {Λ : Type} [CommRing Λ] {d : ℕ}
    {F₀ F : C ⥤ ModuleCat.{0} Λ} (η : F₀ ⟶ F) (D : Fin d → (F ⟶ F)) : Prop where
  inj : ∀ c, Injective (η.app c)
  comm : ∀ i j c x, (D i).app c ((D j).app c x) = (D j).app c ((D i).app c x)
  ker : ∀ c x, (∀ j, (D j).app c x = 0) ↔ ∃ b, η.app c b = x
  onto : ∀ c k x, (∀ i < k, (D i).app c x = 0) →
    ∃ y, (∀ i < k, (D i).app c y = 0) ∧ (D k).app c y = x
namespace T
def Nil : Prop := ∀ (A R E : Type) [CommRing A] [CommRing R] [CommRing E] [Algebra A R] [Algebra A E]
  [Algebra.Etale A R] (I : Ideal E), (∀ x ∈ I, IsNilpotent x) → ∀ f : R →ₐ[A] E ⧸ I,
  ∃! g : R →ₐ[A] E, (Ideal.Quotient.mkₐ A I).comp g = f
variable (p : ℕ) [Fact p.Prime]
structure HasDividedPowers {W : Type} [CommRing W] (B : Th p W) : Prop where
  spec : ∀ x ∈ B.J, ∀ n, n.factorial * dp x n = x ^ n
  mem : ∀ x ∈ B.J, ∀ n, n ≠ 0 → dp x n ∈ B.J
  cancel : ∀ (n : ℕ) (x y : B.B), n ≠ 0 → n * x = n * y → x = y
  unit : ∀ n : ℕ, ¬ p ∣ n → IsUnit (n : B.B)
  map : ∀ (C : Th p W) (f : B.B →+* C.B), ∀ x ∈ B.J, ∀ n, f (dp x n) = dp (f x) n
  add : ∀ x ∈ B.J, ∀ y ∈ B.J, ∀ n, dp (x + y) n = ∑ i ∈ Finset.HasAntidiagonal.antidiagonal n, dp x i.1 * dp y i.2
  mul : ∀ x ∈ B.J, ∀ a n, dp (a * x) n = a ^ n * dp x n
def DpAll : Prop := ∀ (W : Type) [CommRing W] (B : Th p W), HasDividedPowers p B
def LiftEx : Prop := ∀ {R₀ W R : Type} [CommRing R₀] [CommRing W] [CommRing R] [Algebra R₀ R] {d : ℕ}
  (ν : R₀ →+* W ⧸ span {(p : W)}) (T : Fin d → R), Surjective ν → Chart R₀ T → Nonempty (Lift ν T)
def LiftTo : Prop := ∀ {R₀ W R : Type} [CommRing R₀] [CommRing W] [CommRing R] [Algebra R₀ R] {d : ℕ}
  {ν : R₀ →+* W ⧸ span {(p : W)}} {T : Fin d → R} (L : Lift ν T), Surjective ν →
  ∀ c t, IsCoordinateLift T c t → ∃! φ, L.IsPointLift c φ ∧ ∀ j, φ (L.t j) = t j
def CopEx : Prop := ∀ {R₀ W R : Type} [CommRing R₀] [CommRing W] [CommRing R] [Algebra R₀ R] {d : ℕ}
  {ν : R₀ →+* W ⧸ span {(p : W)}} {T : Fin d → R} (L : Lift ν T), Surjective ν →
  (∀ w : W, p * w = 0 → w = 0) → ∃ K : Cop L, Nonempty K.Der
def Desc : Prop := ∀ d : ℕ, ∃ N : ℕ, ∀ {C C' : Type 1} [Category.{0} C] [Category.{0} C'] {Λ Λ' : Type}
  [CommRing Λ] [CommRing Λ'] [Algebra Λ Λ'] [Module.Flat Λ Λ'] (G : C' ⥤ C) {P : Fab C} {P' : Fab C'}
  (e : P' ⟶ G ⋙ P) {F₀ F : C ⥤ ModuleCat.{0} Λ} {F₀' F' : C' ⥤ ModuleCat.{0} Λ'} (η : F₀ ⟶ F)
  (η' : F₀' ⟶ F') (D : Fin d → (F ⟶ F)) (D' : Fin d → (F' ⟶ F')), IsRegularKernelSequence η D → IsRegularKernelSequence η' D' →
  ∀ (a₀ : (ab Λ).obj (G ⋙ F₀) ⟶ (ab Λ').obj F₀') (a : (ab Λ).obj (G ⋙ F) ⟶ (ab Λ').obj F')
  (h₀ : Semi (algebraMap Λ Λ') a₀) (h : Semi (algebraMap Λ Λ') a),
  a₀ ≫ (ab Λ').map η' = (ab Λ).map (G.whiskerLeft η) ≫ a →
  (∀ j, a ≫ (ab Λ').map (D' j) = (ab Λ).map (G.whiskerLeft (D j)) ≫ a) → ∀ (c : Λ') (q₀ : ℕ),
  (∀ q ≤ q₀, IsoUp c (semilinearExtend (cmp G e a h q))) → ∀ q ≤ q₀, IsoUp (c ^ N) (semilinearExtend (cmp G e a₀ h₀ q))
def AmaxCoproductCohomology : Prop := ∀ {R₀ : Type} [CommRing R₀] (ι : R₀ →+* PadicComplexIntegers₃ p) (D : ResidueFieldData ι) (d : ℕ), ∃ c : AmaxRing p, c ≠ 0 ∧
  ∀ (R : Type) [CommRing R] [Algebra R₀ R] (T : Fin d → R), Chart R₀ T → ∀ (L : Lift D.ν T) (K : Cop L)
  (n : ℕ), (∀ q, Kill c (FunctorExtGroup (ZZ (TestObjectOver ι R)) (K.AmaxCoproductModPow n) (q + 1))) ∧
    ∀ j : AmaxRing p ⊗[D.W] (ThickeningModPowModule p D.W n).obj K.D.1 →ₗ[AmaxRing p] FunctorExtGroup (ZZ (TestObjectOver ι R)) (K.AmaxCoproductModPow n) 0,
      (∀ b x, FunctorExtGroup.ev (h := ptF _ ⋙ uliftFunctor.{1}) (F := K.AmaxCoproductModPow n) x ⟨⟨⟩⟩ (j (1 ⊗ₜ b)) =
        (K.k.inr.app ((D.TestObjectToThickening R).obj x)).1.Q n b) → IsoUp c j
def Loc : Prop := ∀ {R₀ : Type} [CommRing R₀] (ι : R₀ →+* PadicComplexIntegers₃ p) (D : ResidueFieldData ι) (d : ℕ), ∃ c : AmaxRing p, c ≠ 0 ∧
  ∀ (R : Type) [CommRing R] [Algebra R₀ R] (T : Fin d → R), Chart R₀ T → ∀ n q,
    IsoUp c (semilinearExtend (cmp D.G (P := FreeAbelianFunctor.obj (ptT D.ν R)) (P' := FreeAbelianFunctor.obj (ptR ι R)) (FreeAbelianFunctor.map (D.up R))
      (D.a n) (D.a_semi n) q))
def ResidueFieldDataExists : Prop := ∀ {R₀ : Type} [CommRing R₀] (ι : R₀ →+* PadicComplexIntegers₃ p), Base ι → Nonempty (ResidueFieldData ι)
def Free : Prop := IsDomain (AmaxRing p) ∧ ∀ {R₀ : Type} [CommRing R₀] (ι : R₀ →+* PadicComplexIntegers₃ p) (D : ResidueFieldData ι),
  Module.Flat D.W (AmaxRing p) ∧ ∃ (J : Type) (e : J → AmaxRing p), ∀ (N : Type u) [AddCommGroup N] [Module D.W N]
    (n : ℕ), (∀ x : N, (p : D.W) ^ n • x = 0) →
    Bijective fun y : J →₀ N => y.sum fun j x => e j ⊗ₜ[D.W] x
def LocOf : Prop := LiftEx p → CopEx p → Free.{2} p → AmaxCoproductCohomology p → Loc p
def Glob : Prop := ExistsChartedCover → ResidueFieldDataExists p → Free.{2} p → Loc p → PerfectRingCohomology.T.SmoothProperCrystallineComparison p
def Gam : Prop := ∀ (Λ S : Type) [CommRing Λ] [CommRing S] [Algebra Λ S] (d n : ℕ) (A : Type)
  (z : Fin d → A → Prop) (ε : Fin d → A → Λ) (b : Λ) (c : ℕ → Λ) (t : Fin d → S)
  (g : Fin d → Module.End S ((Fin d → A) × (Fin d → ℕ) →₀ S)), (p : S) ^ n = 0 → (∀ j, IsUnit (t j)) →
  (p : Λ) ∣ b → c 0 = 1 → c 1 = -b → (∀ k, p * b ∣ c (k + 2)) →
  (∀ j a, z j a → ε j a = 1) → (∀ j a, ¬ z j a → p * (ε j a - 1) ∣ b) →
  (∀ j a v, g j (Finsupp.single (a, v) 1) = ∑ i ∈ Finset.HasAntidiagonal.antidiagonal (v j), Finsupp.single
    (a, update v j i.1) (algebraMap Λ S (ε j (a j) * (1 + b) ^ i.1 * c i.2) * t j ^ i.2)) →
  (∀ k x, (∀ i < k, g i x = x) → ∃ y, (∀ i < k, g i y = y) ∧ g k y - y = algebraMap Λ S b ^ 2 • x) ∧
  ∀ x, (∀ j, g j x = x) → ∀ a v, ¬ (v = 0 ∧ ∀ j, z j (a j)) → algebraMap Λ S b * x (a, v) = 0
def Bas : Prop := ∀ {R₀ : Type} [CommRing R₀] (ι : R₀ →+* PadicComplexIntegers₃ p) (D : ResidueFieldData ι) {d : ℕ} {R : Type}
  [CommRing R] [Algebra R₀ R] (T : Fin d → R), Chart R₀ T → ∀ (L : Lift D.ν T)
  (φ : AmaxRing p ⊗[D.W] L.A →ₐ[AmaxRing p] (TiltedToricTower ι T).M),
  (∀ r a w, L.π r = Ideal.Quotient.mk _ a → TiltedToricTower.θ ι T 1 w = Ideal.Quotient.mk _ (ToricTowerRing.r ι T r) →
    Ideal.Quotient.mk _ (φ (1 ⊗ₜ a)) = wittToAmaxModP (TiltedToricTower ι T) D.m w) → ∀ n,
  (∀ y, ∃ x : (Fin d → FractionalExponent p) →₀ AmaxRing p ⊗[D.W] L.A, (p : (TiltedToricTower ι T).M) ^ n ∣ y - x.sum fun a s => φ s *
    algebraMap _ _ (WittVector.teichmuller p ((TiltedToricTower ι T).mono (TiltedToricTower.TiltedCoordinate ι T) (FractionalExponent.m a) ^ p ^ D.m))) ∧
  ∀ x : (Fin d → FractionalExponent p) →₀ AmaxRing p ⊗[D.W] L.A, ((p : (TiltedToricTower ι T).M) ^ n ∣ x.sum fun a s => φ s *
    algebraMap _ _ (WittVector.teichmuller p ((TiltedToricTower ι T).mono (TiltedToricTower.TiltedCoordinate ι T) (FractionalExponent.m a) ^ p ^ D.m))) →
    ∀ a, (p : AmaxRing p ⊗[D.W] L.A) ^ n ∣ x a
def BasOf : Prop := L.ChartCohomologyComparison p → FunctorDescentStability.Max p → Bas p
end T
end
end PerfectRingCohomology.CrystallinePoincareLemma
end
section

open Ideal Function
set_option linter.unusedSectionVars false

namespace PerfectRingCohomology.CrystallinePoincareLemma
noncomputable section
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W]
namespace ThickeningDividedPowers
variable (B : Th p W)
theorem unit (n : ℕ) (h : ¬ p ∣ n) : IsUnit (n : B.B) := by
  have hc : Nat.Coprime n p := ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 h).symm
  obtain ⟨a, b, e⟩ := Nat.isCoprime_iff_coprime.2 hc
  have e' : (a : B.B) * n + b * p = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → B.B) e
  have := B.cpl
  have hj : (p : B.B) ∈ (⊥ : Ideal B.B).jacobson :=
    IsAdicComplete.le_jacobson_bot (span {(p : B.B)}) (mem_span_singleton_self _)
  have hu := Ideal.mem_jacobson_bot.1 hj (-(b : B.B))
  have e2 : (p : B.B) * -(b : B.B) + 1 = a * n := by linear_combination -e'
  rw [e2] at hu
  exact isUnit_of_mul_isUnit_right hu
theorem eq_zero_of_p_pow_mul_eq_zero₂ (v : ℕ) (z : B.B) (h : (p : B.B) ^ v * z = 0) : z = 0 := by
  induction v with
  | zero => simpa using h
  | succ v ih => exact ih (B.tf _ (by rw [← h]; ring))
theorem cancel (n : ℕ) (x y : B.B) (hn : n ≠ 0) (h : n * x = n * y) : x = y := by
  obtain ⟨v, m, hm, e⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p (Fact.out : p.Prime).ne_one
  have h0 : (p : B.B) ^ v * (m * (x - y)) = 0 := by
    rw [e] at h; push_cast at h; linear_combination h
  exact sub_eq_zero.1 ((unit B m hm).mul_right_eq_zero.1 (eq_zero_of_p_pow_mul_eq_zero₂ B v _ h0))
theorem fac (k : ℕ) :
    ∃ m m' : ℕ, ¬ p ∣ m ∧ (p * k).factorial * m' = p ^ k * k.factorial * m := by
  have hp : p.Prime := Fact.out
  obtain ⟨v, m, hm, e⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Nat.factorial_ne_zero (p * k)) p hp.ne_one
  obtain ⟨v', m', hm', e'⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Nat.factorial_ne_zero k) p hp.ne_one
  have h1 : padicValNat p (p * k).factorial = padicValNat p k.factorial + k := padicValNat_factorial_mul k
  have hv : padicValNat p (p * k).factorial = v := by
    rw [e, padicValNat.mul (pow_ne_zero _ hp.ne_zero) (fun h : m = 0 => hm (h ▸ dvd_zero _)),
      padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd hm, add_zero]
  have hv' : padicValNat p k.factorial = v' := by
    rw [e', padicValNat.mul (pow_ne_zero _ hp.ne_zero) (fun h : m' = 0 => hm' (h ▸ dvd_zero _)),
      padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd hm', add_zero]
  refine ⟨m, m', hm, ?_⟩
  rw [e, e', show v = v' + k by omega]; ring
theorem ex (n : ℕ) : ∀ x ∈ B.J, n ≠ 0 → ∃ y ∈ B.J, x ^ n = n.factorial * y := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro x hx hn
  by_cases hd : p ∣ n
  · obtain ⟨k, rfl⟩ := hd
    have hk : k ≠ 0 := fun h => hn (by simp [h])
    have hlt : k < p * k := by
      have := (Fact.out : p.Prime).two_le
      nlinarith [Nat.pos_of_ne_zero hk]
    obtain ⟨y₁, hy₁, e₁⟩ := B.pd x hx
    obtain ⟨y₂, hy₂, e₂⟩ := ih k hlt y₁ hy₁ hk
    obtain ⟨m, m', hm, e⟩ := fac (p := p) k
    obtain ⟨u, hu⟩ := (unit B m hm).exists_right_inv
    have e' : (((p * k).factorial : ℕ) : B.B) * m' = (p : B.B) ^ k * (k.factorial : ℕ) * m := by
      exact_mod_cast congrArg (Nat.cast : ℕ → B.B) e
    refine ⟨m' * u * y₂, mul_mem_left _ _ hy₂, ?_⟩
    rw [pow_mul, e₁, mul_pow, e₂]
    linear_combination (-(u * y₂)) * e' - ((p : B.B) ^ k * (k.factorial : ℕ) * y₂) * hu
  · rcases n with _ | j
    · exact absurd rfl hn
    by_cases hj : j = 0
    · subst hj; exact ⟨x, hx, by simp⟩
    obtain ⟨y, hy, e⟩ := ih j (Nat.lt_succ_self j) x hx hj
    obtain ⟨u, hu⟩ := (unit B (j + 1) hd).exists_right_inv
    refine ⟨u * x * y, mul_mem_left _ _ hy, ?_⟩
    rw [pow_succ, e, Nat.factorial_succ]
    push_cast at hu ⊢
    linear_combination (-((j.factorial : B.B) * y * x)) * hu
theorem spec (x : B.B) (hx : x ∈ B.J) (n : ℕ) : n.factorial * dp x n = x ^ n := by
  refine Classical.epsilon_spec (p := fun y => (n.factorial : B.B) * y = x ^ n) ?_
  rcases eq_or_ne n 0 with rfl | hn
  · exact ⟨1, by simp⟩
  · obtain ⟨y, -, e⟩ := ex B n x hx hn
    exact ⟨y, e.symm⟩
theorem dp_eq {x z : B.B} {n : ℕ} (h : n.factorial * z = x ^ n) : dp x n = z := by
  have := Classical.epsilon_spec (p := fun y => (n.factorial : B.B) * y = x ^ n) ⟨z, h⟩
  exact cancel B _ _ _ (Nat.factorial_ne_zero n) (this.trans h.symm)
theorem add (x : B.B) (hx : x ∈ B.J) (y : B.B) (hy : y ∈ B.J) (n : ℕ) :
    dp (x + y) n = ∑ i ∈ Finset.HasAntidiagonal.antidiagonal n, dp x i.1 * dp y i.2 := by
  refine dp_eq B ?_
  rw [(Commute.all x y).add_pow', Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain rfl := Finset.HasAntidiagonal.mem_antidiagonal.1 hi
  rw [← spec B x hx, ← spec B y hy, nsmul_eq_mul, ← Nat.add_choose_mul_factorial_mul_factorial,
    Nat.choose_symm_add]
  push_cast; ring
end ThickeningDividedPowers
theorem dpAll : T.DpAll p := fun W _ B =>
  { spec := ThickeningDividedPowers.spec B
    mem := fun x hx n hn => by
      obtain ⟨y, hy, e⟩ := ThickeningDividedPowers.ex B n x hx hn
      rwa [ThickeningDividedPowers.dp_eq B e.symm]
    cancel := fun n x y hn h => ThickeningDividedPowers.cancel B n x y hn h
    unit := ThickeningDividedPowers.unit B
    map := fun C f x hx n => (ThickeningDividedPowers.dp_eq C (by
      rw [← map_pow, ← ThickeningDividedPowers.spec B x hx n, map_mul, map_natCast])).symm
    add := ThickeningDividedPowers.add B
    mul := fun x hx a n => ThickeningDividedPowers.dp_eq B (by
      rw [mul_pow, ← ThickeningDividedPowers.spec B x hx n]; ring) }
namespace ThickeningDividedPowers
end ThickeningDividedPowers
end
end PerfectRingCohomology.CrystallinePoincareLemma
end
section

open Ideal Function

namespace PerfectRingCohomology.CrystallinePoincareLemma
noncomputable section
theorem nil_fg {E : Type} [CommRing E] {I J : Ideal E} (hI : ∀ x ∈ I, IsNilpotent x) (h : J.FG)
    (hJ : J ≤ I) : IsNilpotent J :=
  (Ideal.FG.isNilpotent_iff_le_nilradical h).2 fun x hx => hI x (hJ hx)

theorem nil_ext {A R E : Type} [CommRing A] [CommRing R] [CommRing E] [Algebra A R] [Algebra A E]
    [Algebra.Etale A R] {I : Ideal E} (hI : ∀ x ∈ I, IsNilpotent x) {g₁ g₂ : R →ₐ[A] E}
    (h : (Ideal.Quotient.mkₐ A I).comp g₁ = (Ideal.Quotient.mkₐ A I).comp g₂) : g₁ = g₂ := by
  obtain ⟨ι, _, q, hq, -⟩ : ∃ (ι : Type) (_ : Fintype ι) (f : MvPolynomial ι A →ₐ[A] R),
      Surjective f ∧ (RingHom.ker f.toRingHom).FG :=
    Algebra.FinitePresentation.iff_quotient_mvPolynomial'.1 inferInstance
  let I₁ : Ideal E := span (Set.range fun i => g₁ (q (MvPolynomial.X i)) - g₂ (q (MvPolynomial.X i)))
  have hle : I₁ ≤ I := span_le.2 <| Set.range_subset_iff.2 fun i => Ideal.Quotient.eq.1
    (AlgHom.congr_fun h (q (MvPolynomial.X i)))
  have hn : IsNilpotent I₁ := nil_fg hI (Submodule.fg_span (Set.finite_range _)) hle
  refine Algebra.FormallyUnramified.ext (I := I₁) hn fun r => ?_
  obtain ⟨x, rfl⟩ := hq r
  have : ((Ideal.Quotient.mkₐ A I₁).comp g₁).comp q = ((Ideal.Quotient.mkₐ A I₁).comp g₂).comp q :=
    MvPolynomial.algHom_ext fun i => Ideal.Quotient.eq.2 (subset_span ⟨i, rfl⟩)
  exact AlgHom.congr_fun this x

theorem nil : T.Nil := by
  intro A R E _ _ _ _ _ _ I hI f
  obtain ⟨ι, _, q, hq, hfg⟩ : ∃ (ι : Type) (_ : Fintype ι) (f : MvPolynomial ι A →ₐ[A] R),
      Surjective f ∧ (RingHom.ker f.toRingHom).FG :=
    Algebra.FinitePresentation.iff_quotient_mvPolynomial'.1 inferInstance
  choose e he using fun i => Ideal.Quotient.mk_surjective (f (q (MvPolynomial.X i)))
  let ψ : MvPolynomial ι A →ₐ[A] E := MvPolynomial.aeval e
  have hψ : (Ideal.Quotient.mkₐ A I).comp ψ = f.comp q :=
    MvPolynomial.algHom_ext fun i => by simpa [ψ] using he i
  let I₀ : Ideal E := (RingHom.ker q.toRingHom).map ψ.toRingHom
  have hle : I₀ ≤ I := Ideal.map_le_iff_le_comap.2 fun x hx => by
    have h1 := AlgHom.congr_fun hψ x
    have h2 : q x = 0 := hx
    rw [AlgHom.comp_apply, AlgHom.comp_apply, h2, map_zero] at h1
    exact (Ideal.Quotient.eq_zero_iff_mem (I := I)).1 h1
  have hn : IsNilpotent I₀ := nil_fg hI (hfg.map _) hle
  have hk : RingHom.ker q.toRingHom ≤ RingHom.ker ((Ideal.Quotient.mkₐ A I₀).comp ψ) := fun x hx =>
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ hx)
  let f₀ : R →ₐ[A] E ⧸ I₀ := AlgHom.liftOfSurjective q hq ((Ideal.Quotient.mkₐ A I₀).comp ψ) hk
  have hf₀ : ∀ x, f₀ (q x) = Ideal.Quotient.mk I₀ (ψ x) := fun x =>
    AlgHom.liftOfSurjective_apply ..
  have h₁ : (Ideal.Quotient.mkₐ A I).comp (Algebra.FormallySmooth.lift I₀ hn f₀) = f := by
    refine AlgHom.ext fun r => ?_
    obtain ⟨x, rfl⟩ := hq r
    have h1 := Algebra.FormallySmooth.mk_lift (A := R) I₀ hn f₀ (q x)
    rw [hf₀] at h1
    have h2 := hle (Ideal.Quotient.eq.1 h1)
    have h3 := AlgHom.congr_fun hψ x
    exact (Ideal.Quotient.eq.2 h2).trans h3
  exact ⟨_, h₁, fun g₂ h₂ => nil_ext hI (h₂.trans h₁.symm)⟩
end
end PerfectRingCohomology.CrystallinePoincareLemma
end
section

open Ideal Function

namespace PerfectRingCohomology.CrystallinePoincareLemma
noncomputable section
theorem nil' {A R E E' : Type} [CommRing A] [CommRing R] [CommRing E] [CommRing E'] [Algebra A R]
    [Algebra A E] [Algebra A E'] [Algebra.Etale A R] (q : E →ₐ[A] E') (hq : Surjective q)
    (hn : ∀ x, q x = 0 → IsNilpotent x) (f : R →ₐ[A] E') : ∃! g : R →ₐ[A] E, q.comp g = f := by
  have key : ∀ g : R →ₐ[A] E, (Ideal.Quotient.mkₐ A (RingHom.ker q)).comp g =
      (Ideal.quotientKerAlgEquivOfSurjective hq).symm.toAlgHom.comp f ↔ q.comp g = f := fun g => by
    constructor
    · intro h
      refine AlgHom.ext fun x => ?_
      have h1 : Ideal.Quotient.mk (RingHom.ker q) (g x) =
        (Ideal.quotientKerAlgEquivOfSurjective hq).symm (f x) := AlgHom.congr_fun h x
      exact (Ideal.quotientKerAlgEquivOfSurjective_mk hq _).symm.trans
        ((AlgEquiv.eq_symm_apply _).1 h1)
    · intro h
      refine AlgHom.ext fun x => ?_
      show Ideal.Quotient.mk (RingHom.ker q) (g x) =
        (Ideal.quotientKerAlgEquivOfSurjective hq).symm (f x)
      exact (AlgEquiv.eq_symm_apply _).2
        ((Ideal.quotientKerAlgEquivOfSurjective_mk hq _).trans (AlgHom.congr_fun h x))
  obtain ⟨g, hg, hu⟩ := nil A R E (RingHom.ker q) (fun x hx => hn x hx) 
    ((Ideal.quotientKerAlgEquivOfSurjective hq).symm.toAlgHom.comp f)
  exact ⟨g, (key g).1 hg, fun g' h => hu g' ((key g').2 h)⟩

theorem lim_lift {P A B : Type} [CommRing P] [CommRing A] [CommRing B] [Algebra P A] [Algebra P B]
    [Algebra.Etale P A] (Q J : Ideal B) [IsAdicComplete Q B] (hQ : Q ≤ J)
    (hJ : ∀ x ∈ J, ∃ k, x ^ k ∈ Q) (f : A →ₐ[P] B ⧸ J) :
    ∃! φ : A →ₐ[P] B, (Ideal.Quotient.mkₐ P J).comp φ = f := by
  let q (n : ℕ) : (B ⧸ Q ^ n) →ₐ[P] B ⧸ (Q ^ n ⊔ J) := Ideal.Quotient.factorₐ P le_sup_left
  let r (n : ℕ) : (B ⧸ J) →ₐ[P] B ⧸ (Q ^ n ⊔ J) := Ideal.Quotient.factorₐ P le_sup_right
  have hq (n) : Surjective (q n) := Ideal.Quotient.factor_surjective le_sup_left
  have hn (n) (x) (hx : q n x = 0) : IsNilpotent x := by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.1 ((Ideal.Quotient.eq_zero_iff_mem (I := Q ^ n ⊔ J)).1 hx)
    obtain ⟨k, hk⟩ := hJ v hv
    have e : Ideal.Quotient.mk (Q ^ n) (u + v) = Ideal.Quotient.mk (Q ^ n) v := by
      rw [map_add, Ideal.Quotient.eq_zero_iff_mem.2 hu, zero_add]
    refine ⟨k * n, ?_⟩
    rw [e, ← map_pow, Ideal.Quotient.eq_zero_iff_mem, pow_mul]
    exact pow_mem_pow hk n
  choose g hg hu using fun n => nil' (q n) (hq n) (hn n) ((r n).comp f)
  beta_reduce at hg hu
  have hc {m n : ℕ} (hle : m ≤ n) :
      (Ideal.Quotient.factorₐ P (Ideal.pow_le_pow_right hle)).comp (g n) = g m := by
    refine hu m _ ?_
    beta_reduce
    have hs : Q ^ n ⊔ J ≤ Q ^ m ⊔ J := sup_le_sup_right (Ideal.pow_le_pow_right hle) _
    let s : (B ⧸ (Q ^ n ⊔ J)) →ₐ[P] B ⧸ (Q ^ m ⊔ J) := Ideal.Quotient.factorₐ P hs
    have h1 : (q m).comp (Ideal.Quotient.factorₐ P (Ideal.pow_le_pow_right hle)) = s.comp (q n) :=
      AlgHom.ext fun x => by obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x; rfl
    have h2 : s.comp (r n) = r m :=
      AlgHom.ext fun x => by obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x; rfl
    rw [← AlgHom.comp_assoc, h1, AlgHom.comp_assoc, hg n, ← AlgHom.comp_assoc, h2]
  let φ : A →ₐ[P] B := IsAdicComplete.liftAlgHom Q g hc
  have hφ (n) : (Ideal.Quotient.mkₐ P (Q ^ n)).comp φ = g n := IsAdicComplete.mkₐ_comp_liftAlgHom Q g hc n
  have hs1 : Q ^ 1 ⊔ J ≤ J := sup_le (by simpa using hQ) le_rfl
  let e : (B ⧸ (Q ^ 1 ⊔ J)) →ₐ[P] B ⧸ J := Ideal.Quotient.factorₐ P hs1
  have h1 : e.comp (r 1) = AlgHom.id P _ :=
    AlgHom.ext fun x => by obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x; rfl
  have h2 : (Ideal.Quotient.mkₐ P J) = (e.comp (q 1)).comp (Ideal.Quotient.mkₐ P (Q ^ 1)) := rfl
  refine ⟨φ, ?_, fun φ' h => ?_⟩
  · beta_reduce
    rw [h2, AlgHom.comp_assoc, hφ, AlgHom.comp_assoc, hg, ← AlgHom.comp_assoc, h1, AlgHom.id_comp]
  · refine IsAdicComplete.algHom_ext Q fun n => ?_
    rw [hφ]
    refine hu n _ ?_
    show (q n).comp ((Ideal.Quotient.mkₐ P (Q ^ n)).comp φ') = (r n).comp f
    rw [← h]
    exact AlgHom.ext fun x => rfl

theorem lim_lift' {P A B : Type} [CommRing P] [CommRing A] [CommRing B] (a : P →+* A) (b : P →+* B)
    (ha : a.Etale) (Q J : Ideal B) [IsAdicComplete Q B] (hQ : Q ≤ J)
    (hJ : ∀ x ∈ J, ∃ k, x ^ k ∈ Q) (f : A →+* B ⧸ J) (hf : f.comp a = (Ideal.Quotient.mk J).comp b) :
    ∃! φ : A →+* B, φ.comp a = b ∧ (Ideal.Quotient.mk J).comp φ = f := by
  letI := a.toAlgebra
  letI := b.toAlgebra
  haveI : Algebra.Etale P A := ha
  let f' : A →ₐ[P] B ⧸ J := { f with commutes' := fun r => RingHom.congr_fun hf r }
  obtain ⟨φ, h, hu⟩ := lim_lift Q J hQ hJ f'
  refine ⟨φ.toRingHom, ⟨RingHom.ext φ.commutes, RingHom.ext fun x => AlgHom.congr_fun h x⟩, ?_⟩
  rintro ψ ⟨h1, h2⟩
  have := hu { ψ with commutes' := fun r => RingHom.congr_fun h1 r }
    (AlgHom.ext fun x => RingHom.congr_fun h2 x)
  exact RingHom.ext fun x => AlgHom.congr_fun this x
end
end PerfectRingCohomology.CrystallinePoincareLemma
end
section

open Ideal Function
set_option linter.unusedSectionVars false

namespace PerfectRingCohomology.CrystallinePoincareLemma
noncomputable section
variable {p : ℕ} [Fact p.Prime] {R₀ W R : Type} [CommRing R₀] [CommRing W] [CommRing R] [Algebra R₀ R]
  {d : ℕ} {ν : R₀ →+* W ⧸ span {(p : W)}} {T : Fin d → R}
namespace LiftReduction
variable (L : Lift ν T) (c : ThR ν R)
theorem ker_le : RingHom.ker L.π ≤ RingHom.ker c.2.1 := by
  rw [L.ker, Ideal.map_le_iff_le_comap]
  intro a (ha : ν a = 0)
  have := RingHom.congr_fun c.2.2 a
  rw [RingHom.comp_apply, RingHom.comp_apply, ha, map_zero] at this
  exact this
def bar : L.A ⧸ span {(p : L.A)} →+* c.1.B ⧸ c.1.J := L.π.liftOfSurjective L.surj ⟨c.2.1, ker_le L c⟩
theorem bar_π (r : R) : bar L c (L.π r) = c.2.1 r := L.π.liftOfRightInverse_comp_apply _ _ _ r
theorem bar_w (hν : Surjective ν) (w : W) :
    bar L c (Ideal.Quotient.mk _ (algebraMap W L.A w)) = Ideal.Quotient.mk _ (c.1.ω w) := by
  obtain ⟨a, ha⟩ := hν (Ideal.Quotient.mk _ w)
  rw [← L.π_ν a w ha, bar_π]
  exact (RingHom.congr_fun c.2.2 a).trans (congrArg c.1.ω₁ ha)
end LiftReduction
theorem liftTo : CrystallinePoincareLemma.T.LiftTo p := by
  intro R₀ W R _ _ _ _ d ν T L hν c t ht
  have := c.1.cpl
  let f : L.A →+* c.1.B ⧸ c.1.J := (LiftReduction.bar L c).comp (Ideal.Quotient.mk _)
  letI : Algebra W c.1.B := c.1.ω.toAlgebra
  let b : MvPolynomial (Fin d) W →+* c.1.B := (MvPolynomial.aeval (R := W) t).toRingHom
  have hf : f.comp (MvPolynomial.aeval (R := W) L.t).toRingHom = (Ideal.Quotient.mk c.1.J).comp b := by
    refine MvPolynomial.ringHom_ext (fun w => ?_) fun j => ?_
    · have h1 : (MvPolynomial.aeval (R := W) L.t) (MvPolynomial.C w) = algebraMap W L.A w := by simp
      have h2 : b (MvPolynomial.C w) = c.1.ω w := (MvPolynomial.aeval_C _ _).trans rfl
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, f]
      rw [h1, LiftReduction.bar_w L c hν]
      exact (congrArg _ h2).symm
    · have h1 : (MvPolynomial.aeval (R := W) L.t) (MvPolynomial.X j) = L.t j := by simp
      have h2 : b (MvPolynomial.X j) = t j := MvPolynomial.aeval_X _ _
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, f]
      rw [h1, ← L.π_t, LiftReduction.bar_π, h2]
      exact (ht j).symm
  obtain ⟨φ, ⟨h1, h2⟩, hu⟩ := lim_lift' _ b L.et (span {(p : c.1.B)}) c.1.J
    ((span_singleton_le_iff_mem _).2 c.1.pJ) (fun x hx => by
      obtain ⟨y, -, e⟩ := c.1.pd x hx
      exact ⟨p, e ▸ mem_span_singleton.2 (dvd_mul_right _ _)⟩) f hf
  refine ⟨φ, ⟨⟨?_, fun r a e => ?_⟩, fun j => ?_⟩, ?_⟩
  · refine RingHom.ext fun w => ?_
    have h3 := RingHom.congr_fun h1 (MvPolynomial.C w)
    have h4 : (MvPolynomial.aeval (R := W) L.t).toRingHom (MvPolynomial.C w) = algebraMap W L.A w := by simp
    rw [RingHom.comp_apply, h4] at h3
    exact h3.trans ((MvPolynomial.aeval_C _ _).trans rfl)
  · have h3 := RingHom.congr_fun h2 a
    rw [RingHom.comp_apply] at h3
    rw [h3]
    exact (LiftReduction.bar_π L c r).symm.trans (congrArg _ e)
  · have h3 := RingHom.congr_fun h1 (MvPolynomial.X j)
    have h4 : (MvPolynomial.aeval (R := W) L.t).toRingHom (MvPolynomial.X j) = L.t j := by simp
    rw [RingHom.comp_apply, h4] at h3
    exact h3.trans (MvPolynomial.aeval_X _ _)
  · rintro ψ ⟨hI, ht'⟩
    refine hu ψ ⟨MvPolynomial.ringHom_ext (fun w => ?_) fun j => ?_, RingHom.ext fun a => ?_⟩
    · have h4 : (MvPolynomial.aeval (R := W) L.t).toRingHom (MvPolynomial.C w) = algebraMap W L.A w := by simp
      rw [RingHom.comp_apply, h4]
      exact (RingHom.congr_fun hI.ω w).trans ((MvPolynomial.aeval_C _ _).trans rfl).symm
    · have h4 : (MvPolynomial.aeval (R := W) L.t).toRingHom (MvPolynomial.X j) = L.t j := by simp
      rw [RingHom.comp_apply, h4, ht']
      exact (MvPolynomial.aeval_X _ _).symm
    · obtain ⟨r, e⟩ := L.surj (Ideal.Quotient.mk _ a)
      refine (hI.y r a e).symm.trans ?_
      exact (LiftReduction.bar_π L c r).symm.trans (congrArg _ e)
end
end PerfectRingCohomology.CrystallinePoincareLemma
end
section

open Function MvPolynomial
set_option linter.unusedSectionVars false

namespace PerfectRingCohomology.CrystallinePoincareLemma.DividedPowerCoproduct
noncomputable section
variable {d : ℕ}
def e1 (j : Fin d) (m : ℕ) : MvPolynomial (Fin d) ℚ := C ((m.factorial : ℚ)⁻¹) * X j ^ m
def e (v : Fin d → ℕ) : MvPolynomial (Fin d) ℚ := ∏ j, e1 j (v j)
def bi (v u : Fin d → ℕ) : ℕ := ∏ j, (v j + u j).choose (v j)
theorem e1_mul (j : Fin d) (a b : ℕ) :
    e1 j a * e1 j b = ((a + b).choose a : ℤ) • e1 j (a + b) := by
  have h : ((a + b).choose a : ℚ) * (a.factorial : ℚ) * (b.factorial : ℚ) = ((a + b).factorial : ℚ) := by
    have := Nat.add_choose_mul_factorial_mul_factorial a b
    rw [← Nat.choose_symm_add] at this
    exact_mod_cast this
  have ha : (a.factorial : ℚ) ≠ 0 := by exact_mod_cast a.factorial_ne_zero
  have hb : (b.factorial : ℚ) ≠ 0 := by exact_mod_cast b.factorial_ne_zero
  have hc : ((a + b).factorial : ℚ) ≠ 0 := by exact_mod_cast (a + b).factorial_ne_zero
  have h2 : ((a.factorial : ℚ)⁻¹ * (b.factorial : ℚ)⁻¹) =
      ((a + b).choose a : ℚ) * ((a + b).factorial : ℚ)⁻¹ := by
    field_simp
    linarith
  rw [zsmul_eq_mul, e1, e1, e1, mul_mul_mul_comm, ← pow_add, ← C_mul, h2, C_mul, mul_assoc]
  simp
theorem e_mul (v u : Fin d → ℕ) : e v * e u = (bi v u : ℤ) • e (v + u) := by
  rw [e, e, ← Finset.prod_mul_distrib, e, bi]
  simp_rw [e1_mul, zsmul_eq_mul]
  rw [Finset.prod_mul_distrib]
  simp
theorem e_zero : e (0 : Fin d → ℕ) = 1 := by simp [e, e1]
theorem e_eq (v : Fin d → ℕ) :
    e v = monomial (Finsupp.equivFunOnFinite.symm v) (∏ j, ((v j).factorial : ℚ)⁻¹) := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), e, map_prod]
  simp [e1, Finset.prod_mul_distrib]
variable (d) in
def DividedPowerPolynomialRing : Subalgebra ℤ (MvPolynomial (Fin d) ℚ) :=
  (Submodule.span ℤ (Set.range (e (d := d)))).toSubalgebra
    (Submodule.subset_span ⟨0, e_zero⟩) fun x y hx hy => by
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨v, rfl⟩ := hx
        induction hy using Submodule.span_induction with
        | mem y hy =>
          obtain ⟨u, rfl⟩ := hy
          rw [e_mul]
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
        | zero => simp
        | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb
        | smul r a _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ ha
      | zero => simp
      | add a b _ _ ha hb => rw [add_mul]; exact add_mem ha hb
      | smul r a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ ha
variable (d) in
abbrev P : Type := DividedPowerPolynomialRing d
def eP (v : Fin d → ℕ) : P d := ⟨e v, Submodule.subset_span ⟨v, rfl⟩⟩
theorem dividedMonomial_mul (v u : Fin d → ℕ) : eP v * eP u = (bi v u : ℤ) • eP (v + u) := Subtype.ext (e_mul v u)
theorem dividedMonomial_zero : eP (0 : Fin d → ℕ) = 1 := Subtype.ext e_zero
theorem dividedMonomial_linearIndependent : LinearIndependent ℤ (e (d := d)) := by
  rw [linearIndependent_iff']
  intro s g hg i hi
  have hc : ∀ v, coeff (Finsupp.equivFunOnFinite.symm i) (e v) =
      if v = i then ∏ j, ((i j).factorial : ℚ)⁻¹ else 0 := by
    intro v
    rw [e_eq, CompatibilityTheory.MvPolynomial.coeff_monomial]
    by_cases h : v = i
    · subst h; simp
    · rw [if_neg h, if_neg]
      exact fun h' => h (Finsupp.equivFunOnFinite.symm.injective h')
  have h := congrArg (coeff (Finsupp.equivFunOnFinite.symm i)) hg
  simp only [CompatibilityTheory.MvPolynomial.coeff_sum, CompatibilityTheory.MvPolynomial.coeff_smul, hc, CompatibilityTheory.MvPolynomial.coeff_zero, smul_ite, smul_zero] at h
  rw [Finset.sum_ite_eq' s i, if_pos hi, zsmul_eq_mul] at h
  have hne : (∏ j, ((i j).factorial : ℚ)⁻¹) ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ =>
    inv_ne_zero (by exact_mod_cast (i j).factorial_ne_zero)
  exact_mod_cast (mul_eq_zero.1 h).resolve_right hne
theorem linearIndependent_eP : LinearIndependent ℤ (eP (d := d)) :=
  LinearIndependent.of_comp (DividedPowerPolynomialRing d).val.toLinearMap dividedMonomial_linearIndependent
theorem top_le_span_range_eP : ⊤ ≤ Submodule.span ℤ (Set.range (eP (d := d))) := by
  rintro ⟨x, hx⟩ -
  change x ∈ Submodule.span ℤ (Set.range (e (d := d))) at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, rfl⟩ := hx
    exact Submodule.subset_span ⟨v, rfl⟩
  | zero => exact zero_mem _
  | add a b ha' hb' ha hb => exact add_mem ha hb
  | smul r a ha' ha => exact Submodule.smul_mem _ r ha
def bP : Module.Basis (Fin d → ℕ) ℤ (P d) := Module.Basis.mk linearIndependent_eP top_le_span_range_eP
theorem dividedMonomialBasis_apply (v : Fin d → ℕ) : bP v = eP v := Module.Basis.mk_apply _ _ _
theorem p_dvd_choose (p m : ℕ) (hp : p.Prime) (hm : m ≠ 0) : p ∣ (p * m).choose m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.mul_ne_zero hp.ne_zero hm)
  have h := Nat.add_one_mul_choose_eq n k
  rw [show n + 1 = p * k.succ from hn.symm] at h
  refine ⟨n.choose k, ?_⟩
  have : (p * n.choose k) * k.succ = (p * k.succ).choose k.succ * k.succ := by rw [← h]; ring
  exact (Nat.eq_of_mul_eq_mul_right (Nat.succ_pos k) this).symm
theorem exists_eP_pow_succ_eq_smul (v : Fin d → ℕ) (k : ℕ) : ∃ N : ℤ, eP v ^ (k + 1) = N • eP ((k + 1) • v) := by
  induction k with
  | zero => exact ⟨1, by simp⟩
  | succ k ih =>
    obtain ⟨N, hN⟩ := ih
    refine ⟨bi v ((k + 1) • v) * N, ?_⟩
    rw [pow_succ', hN, mul_smul_comm, dividedMonomial_mul, smul_smul, mul_comm N]
    congr 2
    rw [add_smul (k + 1) 1 v, one_smul, add_comm]
theorem exists_eP_pow_prime_eq_prime_mul_smul (p : ℕ) (hp : p.Prime) (v : Fin d → ℕ) (hv : v ≠ 0) :
    ∃ N : ℤ, eP v ^ p = ((p : ℤ) * N) • eP (p • v) := by
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 2 := ⟨p - 2, by have := hp.two_le; omega⟩
  obtain ⟨N, hN⟩ := exists_eP_pow_succ_eq_smul v k
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := Function.ne_iff.1 hv
  have hd : (k + 2) ∣ bi v ((k + 1) • v) := by
    refine (?_ : k + 2 ∣ (v j + ((k + 1) • v) j).choose (v j)).trans
      (Finset.dvd_prod_of_mem (fun i => (v i + ((k + 1) • v) i).choose (v i)) (Finset.mem_univ j))
    have := p_dvd_choose (k + 2) (v j) hp hj
    rwa [show (k + 2) * v j = v j + ((k + 1) • v) j by simp; ring] at this
  obtain ⟨c, hc⟩ := hd
  refine ⟨c * N, ?_⟩
  rw [pow_succ', hN, mul_smul_comm, dividedMonomial_mul, smul_smul, hc]
  congr 1
  · push_cast; ring
  · congr 1
    funext i
    simp
    ring
theorem e1_single (j : Fin d) (m : ℕ) : e (Pi.single j m) = e1 j m := by
  rw [e, Finset.prod_eq_single j (fun i _ hi => by simp [e1, hi]) (by simp)]
  simp
theorem eP_eq_prod_single (v : Fin d → ℕ) : eP v = ∏ j, eP (Pi.single j (v j)) := by
  refine Subtype.ext ?_
  have h : (DividedPowerPolynomialRing d).val (∏ j, eP (Pi.single j (v j))) = ∏ j, (DividedPowerPolynomialRing d).val (eP (Pi.single j (v j))) :=
    map_prod _ _ _
  refine Eq.trans ?_ h.symm
  show (∏ j, e1 j (v j)) = ∏ j, e (Pi.single j (v j))
  exact Finset.prod_congr rfl fun j _ => (e1_single j (v j)).symm
def wP (j : Fin d) : P d := eP (Pi.single j 1)
theorem variable_pow_eq_factorial_smul (j : Fin d) (m : ℕ) : wP j ^ m = (m.factorial : ℤ) • eP (Pi.single j m) :=
  Subtype.ext <| by
    have h : ((wP j : P d) : MvPolynomial (Fin d) ℚ) = X j := by
      show e _ = _
      rw [e1_single]; simp [e1]
    have hf : (m.factorial : ℚ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
    show ((wP j ^ m : P d) : MvPolynomial (Fin d) ℚ) = (m.factorial : ℤ) • e (Pi.single j m)
    rw [SubmonoidClass.coe_pow, h, e1_single, e1, zsmul_eq_mul, ← mul_assoc]
    have : ((m.factorial : ℤ) : MvPolynomial (Fin d) ℚ) * C ((m.factorial : ℚ)⁻¹) = 1 := by
      rw [show ((m.factorial : ℤ) : MvPolynomial (Fin d) ℚ) = C (m.factorial : ℚ) by simp, ← C_mul,
        mul_inv_cancel₀ hf, C_1]
    rw [this, one_mul]
end
end PerfectRingCohomology.CrystallinePoincareLemma.DividedPowerCoproduct
end
section

open Ideal Function
set_option linter.unusedSectionVars false

namespace PerfectRingCohomology.CrystallinePoincareLemma.DividedPowerCoproduct
noncomputable section
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] {d : ℕ}
open PadicHodge in
def adicCompletionLift {R C : Type} [CommRing R] [CommRing C] (h : IsAdicComplete (span {(p : C)}) C)
    (q : R →+* C) : PadicCompletionRing₂ p R →+* C :=
  ((AdicCompletion.ofAlgEquiv (span {(p : C)})).symm : _ →+* _).comp (padicCompletionMap₂ p q)
open PadicHodge in
theorem adicCompletionLift_alg {R C : Type} [CommRing R] [CommRing C] (h : IsAdicComplete (span {(p : C)}) C)
    (q : R →+* C) (x : R) : adicCompletionLift h q (algebraMap R _ x) = q x := by
  show (AdicCompletion.ofAlgEquiv (span {(p : C)})).symm (padicCompletionMap₂ p q (algebraMap R _ x)) = _
  rw [AlgEquiv.symm_apply_eq]
  exact compMap_of _ _ _ _ x
open PadicHodge in
theorem padicCompletion_hom_ext {R C : Type} [CommRing R] [CommRing C] (h : IsHausdorff (span {(p : C)}) C)
    {f g : PadicCompletionRing₂ p R →+* C} (hfg : ∀ x, f (algebraMap R _ x) = g (algebraMap R _ x)) : f = g := by
  refine RingHom.ext fun x => sub_eq_zero.1 (h.haus _ fun n => ?_)
  obtain ⟨y, z, hz⟩ := padicCompletion_dense (p := p) n x
  have e : x = algebraMap R _ y + p ^ n * z := by linear_combination hz
  rw [SModEq.zero, smul_eq_mul, mul_top, span_singleton_pow, mem_span_singleton, e]
  simp only [map_add, map_mul, map_pow, map_natCast, hfg]
  exact ⟨f z - g z, by ring⟩
theorem dp_zero (C : Th p W) (x : C.B) : dp x 0 = 1 := ThickeningDividedPowers.dp_eq C (by simp)
theorem dp_one (C : Th p W) (x : C.B) : dp x 1 = x := ThickeningDividedPowers.dp_eq C (by simp)
theorem dp_mul (C : Th p W) {x : C.B} (hx : x ∈ C.J) (a b : ℕ) :
    dp x a * dp x b = ((a + b).choose a : ℕ) * dp x (a + b) := by
  refine ThickeningDividedPowers.cancel C (a + b).factorial _ _ (Nat.factorial_ne_zero _) ?_
  have h := Nat.add_choose_mul_factorial_mul_factorial a b
  rw [← Nat.choose_symm_add] at h
  have h' : ((a + b).factorial : C.B) = ((a + b).choose a : ℕ) * a.factorial * b.factorial := by
    rw [← h, Nat.cast_mul, Nat.cast_mul]
  have h1 := ThickeningDividedPowers.spec C x hx a
  have h2 := ThickeningDividedPowers.spec C x hx b
  have h3 := ThickeningDividedPowers.spec C x hx (a + b)
  calc ((a + b).factorial : C.B) * (dp x a * dp x b)
      = ((a + b).choose a : ℕ) * ((a.factorial * dp x a) * (b.factorial * dp x b)) := by
        rw [h']; ring
    _ = ((a + b).choose a : ℕ) * ((a + b).factorial * dp x (a + b)) := by
        rw [h1, h2, h3, pow_add]
    _ = _ := by ring
def wU {B : Type} [CommRing B] (u : Fin d → B) (v : Fin d → ℕ) : B := ∏ j, dp (u j) (v j)
theorem wU_zero_eq_one (C : Th p W) (u : Fin d → C.B) : wU u 0 = 1 := by simp [wU, dp_zero]
theorem wU_mul_wU_eq_bi_mul (C : Th p W) {u : Fin d → C.B} (hu : ∀ j, u j ∈ C.J) (v v' : Fin d → ℕ) :
    wU u v * wU u v' = (bi v v' : ℕ) * wU u (v + v') := by
  rw [wU, wU, wU, bi, ← Finset.prod_mul_distrib, Nat.cast_prod, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ => dp_mul C (hu j) _ _
def tupleLinearExtension {B : Type} [CommRing B] (u : Fin d → B) : P d →ₗ[ℤ] B := bP.constr ℤ (wU u)
theorem lU_eP_eq_wU {B : Type} [CommRing B] (u : Fin d → B) (v : Fin d → ℕ) : tupleLinearExtension u (eP v) = wU u v := by
  rw [← dividedMonomialBasis_apply, tupleLinearExtension, Module.Basis.constr_basis]
theorem lU_map_mul (C : Th p W) {u : Fin d → C.B} (hu : ∀ j, u j ∈ C.J) (x y : P d) :
    tupleLinearExtension u (x * y) = tupleLinearExtension u x * tupleLinearExtension u y := by
  have h1 : ∀ v, (tupleLinearExtension u) ∘ₗ LinearMap.mulLeft ℤ (eP v) = LinearMap.mulLeft ℤ (tupleLinearExtension u (eP v)) ∘ₗ (tupleLinearExtension u) :=
    fun v => bP.ext fun v' => by
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, dividedMonomialBasis_apply, dividedMonomial_mul, map_zsmul, lU_eP_eq_wU]
      rw [wU_mul_wU_eq_bi_mul C hu]
      simp
  have h2 : (tupleLinearExtension u) ∘ₗ LinearMap.mulRight ℤ y = LinearMap.mulRight ℤ (tupleLinearExtension u y) ∘ₗ (tupleLinearExtension u) :=
    bP.ext fun v => by
      simpa [dividedMonomialBasis_apply] using LinearMap.congr_fun (h1 v) y
  exact LinearMap.congr_fun h2 x
def evP (C : Th p W) (u : Fin d → C.B) (hu : ∀ j, u j ∈ C.J) : P d →ₐ[ℤ] C.B :=
  AlgHom.ofLinearMap (tupleLinearExtension u) (by
    rw [← dividedMonomial_zero, lU_eP_eq_wU, wU_zero_eq_one]) (lU_map_mul C hu)
theorem eval_dividedPowerMonomial (C : Th p W) (u : Fin d → C.B) (hu : ∀ j, u j ∈ C.J) (v : Fin d → ℕ) :
    evP C u hu (eP v) = wU u v := lU_eP_eq_wU u v
end
end PerfectRingCohomology.CrystallinePoincareLemma.DividedPowerCoproduct
end
section

open Ideal Function PadicHodge
open scoped TensorProduct
set_option linter.unusedSectionVars false

namespace PerfectRingCohomology.CrystallinePoincareLemma.DividedPowerCoproduct
noncomputable section
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] {d : ℕ}
variable (d) in
abbrev E (B : Th p W) : Type := B.B ⊗[ℤ] P d
variable (B C : Th p W)
def tb : Module.Basis (Fin d → ℕ) B.B (E d B) := Algebra.TensorProduct.basis B.B bP
theorem tensorBasis_eq_one_tmul_monomial (v : Fin d → ℕ) : tb B v = 1 ⊗ₜ[ℤ] eP v := by
  rw [tb, Algebra.TensorProduct.basis_apply, dividedMonomialBasis_apply]
def iE : B.B →+* E d B := Algebra.TensorProduct.includeLeftRingHom
def jE : P d →+* E d B := (Algebra.TensorProduct.includeRight : P d →ₐ[ℤ] E d B).toRingHom
theorem smul_tensorBasis_eq_mul (c : B.B) (v : Fin d → ℕ) : c • tb B v = iE B c * jE B (eP v) := by
  rw [tensorBasis_eq_one_tmul_monomial, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  show _ = (c ⊗ₜ[ℤ] 1) * (1 ⊗ₜ[ℤ] eP v)
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
theorem tfE (x : E d B) (h : p * x = 0) : x = 0 := by
  refine (tb B).repr.map_eq_zero_iff.1 (Finsupp.ext fun v => B.tf _ ?_)
  have h2 : (p : B.B) • x = 0 := by
    rw [← h, Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
  have := congrArg (fun y => (tb B).repr y v) h2
  simpa using this
variable {B C}
def evE (f : B.B →+* C.B) (u : Fin d → C.B) (hu : ∀ j, u j ∈ C.J) : E d B →+* C.B :=
  (Algebra.TensorProduct.productMap f.toIntAlgHom (evP C u hu)).toRingHom
theorem tensorEval_includeLeft (f : B.B →+* C.B) (u : Fin d → C.B) (hu : ∀ j, u j ∈ C.J) (b : B.B) :
    evE f u hu (iE B b) = f b := by
  show Algebra.TensorProduct.productMap f.toIntAlgHom (evP C u hu) (b ⊗ₜ[ℤ] 1) = _
  simp
theorem tensorEval_includeRight (f : B.B →+* C.B) (u : Fin d → C.B) (hu : ∀ j, u j ∈ C.J) (x : P d) :
    evE f u hu (jE B x) = evP C u hu x := by
  show Algebra.TensorProduct.productMap f.toIntAlgHom (evP C u hu) (1 ⊗ₜ[ℤ] x) = _
  simp
variable (d B) in
abbrev CompletedDividedPowerRing : Type := PadicCompletionRing₂ p (E d B)
variable (B) in
def lK : B.B →+* CompletedDividedPowerRing d B := (algebraMap (E d B) (CompletedDividedPowerRing d B)).comp (iE B)
variable (B) in
def pK : P d →+* CompletedDividedPowerRing d B := (algebraMap (E d B) (CompletedDividedPowerRing d B)).comp (jE B)
def evK (f : B.B →+* C.B) (u : Fin d → C.B) (hu : ∀ j, u j ∈ C.J) : CompletedDividedPowerRing d B →+* C.B :=
  adicCompletionLift C.cpl (evE f u hu)
theorem thickeningEval_base (f : B.B →+* C.B) (u : Fin d → C.B) (hu : ∀ j, u j ∈ C.J) (b : B.B) :
    evK f u hu (lK B b) = f b := (adicCompletionLift_alg _ _ _).trans (tensorEval_includeLeft f u hu b)
theorem thickeningEval_dividedPowerPolynomial (f : B.B →+* C.B) (u : Fin d → C.B) (hu : ∀ j, u j ∈ C.J) (x : P d) :
    evK f u hu (pK B x) = evP C u hu x := (adicCompletionLift_alg _ _ _).trans (tensorEval_includeRight f u hu x)
variable (d B) in
def aug : CompletedDividedPowerRing d B →+* B.B := evK (RingHom.id _) 0 fun _ => zero_mem _
theorem aug_l (b : B.B) : aug d B (lK B b) = b := thickeningEval_base _ _ _ b
theorem aug_p (v : Fin d → ℕ) : aug d B (pK B (eP v)) = wU 0 v :=
  (thickeningEval_dividedPowerPolynomial _ _ _ _).trans (eval_dividedPowerMonomial _ _ _ v)
theorem wU_zero_left_eq_zero_of_ne_zero {v : Fin d → ℕ} (hv : v ≠ 0) : wU (0 : Fin d → B.B) v = 0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hv
  refine Finset.prod_eq_zero (Finset.mem_univ j) (ThickeningDividedPowers.dp_eq B ?_)
  simp [zero_pow hj]
variable (d B) in
def DividedPowerIdeal : Ideal (CompletedDividedPowerRing d B) := B.J.comap (aug d B)
theorem pK_eP_mem_JK {v : Fin d → ℕ} (hv : v ≠ 0) : pK B (eP v) ∈ DividedPowerIdeal d B := by
  rw [DividedPowerIdeal, mem_comap, aug_p, wU_zero_left_eq_zero_of_ne_zero hv]
  exact zero_mem _
theorem lK_mem_JK {b : B.B} (hb : b ∈ B.J) : lK B b ∈ DividedPowerIdeal d B := by
  rwa [DividedPowerIdeal, mem_comap, aug_l]
theorem p_mem : (p : CompletedDividedPowerRing d B) ∈ DividedPowerIdeal d B := by
  rw [DividedPowerIdeal, mem_comap, map_natCast]
  exact B.pJ
theorem rep_E (e : E d B) : ∃ (s : Finset (Fin d → ℕ)) (c : (Fin d → ℕ) → B.B), (∀ v ∈ s, v ≠ 0) ∧
    e = iE B (((tb B).repr e) 0) + ∑ v ∈ s, iE B (c v) * jE B (eP v) := by
  set a := (tb B).repr e with ha
  refine ⟨a.support.erase 0, a, fun v hv => (Finset.mem_erase.1 hv).1, ?_⟩
  have h0 : (a 0) • tb B (0 : Fin d → ℕ) = iE B (a 0) := by
    rw [smul_tensorBasis_eq_mul, dividedMonomial_zero, map_one, mul_one]
  have h1 : e = ∑ v ∈ a.support, a v • tb B v := by
    have := (tb B).linearCombination_repr e
    rw [Finsupp.linearCombination_apply] at this
    exact this.symm
  have h2 : ∑ v ∈ a.support, a v • tb B v =
      a 0 • tb B (0 : Fin d → ℕ) + ∑ v ∈ a.support.erase 0, a v • tb B v := by
    by_cases h : (0 : Fin d → ℕ) ∈ a.support
    · exact (Finset.add_sum_erase _ (fun v => a v • tb B v) h).symm
    · rw [Finset.erase_eq_of_notMem h, Finsupp.notMem_support_iff.1 h, zero_smul, zero_add]
  rw [← h0]
  simp_rw [← smul_tensorBasis_eq_mul]
  exact h1.trans h2
set_option maxHeartbeats 1600000 in
theorem pdK (x : CompletedDividedPowerRing d B) (hx : x ∈ DividedPowerIdeal d B) : ∃ y ∈ DividedPowerIdeal d B, x ^ p = p * y := by
  have hp : p.Prime := Fact.out
  let G : CompletedDividedPowerRing d B → Prop := fun x => x ∈ DividedPowerIdeal d B ∧ ∃ y ∈ DividedPowerIdeal d B, x ^ p = p * y
  have hadd : ∀ a b, G a → G b → G (a + b) := by
    rintro a b ⟨ha, y, hy, ea⟩ ⟨hb, y', hy', eb⟩
    obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hp a b
    refine ⟨add_mem ha hb, y + y' + a * b * r, add_mem (add_mem hy hy') (mul_mem_right _ _ (mul_mem_right _ _ ha)), ?_⟩
    rw [hr, ea, eb]
    ring
  have hmul : ∀ c a, G a → G (c * a) := by
    rintro c a ⟨ha, y, hy, ea⟩
    exact ⟨mul_mem_left _ _ ha, c ^ p * y, mul_mem_left _ _ hy, by rw [mul_pow, ea]; ring⟩
  have h0 : G 0 := ⟨zero_mem _, 0, zero_mem _, by rw [zero_pow hp.ne_zero, mul_zero]⟩
  have hl : ∀ b ∈ B.J, G (lK B b) := fun b hb => by
    obtain ⟨y, hy, e⟩ := B.pd b hb
    exact ⟨lK_mem_JK hb, lK B y, lK_mem_JK hy, by rw [← map_pow, e, map_mul, map_natCast]⟩
  have hw : ∀ v : Fin d → ℕ, v ≠ 0 → G (pK B (eP v)) := fun v hv => by
    obtain ⟨N, hN⟩ := exists_eP_pow_prime_eq_prime_mul_smul p hp v hv
    have hv' : p • v ≠ 0 := by
      obtain ⟨j, hj⟩ := Function.ne_iff.1 hv
      refine Function.ne_iff.2 ⟨j, ?_⟩
      simpa [hp.ne_zero] using hj
    refine ⟨pK_eP_mem_JK hv, N • pK B (eP (p • v)), ?_, ?_⟩
    · rw [zsmul_eq_mul]
      exact mul_mem_left _ _ (pK_eP_mem_JK hv')
    · rw [← map_pow, hN, map_zsmul, zsmul_eq_mul, zsmul_eq_mul]
      push_cast
      ring
  have hpz : ∀ z, G (p * z) := fun z => by
    obtain ⟨k, hk⟩ : ∃ k, p = k + 1 := ⟨p - 1, by have := hp.pos; omega⟩
    have hk0 : k ≠ 0 := by have := hp.two_le; omega
    refine ⟨mul_mem_right _ _ p_mem, (p : CompletedDividedPowerRing d B) ^ k * z ^ p,
      mul_mem_right _ _ (pow_mem_of_mem _ p_mem _ (Nat.pos_of_ne_zero hk0)), ?_⟩
    have hy : ∀ y : CompletedDividedPowerRing d B, y ^ p = y * y ^ k := fun y => by
      rw [show y ^ p = y ^ (k + 1) from congrArg (y ^ ·) hk]
      ring
    rw [mul_pow, hy (p : CompletedDividedPowerRing d B)]
    ring
  obtain ⟨e, z, hz⟩ := padicCompletion_dense (p := p) 1 x
  obtain ⟨s, c, hs, he⟩ := rep_E e
  have hsum : G (∑ v ∈ s, lK B (c v) * pK B (eP v)) :=
    Finset.sum_induction _ G hadd h0 fun v hv => hmul _ _ (hw v (hs v hv))
  have hx' : x = lK B ((tb B).repr e 0) + (∑ v ∈ s, lK B (c v) * pK B (eP v)) + (p : CompletedDividedPowerRing d B) * z := by
    have h1 : algebraMap (E d B) (CompletedDividedPowerRing d B) e = lK B ((tb B).repr e 0) +
        ∑ v ∈ s, lK B (c v) * pK B (eP v) := by
      conv_lhs => rw [he]
      rw [map_add, map_sum]
      rfl
    rw [← h1]
    linear_combination hz
  have hb : (tb B).repr e 0 ∈ B.J := by
    have h3 : lK B ((tb B).repr e 0) ∈ DividedPowerIdeal d B := by
      have : lK B ((tb B).repr e 0) = x - (∑ v ∈ s, lK B (c v) * pK B (eP v)) - (p : CompletedDividedPowerRing d B) * z := by
        rw [hx']; ring
      rw [this]
      exact sub_mem (sub_mem hx hsum.1) (hpz z).1
    rwa [DividedPowerIdeal, mem_comap, aug_l] at h3
  rw [hx']
  exact (hadd _ _ (hadd _ _ (hl _ hb) hsum) (hpz z)).2
variable (d B) in
def DividedPowerThickening : Th p W where
  B := CompletedDividedPowerRing d B
  J := DividedPowerIdeal d B
  ω := (lK B).comp B.ω
  tf := PC_eq_zero_of_p_mul_eq_zero (tfE B)
  cpl := isAdicComplete_PC _
  pJ := p_mem
  pd := pdK
end
end PerfectRingCohomology.CrystallinePoincareLemma.DividedPowerCoproduct
end
section

open Ideal Function PadicHodge
open scoped TensorProduct
set_option linter.unusedSectionVars false

namespace PerfectRingCohomology.CrystallinePoincareLemma.DividedPowerCoproduct
noncomputable section
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] {d : ℕ} {B C : Th p W}
theorem exists_eq_lK_add_sum_add_p_mul_JK (x : CompletedDividedPowerRing d B) (hx : x ∈ DividedPowerIdeal d B) : ∃ (b : B.B) (s : Finset (Fin d → ℕ))
    (c : (Fin d → ℕ) → B.B) (z : CompletedDividedPowerRing d B), b ∈ B.J ∧ (∀ v ∈ s, v ≠ 0) ∧
      x = lK B b + (∑ v ∈ s, lK B (c v) * pK B (eP v)) + (p : CompletedDividedPowerRing d B) * z := by
  obtain ⟨e, z, hz⟩ := padicCompletion_dense (p := p) 1 x
  obtain ⟨s, c, hs, he⟩ := rep_E e
  have hsum : (∑ v ∈ s, lK B (c v) * pK B (eP v)) ∈ DividedPowerIdeal d B :=
    sum_mem fun v hv => mul_mem_left _ _ (pK_eP_mem_JK (hs v hv))
  have hx' : x = lK B ((tb B).repr e 0) + (∑ v ∈ s, lK B (c v) * pK B (eP v)) + (p : CompletedDividedPowerRing d B) * z := by
    have h1 : algebraMap (E d B) (CompletedDividedPowerRing d B) e = lK B ((tb B).repr e 0) +
        ∑ v ∈ s, lK B (c v) * pK B (eP v) := by
      conv_lhs => rw [he]
      rw [map_add, map_sum]
      rfl
    rw [← h1]
    linear_combination hz
  refine ⟨_, s, c, z, ?_, hs, hx'⟩
  have h3 : lK B ((tb B).repr e 0) ∈ DividedPowerIdeal d B := by
    have : lK B ((tb B).repr e 0) = x - (∑ v ∈ s, lK B (c v) * pK B (eP v)) - (p : CompletedDividedPowerRing d B) * z := by
      rw [hx']; ring
    rw [this]
    exact sub_mem (sub_mem hx hsum) (mul_mem_right _ _ p_mem)
  rwa [DividedPowerIdeal, mem_comap, aug_l] at h3
theorem wU_mem_J_of_ne_zero {u : Fin d → C.B} (hu : ∀ j, u j ∈ C.J) {v : Fin d → ℕ} (hv : v ≠ 0) : wU u v ∈ C.J := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hv
  exact Ideal.mem_of_dvd _ (Finset.dvd_prod_of_mem (fun i => dp (u i) (v i)) (Finset.mem_univ j))
    ((dpAll (p := p) W C).mem _ (hu j) _ hj)
variable (d B) in
def toDividedPowerThickening : B ⟶ DividedPowerThickening d B := ⟨lK B, rfl, fun _ h => lK_mem_JK h⟩
variable (B) in
def wK (j : Fin d) : (DividedPowerThickening d B).B := pK B (wP j)
theorem wK_mem_Kt_J (j : Fin d) : wK B j ∈ (DividedPowerThickening d B).J :=
  pK_eP_mem_JK (Function.ne_iff.2 ⟨j, by simp⟩)
def evH (f : B ⟶ C) (u : Fin d → C.B) (hu : ∀ j, u j ∈ C.J) : DividedPowerThickening d B ⟶ C where
  f := evK f.f u hu
  hω := RingHom.ext fun x => (thickeningEval_base _ _ _ _).trans (RingHom.congr_fun f.hω x)
  hJ := fun x hx => by
    obtain ⟨b, s, c, z, hb, hs, rfl⟩ := exists_eq_lK_add_sum_add_p_mul_JK x hx
    show evK f.f u hu _ ∈ C.J
    rw [map_add, map_add, map_sum, map_mul, map_natCast, thickeningEval_base]
    refine add_mem (add_mem (f.hJ hb) (sum_mem fun v hv => ?_)) (mul_mem_right _ _ C.pJ)
    rw [map_mul, thickeningEval_base, thickeningEval_dividedPowerPolynomial, eval_dividedPowerMonomial]
    exact mul_mem_left _ _ (wU_mem_J_of_ne_zero hu (hs v hv))
theorem thickeningEvalHom_base (f : B ⟶ C) (u : Fin d → C.B) (hu : ∀ j, u j ∈ C.J) (b : B.B) :
    (evH f u hu).f (lK B b) = f.f b := thickeningEval_base _ _ _ _
theorem wU_single_eq_dp (u : Fin d → C.B) (j : Fin d) (m : ℕ) : wU u (Pi.single j m) = dp (u j) m := by
  rw [wU, Finset.prod_eq_single j (fun i _ hi => by simp [hi, dp_zero]) (by simp)]
  simp
theorem thickeningEvalHom_generator (f : B ⟶ C) (u : Fin d → C.B) (hu : ∀ j, u j ∈ C.J) (j : Fin d) :
    (evH f u hu).f (wK B j) = u j :=
  ((thickeningEval_dividedPowerPolynomial _ _ _ _).trans (eval_dividedPowerMonomial _ _ _ _)).trans ((wU_single_eq_dp u j 1).trans (dp_one C _))
theorem hom_dividedPowerMonomial_eq (f : CompletedDividedPowerRing d B →+* C.B) (v : Fin d → ℕ) : f (pK B (eP v)) = wU (fun j => f (wK B j)) v := by
  have h1 : ∀ j m, f (pK B (eP (Pi.single j m))) = dp (f (wK B j)) m := fun j m => by
    refine (ThickeningDividedPowers.dp_eq C ?_).symm
    rw [wK, wP, ← map_pow, ← map_pow, ← wP, variable_pow_eq_factorial_smul, map_zsmul, map_zsmul, zsmul_eq_mul]
    simp
  rw [eP_eq_prod_single, map_prod, map_prod]
  exact Finset.prod_congr rfl fun j _ => h1 j _
theorem hom_ext {f g : CompletedDividedPowerRing d B →+* C.B} (hl : ∀ b, f (lK B b) = g (lK B b))
    (hw : ∀ j, f (wK B j) = g (wK B j)) : f = g := by
  have := C.cpl
  refine padicCompletion_hom_ext (p := p) inferInstance fun x => ?_
  have h : (f.comp (algebraMap (E d B) (CompletedDividedPowerRing d B))).toIntAlgHom =
      (g.comp (algebraMap (E d B) (CompletedDividedPowerRing d B))).toIntAlgHom := by
    refine Algebra.TensorProduct.ext ?_ ?_
    · exact AlgHom.ext fun b => hl b
    · have : ∀ y : P d, f (pK B y) = g (pK B y) := fun y => by
        have h2 : (f.comp (pK B)).toIntAlgHom.toLinearMap = (g.comp (pK B)).toIntAlgHom.toLinearMap :=
          bP.ext fun v => by
            rw [dividedMonomialBasis_apply]
            exact (hom_dividedPowerMonomial_eq f v).trans ((congrArg (fun u => wU u v) (funext hw)).trans (hom_dividedPowerMonomial_eq g v).symm)
        exact LinearMap.congr_fun h2 y
      exact AlgHom.ext this
  exact AlgHom.congr_fun h x
end
end PerfectRingCohomology.CrystallinePoincareLemma.DividedPowerCoproduct
end
section

open Ideal Function PadicHodge
open scoped TensorProduct
set_option linter.unusedSectionVars false

namespace PerfectRingCohomology.CrystallinePoincareLemma.DividedPowerCoproduct
noncomputable section
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] {d : ℕ} {B C : Th p W}
theorem thickening_proj_eq_iff_dvd (B : Th p W) (n : ℕ) (x y : B.B) : B.pr n x = B.pr n y ↔ (p : B.B) ^ n ∣ x - y :=
  Ideal.Quotient.eq.trans mem_span_singleton
theorem pK_eP_eq_wU_wK (v : Fin d → ℕ) : pK B (eP v) = wU (wK B) v := hom_dividedPowerMonomial_eq (C := DividedPowerThickening d B) (RingHom.id _) v
variable (d B) in
def toCompletionModPow (n : ℕ) : E d B →+* (DividedPowerThickening d B).Q n :=
  ((DividedPowerThickening d B).pr n).comp (algebraMap (E d B) (CompletedDividedPowerRing d B) : E d B →+* (DividedPowerThickening d B).B)
theorem quotientMap_eq_zero_iff_pow_dvd (n : ℕ) (e : E d B) : toCompletionModPow d B n e = 0 ↔ (p : E d B) ^ n ∣ e :=
  (Ideal.Quotient.eq_zero_iff_mem.trans mem_span_singleton).trans (padicCompletion_p_pow_dvd_algebraMap n e)
theorem bas_eq (b : (Fin d → ℕ) →₀ B.B) (n : ℕ) :
    (b.mapRange (B.pr n) (map_zero _)).sum (fun v x => (toDividedPowerThickening d B).Q n x * (DividedPowerThickening d B).pr n (wU (wK B) v)) =
      toCompletionModPow d B n (Finsupp.linearCombination B.B (tb B) b) := by
  rw [Finsupp.sum_mapRange_index (fun v => by rw [map_zero]; exact zero_mul _),
    Finsupp.linearCombination_apply, map_finsuppSum]
  refine Finsupp.sum_congr fun v _ => ?_
  rw [smul_tensorBasis_eq_mul, map_mul, ← pK_eP_eq_wU_wK]
  rfl
theorem bijective_sum_dividedPowerMonomial (n : ℕ) : Bijective fun a : (Fin d → ℕ) →₀ B.Q n =>
    a.sum fun v x => (toDividedPowerThickening d B).Q n x * (DividedPowerThickening d B).pr n (wU (wK B) v) := by
  have hs : Surjective fun b : (Fin d → ℕ) →₀ B.B => b.mapRange (B.pr n) (map_zero _) :=
    Finsupp.mapRange_surjective _ _ (B.pdThickening_proj_surjective n)
  constructor
  · intro a a' h
    obtain ⟨b, rfl⟩ := hs a
    obtain ⟨b', rfl⟩ := hs a'
    beta_reduce at h
    rw [bas_eq, bas_eq, ← sub_eq_zero, ← map_sub, quotientMap_eq_zero_iff_pow_dvd] at h
    obtain ⟨e, he⟩ := h
    refine Finsupp.ext fun v => ?_
    refine (thickening_proj_eq_iff_dvd B n _ _).2 ⟨(tb B).repr e v, ?_⟩
    have h2 := congrArg (fun y => (tb B).repr y v) he
    have h3 : ((p : E d B) ^ n * e) = ((p : B.B) ^ n) • e := by
      rw [← Nat.cast_pow, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
    simpa [h3, map_sub, Module.Basis.repr_linearCombination] using h2
  · intro y
    obtain ⟨x, rfl⟩ := (DividedPowerThickening d B).pdThickening_proj_surjective n y
    obtain ⟨e, he⟩ := padicCompletion_dense (p := p) n x
    refine ⟨((tb B).repr e).mapRange (B.pr n) (map_zero _), ?_⟩
    beta_reduce
    rw [bas_eq, Module.Basis.linearCombination_repr]
    exact (thickening_proj_eq_iff_dvd (DividedPowerThickening d B) n _ _).2 ((dvd_sub_comm).1 he)
theorem ringHom_map_wU {C' : Th p W} (f : C.B →+* C'.B) {u : Fin d → C.B} (hu : ∀ j, u j ∈ C.J)
    (v : Fin d → ℕ) : f (wU u v) = wU (fun j => f (u j)) v := by
  rw [wU, map_prod]
  exact Finset.prod_congr rfl fun j _ => (dpAll (p := p) W C).map C' f _ (hu j) _
theorem Q_pr' {B C : Th p W} (a : B ⟶ C) (n : ℕ) (x : B.B) : a.Q n (B.pr n x) = C.pr n (a.f x) := rfl
theorem Q_bij {B C : Th p W} (g : B ⟶ C) (g' : C ⟶ B) (h : ∀ x, g'.f (g.f x) = x)
    (h' : ∀ x, g.f (g'.f x) = x) (n : ℕ) : Bijective (g.Q n) :=
  Function.bijective_iff_has_inverse.2 ⟨g'.Q n, fun x => by
    obtain ⟨x, rfl⟩ := B.pdThickening_proj_surjective n x
    rw [Q_pr', Q_pr', h], fun x => by
    obtain ⟨x, rfl⟩ := C.pdThickening_proj_surjective n x
    rw [Q_pr', Q_pr', h']⟩
theorem bas_aut (s : Fin d → B.B) (hs : ∀ j, s j ∈ B.J) (n : ℕ) :
    Bijective fun a : (Fin d → ℕ) →₀ B.Q n =>
      a.sum fun v x => (toDividedPowerThickening d B).Q n x * (DividedPowerThickening d B).pr n (wU (fun j => wK B j + (toDividedPowerThickening d B).f (s j)) v) := by
  have hu : ∀ j, wK B j + (toDividedPowerThickening d B).f (s j) ∈ (DividedPowerThickening d B).J := fun j => add_mem (wK_mem_Kt_J j) ((toDividedPowerThickening d B).hJ (hs j))
  have hu' : ∀ j, wK B j - (toDividedPowerThickening d B).f (s j) ∈ (DividedPowerThickening d B).J := fun j => sub_mem (wK_mem_Kt_J j) ((toDividedPowerThickening d B).hJ (hs j))
  let θ := evH (toDividedPowerThickening d B) _ hu
  let θ' := evH (toDividedPowerThickening d B) _ hu'
  have hl : ∀ b, θ.f ((toDividedPowerThickening d B).f b) = (toDividedPowerThickening d B).f b := thickeningEvalHom_base _ _ hu
  have hl' : ∀ b, θ'.f ((toDividedPowerThickening d B).f b) = (toDividedPowerThickening d B).f b := thickeningEvalHom_base _ _ hu'
  have hw : ∀ j, θ.f (wK B j) = wK B j + (toDividedPowerThickening d B).f (s j) := thickeningEvalHom_generator _ _ hu
  have hw' : ∀ j, θ'.f (wK B j) = wK B j - (toDividedPowerThickening d B).f (s j) := thickeningEvalHom_generator _ _ hu'
  have h1 : θ'.f.comp θ.f = RingHom.id _ := hom_ext (C := DividedPowerThickening d B)
    (fun b => (congrArg θ'.f (hl b)).trans (hl' b)) fun j => by
      show θ'.f (θ.f (wK B j)) = wK B j
      rw [hw, map_add, hw', hl']
      exact sub_add_cancel _ _
  have h2 : θ.f.comp θ'.f = RingHom.id _ := hom_ext (C := DividedPowerThickening d B)
    (fun b => (congrArg θ.f (hl' b)).trans (hl b)) fun j => by
      show θ.f (θ'.f (wK B j)) = wK B j
      rw [hw', map_sub, hw, hl]
      exact add_sub_cancel_right _ _
  have hb : Bijective (θ.Q n) := Q_bij θ θ' (RingHom.congr_fun h1) (RingHom.congr_fun h2) n
  have hQ : ∀ x, θ.Q n ((toDividedPowerThickening d B).Q n x) = (toDividedPowerThickening d B).Q n x := fun x => by
    obtain ⟨x, rfl⟩ := B.pdThickening_proj_surjective n x
    exact congrArg ((DividedPowerThickening d B).pr n) (hl x)
  have e : (fun a : (Fin d → ℕ) →₀ B.Q n =>
      a.sum fun v x => (toDividedPowerThickening d B).Q n x * (DividedPowerThickening d B).pr n (wU (fun j => wK B j + (toDividedPowerThickening d B).f (s j)) v)) =
      θ.Q n ∘ fun a => a.sum fun v x => (toDividedPowerThickening d B).Q n x * (DividedPowerThickening d B).pr n (wU (wK B) v) := by
    funext a
    rw [Function.comp_apply, map_finsuppSum]
    refine Finsupp.sum_congr fun v _ => ?_
    rw [map_mul, hQ, Q_pr', ringHom_map_wU (C := DividedPowerThickening d B) (C' := DividedPowerThickening d B) θ.f wK_mem_Kt_J]
    simp only [hw]
  rw [e]
  exact hb.comp (bijective_sum_dividedPowerMonomial n)
variable (d B) in
def thickeningQuotientCoordinates (n : ℕ) : ((Fin d → ℕ) →₀ B.Q n) ≃+ (DividedPowerThickening d B).Q n :=
  AddEquiv.ofBijective (Finsupp.liftAddHom fun v =>
    (AddMonoidHom.mulRight ((DividedPowerThickening d B).pr n (wU (wK B) v))).comp ((toDividedPowerThickening d B).Q n).toAddMonoidHom) (bijective_sum_dividedPowerMonomial n)
theorem thickeningQuotientCoordinates_apply (n : ℕ) (a : (Fin d → ℕ) →₀ B.Q n) : thickeningQuotientCoordinates d B n a =
    a.sum fun v x => (toDividedPowerThickening d B).Q n x * (DividedPowerThickening d B).pr n (wU (wK B) v) := rfl
theorem thickeningQuotientCoordinates_single (n : ℕ) (v : Fin d → ℕ) (x : B.Q n) : thickeningQuotientCoordinates d B n (Finsupp.single v x) =
    (toDividedPowerThickening d B).Q n x * (DividedPowerThickening d B).pr n (wU (wK B) v) := by
  rw [thickeningQuotientCoordinates_apply, Finsupp.sum_single_index]
  rw [map_zero]
  exact zero_mul _
end
end PerfectRingCohomology.CrystallinePoincareLemma.DividedPowerCoproduct
end
section

open Ideal Function PadicHodge CategoryTheory
set_option linter.unusedSectionVars false

namespace PerfectRingCohomology.CrystallinePoincareLemma.DividedPowerCoproduct
noncomputable section
variable {p : ℕ} [Fact p.Prime] {R₀ W R : Type} [CommRing R₀] [CommRing W] [CommRing R] [Algebra R₀ R]
  {d : ℕ} {ν : R₀ →+* W ⧸ span {(p : W)}} {T : Fin d → R}
theorem hom_y {c c' : ThR ν R} (u : c ⟶ c') (r : R) : u.1.q (c.2.1 r) = c'.2.1 r :=
  congrArg (fun y : (ptT ν R).obj c'.1 => y.1 r) u.2
def mkH {c c' : ThR ν R} (f : c.1 ⟶ c'.1) (h : ∀ r, f.q (c.2.1 r) = c'.2.1 r) : c ⟶ c' :=
  ⟨f, Subtype.ext (RingHom.ext h)⟩
theorem hom_ext' {c c' : ThR ν R} {a b : c ⟶ c'} (h : ∀ x, a.1.f x = b.1.f x) : a = b :=
  CategoryTheory.Functor.Elements.hom_ext (Th.Hom.ext (RingHom.ext h))
theorem lift_eq_zero_of_prime_mul_eq_zero (L : Lift ν T) (htf : ∀ w : W, p * w = 0 → w = 0) (x : L.A) (h : (p : L.A) * x = 0) :
    x = 0 := by
  letI := (MvPolynomial.aeval (R := W) L.t).toRingHom.toAlgebra
  haveI : Algebra.Etale (MvPolynomial (Fin d) W) L.A := L.et
  have hr : IsSMulRegular (MvPolynomial (Fin d) W) (p : MvPolynomial (Fin d) W) := fun a b hab => by
    refine CompatibilityTheory.MvPolynomial.ext _ _ fun m => sub_eq_zero.1 (htf _ ?_)
    have h1 := congrArg (MvPolynomial.coeff m) (show (p : MvPolynomial (Fin d) W) * a = p * b from hab)
    rw [show (p : MvPolynomial (Fin d) W) = MvPolynomial.C (p : W) from (map_natCast _ _).symm,
      CompatibilityTheory.MvPolynomial.coeff_C_mul, CompatibilityTheory.MvPolynomial.coeff_C_mul] at h1
    linear_combination h1
  have h2 := IsSMulRegular.of_flat (S := L.A) hr
  refine h2 ?_
  show (p : MvPolynomial (Fin d) W) • x = (p : MvPolynomial (Fin d) W) • (0 : L.A)
  rw [Algebra.smul_def, map_natCast, h, smul_zero]
variable (L : Lift ν T) (htf : ∀ w : W, p * w = 0 → w = 0)
def Db : Th p W where
  B := PadicCompletionRing₂ p L.A
  J := span {(p : PadicCompletionRing₂ p L.A)}
  ω := (algebraMap L.A (PadicCompletionRing₂ p L.A)).comp (algebraMap W L.A)
  tf := PC_eq_zero_of_p_mul_eq_zero (lift_eq_zero_of_prime_mul_eq_zero L htf)
  cpl := isAdicComplete_PC _
  pJ := mem_span_singleton_self _
  pd := fun x hx => by
    obtain ⟨y, rfl⟩ := mem_span_singleton.1 hx
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Fact.out : p.Prime).two_le
    refine ⟨p * (p ^ k * y ^ p), mem_span_singleton.2 (dvd_mul_right _ _), ?_⟩
    rw [mul_pow, show (p : PadicCompletionRing₂ p L.A) ^ p = p ^ (2 + k) from congrArg _ hk]
    ring
def iA : L.A →+* (Db L htf).B := algebraMap L.A (PadicCompletionRing₂ p L.A)
def qA : L.A ⧸ span {(p : L.A)} →+* (Db L htf).B ⧸ (Db L htf).J :=
  Ideal.quotientMap _ (iA L htf) (span_le.2 (by
    rintro _ rfl
    exact mem_comap.2 ((map_natCast (iA L htf) p).symm ▸ (Db L htf).pJ)))
theorem liftQuotientMap_mk (a : L.A) : qA L htf (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (iA L htf a) := rfl
def CompletedLiftPoint : ThR ν R := CategoryTheory.Functor.elementsMk _ (Db L htf) ⟨(qA L htf).comp L.π, RingHom.ext fun a => by
  obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective (ν a)
  show qA L htf (L.π (algebraMap R₀ R a)) = (Db L htf).ω₁ (ν a)
  rw [L.π_ν a w hw.symm, ← hw, liftQuotientMap_mk]
  rfl⟩
theorem is_Dc_iA : L.IsPointLift (CompletedLiftPoint L htf) (iA L htf) where
  ω := rfl
  y := fun r a e => by
    show qA L htf (L.π r) = _
    rw [e, liftQuotientMap_mk]
    rfl
variable {L htf}
theorem out (hν : Surjective ν) (c : ThR ν R) (t : Fin d → c.1.B) (ht : IsCoordinateLift T c t) :
    ∃ g : CompletedLiftPoint L htf ⟶ c, ∀ j, g.1.f (iA L htf (L.t j)) = t j := by
  obtain ⟨φ, ⟨hI, hφ⟩, -⟩ := liftTo (p := p) L hν c t ht
  let gf : (Db L htf).B →+* c.1.B := adicCompletionLift c.1.cpl φ
  have hg : ∀ a, gf (iA L htf a) = φ a := adicCompletionLift_alg _ _
  let g : Db L htf ⟶ c.1 := ⟨gf, RingHom.ext fun w => (hg _).trans (RingHom.congr_fun hI.ω w),
    span_le.2 (by
      rintro _ rfl
      exact mem_comap.2 ((map_natCast gf p).symm ▸ c.1.pJ))⟩
  refine ⟨mkH g fun r => ?_, fun j => (hg _).trans (hφ j)⟩
  obtain ⟨a, e⟩ := Ideal.Quotient.mk_surjective (L.π r)
  show g.q (qA L htf (L.π r)) = _
  rw [← e, liftQuotientMap_mk, hI.y r a e.symm, ← hg]
  rfl
theorem uniq (hν : Surjective ν) {c : ThR ν R} {g g' : CompletedLiftPoint L htf ⟶ c}
    (h : ∀ j, g.1.f (iA L htf (L.t j)) = g'.1.f (iA L htf (L.t j))) : g = g' := by
  have hIs : ∀ g : CompletedLiftPoint L htf ⟶ c, L.IsPointLift c (g.1.f.comp (iA L htf)) := fun g =>
    { ω := g.1.hω
      y := fun r a e => by
        rw [← hom_y g r]
        show g.1.q (qA L htf (L.π r)) = _
        rw [e, liftQuotientMap_mk]
        rfl }
  have ht : IsCoordinateLift T c fun j => g.1.f (iA L htf (L.t j)) := fun j =>
    ((hIs g).y (T j) (L.t j) (L.π_t j)).symm
  have e := (liftTo (p := p) L hν c _ ht).unique ⟨hIs g, fun _ => rfl⟩ ⟨hIs g', fun j => (h j).symm⟩
  have := c.1.cpl
  have e2 : g.1.f = g'.1.f := padicCompletion_hom_ext (p := p) (R := L.A) inferInstance fun x =>
    RingHom.congr_fun e x
  exact hom_ext' fun x => RingHom.congr_fun e2 x
end
end PerfectRingCohomology.CrystallinePoincareLemma.DividedPowerCoproduct
end
section

open Ideal Function PadicHodge CategoryTheory
set_option linter.unusedSectionVars false

namespace PerfectRingCohomology.CrystallinePoincareLemma.DividedPowerCoproduct
noncomputable section
section
variable {C : Type 1} [Category.{0} C] {D : C} (Lo : C → C) (il : ∀ c, c ⟶ Lo c) (ir : ∀ c, D ⟶ Lo c)
  (h : ∀ c c', Bijective fun k : Lo c ⟶ c' => ((il c ≫ k, ir c ≫ k) : (c ⟶ c') × (D ⟶ c')))
include h
def cMap {c c' : C} (f : c ⟶ c') : Lo c ⟶ Lo c' := Classical.choose ((h c (Lo c')).2 (f ≫ il c', ir c'))
theorem cMap_l {c c' : C} (f : c ⟶ c') : il c ≫ cMap Lo il ir h f = f ≫ il c' :=
  congrArg Prod.fst (Classical.choose_spec ((h c (Lo c')).2 (f ≫ il c', ir c')))
theorem cMap_r {c c' : C} (f : c ⟶ c') : ir c ≫ cMap Lo il ir h f = ir c' :=
  congrArg Prod.snd (Classical.choose_spec ((h c (Lo c')).2 (f ≫ il c', ir c')))
def coproductOfUniversal : FunctorialCoproduct D where
  L :=
    { obj := Lo
      map := cMap Lo il ir h
      map_id := fun c => (h c (Lo c)).1 (Prod.ext
        ((cMap_l Lo il ir h _).trans ((Category.id_comp _).trans (Category.comp_id _).symm))
        ((cMap_r Lo il ir h _).trans (Category.comp_id _).symm))
      map_comp := fun {a b c} f g => (h a (Lo c)).1 (Prod.ext
        ((cMap_l Lo il ir h _).trans (by
          show (f ≫ g) ≫ il c = il a ≫ cMap Lo il ir h f ≫ cMap Lo il ir h g
          rw [Category.assoc f g, ← Category.assoc (il a), cMap_l Lo il ir h, Category.assoc f,
            cMap_l Lo il ir h]))
        ((cMap_r Lo il ir h _).trans (by
          show _ = ir a ≫ cMap Lo il ir h f ≫ cMap Lo il ir h g
          rw [← Category.assoc, cMap_r Lo il ir h, cMap_r Lo il ir h]))) }
  inl := { app := il, naturality := fun _ _ f => (cMap_l Lo il ir h f).symm }
  inr := { app := ir, naturality := fun _ _ f => (Category.id_comp _).trans (cMap_r Lo il ir h f).symm }
  univ := h
end
variable {p : ℕ} [Fact p.Prime] {R₀ W R : Type} [CommRing R₀] [CommRing W] [CommRing R] [Algebra R₀ R]
  {d : ℕ} {ν : R₀ →+* W ⧸ span {(p : W)}} {T : Fin d → R}
variable (d) in
def CoproductThickening (c : ThR ν R) : ThR ν R := CategoryTheory.Functor.elementsMk _ (DividedPowerThickening d c.1) ((ptT ν R).map (toDividedPowerThickening d c.1) c.2)
variable (d) in
def lC (c : ThR ν R) : c ⟶ CoproductThickening d c := ⟨toDividedPowerThickening d c.1, rfl⟩
variable (T) in
def tc (c : ThR ν R) (j : Fin d) : c.1.B :=
  Function.surjInv Ideal.Quotient.mk_surjective (c.2.1 (T j))
theorem isCoordinateLift_chosenCoordinates (c : ThR ν R) : IsCoordinateLift T c (tc T c) := fun _ => Function.surjInv_eq _ _
theorem isCoordinateLift_coproductThickening (c : ThR ν R) {t} (ht : IsCoordinateLift T c t) :
    IsCoordinateLift T (CoproductThickening d c) fun j => (toDividedPowerThickening d c.1).f (t j) + wK c.1 j := fun j => by
  show Ideal.Quotient.mk (DividedPowerThickening d c.1).J _ = (toDividedPowerThickening d c.1).q (c.2.1 (T j))
  rw [map_add, Ideal.Quotient.eq_zero_iff_mem.2 (wK_mem_Kt_J j), add_zero, ← ht j]
  rfl
variable {L : Lift ν T} {htf : ∀ w : W, p * w = 0 → w = 0} (hν : Surjective ν)
def rC (c : ThR ν R) {t} (ht : IsCoordinateLift T c t) : CompletedLiftPoint L htf ⟶ CoproductThickening d c :=
  Classical.choose (out hν (CoproductThickening d c) _ (isCoordinateLift_coproductThickening c ht))
theorem rC_spec (c : ThR ν R) {t} (ht : IsCoordinateLift T c t) (j : Fin d) :
    (rC (L := L) (htf := htf) hν c ht).1.f (iA L htf (L.t j)) = (toDividedPowerThickening d c.1).f (t j) + wK c.1 j :=
  Classical.choose_spec (out hν (CoproductThickening d c) _ (isCoordinateLift_coproductThickening c ht)) j
theorem univ (c : ThR ν R) {t} (ht : IsCoordinateLift T c t) (c' : ThR ν R) : Bijective fun k : CoproductThickening d c ⟶ c' =>
    ((lC d c ≫ k, rC (L := L) (htf := htf) hν c ht ≫ k) : (c ⟶ c') × (CompletedLiftPoint L htf ⟶ c')) := by
  constructor
  · intro k k' h
    have h1 : ∀ b, k.1.f ((toDividedPowerThickening d c.1).f b) = k'.1.f ((toDividedPowerThickening d c.1).f b) := fun b =>
      congrArg (fun x : c ⟶ c' => x.1.f b) (congrArg Prod.fst h)
    have h2 : ∀ x, k.1.f ((rC (L := L) (htf := htf) hν c ht).1.f x) =
        k'.1.f ((rC (L := L) (htf := htf) hν c ht).1.f x) := fun x =>
      congrArg (fun x' : CompletedLiftPoint L htf ⟶ c' => x'.1.f x) (congrArg Prod.snd h)
    have e : k.1.f = k'.1.f := hom_ext (B := c.1) (C := c'.1) h1 fun j => by
      have h3 := h2 (iA L htf (L.t j))
      rw [rC_spec] at h3
      let kf : (DividedPowerThickening d c.1).B →+* c'.1.B := k.1.f
      let kf' : (DividedPowerThickening d c.1).B →+* c'.1.B := k'.1.f
      have h4 : kf ((toDividedPowerThickening d c.1).f (t j)) + kf (wK c.1 j) = kf' ((toDividedPowerThickening d c.1).f (t j)) + kf' (wK c.1 j) := by
        rw [← map_add, ← map_add]
        exact h3
      have h5 : kf ((toDividedPowerThickening d c.1).f (t j)) = kf' ((toDividedPowerThickening d c.1).f (t j)) := h1 _
      rw [h5] at h4
      exact add_left_cancel h4
    exact hom_ext' fun x => RingHom.congr_fun e x
  · rintro ⟨f, g⟩
    let u : Fin d → c'.1.B := fun j => g.1.f (iA L htf (L.t j)) - f.1.f (t j)
    have hu : ∀ j, u j ∈ c'.1.J := fun j => by
      refine Ideal.Quotient.eq.1 ?_
      have h1 : Ideal.Quotient.mk c'.1.J (f.1.f (t j)) = c'.2.1 (T j) := by
        rw [← hom_y f, ← ht j]
        rfl
      have h2 : Ideal.Quotient.mk c'.1.J (g.1.f (iA L htf (L.t j))) = c'.2.1 (T j) := by
        rw [← hom_y g]
        show _ = g.1.q (qA L htf (L.π (T j)))
        rw [L.π_t, liftQuotientMap_mk]
        rfl
      rw [h1, h2]
    let k : CoproductThickening d c ⟶ c' := mkH (evH f.1 u hu) fun r => by
      obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (c.2.1 r)
      show (evH f.1 u hu).q ((toDividedPowerThickening d c.1).q (c.2.1 r)) = _
      rw [← hom_y f, ← hx]
      exact congrArg (Ideal.Quotient.mk c'.1.J) (thickeningEvalHom_base f.1 u hu x)
    refine ⟨k, Prod.ext (hom_ext' fun b => thickeningEvalHom_base f.1 u hu b) (uniq hν fun j => ?_)⟩
    show (evH f.1 u hu).f ((rC (L := L) (htf := htf) hν c ht).1.f (iA L htf (L.t j))) = _
    rw [rC_spec, map_add, thickeningEvalHom_generator]
    refine (congrArg (· + u j) (thickeningEvalHom_base f.1 u hu (t j))).trans ?_
    exact add_sub_cancel _ _
def rK (c : ThR ν R) {t} (ht : IsCoordinateLift T c t) (j : Fin d) : (DividedPowerThickening d c.1).B :=
  (rC (L := L) (htf := htf) hν c ht).1.f (iA L htf (L.t j))
theorem bas_c (c : ThR ν R) {t} (ht : IsCoordinateLift T c t) (n : ℕ) :
    Bijective fun a : (Fin d → ℕ) →₀ c.1.Q n => a.sum fun v b =>
      (toDividedPowerThickening d c.1).Q n b * (DividedPowerThickening d c.1).pr n (wB (rK (L := L) (htf := htf) hν c (isCoordinateLift_chosenCoordinates c))
        (fun j => (toDividedPowerThickening d c.1).f (t j)) v) := by
  have hs : ∀ j, tc T c j - t j ∈ c.1.J := fun j =>
    Ideal.Quotient.eq.1 ((isCoordinateLift_chosenCoordinates c j).trans (ht j).symm)
  have e1 : ∀ j, rK (L := L) (htf := htf) hν c (isCoordinateLift_chosenCoordinates c) j - (toDividedPowerThickening d c.1).f (t j) =
      wK c.1 j + (toDividedPowerThickening d c.1).f (tc T c j - t j) := fun j => by
    rw [rK, rC_spec, map_sub]
    ring
  have e : ∀ v, wB (rK (L := L) (htf := htf) hν c (isCoordinateLift_chosenCoordinates c)) (fun j => (toDividedPowerThickening d c.1).f (t j)) v =
      wU (fun j => wK c.1 j + (toDividedPowerThickening d c.1).f (tc T c j - t j)) v := fun v =>
    Finset.prod_congr rfl fun j _ => congrArg (dp · (v j)) (e1 j)
  simp only [e]
  exact bas_aut (d := d) (B := c.1) _ hs n
end
end PerfectRingCohomology.CrystallinePoincareLemma.DividedPowerCoproduct
namespace PerfectRingCohomology.CrystallinePoincareLemma
open DividedPowerCoproduct in
theorem copEx0 {p : ℕ} [Fact p.Prime] {R₀ W R : Type} [CommRing R₀] [CommRing W] [CommRing R]
    [Algebra R₀ R] {d : ℕ} {ν : R₀ →+* W ⧸ span {(p : W)}} {T : Fin d → R} (L : Lift ν T)
    (hν : Surjective ν) (htf : ∀ w : W, p * w = 0 → w = 0) : Nonempty (Cop L) :=
  ⟨{ D := CompletedLiftPoint L htf
     i := iA L htf
     hi := is_Dc_iA L htf
     surj := fun n x => by
       obtain ⟨x, rfl⟩ := (CompletedLiftPoint L htf).1.pdThickening_proj_surjective n x
       obtain ⟨y, hy⟩ := padicCompletion_dense (p := p) (R := L.A) n x
       exact ⟨y, (thickening_proj_eq_iff_dvd (CompletedLiftPoint L htf).1 n _ _).2 ((dvd_sub_comm).1 hy)⟩
     ker := fun n => Ideal.ext fun x => by
       rw [RingHom.mem_ker, mem_span_singleton]
       refine (Ideal.Quotient.eq_zero_iff_mem.trans mem_span_singleton).trans ?_
       exact padicCompletion_p_pow_dvd_algebraMap n x
     out := out hν
     k := coproductOfUniversal (CoproductThickening d) (lC d) (fun c => rC hν c (isCoordinateLift_chosenCoordinates c)) fun c c' => univ hν c (isCoordinateLift_chosenCoordinates c) c'
     bas := fun c t ht n => bas_c hν c ht n }⟩
end PerfectRingCohomology.CrystallinePoincareLemma
end
section

open CategoryTheory Ideal PadicHodge Function

namespace PerfectRingCohomology.CrystallinePoincareLemma
noncomputable section
variable {p : ℕ} [Fact p.Prime]
namespace CrystallineGluing
open PadicHodge.O
theorem residue_galois_equivariant₂ (g : Γ p) (b : PadicComplexIntegers₃ p) : σF g (residueDatum b) = residueDatum (σO g b) := by
  have h : residueDatum (σO g b) = pi0 p (σF g (flt b)) := residue_eq_of_norm_sub_untilt_lt_one (by
    rw [untilt_σF, flt_spec]; simp)
  rw [h, fl1.pi0_σ]; rfl
theorem residue_untilt_residue (b : PadicComplexIntegers₃ p) : residueDatum ((residueDatum b).untilt) = residueDatum b := by
  rw [residue_untilt]; exact residueProj_eq_self (Fb_pi0_apply _)
theorem tiltNorm_sub_le_max (x y : Fl p) :
    nF (x - y) ≤ max ‖(p : ℂ_[p])‖ ‖((x.untilt : ℂ_[p]) - y.untilt)‖ := by
  have h := untilt_sub x y
  have e : ((x - y).untilt : ℂ_[p]) = (((x - y).untilt : ℂ_[p]) - (x.untilt - y.untilt)) + (x.untilt - y.untilt) := by
    ring
  change ‖((x - y).untilt : ℂ_[p])‖ ≤ _
  rw [e]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max_right _ h)
theorem norm_coe_padicComplexInteger_le_one (a : PadicComplexIntegers₃ p) : ‖(a : ℂ_[p])‖ ≤ 1 := (mem_padicComplexInt_iff_norm_le_one₃ _).1 a.2
theorem unit_of_norm (a : PadicComplexIntegers₃ p) (h : ¬ ‖(a : ℂ_[p])‖ < 1) : IsUnit a := by
  obtain ⟨x, rfl⟩ := fl1.surj a
  have hn : nF x = 1 := le_antisymm (norm_coe_padicComplexInteger_le_one _) (not_lt.1 h)
  obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.1 ((integerTilt_isUnit_iff_tiltNorm_eq_one x).2 hn)
  exact isUnit_iff_exists_inv.2 ⟨y.untilt, by
    have := congrArg (fun z => (PreTilt.untilt z : PadicComplexIntegers₃ p)) hy
    simpa using this⟩
variable {R₀ : Type} [CommRing R₀] {ι : R₀ →+* PadicComplexIntegers₃ p}
theorem residue_eq_zero_of_not_isUnit (hb : Base ι) {a : R₀} (h : ¬ IsUnit a) : residueDatum (ι a) = 0 :=
  residue_eq_zero_iff_norm_lt_one₂.2 (not_not.1 fun e => h (hb.loc a (unit_of_norm _ e)))
theorem p_nonunit (hb : Base ι) : ¬ IsUnit (p : R₀) := fun h => by
  have := h.map ι
  have e := this.map (residueDatum (p := p))
  rw [map_natCast, map_natCast, CharP.cast_eq_zero] at e
  exact not_isUnit_zero e
variable [IsLocalRing R₀]
def κ₀ (hb : Base ι) : IsLocalRing.ResidueField R₀ →+* Fl p :=
  Ideal.Quotient.lift _ ((residueDatum (p := p)).comp ι) fun a h => residue_eq_zero_of_not_isUnit hb ((IsLocalRing.mem_maximalIdeal a).1 h)
theorem κ₀_res (hb : Base ι) (a : R₀) : κ₀ hb (IsLocalRing.residue R₀ a) = residueDatum (ι a) := rfl
theorem p_res (hb : Base ι) : (p : IsLocalRing.ResidueField R₀) = 0 := by
  rw [← map_natCast (IsLocalRing.residue R₀), IsLocalRing.residue_eq_zero_iff]
  exact (IsLocalRing.mem_maximalIdeal _).2 (p_nonunit hb)
theorem k_fin (hb : Base ι) : Finite (IsLocalRing.ResidueField R₀) := by
  have := hb.fin
  have hp : span {(p : R₀)} ≤ IsLocalRing.maximalIdeal R₀ :=
    span_le.2 (Set.singleton_subset_iff.2 ((IsLocalRing.mem_maximalIdeal _).2 (p_nonunit hb)))
  exact Finite.of_surjective (Ideal.Quotient.factor hp) (Ideal.Quotient.factor_surjective hp)
theorem bound (hb : Base ι) [IsPrincipalIdealRing R₀] : ∃ r : ℝ, r < 1 ∧ ‖(p : ℂ_[p])‖ ≤ r ∧
    ∀ a, ‖((ι a : PadicComplexIntegers₃ p) : ℂ_[p]) - (residueDatum (ι a)).untilt‖ ≤ r := by
  have := k_fin hb
  obtain ⟨u, hu⟩ := (IsPrincipalIdealRing.principal (IsLocalRing.maximalIdeal R₀)).principal
  have hu' : u ∈ IsLocalRing.maximalIdeal R₀ := by rw [hu]; exact mem_span_singleton_self u
  have hun : ‖((ι u : PadicComplexIntegers₃ p) : ℂ_[p])‖ < 1 :=
    residue_eq_zero_iff_norm_lt_one₂.1 (residue_eq_zero_of_not_isUnit hb ((IsLocalRing.mem_maximalIdeal _).1 hu'))
  choose s hs using IsLocalRing.residue_surjective (R := R₀)
  let f : IsLocalRing.ResidueField R₀ → ℝ := fun c => ‖((ι (s c) : PadicComplexIntegers₃ p) : ℂ_[p]) - (κ₀ hb c).untilt‖
  have hf : ∀ c, f c < 1 := fun c => by
    have : residueDatum (ι (s c) - (residueDatum (ι (s c))).untilt) = 0 := by
      rw [map_sub, residue_untilt_residue, sub_self]
    have := residue_eq_zero_iff_norm_lt_one₂.1 this
    rw [← κ₀_res hb, hs] at this
    exact this
  obtain ⟨c₀, hc₀⟩ := Finite.exists_max f
  refine ⟨max ‖(p : ℂ_[p])‖ (max ‖((ι u : PadicComplexIntegers₃ p) : ℂ_[p])‖ (f c₀)),
    max_lt norm_p_lt (max_lt hun (hf c₀)), le_max_left _ _, fun a => ?_⟩
  obtain ⟨b, hb'⟩ : ∃ b, a - s (IsLocalRing.residue R₀ a) = u * b := by
    have : a - s (IsLocalRing.residue R₀ a) ∈ IsLocalRing.maximalIdeal R₀ := by
      rw [← IsLocalRing.residue_eq_zero_iff, map_sub, hs, sub_self]
    rw [hu] at this
    exact mem_span_singleton'.1 this |>.imp fun b h => by rw [← h, mul_comm]
  have e : ((ι a : PadicComplexIntegers₃ p) : ℂ_[p]) - (residueDatum (ι a)).untilt =
      ((ι (a - s (IsLocalRing.residue R₀ a)) : PadicComplexIntegers₃ p) : ℂ_[p]) +
        (((ι (s (IsLocalRing.residue R₀ a)) : PadicComplexIntegers₃ p) : ℂ_[p]) - (κ₀ hb (IsLocalRing.residue R₀ a)).untilt) := by
    rw [κ₀_res, map_sub]; push_cast; ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ((hc₀ _).trans ?_))
  · rw [hb', map_mul]
    refine le_trans ?_ (le_max_of_le_right (le_max_left _ _))
    push_cast
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_coe_padicComplexInteger_le_one _)
  · exact le_max_of_le_right (le_max_right _ _)
end CrystallineGluing
open CrystallineGluing PadicHodge.O in
theorem rsEx_holds : T.ResidueFieldDataExists p := fun {R₀} _ ι hb => by
  obtain ⟨_, hd⟩ := hb.dvr
  obtain ⟨r, hr, hpr, hB⟩ := bound hb
  have hfin := k_fin hb
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < ‖(p : ℂ_[p])‖ by simp [(Fact.out : p.Prime).ne_zero]) hr
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have := (CharP.charP_iff_prime_eq_zero (R := IsLocalRing.ResidueField R₀) (Fact.out : p.Prime)).2 (p_res hb)
  have hr0 : 0 ≤ r := (norm_nonneg _).trans hpr
  have key : ∀ m : ℕ, n ≤ m → r ^ m ≤ ‖(p : ℂ_[p])‖ := fun m h =>
    (pow_le_pow_of_le_one hr0 hr.le h).trans hn.le
  refine ⟨{ k := IsLocalRing.ResidueField R₀, π := IsLocalRing.residue R₀,
            surj := IsLocalRing.residue_surjective, m := n + 2, hm := by omega,
            κ := (iterateFrobenius (Fl p) p (n + 2)).comp (κ₀ hb),
            pf := PerfectRing.ofFiniteOfIsReduced _ _,
            hκ := ?_, fix := ?_ }⟩
  · intro a x h
    rw [RingHom.comp_apply, κ₀_res, iterateFrobenius_def, ← sub_pow_char_pow, (fl1 (p := p)).dvd,
      tiltNorm_pow₃, (show nF (pb p) = ‖(p : ℂ_[p])‖ by rw [nF, (fl1 (p := p)).pb]; rfl)]
    have h1 : nF (x - residueDatum (ι a)) ≤ r := by
      refine (tiltNorm_sub_le_max _ _).trans (max_le hpr ?_)
      obtain ⟨c, hc⟩ := h
      have e : ((x.untilt : PadicComplexIntegers₃ p) : ℂ_[p]) - (residueDatum (ι a)).untilt = (p * c : PadicComplexIntegers₃ p) + (((ι a : PadicComplexIntegers₃ p) : ℂ_[p]) - (residueDatum (ι a)).untilt) := by
        rw [← hc]; push_cast; ring
      rw [e]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ (hB a))
      push_cast
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (norm_coe_padicComplexInteger_le_one _)).trans hpr
    refine (pow_le_pow_left₀ (tiltNorm_nonneg₄ _) h1 _).trans (key _ ?_)
    exact (Nat.lt_pow_self hp1).le.trans' (by omega)
  · intro g hg c
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective c
    rw [RingHom.comp_apply, κ₀_res, iterateFrobenius_def, map_pow, residue_galois_equivariant₂, hg a]
end
end PerfectRingCohomology.CrystallinePoincareLemma
end
section

open Function
open scoped TensorProduct

namespace PerfectRingCohomology.CrystallinePoincareLemma
universe u v
theorem chart_pi {R₀ : Type} [CommRing R₀] {d : ℕ} {I : Type} [Finite I] {S : I → Type}
    [∀ i, CommRing (S i)] [∀ i, Algebra R₀ (S i)] (h : ∀ i, ∃ T : Fin d → S i, Chart R₀ T) :
    ∃ T : Fin d → ∀ i, S i, Chart R₀ T := by
  choose T h using h
  refine ⟨fun j i => T i j, fun j => Pi.isUnit_iff.2 fun i => (h i).1 j, ?_⟩
  letI : ∀ i, Algebra (MvPolynomial (Fin d) R₀) (S i) := fun i =>
    (MvPolynomial.aeval (R := R₀) (T i)).toRingHom.toAlgebra
  haveI : ∀ i, Algebra.Etale (MvPolynomial (Fin d) R₀) (S i) := fun i => (h i).2
  have : (MvPolynomial.aeval (R := R₀) fun j i => T i j).toRingHom =
      algebraMap (MvPolynomial (Fin d) R₀) (∀ i, S i) := by
    refine MvPolynomial.ringHom_ext (fun a => funext fun i => ?_) fun j => funext fun i => ?_
    · change _ = MvPolynomial.aeval (T i) _; simp
    · change _ = MvPolynomial.aeval (T i) _; simp
  rw [this, RingHom.etale_algebraMap]
  infer_instance
theorem limit {W Λ : Type} [CommRing W] [CommRing Λ] [Algebra W Λ] {H : ℕ → Type u} {M : ℕ → Type v}
    [∀ n, AddCommGroup (H n)] [∀ n, Module W (H n)] [∀ n, AddCommGroup (M n)] [∀ n, Module Λ (M n)]
    (r : ∀ {n m}, m ≤ n → H n →ₗ[W] H m) (r' : ∀ {n m}, m ≤ n → M n →ₗ[Λ] M m)
    (β : ∀ n, H n →ₛₗ[algebraMap W Λ] M n) (hr : ∀ n m (h : m ≤ n) x, r' h (β n x) = β m (r h x))
    {J : Type} (e : J → Λ) (he : ∀ n, Bijective fun y : J →₀ H n => y.sum fun j x => e j ⊗ₜ[W] x)
    (c : Λ) (hc : ∀ n, IsoUp c (semilinearExtend (β n))) (x : ∀ n, M n) (hx : ∀ n m (h : m ≤ n), r' h (x n) = x m) :
    ∃ y : J → ∀ n, H n, (∀ j n m (h : m ≤ n), r h (y j n) = y j m) ∧
      ∀ n, ∃ F : Finset J, c ^ 2 • x n = ∑ j ∈ F, e j • β n (y j n) := by
  choose z hz using fun n => (hc n).2 (x n)
  choose y hy using fun n => (he n).2 (c • z n)
  refine ⟨fun j n => y n j, fun j n m h => ?_, fun n => ⟨(y n).support, ?_⟩⟩
  · have k := semilinearExtend_comm (f := β n) (f' := β m) (g := r h) (g' := r' h) fun x => (hr n m h x).symm
    have := (hc m).1 (TensorProduct.AlgebraTensorModule.lTensor Λ Λ (r h) (z n) - z m) (by
      rw [map_sub, k, hz, hz, map_smul, hx, sub_self])
    rw [smul_sub, sub_eq_zero, ← map_smul, ← hy, ← hy] at this
    have e' : (y n).mapRange (r h) (map_zero _) = y m := (he m).1 (Eq.trans (by
      beta_reduce
      rw [Finsupp.sum_mapRange_index fun _ => TensorProduct.tmul_zero _ _, map_finsuppSum]; rfl) this)
    exact DFunLike.congr_fun e' j
  · rw [sq, mul_smul, ← hz, ← map_smul, ← hy]
    beta_reduce
    rw [map_finsuppSum]; rfl
end PerfectRingCohomology.CrystallinePoincareLemma
end
section

open Ideal Function MvPolynomial
set_option linter.unusedSectionVars false

namespace PerfectRingCohomology.CrystallinePoincareLemma
noncomputable section
namespace EtaleLifting
variable {ι : Type} [Fintype ι] [DecidableEq ι]
def jc {S : Type} [CommRing S] (f : ι → MvPolynomial ι S) : MvPolynomial ι S :=
  Matrix.det (Matrix.of fun i j => pderiv i (f j))
theorem map_jc_eq_jc_map {S S₁ : Type} [CommRing S] [CommRing S₁] (φ : S →+* S₁) (f : ι → MvPolynomial ι S) :
    map φ (jc f) = jc fun j => map φ (f j) := by
  rw [jc, RingHom.map_det]
  congr 1
  ext1 i j
  simp [pderiv_map]
theorem et_pres {S R : Type} [CommRing S] [CommRing R] (h : S →+* R) (he : h.Etale) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (f : ι → MvPolynomial ι S) (val : ι → R),
      Surjective (eval₂Hom h val) ∧ RingHom.ker (eval₂Hom h val) = span (Set.range f) ∧
        IsUnit (eval₂Hom h val (jc f)) := by
  letI := h.toAlgebra
  have h1 : Algebra.Etale S R := he
  obtain ⟨ι, σ, _, _, P, hP⟩ := (Algebra.Etale.iff_isStandardSmoothOfRelativeDimension_zero.1 h1).out
  have hc : Nat.card ι ≤ Nat.card σ := by
    have : Nat.card ι - Nat.card σ = 0 := hP
    omega
  let e : σ ≃ ι := Equiv.ofBijective P.map (Function.Injective.bijective_of_nat_card_le P.map_inj hc)
  let Q := P.reindex e (Equiv.refl σ)
  classical
  let _ : Fintype σ := Fintype.ofFinite σ
  have hm : ∀ i, Q.map i = i := fun i => e.symm_apply_apply i
  have hev : ∀ q, eval₂Hom h Q.val q = aeval Q.val q := fun q => rfl
  refine ⟨σ, inferInstance, inferInstance, Q.relation, Q.val, Q.aeval_val_surjective, ?_, ?_⟩
  · rw [Q.span_range_relation_eq_ker, Q.ker_eq_ker_aeval_val]
    rfl
  · have := Q.jacobian_isUnit
    rw [Q.jacobian_eq_jacobiMatrix_det, Q.algebraMap_apply] at this
    rw [hev, jc]
    convert this using 3
    ext1 i j
    rw [Q.jacobiMatrix_apply, hm]
    rfl
variable {S : Type} [CommRing S]
def vv (f : ι → MvPolynomial ι S) : ι ⊕ Unit → MvPolynomial (ι ⊕ Unit) S :=
  Sum.elim (fun i => rename Sum.inl (f i)) fun _ => X (Sum.inr ()) * rename Sum.inl (jc f) - 1
abbrev AA (f : ι → MvPolynomial ι S) : Type := MvPolynomial (ι ⊕ Unit) S ⧸ span (Set.range (vv f))
theorem pd0 {τ : Type} (q : MvPolynomial ι S) (u : τ) :
    pderiv (Sum.inr u) (rename (Sum.inl : ι → ι ⊕ τ) q) = 0 := by
  classical
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add a b ha hb => simp [ha, hb]
  | mul_X a i ih => simp [ih, pderiv_X]
theorem det_pderiv_eq_jacobian_mul_self (f : ι → MvPolynomial ι S) :
    Matrix.det (Matrix.of fun i j => pderiv i (vv f j)) =
      rename Sum.inl (jc f) * rename Sum.inl (jc f) := by
  set M : Matrix (ι ⊕ Unit) (ι ⊕ Unit) (MvPolynomial (ι ⊕ Unit) S) :=
    Matrix.of fun i j => pderiv i (vv f j) with hM
  have h21 : M.toBlocks₂₁ = 0 := by
    ext1 i j
    simp [hM, Matrix.toBlocks₂₁, vv, pd0]
  have h11 : M.toBlocks₁₁ = (rename Sum.inl : MvPolynomial ι S →ₐ[S] _).toRingHom.mapMatrix
      (Matrix.of fun i j => pderiv i (f j)) := by
    ext1 i j
    simp [hM, Matrix.toBlocks₁₁, vv, pderiv_rename Sum.inl_injective]
  have h22 : M.toBlocks₂₂ () () = rename Sum.inl (jc f) := by
    simp [hM, Matrix.toBlocks₂₂, vv, pd0, Derivation.leibniz, pderiv_X]
  have h3 : M.toBlocks₂₂.det = rename Sum.inl (jc f) := (Matrix.det_unique _).trans h22
  rw [← Matrix.fromBlocks_toBlocks M, h21, Matrix.det_fromBlocks_zero₂₁, h11, ← RingHom.map_det, h3]
  rfl
theorem etale_jacobianAlgebra (f : ι → MvPolynomial ι S) : Algebra.Etale S (AA f) := by
  let P := Algebra.PreSubmersivePresentation.naive (R := S) (v := vv f) id injective_id
  have hm : ∀ q, algebraMap P.Ring (AA f) q = Ideal.Quotient.mk _ q := fun q => by
    rw [P.algebraMap_apply]
    have : aeval (R := S) P.val = Ideal.Quotient.mkₐ S (span (Set.range (vv f))) :=
      MvPolynomial.algHom_ext fun i => by rw [aeval_X]; rfl
    exact AlgHom.congr_fun this q
  have hj : P.jacobian = Ideal.Quotient.mk _ (rename Sum.inl (jc f) * rename Sum.inl (jc f)) := by
    rw [P.jacobian_eq_jacobiMatrix_det, hm, ← det_pderiv_eq_jacobian_mul_self]
    congr 2
    ext1 i j
    exact Algebra.PreSubmersivePresentation.jacobiMatrix_naive _ _ _ _ i j
  have hy : Ideal.Quotient.mk (span (Set.range (vv f))) (X (Sum.inr ()) * rename Sum.inl (jc f)) = 1 := by
    rw [← map_one (Ideal.Quotient.mk _)]
    exact Ideal.Quotient.eq.2 (subset_span ⟨Sum.inr (), rfl⟩)
  have hu : IsUnit P.jacobian := by
    rw [hj, map_mul]
    rw [map_mul] at hy
    have : IsUnit (Ideal.Quotient.mk (span (Set.range (vv f))) (rename Sum.inl (jc f))) :=
      IsUnit.of_mul_eq_one _ ((mul_comm _ _).trans hy)
    exact this.mul this
  let Q : Algebra.SubmersivePresentation S (AA f) (ι ⊕ Unit) (ι ⊕ Unit) := ⟨P, hu⟩
  have hd : Q.dimension = 0 := Nat.sub_self _
  exact Algebra.Etale.iff_isStandardSmoothOfRelativeDimension_zero.2
    (Q.isStandardSmoothOfRelativeDimension hd)
variable {Ē : Type} [CommRing Ē]
theorem inv_uniq {E : Type} [CommRing E] {a b c : E} (h : a * c = 1) (h' : b * c = 1) : a = b := by
  linear_combination b * h - a * h'
theorem lift_pres (κ : S →+* Ē) (hκ : Surjective κ) (p : ℕ) (hk : RingHom.ker κ = span {(p : S)})
    (F : ι → MvPolynomial ι Ē)
    (hu : IsUnit (Ideal.Quotient.mk (span (Set.range F)) (jc F))) :
    ∃ (A : Type) (_ : CommRing A) (h : S →+* A) (x : ι → A)
      (e : (A ⧸ span {(p : A)}) ≃+* (MvPolynomial ι Ē ⧸ span (Set.range F))), h.Etale ∧
      (∀ s, e (Ideal.Quotient.mk _ (h s)) = Ideal.Quotient.mk _ (C (κ s))) ∧
      ∀ i, e (Ideal.Quotient.mk _ (x i)) = Ideal.Quotient.mk _ (X i) := by
  choose f hf using fun i => MvPolynomial.map_surjective κ hκ (F i)
  have hF : F = fun i => MvPolynomial.map κ (f i) := funext fun i => (hf i).symm
  have hg : MvPolynomial.map κ (jc f) = jc F := by rw [map_jc_eq_jc_map, hF]
  obtain ⟨u, hu⟩ := hu
  let mC := Ideal.Quotient.mk (span (Set.range F))
  let mA := Ideal.Quotient.mk (span (Set.range (vv f)))
  let mp := Ideal.Quotient.mk (span {(p : AA f)})
  let h : S →+* AA f := algebraMap S (AA f)
  have hh : ∀ s, h s = mA (C s) := fun s => rfl
  let x : ι → AA f := fun i => mA (X (Sum.inl i))
  let y : AA f := mA (X (Sum.inr ()))
  let G : MvPolynomial (ι ⊕ Unit) S := rename Sum.inl (jc f)
  have hy : y * mA G = 1 := by
    rw [← map_mul, ← map_one mA]
    exact Ideal.Quotient.eq.2 (subset_span ⟨Sum.inr (), rfl⟩)
  have hmC : eval₂Hom (mC.comp C) (fun i => mC (X i)) = mC :=
    MvPolynomial.ringHom_ext (fun _ => by simp) fun i => by simp
  let Φ₀ : MvPolynomial (ι ⊕ Unit) S →+* MvPolynomial ι Ē ⧸ span (Set.range F) :=
    eval₂Hom ((mC.comp C).comp κ) (Sum.elim (fun i => mC (X i)) fun _ => ↑u⁻¹)
  have hΦ₀ : ∀ q, Φ₀ (rename Sum.inl q) = mC (MvPolynomial.map κ q) := fun q => by
    rw [← hmC, coe_eval₂Hom, coe_eval₂Hom, eval₂_map, eval₂_rename]
    rfl
  have hΦv : span (Set.range (vv f)) ≤ RingHom.ker Φ₀ := span_le.2 <| by
    rintro _ ⟨i | _, rfl⟩
    · show Φ₀ (rename Sum.inl (f i)) = 0
      rw [hΦ₀, hf]
      exact Ideal.Quotient.eq_zero_iff_mem.2 (subset_span ⟨i, rfl⟩)
    · show Φ₀ (X (Sum.inr ()) * rename Sum.inl (jc f) - 1) = 0
      rw [map_sub, map_mul, hΦ₀, hg, map_one, ← hu]
      have : Φ₀ (X (Sum.inr ())) = ↑u⁻¹ := by simp [Φ₀]
      rw [this, Units.inv_mul, sub_self]
  let Φ₁ : AA f →+* MvPolynomial ι Ē ⧸ span (Set.range F) := Ideal.Quotient.lift _ Φ₀ hΦv
  have hpE : (p : Ē) = 0 := by
    have : (p : S) ∈ RingHom.ker κ := hk ▸ mem_span_singleton_self _
    simpa using this
  have hpC : (p : MvPolynomial ι Ē ⧸ span (Set.range F)) = 0 := by
    rw [← map_natCast (mC.comp C) p, hpE, map_zero]
  let Φ : (AA f ⧸ span {(p : AA f)}) →+* MvPolynomial ι Ē ⧸ span (Set.range F) :=
    Ideal.Quotient.lift _ Φ₁ fun a ha => by
      obtain ⟨b, rfl⟩ := mem_span_singleton.1 ha
      rw [map_mul, map_natCast, hpC, zero_mul]
  have hpp : mp (p : AA f) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (mem_span_singleton_self _)
  let Ψ₀ : Ē →+* AA f ⧸ span {(p : AA f)} := κ.liftOfSurjective hκ ⟨mp.comp h, fun a ha => by
    rw [hk] at ha
    obtain ⟨b, rfl⟩ := mem_span_singleton.1 ha
    show mp (h (p * b)) = 0
    rw [map_mul, map_mul, map_natCast, hpp]
    exact zero_mul (mp (h b))⟩
  have hΨ₀ : ∀ s, Ψ₀ (κ s) = mp (h s) := fun s => κ.liftOfRightInverse_comp_apply _ _ _ s
  let Ψ₁ : MvPolynomial ι Ē →+* AA f ⧸ span {(p : AA f)} := eval₂Hom Ψ₀ fun i => mp (x i)
  have hΨ₁ : ∀ q, Ψ₁ (MvPolynomial.map κ q) = mp (mA (rename Sum.inl q)) := fun q => by
    have : Ψ₁.comp (MvPolynomial.map κ) =
        (mp.comp mA).comp (rename Sum.inl : MvPolynomial ι S →ₐ[S] _).toRingHom :=
      MvPolynomial.ringHom_ext (fun s => by simp [Ψ₁, hΨ₀, hh]) fun i => by simp [Ψ₁, x]
    exact RingHom.congr_fun this q
  let Ψ : (MvPolynomial ι Ē ⧸ span (Set.range F)) →+* AA f ⧸ span {(p : AA f)} :=
    Ideal.Quotient.lift _ Ψ₁ fun a ha => by
      have : span (Set.range F) ≤ RingHom.ker Ψ₁ := span_le.2 <| by
        rintro _ ⟨i, rfl⟩
        show Ψ₁ (F i) = 0
        have hz : mA (rename Sum.inl (f i)) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.2 (subset_span ⟨Sum.inl i, rfl⟩)
        rw [← hf, hΨ₁, hz, map_zero]
      exact this ha
  have hΦm : ∀ z, Φ (mp (mA z)) = Φ₀ z := fun _ => rfl
  have hΨm : ∀ z, Ψ (mC z) = Ψ₁ z := fun _ => rfl
  have hΦC : ∀ s, Φ₀ (C s) = mC (C (κ s)) := fun s => by simp [Φ₀]
  have hΦX : ∀ i, Φ₀ (X (Sum.inl i)) = mC (X i) := fun i => by simp [Φ₀]
  have hΨC : ∀ e, Ψ₁ (C e) = Ψ₀ e := fun e => by simp [Ψ₁]
  have hΨX : ∀ i, Ψ₁ (X i) = mp (x i) := fun i => by simp [Ψ₁]
  have h1 : Φ.comp Ψ = RingHom.id _ := Ideal.Quotient.ringHom_ext (MvPolynomial.ringHom_ext
    (fun e => by
      obtain ⟨s, rfl⟩ := hκ e
      show Φ (Ψ (mC (C (κ s)))) = mC (C (κ s))
      rw [hΨm, hΨC, hΨ₀, hh, hΦm, hΦC])
    fun i => by
      show Φ (Ψ (mC (X i))) = mC (X i)
      rw [hΨm, hΨX]
      exact (hΦm _).trans (hΦX i))
  have hG : Ψ ↑u = mp (mA G) := by rw [hu, ← hg]; exact hΨ₁ _
  have h2 : Ψ.comp Φ = RingHom.id _ := Ideal.Quotient.ringHom_ext (Ideal.Quotient.ringHom_ext
    (MvPolynomial.ringHom_ext (fun s => by
      show Ψ (Φ (mp (mA (C s)))) = mp (mA (C s))
      rw [hΦm, hΦC, hΨm, hΨC, hΨ₀, hh])
    (by
      rintro (i | _)
      · show Ψ (Φ (mp (mA (X (Sum.inl i))))) = mp (mA (X (Sum.inl i)))
        rw [hΦm, hΦX, hΨm, hΨX]
      · show Ψ (Φ (mp (mA (X (Sum.inr ()))))) = mp (mA (X (Sum.inr ())))
        have e1 : Φ (mp (mA (X (Sum.inr ())))) = ↑u⁻¹ := (hΦm _).trans (by simp [Φ₀])
        rw [e1]
        have a : Ψ ↑u⁻¹ * mp (mA G) = 1 := by rw [← hG, ← map_mul, Units.inv_mul, map_one]
        have b : mp y * mp (mA G) = 1 := by rw [← map_mul, hy, map_one]
        exact inv_uniq a b)))
  refine ⟨AA f, inferInstance, h, x, RingEquiv.ofRingHom Φ Ψ h1 h2,
    RingHom.etale_algebraMap.2 (etale_jacobianAlgebra f), fun s => ?_, fun i => ?_⟩
  · exact (hΦm _).trans (hΦC s)
  · exact (hΦm _).trans (hΦX i)
end EtaleLifting
end
end PerfectRingCohomology.CrystallinePoincareLemma
end
