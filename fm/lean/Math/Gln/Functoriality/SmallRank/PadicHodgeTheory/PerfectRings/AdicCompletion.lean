import Mathlib
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PerfectRings.Defs
import Gln.Functoriality.SmallRank.HomologicalAlgebra.FunctorCohomology.SemisimplicialFunctors
section

open Ideal AdicCompletion

namespace PerfectRingCohomology.G
variable {R : Type} [CommRing R] (a : R)

theorem mem_span_pow_smul_top_iff {x : R} {n : ℕ} : x ∈ ((span {a}) ^ n • ⊤ : Submodule R R) ↔ a ^ n ∣ x := by
  rw [Ideal.span_singleton_pow, ← Ideal.mem_span_singleton]
  change x ∈ (span {a ^ n} • (⊤ : Ideal R)) ↔ _
  rw [Ideal.smul_eq_mul, Ideal.mul_top]

theorem mk_eq_zero (f : AdicCauchySequence (span {a}) R) :
    AdicCompletion.mk (span {a}) R f = 0 ↔ ∀ n, a ^ n ∣ f n := by
  constructor
  · intro h n
    have := congrArg (fun x : AdicCompletion (span {a}) R => x.val n) h
    simp only [mk_apply_coe, Submodule.mkQ_apply, val_zero, Pi.zero_apply] at this
    exact (mem_span_pow_smul_top_iff a).1 ((Submodule.Quotient.mk_eq_zero _).1 this)
  · intro h
    ext n
    simp only [mk_apply_coe, Submodule.mkQ_apply, val_zero, Pi.zero_apply]
    exact (Submodule.Quotient.mk_eq_zero _).2 ((mem_span_pow_smul_top_iff a).2 (h n))

variable {a}
theorem cancel (ha : ∀ y : R, a * y = 0 → y = 0) (k : ℕ) {u v : R} (h : a ^ k * u = a ^ k * v) : u = v := by
  induction k generalizing u v with
  | zero => simpa using h
  | succ k ih =>
    refine ih ?_
    have := ha (a ^ k * u - a ^ k * v) (by rw [pow_succ] at h; linear_combination h)
    exact sub_eq_zero.1 this

theorem cau_dvd (f : AdicCauchySequence (span {a}) R) {m n : ℕ} (h : m ≤ n) : a ^ m ∣ f n - f m := by
  have := f.property h
  rw [SModEq.sub_mem] at this
  rw [← neg_sub]; exact (dvd_neg).2 ((mem_span_pow_smul_top_iff a).1 this)

theorem tf (ha : ∀ y : R, a * y = 0 → y = 0) (x : AdicCompletion (span {a}) R) (h : a • x = 0) :
    x = 0 := by
  induction x using AdicCompletion.induction_on with
  | h f =>
  rw [← map_smul, mk_eq_zero] at h
  rw [mk_eq_zero]
  intro n
  obtain ⟨c, hc⟩ := h (n + 1)
  change a * f (n + 1) = _ at hc
  have e : f (n + 1) = a ^ n * c := sub_eq_zero.1 (ha _ (by linear_combination hc))
  have := cau_dvd f (Nat.le_succ n)
  rw [e] at this
  have h2 : a ^ n ∣ a ^ n * c - (a ^ n * c - f n) := dvd_sub (dvd_mul_right _ _) this
  simpa using h2

theorem dvd (ha : ∀ y : R, a * y = 0 → y = 0) (x : AdicCompletion (span {a}) R) (k : ℕ)
    (h : x.val k = 0) : ∃ y, x = a ^ k • y := by
  induction x using AdicCompletion.induction_on with
  | h f =>
  have hk : a ^ k ∣ f k := by
    have := h
    simp only [mk_apply_coe, Submodule.mkQ_apply] at this
    exact (mem_span_pow_smul_top_iff a).1 ((Submodule.Quotient.mk_eq_zero _).1 this)
  have hn : ∀ n, a ^ k ∣ f (n + k) := fun n => by
    have := cau_dvd f (Nat.le_add_left k n)
    have h2 := dvd_add this hk
    simpa using h2
  choose g hg using hn
  have hc : ∀ n, g n ≡ g (n + 1) [SMOD ((span {a}) ^ n • ⊤ : Submodule R R)] := fun n => by
    rw [SModEq.sub_mem, mem_span_pow_smul_top_iff]
    obtain ⟨c, hc⟩ := cau_dvd f (show n + k ≤ n + 1 + k by omega)
    refine ⟨-c, cancel ha k ?_⟩
    linear_combination (-1 : R) * hc + hg (n + 1) - hg n
  refine ⟨AdicCompletion.mk _ _ (AdicCauchySequence.mk _ _ g hc), ?_⟩
  rw [← map_smul, ← sub_eq_zero, ← map_sub, mk_eq_zero]
  intro n
  show a ^ n ∣ f n - a ^ k • g n
  rw [smul_eq_mul, ← hg n, ← neg_sub]
  exact (dvd_neg).2 (cau_dvd f (Nat.le_add_right n k))
end PerfectRingCohomology.G
end
section

open CategoryTheory CategoryTheory.Abelian Ideal PadicHodge AlgebraicGeometry

namespace PerfectRingCohomology
noncomputable section
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime]
theorem pcMap_comp {R S U : Type} [CommRing R] [CommRing S] [CommRing U] (f : R →+* S) (g : S →+* U)
    (x : PadicCompletionRing₂ p R) : padicCompletionMap₂ p g (padicCompletionMap₂ p f x) = padicCompletionMap₂ p (g.comp f) x := by
  refine AdicCompletion.ext_evalₐ fun n => ?_
  simp only [padicCompletionMap₂, evalₐ_compMap, compLev, RingHom.comp_apply]
  erw [evalₐ_compMap]
  simp only [compLev, RingHom.comp_apply]
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (span {(p : R)}) n x)
  erw [← hy]; rfl
theorem pcMap_id {R : Type} [CommRing R] (x : PadicCompletionRing₂ p R) : padicCompletionMap₂ p (RingHom.id R) x = x := by
  refine AdicCompletion.ext_evalₐ fun n => ?_
  simp only [padicCompletionMap₂, evalₐ_compMap, compLev, RingHom.comp_apply]
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (span {(p : R)}) n x)
  erw [← hy]; rfl
theorem Pf.mP_comp {B C D : Pf p} (f : B.T →+* C.T) (g : C.T →+* D.T) :
    (Pf.mP g).comp (Pf.mP f) = Pf.mP (g.comp f) := by
  refine IsLocalization.ringHom_ext (Submonoid.powers (p : WittVector p B.T)) (RingHom.ext fun x => ?_)
  simp only [Pf.mP, RingHom.comp_apply, IsLocalization.map_eq]
  exact congrArg _ (WittVector.ext fun _ => rfl)
theorem Pf.amaxMap_comp {B C D : Pf p} (f : B.T →+* C.T) (g : C.T →+* D.T) (hf hg h) (x : B.M) :
    Pf.mM g hg (Pf.mM f hf x) = Pf.mM (g.comp f) h x :=
  (pcMap_comp _ _ x).trans (congrArg (fun φ => padicCompletionMap₂ p φ x)
    (RingHom.ext fun y => Subtype.ext (RingHom.congr_fun (Pf.mP_comp f g) y)))
theorem Pf.mM_id_apply {B : Pf p} (h) (x : B.M) : Pf.mM (RingHom.id _) h x = x := by
  refine Eq.trans (congrArg (fun φ => padicCompletionMap₂ p φ x) (RingHom.ext fun y => Subtype.ext ?_)) (pcMap_id x)
  refine RingHom.congr_fun (IsLocalization.ringHom_ext (Submonoid.powers (p : WittVector p B.T))
    (j := Pf.mP (RingHom.id _)) (k := RingHom.id _) (RingHom.ext fun x => ?_)) _
  simp only [Pf.mP, RingHom.comp_apply, IsLocalization.map_eq]
  exact congrArg _ (WittVector.ext fun _ => rfl)
def Pf.AmaxAlgHom {B C : Pf p} (f : B ⟶ C) : B.M →ₐ[AmaxRing p] C.M :=
  ⟨Pf.mM f.f f.tI, fun x => by
    have h : ∀ (s : (Pf.O p).T →+* C.T) (_ : s = C.perfectStructureMap.f) hs, Pf.mM s hs x = Pf.mM C.perfectStructureMap.f C.perfectStructureMap.tI x := by
      rintro _ rfl _; rfl
    exact (Pf.amaxMap_comp B.perfectStructureMap.f f.f B.perfectStructureMap.tI f.tI (B.perfectStructureMap ≫ f).tI x).trans (h _ f.hs _)⟩
def Pf.AmaxModPow (B : Pf p) (n : ℕ) : Type := B.M ⧸ span {(p : B.M) ^ n}
instance (B : Pf p) (n : ℕ) : CommRing (B.AmaxModPow n) := inferInstanceAs (CommRing (B.M ⧸ span {(p : B.M) ^ n}))
instance (B : Pf p) (n : ℕ) : Algebra (AmaxRing p) (B.AmaxModPow n) :=
  inferInstanceAs (Algebra _ (B.M ⧸ span {(p : B.M) ^ n}))
def Pf.mq (B : Pf p) (n : ℕ) : B.M →ₐ[AmaxRing p] B.AmaxModPow n := Ideal.Quotient.mkₐ _ _
theorem Pf.amaxQuotientMk_surjective (B : Pf p) (n : ℕ) : Function.Surjective (B.mq n) := Ideal.Quotient.mk_surjective
def Pf.amaxQuotientMap {B C : Pf p} (f : B.T →+* C.T) (h : ∀ x ∈ B.tI, f x ∈ C.tI) (n : ℕ) : B.AmaxModPow n →+* C.AmaxModPow n :=
  Ideal.quotientMap _ (Pf.mM f h) (by simp [span_le])
def Pf.Mqm {B C : Pf p} (f : B ⟶ C) (n : ℕ) : B.AmaxModPow n →ₐ[AmaxRing p] C.AmaxModPow n :=
  ⟨Pf.amaxQuotientMap f.f f.tI n, fun x => congrArg (C.mq n) ((Pf.AmaxAlgHom f).commutes x)⟩
theorem Pf.amaxQuotientMap_mk {B C : Pf p} (f : B ⟶ C) (n : ℕ) (y : B.M) :
    Pf.Mqm f n (B.mq n y) = C.mq n (Pf.AmaxAlgHom f y) := rfl
def Pf.Mqr (B : Pf p) {n m : ℕ} (h : m ≤ n) : B.AmaxModPow n →ₐ[AmaxRing p] B.AmaxModPow m := Ideal.Quotient.factorₐ (AmaxRing p)
    (span_singleton_le_span_singleton.2 (pow_dvd_pow (p : B.M) h))
theorem Pf.amaxQuotientReduce_mk (B : Pf p) {n m : ℕ} (h : m ≤ n) (y : B.M) : B.Mqr h (B.mq n y) = B.mq m y := rfl
variable (p) in
def AmaxModPowFunctor (n : ℕ) : Pf p ⥤ ModuleCat.{0} (AmaxRing p) where
  obj B := ModuleCat.of _ (B.AmaxModPow n)
  map f := ModuleCat.ofHom (Pf.Mqm f n).toLinearMap
  map_id B := ModuleCat.hom_ext (LinearMap.ext fun x => by
    obtain ⟨y, rfl⟩ := B.amaxQuotientMk_surjective n x
    exact (Pf.amaxQuotientMap_mk _ n y).trans (congrArg (B.mq n) (Pf.mM_id_apply (Pf.Hom.tI (𝟙 B)) y)))
  map_comp {B C D} f g := ModuleCat.hom_ext (LinearMap.ext fun x => by
    obtain ⟨y, rfl⟩ := B.amaxQuotientMk_surjective n x
    exact (Pf.amaxQuotientMap_mk _ n y).trans
      (congrArg (D.mq n) (Pf.amaxMap_comp f.f g.f f.tI g.tI (f ≫ g).tI y).symm))
def AmaxModPowFunctor.r {n m : ℕ} (h : m ≤ n) : AmaxModPowFunctor p n ⟶ AmaxModPowFunctor p m where
  app B := ModuleCat.ofHom (B.Mqr h).toLinearMap
  naturality B _ f := ModuleCat.hom_ext (LinearMap.ext fun x => by
    obtain ⟨y, rfl⟩ := B.amaxQuotientMk_surjective n x; rfl)

section
variable {C C' : Type 1} [Category.{0} C] [Category.{0} C']
abbrev ZZ (C : Type 1) [Category.{0} C] : Fab C := FreeAbelianFunctor.obj ((Functor.const C).obj PUnit)
abbrev rs (G : C' ⥤ C) : Fab C ⥤ Fab C' := (Functor.whiskeringLeft _ _ _).obj G
def pull (G : C' ⥤ C) {E : Fab C} {E' : Fab C'} (e : G ⋙ E ⟶ E') (q : ℕ) :
    Ext.{2} (ZZ C) E q →+ Ext.{2} (ZZ C') E' q :=
  ((Ext.mk₀ e).postcomp (ZZ C') (add_zero q)).comp ((rs G).mapExtAddHom (ZZ C) E q)
end

variable {R₀ : Type} [CommRing R₀] (ι : R₀ →+* PadicComplexIntegers₃ p) {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of R₀))
abbrev TestObjectOverScheme : Type 1 := (pt ι f).Elements
def Fix : Subgroup (Γ p) where
  carrier := {g | ∀ a, σO g (ι a) = ι a}
  one_mem' a := Subtype.ext (σC_one _)
  mul_mem' {g h} hg hh a := (Subtype.ext (σC_mul g h _) : _ = σO g (σO h (ι a))).trans (by rw [hh, hg])
  inv_mem' {g} hg a := by
    have : σO g⁻¹ (σO g (ι a)) = ι a := Subtype.ext (by
      change σC g⁻¹ (σC g _) = _; rw [← σC_mul, inv_mul_cancel, σC_one]; rfl)
    rwa [hg] at this
theorem pt_map {c c' : PerfectTestObject p} (a : c ⟶ c') (x : (pt ι f).obj c) :
    ((pt ι f).map a x).1 = Spec.map (CommRingCat.ofHom a.g) ≫ x.1 := rfl
abbrev ZModPowCohomology (i n : ℕ) : Type 2 := FunctorExtGroup (ZZ (TestObjectOverScheme ι f)) (CategoryOfElements.π _ ⋙ Lam p n) i
abbrev AmaxModPowCohomology (i n : ℕ) : Type 2 := FunctorExtGroup (ZZ (TestObjectOverScheme ι f)) (onE (pt ι f) (AmaxModPowFunctor p n)) i
def AmaxModPowCohomology.r (i : ℕ) {n m : ℕ} (h : m ≤ n) : AmaxModPowCohomology ι f i n →ₗ[AmaxRing p] AmaxModPowCohomology ι f i m :=
  FunctorExtGroup.map (Functor.whiskerLeft _ (Functor.whiskerLeft _ (AmaxModPowFunctor.r h)))
def Lam.r {n m : ℕ} (h : m ≤ n) : Lam p n ⟶ Lam p m :=
  letI : Algebra ℤ_[p] (ZMod (p ^ n)) := (PadicInt.toZModPow n).toAlgebra
  letI : Algebra ℤ_[p] (ZMod (p ^ m)) := (PadicInt.toZModPow m).toAlgebra
  { app c := ModuleCat.ofHom (X := LocallyConstant (PrimeSpectrum c.A) (ZMod (p ^ n)))
     (Y := LocallyConstant (PrimeSpectrum c.A) (ZMod (p ^ m)))
     { toFun := fun φ => LocallyConstant.map (ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m))) φ
       map_add' := fun _ _ => LocallyConstant.ext fun _ => map_add (ZMod.castHom (pow_dvd_pow p h) _) _ _
       map_smul' := fun a φ => LocallyConstant.ext fun q => by
        change ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m)) (PadicInt.toZModPow n a * φ q) =
          PadicInt.toZModPow m a * ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m)) (φ q)
        rw [map_mul, ← PadicInt.zmod_cast_comp_toZModPow m n h]; rfl }
    naturality _ _ _ := rfl }
def ZModPowCohomology.r (i : ℕ) {n m : ℕ} (h : m ≤ n) : ZModPowCohomology ι f i n →ₗ[ℤ_[p]] ZModPowCohomology ι f i m :=
  FunctorExtGroup.map (Functor.whiskerLeft _ (Lam.r h))
def ptR (R : Type) [CommRing R] [Algebra R₀ R] : PerfectTestObject p ⥤ Type where
  obj c := {y : R →+* c.A // y.comp (algebraMap R₀ R) = c.o.comp ι}
  map a := TypeCat.ofHom fun y => ⟨a.g.comp y.1, by
    rw [RingHom.comp_assoc, y.2, ← RingHom.comp_assoc, PerfectTestObject.Hom.ho]⟩
abbrev TestObjectOver (R : Type) [CommRing R] [Algebra R₀ R] : Type 1 := (ptR ι R).Elements
def fib {R : Type} [CommRing R] (v : Spec (CommRingCat.of R) ⟶ X) : TestObjectOverScheme ι f ⥤ Type where
  obj c := {y : R →+* c.1.A // Spec.map (CommRingCat.ofHom y) ≫ v = c.2.1}
  map {c c'} a := TypeCat.ofHom fun y => ⟨a.1.g.comp y.1, by
    rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, y.2]
    exact congrArg Subtype.val a.2⟩
structure Base : Prop where
  dom : IsDomain R₀
  dvr : ∃ _ : IsDomain R₀, IsDiscreteValuationRing R₀
  inj : Function.Injective ι
  loc : ∀ a, IsUnit (ι a) → IsUnit a
  fin : Finite (R₀ ⧸ span {(p : R₀)})
  alg : ∀ a, ∃ b : Qp p, (ι a : ℂ_[p]) = b
  op : IsOpen (Fix ι : Set (Γ p))
end
end PerfectRingCohomology
end
section

open CategoryTheory CategoryTheory.Abelian Ideal PadicHodge AlgebraicGeometry

namespace PerfectRingCohomology
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {R₀ : Type} [CommRing R₀] (ι : R₀ →+* PadicComplexIntegers₃ p) {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of R₀))
def twPt (g : Fix ι) (c : PerfectTestObject p) (x : (pt ι f).obj c) : (pt ι f).obj (c.tw g) :=
  ⟨x.1, x.2.trans (congrArg (fun φ : R₀ →+* c.A => Spec.map (CommRingCat.ofHom φ))
    (RingHom.ext fun a => congrArg c.o (by rw [opaqueCopy_eq]; exact (g.2 a).symm)))⟩
theorem twPt_map (g : Fix ι) {c c' : PerfectTestObject p} (a : c ⟶ c') (x : (pt ι f).obj c) :
    (pt ι f).map ((twF g.1).map a) (twPt ι f g c x) = twPt ι f g c' ((pt ι f).map a x) :=
  Subtype.ext rfl
@[reducible] def twE (g : Fix ι) : TestObjectOverScheme ι f ⥤ TestObjectOverScheme ι f where
  obj c := CategoryTheory.Functor.elementsMk _ (c.1.tw g) (twPt ι f g c.1 c.2)
  map {c c'} a := ⟨(twF g.1).map a.1, (twPt_map ι f g a.1 c.2).trans (congrArg (twPt ι f g c'.1) a.2)⟩
  map_id _ := CategoryTheory.Functor.Elements.hom_ext rfl
  map_comp _ _ := CategoryTheory.Functor.Elements.hom_ext rfl
def ZModPowCohomology.act (g : Fix ι) (i n : ℕ) : ZModPowCohomology ι f i n →+ ZModPowCohomology ι f i n := pull (twE ι f g) (𝟙 _) i
theorem mMq_tw {B C : Pf p} (g : Γ p) (φ : B.T →+* C.T) (h) (n : ℕ) :
    Pf.amaxQuotientMap (B := B.tw g) (C := C.tw g) φ h n = Pf.amaxQuotientMap φ h n := rfl
def AmaxModPowCohomology.e (g : Fix ι) (n : ℕ) : twE ι f g ⋙ (ab _).obj (onE (pt ι f) (AmaxModPowFunctor p n)) ⟶
    (ab _).obj (onE (pt ι f) (AmaxModPowFunctor p n)) where
  app c := AddCommGrpCat.ofHom (AddMonoidHom.id (ULift.{1} (c.1.toPf.AmaxModPow n)))
  naturality _ _ a := AddCommGrpCat.ext fun x => congrArg ULift.up (RingHom.congr_fun (mMq_tw g.1 a.1.f.f a.1.f.tI n) x.down)
def AmaxModPowCohomology.act (g : Fix ι) (i n : ℕ) : AmaxModPowCohomology ι f i n →+ AmaxModPowCohomology ι f i n := pull (twE ι f g) (AmaxModPowCohomology.e ι f g n) i
end
end PerfectRingCohomology
end
section

open Ideal PadicHodge

namespace PerfectRingCohomology.Q
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem J0_iff (x : Ainf p) : x ∈ J0 p ↔ x.coeff 0 ∈ (Pf.O p).tI := by
  change _ ↔ x.coeff 0 ∈ span {pb p}
  rw [ainfIdeal_eq_span_p_sup_span_teichmuller_pFlat, Ideal.mem_span_singleton]
  constructor
  · intro h
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 h
    obtain ⟨a, rfl⟩ := mem_span_singleton'.1 ha
    obtain ⟨b, rfl⟩ := mem_span_singleton'.1 hb
    have : (a * p).coeff 0 = 0 :=
      (WittVector.mem_span_p_iff_coeff_zero_eq_zero _).1 (mem_span_singleton.2 (dvd_mul_left _ _))
    rw [WittVector.add_coeff_zero, this, zero_add, WittVector.mul_coeff_zero,
      WittVector.teichmuller_coeff_zero]
    exact dvd_mul_left _ _
  · rintro ⟨c, hc⟩
    have h : x - tm (pb p) * tm c ∈ span {(p : Ainf p)} := by
      rw [WittVector.mem_span_p_iff_coeff_zero_eq_zero]
      change WittVector.constantCoeff (x - tm (pb p) * tm c) = 0
      rw [map_sub, map_mul]
      change x.coeff 0 - (tm (pb p)).coeff 0 * (tm c).coeff 0 = 0
      rw [WittVector.teichmuller_coeff_zero, WittVector.teichmuller_coeff_zero, hc, sub_self]
    rw [show x = (x - tm (pb p) * tm c) + tm c * tm (pb p) by ring]
    exact Submodule.add_mem_sup h (mem_span_singleton.2 (dvd_mul_left _ _))

variable (p) in
def e0 : Ainf p ≃+* AinfWithCoefficients p ℤ_[p] := RingEquiv.ofBijective (iR p ℤ_[p]) (BreuilKisin.BoundedProjections.iR_padicInt_bijective₂ (BreuilKisin.fn p))
theorem e0_apply (a : Ainf p) : e0 p a = iR p ℤ_[p] a := rfl
variable (p) in
def eP : (Pf.O p).WittAwayP ≃+* RP p ℤ_[p] :=
  IsLocalization.ringEquivOfRingEquiv (M := Submonoid.powers (p : WittVector p (Pf.O p).T))
    (T := Submonoid.powers (p : AinfWithCoefficients p ℤ_[p])) _ _ (e0 p) (by
      rw [Submonoid.map_powers]; congr 1; exact map_natCast (e0 p) p)
theorem eP_algebraMap (a : Ainf p) : eP p (algebraMap (WittVector p (Pf.O p).T) _ a) =
    algebraMap (AinfWithCoefficients p ℤ_[p]) (RP p ℤ_[p]) (iR p ℤ_[p] a) :=
  IsLocalization.ringEquivOfRingEquiv_eq _ _
theorem eP_symm_algebraMap (a : Ainf p) : (eP p).symm (algebraMap (AinfWithCoefficients p ℤ_[p]) (RP p ℤ_[p]) (iR p ℤ_[p] a)) =
    algebraMap (WittVector p (Pf.O p).T) _ a := by
  rw [← eP_algebraMap, RingEquiv.symm_apply_apply]
theorem aux_map_mem_amax_subring : ∀ y ∈ (Pf.O p).M0, eP p y ∈ M0 p ℤ_[p] := by
  intro y hy
  induction hy using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨x, hx, e'⟩ := hy
    refine Algebra.subset_adjoin ⟨x, (J0_iff x).2 hx, ?_⟩
    have := congrArg (eP p) e'
    rw [map_mul, map_natCast] at this
    exact this.trans (eP_algebraMap x)
  | algebraMap r =>
    convert Subalgebra.algebraMap_mem (M0 p ℤ_[p]) (iR p ℤ_[p] r) using 1
    exact eP_algebraMap r
  | add x y _ _ a b => rw [map_add]; exact add_mem a b
  | mul x y _ _ a b => rw [map_mul]; exact mul_mem a b
theorem eP_symm_mem_M0 : ∀ y ∈ M0 p ℤ_[p], (eP p).symm y ∈ (Pf.O p).M0 := by
  intro y hy
  induction hy using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨x, hx, e'⟩ := hy
    refine Algebra.subset_adjoin ⟨x, (J0_iff x).1 hx, ?_⟩
    have := congrArg (eP p).symm e'
    rw [map_mul, map_natCast] at this
    exact this.trans (eP_symm_algebraMap x)
  | algebraMap r =>
    obtain ⟨a, rfl⟩ := (BreuilKisin.BoundedProjections.iR_padicInt_bijective₂ (BreuilKisin.fn p)).2 r
    convert Subalgebra.algebraMap_mem (Pf.O p).M0 a using 1
    exact eP_symm_algebraMap a
  | add x y _ _ a b => rw [map_add]; exact add_mem a b
  | mul x y _ _ a b => rw [map_mul]; exact mul_mem a b
theorem completionMap_leftInverse {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (g : S →+* R)
    (h : ∀ y, g (f y) = y) (x : PadicCompletionRing₂ p R) : padicCompletionMap₂ p g (padicCompletionMap₂ p f x) = x := by
  rw [pcMap_comp]
  exact Eq.trans (congrArg (fun φ => padicCompletionMap₂ p φ x) (RingHom.ext h)) (pcMap_id x)
variable (p) in
def eR : (Pf.O p).M0 →+* M0 p ℤ_[p] := (eP p : _ →+* _).restrict _ _ aux_map_mem_amax_subring
variable (p) in
def eR' : M0 p ℤ_[p] →+* (Pf.O p).M0 := ((eP p).symm : _ →+* _).restrict _ _ eP_symm_mem_M0
variable (p) in
def eM : AmaxRing p ≃+* AmaxWithCoefficients p ℤ_[p] where
  toFun := padicCompletionMap₂ p (eR p)
  invFun := padicCompletionMap₂ p (eR' p)
  left_inv x := completionMap_leftInverse (eR p) (eR' p) (fun y => Subtype.ext ((eP p).symm_apply_apply y.1)) x
  right_inv x := completionMap_leftInverse (eR' p) (eR p) (fun y => Subtype.ext ((eP p).apply_symm_apply y.1)) x
  map_mul' := map_mul _
  map_add' := map_add _
theorem eM_alg (a : Ainf p) : eM p (algebraMap (Ainf p) (AmaxRing p) a) =
    algebraMap (AinfWithCoefficients p ℤ_[p]) (AmaxWithCoefficients p ℤ_[p]) (iR p ℤ_[p] a) := by
  change padicCompletionMap₂ p (eR p) (algebraMap (Pf.O p).M0 (PadicCompletionRing₂ p (Pf.O p).M0)
      (algebraMap (WittVector p (Pf.O p).T) (Pf.O p).M0 a)) =
    algebraMap (M0 p ℤ_[p]) (PadicCompletionRing₂ p (M0 p ℤ_[p])) (algebraMap _ _ (iR p ℤ_[p] a))
  rw [padicCompletionMap₂, compMap_of]
  exact congrArg _ (Subtype.ext (eP_algebraMap a))
theorem completionMap_comm_square {R S R' S' : Type} [CommRing R] [CommRing S] [CommRing R'] [CommRing S']
    (f : R →+* S) (g : S →+* S') (f' : R' →+* S') (g' : R →+* R') (h : ∀ y, g (f y) = f' (g' y))
    (x : PadicCompletionRing₂ p R) : padicCompletionMap₂ p g (padicCompletionMap₂ p f x) = padicCompletionMap₂ p f' (padicCompletionMap₂ p g' x) := by
  rw [pcMap_comp, pcMap_comp]; exact congrArg (fun φ => padicCompletionMap₂ p φ x) (RingHom.ext h)
theorem eM_σ (g : Γ p) (x : AmaxRing p) : eM p (σM g x) = (mσ ℤ_[p] g).M (eM p x) := by
  refine completionMap_comm_square _ (eR p) _ (eR p) (fun y => Subtype.ext ?_) x
  obtain ⟨y, -⟩ := y
  change eP p (Pf.mP (B := Pf.O p) (C := Pf.O p) (σF g) y) = (mσ ℤ_[p] g).P (eP p y)
  have := IsLocalization.ringHom_ext (M := Submonoid.powers (p : WittVector p (Pf.O p).T))
    (S := (Pf.O p).WittAwayP)
    (j := (eP p : (Pf.O p).WittAwayP →+* RP p ℤ_[p]).comp (Pf.mP (B := Pf.O p) (C := Pf.O p) (σF g)))
    (k := (mσ ℤ_[p] g).P.comp (eP p : (Pf.O p).WittAwayP →+* RP p ℤ_[p])) (RingHom.ext fun r => ?_)
  · exact RingHom.congr_fun this y
  change eP p (Pf.mP (B := Pf.O p) (C := Pf.O p) (σF g) (algebraMap _ _ r)) =
    (mσ ℤ_[p] g).P (eP p (algebraMap _ _ r))
  unfold Pf.mP; rw [IsLocalization.map_eq]
  refine (eP_algebraMap _).trans ?_
  refine Eq.trans ?_ (congrArg _ (eP_algebraMap r)).symm
  refine Eq.trans ?_ (Mor.P_alg _ _).symm
  exact congrArg _ (Mor.morphism_map_ainf (mσ ℤ_[p] g) (r : Ainf p)).symm
end
end PerfectRingCohomology.Q
end
section

open CategoryTheory Ideal PadicHodge

namespace PerfectRingCohomology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def GoodOnDirectSums {R : Type} [CommRing R] [Algebra (Ainf p) R] (F : Pf p ⥤ ModuleCat.{0} R) : Prop :=
  ∀ J : Type, Good (F ⋙ sf R J)

def Pf.u (B : Pf p) : B.WittAwayP := IsLocalization.mk' B.WittAwayP (WittVector.teichmuller p (B.s (pb p)))
  (⟨p, 1, pow_one _⟩ : Submonoid.powers (p : WittVector p B.T))
theorem Pf.u_mem (B : Pf p) : B.u ∈ B.M0 := Algebra.subset_adjoin ⟨WittVector.teichmuller p (B.s (pb p)), by
  rw [WittVector.teichmuller_coeff_zero, B.htI]; exact mem_span_singleton_self _, by
  rw [Pf.u, mul_comm, ← map_natCast (algebraMap (WittVector p B.T) B.WittAwayP) p]
  exact IsLocalization.mk'_spec (M := Submonoid.powers (p : WittVector p B.T)) B.WittAwayP _ _⟩
def Pf.u0 (B : Pf p) : B.M0 := ⟨B.u, B.u_mem⟩
def Pf.ev (B : Pf p) : Polynomial (WittVector p B.T) →ₐ[WittVector p B.T] B.M0 := Polynomial.aeval B.u0
def Pf.ev1 (B : Pf p) : Polynomial (WittVector p B.T) →+* B.AmaxModPow 1 :=
  (B.mq 1).toRingHom.comp (((algebraMap B.M0 (PadicCompletionRing₂ p B.M0)) : B.M0 →+* B.M).comp B.ev.toRingHom)
def Pf.pm (B : Pf p) (n m : ℕ) : B.AmaxModPow m →ₗ[AmaxRing p] B.AmaxModPow (n + m) :=
  (Submodule.liftQ (span {(p : B.M) ^ m})
    ((Ideal.Quotient.mkₐ B.M (span {(p : B.M) ^ (n + m)})).toLinearMap ∘ₗ LinearMap.mulLeft B.M ((p : B.M) ^ n))
    (by
      intro y hy
      obtain ⟨a, rfl⟩ := mem_span_singleton'.1 hy
      simp only [LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply, LinearMap.mulLeft_apply,
        AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      exact mem_span_singleton.2 ⟨a, by ring⟩)).restrictScalars (AmaxRing p)

namespace FunctorDescentStability
variable (p)
def Iso : Prop := ∀ {R : Type} [CommRing R] [Algebra (Ainf p) R] (F F' : Pf p ⥤ ModuleCat.{0} R),
  (F ≅ F') → Good F → Good F'
def AlmostIsoInvariance : Prop := ∀ {R : Type} [CommRing R] [Algebra (Ainf p) R] (F F' : Pf p ⥤ ModuleCat.{0} R) (a : F ⟶ F'),
  (∀ B : Pf p, B.IsTiltParameterTorsionFree → IsAlmostIso p (a.app B).hom) → (Good F ↔ Good F')
def Ext : Prop := ∀ {R : Type} [CommRing R] [Algebra (Ainf p) R] (F₁ F₂ F₃ : Pf p ⥤ ModuleCat.{0} R)
  (f : F₁ ⟶ F₂) (g : F₂ ⟶ F₃), (∀ B : Pf p, B.IsTiltParameterTorsionFree → Function.Injective (f.app B) ∧
    Function.Exact (f.app B) (g.app B) ∧ Function.Surjective (g.app B)) → Good F₁ → Good F₃ → Good F₂
def Ring : Prop := ∀ {S S' : Type} [CommRing S] [CommRing S'] [Algebra (Ainf p) S] [Algebra (Ainf p) S']
  (F : Pf p ⥤ ModuleCat.{0} S) (F' : Pf p ⥤ ModuleCat.{0} S') (e : ∀ B, F.obj B ≃+ F'.obj B),
  (∀ {B C : Pf p} (u : B ⟶ C) x, e C (F.map u x) = F'.map u (e B x)) →
  (∀ B (a : Ainf p) x, e B (algebraMap (Ainf p) S a • x) = algebraMap (Ainf p) S' a • e B x) →
  (Good F ↔ Good F')
structure Sum : Prop where
  good : ∀ {R : Type} [CommRing R] [Algebra (Ainf p) R] (F : Pf p ⥤ ModuleCat.{0} R), GoodOnDirectSums F → Good F
  sum : ∀ {R : Type} [CommRing R] [Algebra (Ainf p) R] (F : Pf p ⥤ ModuleCat.{0} R) (J : Type),
    GoodOnDirectSums F → GoodOnDirectSums (F ⋙ sf R J)
  ai : ∀ {R : Type} [CommRing R] [Algebra (Ainf p) R] (F F' : Pf p ⥤ ModuleCat.{0} R) (a : F ⟶ F'),
    (∀ B : Pf p, B.IsTiltParameterTorsionFree → IsAlmostIso p (a.app B).hom) → (GoodOnDirectSums F ↔ GoodOnDirectSums F')
  ext : ∀ {R : Type} [CommRing R] [Algebra (Ainf p) R] (F₁ F₂ F₃ : Pf p ⥤ ModuleCat.{0} R)
    (f : F₁ ⟶ F₂) (g : F₂ ⟶ F₃), (∀ B : Pf p, B.IsTiltParameterTorsionFree → Function.Injective (f.app B) ∧
      Function.Exact (f.app B) (g.app B) ∧ Function.Surjective (g.app B)) → GoodOnDirectSums F₁ → GoodOnDirectSums F₃ → GoodOnDirectSums F₂
  ring : ∀ {S S' : Type} [CommRing S] [CommRing S'] [Algebra (Ainf p) S] [Algebra (Ainf p) S']
    (F : Pf p ⥤ ModuleCat.{0} S) (F' : Pf p ⥤ ModuleCat.{0} S') (e : ∀ B, F.obj B ≃+ F'.obj B),
    (∀ {B C : Pf p} (u : B ⟶ C) x, e C (F.map u x) = F'.map u (e B x)) →
    (∀ B (a : Ainf p) x, e B (algebraMap (Ainf p) S a • x) = algebraMap (Ainf p) S' a • e B x) →
    (GoodOnDirectSums F ↔ GoodOnDirectSums F')
structure AmaxPresentation (B : Pf p) : Prop where
  surj : Function.Surjective B.ev
  ker : RingHom.ker B.ev = span {Polynomial.C (p : WittVector p B.T) * Polynomial.X -
    Polynomial.C (WittVector.teichmuller p (B.s (pb p)))}
  tf : ∀ y : B.M, (p : B.M) * y = 0 → y = 0
  surj1 : Function.Surjective B.ev1
  ker1 : RingHom.ker B.ev1 = span {Polynomial.C (p : WittVector p B.T),
    Polynomial.C (WittVector.teichmuller p (B.s (pb p)))}
def Max : Prop := (∀ B : Pf p, B.IsTiltParameterTorsionFree → AmaxPresentation p B) ∧ (∀ (B : Pf p) (n m : ℕ), B.IsTiltParameterTorsionFree →
  Function.Injective (B.pm n m) ∧ Function.Exact (B.pm n m) (B.Mqr (Nat.le_add_right n m)))
def Coef : Prop := (∀ J, Good (TiltModTFunctor p ⋙ sf _ J)) → Good (TiltModTFunctor p) ∧ (∀ n, GoodOnDirectSums (UntiltModPowFunctor p n)) ∧
  (∀ n, Good (UntiltModPowFunctor p n)) ∧ (∀ n, GoodOnDirectSums (AmaxModPowFunctor p n)) ∧ ∀ n, Good (AmaxModPowFunctor p n)
end FunctorDescentStability
end
end PerfectRingCohomology
end
section

open CategoryTheory PadicHodge

namespace PerfectRingCohomology
noncomputable section
variable {p : ℕ} [Fact p.Prime]
namespace G

theorem tiltNorm_pow (x : Fl p) (n : ℕ) : nF (x ^ n) = nF x ^ n := by
  induction n with
  | zero =>
    have h := (fl1 (p := p)).mul 1 1
    rw [one_mul] at h
    have h0 : nF (1 : Fl p) ≠ 0 := fun e => one_ne_zero (((fl1 (p := p)).zero 1).1 e)
    rw [pow_zero, pow_zero]
    exact (mul_eq_left₀ h0).1 h.symm
  | succ n ih => rw [pow_succ, (fl1 (p := p)).mul, ih, pow_succ]

theorem tiltNorm_nonneg₂ (x : Fl p) : 0 ≤ nF x := norm_nonneg _

theorem split {x : Fl p} (hx : nF x < 1) : ∃ y z : Fl p, nF y < 1 ∧ nF z < 1 ∧ x = y * z := by
  set y := (frobeniusEquiv (Fl p) p).symm x
  have e : y ^ p = x := frobenius_apply_frobeniusEquiv_symm (Fl p) p x
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hy : nF y < 1 := by
    by_contra h
    push_neg at h
    have : 1 ≤ nF y ^ p := one_le_pow₀ h
    rw [← tiltNorm_pow, e] at this
    linarith
  refine ⟨y, y ^ (p - 1), hy, ?_, ?_⟩
  · rw [tiltNorm_pow]; exact pow_lt_one₀ (tiltNorm_nonneg₂ y) hy (by omega)
  · rw [← pow_succ', Nat.sub_add_cancel (by omega), e]

theorem split3 {x : Fl p} (hx : nF x < 1) :
    ∃ y z w : Fl p, nF y < 1 ∧ nF z < 1 ∧ nF w < 1 ∧ x = y * z * w := by
  obtain ⟨a, w, ha, hw, rfl⟩ := split hx
  obtain ⟨y, z, hy, hz, rfl⟩ := split ha
  exact ⟨y, z, w, hy, hz, hw, rfl⟩

section
variable {R : Type} [CommRing R]
variable {N₁ N₂ N₃ N₄ : Type*} [AddCommGroup N₁] [Module R N₁] [AddCommGroup N₂] [Module R N₂]
  [AddCommGroup N₃] [Module R N₃] [AddCommGroup N₄] [Module R N₄]

theorem isoUp_comp {c d : R} {f : N₁ →ₗ[R] N₂} {g : N₂ →ₗ[R] N₃} (hf : IsoUp c f) (hg : IsoUp d g) :
    IsoUp (c * d) (g ∘ₗ f) := by
  refine ⟨fun y hy => ?_, fun z => ?_⟩
  · have := hg.1 (f y) hy
    rw [← map_smul] at this
    have := hf.1 _ this
    rwa [smul_smul] at this
  · obtain ⟨y', hy'⟩ := hg.2 z
    obtain ⟨y, hy⟩ := hf.2 y'
    exact ⟨y, by rw [LinearMap.comp_apply, hy, map_smul, hy', smul_smul]⟩

theorem sq3 {c₁ c₂ c₃ : R} {f₁ : N₁ →ₗ[R] N₂} {f₂ : N₁ →ₗ[R] N₃} {f₃ : N₂ →ₗ[R] N₄} {f₄ : N₃ →ₗ[R] N₄}
    (e : ∀ y, f₃ (f₁ y) = f₄ (f₂ y)) (h₁ : IsoUp c₁ f₁) (h₄ : IsoUp c₂ f₄) (h₂ : IsoUp c₃ f₂) :
    IsoUp (c₁ * c₂ * c₃) f₃ := by
  refine ⟨fun y hy => ?_, fun z => ?_⟩
  · obtain ⟨y₀, hy₀⟩ := h₁.2 y
    have a1 : f₄ (f₂ y₀) = 0 := by rw [← e, hy₀, map_smul, hy, smul_zero]
    have a2 : f₂ (c₂ • y₀) = 0 := by rw [map_smul]; exact h₄.1 _ a1
    have a3 := h₂.1 _ a2
    calc (c₁ * c₂ * c₃) • y = (c₂ * c₃) • (c₁ • y) := by rw [smul_smul]; ring_nf
      _ = 0 := by rw [← hy₀, ← map_smul, mul_comm, ← smul_smul, a3, map_zero]
  · obtain ⟨w, hw⟩ := h₄.2 z
    obtain ⟨y, hy⟩ := h₂.2 w
    obtain ⟨y₁, hy₁⟩ := h₁.2 (f₁ y)
    refine ⟨c₁ • f₁ y, ?_⟩
    rw [map_smul, e, hy, map_smul, hw, smul_smul, smul_smul]; ring_nf

theorem sq2 {c₁ c₂ c₃ : R} {f₁ : N₁ →ₗ[R] N₂} {f₂ : N₁ →ₗ[R] N₃} {f₃ : N₂ →ₗ[R] N₄} {f₄ : N₃ →ₗ[R] N₄}
    (e : ∀ y, f₃ (f₁ y) = f₄ (f₂ y)) (h₁ : IsoUp c₁ f₁) (h₄ : IsoUp c₂ f₄) (h₃ : IsoUp c₃ f₃) :
    IsoUp (c₁ * c₂ * c₃) f₂ := by
  refine ⟨fun y hy => ?_, fun w => ?_⟩
  · have a1 : f₃ (f₁ y) = 0 := by rw [e, hy, map_zero]
    have a2 := h₃.1 _ a1
    rw [← map_smul] at a2
    have a3 := h₁.1 _ a2
    calc (c₁ * c₂ * c₃) • y = c₂ • (c₁ • c₃ • y) := by rw [smul_smul, smul_smul]; ring_nf
      _ = 0 := by rw [a3, smul_zero]
  · obtain ⟨y', hy'⟩ := h₃.2 (f₄ w)
    obtain ⟨y₀, hy₀⟩ := h₁.2 y'
    have a1 : f₄ ((c₁ * c₃) • w - f₂ y₀) = 0 := by
      rw [map_sub, ← e, hy₀, f₃.map_smul, hy', map_smul, smul_smul, sub_self]
    have a2 := h₄.1 _ a1
    refine ⟨c₂ • y₀, ?_⟩
    rw [smul_sub, sub_eq_zero, smul_smul] at a2
    rw [map_smul, ← a2]; ring_nf
end
end G
end
end PerfectRingCohomology
end
section

open CategoryTheory Function
namespace PerfectRingCohomology.Q
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def zmodMulPow {m k : ℕ} (h : m ≤ k) : ZMod (p ^ m) →+ ZMod (p ^ k) :=
  ZMod.lift (p ^ m) ⟨zmultiplesHom (ZMod (p ^ k)) ((p : ZMod (p ^ k)) ^ (k - m)), by
    rw [zmultiplesHom_apply, zsmul_eq_mul, Int.cast_natCast, Nat.cast_pow, ← pow_add,
      Nat.add_sub_cancel' h, ← Nat.cast_pow, ZMod.natCast_self]⟩
theorem zmodMulPow_apply {m k : ℕ} (h : m ≤ k) (x : ZMod (p ^ m)) :
    zmodMulPow h x = (p : ZMod (p ^ k)) ^ (k - m) * (x.val : ZMod (p ^ k)) := by
  conv_lhs => rw [← ZMod.natCast_zmod_val x, ← Int.cast_natCast]
  rw [zmodMulPow, ZMod.lift_coe, zmultiplesHom_apply, zsmul_eq_mul, mul_comm]; simp
theorem zmodMulPow_natCast_mul {m k : ℕ} (h : m ≤ k) (N : ℕ) (x : ZMod (p ^ m)) :
    zmodMulPow h ((N : ZMod (p ^ m)) * x) = (N : ZMod (p ^ k)) * zmodMulPow h x := by
  rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]
theorem toZModPow_cast {m k : ℕ} (h : m ≤ k) (u : ℤ_[p]) :
    PadicInt.toZModPow m u = ((PadicInt.toZModPow k u).val : ZMod (p ^ m)) := by
  rw [← PadicInt.zmod_cast_comp_toZModPow m k h, RingHom.comp_apply, ZMod.castHom_apply,
    ZMod.cast_eq_val]
theorem zmodMulPow_toZModPow_mul {m k : ℕ} (h : m ≤ k) (u : ℤ_[p]) (x : ZMod (p ^ m)) :
    zmodMulPow h (PadicInt.toZModPow m u * x) = PadicInt.toZModPow k u * zmodMulPow h x := by
  rw [toZModPow_cast h, zmodMulPow_natCast_mul, ZMod.natCast_zmod_val]
abbrev zmodPowReduction₃ {m k : ℕ} (h : m ≤ k) : ZMod (p ^ k) →+* ZMod (p ^ m) := ZMod.castHom (pow_dvd_pow p h) _
theorem zmodPowReduction_zmodMulPow (n m : ℕ) (x : ZMod (p ^ m)) :
    zmodPowReduction₃ (Nat.le_add_left m n) (zmodMulPow (Nat.le_add_left m n) x) = (p : ZMod (p ^ m)) ^ n * x := by
  rw [zmodMulPow_apply, map_mul, map_pow, map_natCast, map_natCast, ZMod.natCast_zmod_val,
    Nat.add_sub_cancel]
theorem zmodMulPow_injective {m k : ℕ} (h : m ≤ k) : Injective (zmodMulPow (p := p) h) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  rw [zmodMulPow_apply, ← Nat.cast_pow, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at hx
  rw [← ZMod.natCast_zmod_val x, ZMod.natCast_eq_zero_iff]
  have hp : 0 < p ^ (k - m) := pow_pos (Fact.out : p.Prime).pos _
  rw [show p ^ k = p ^ (k - m) * p ^ m by rw [← pow_add, Nat.sub_add_cancel h]] at hx
  exact (Nat.mul_dvd_mul_iff_left hp).1 hx
theorem exists_zmodMulPow_eq_of_reduction_eq_zero (n m : ℕ) (y : ZMod (p ^ (n + m))) (hy : zmodPowReduction₃ (Nat.le_add_right n m) y = 0) :
    ∃ x, zmodMulPow (Nat.le_add_left m n) x = y := by
  rw [← ZMod.natCast_zmod_val y, map_natCast, ZMod.natCast_eq_zero_iff] at hy
  obtain ⟨t, ht⟩ := hy
  have ht' : t < p ^ m := by
    have := ZMod.val_lt y; rw [ht, pow_add] at this
    exact lt_of_mul_lt_mul_left this (Nat.zero_le _)
  refine ⟨(t : ZMod (p ^ m)), ?_⟩
  rw [zmodMulPow_apply, Nat.add_sub_cancel, ZMod.val_natCast, Nat.mod_eq_of_lt ht', ← Nat.cast_pow,
    ← Nat.cast_mul, ← ht, ZMod.natCast_zmod_val]
end
end PerfectRingCohomology.Q
end
section

open CategoryTheory Function
namespace PerfectRingCohomology.Q
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem zmodMulPow_natCast {m k : ℕ} (h : m ≤ k) (N : ℕ) :
    zmodMulPow (p := p) h (N : ZMod (p ^ m)) = (N : ZMod (p ^ k)) * (p : ZMod (p ^ k)) ^ (k - m) := by
  rw [zmodMulPow_apply, ZMod.val_natCast]
  have hk : (p : ZMod (p ^ k)) ^ m * (p : ZMod (p ^ k)) ^ (k - m) = 0 := by
    rw [← pow_add, Nat.add_sub_cancel' h, ← Nat.cast_pow, ZMod.natCast_self]
  conv_rhs => rw [← Nat.mod_add_div N (p ^ m)]
  push_cast
  linear_combination (-((N / p ^ m : ℕ) : ZMod (p ^ k))) * hk
theorem zmodPowReduction_zmodMulPow_comm (n : ℕ) {m m' : ℕ} (h : m ≤ m') (x : ZMod (p ^ m')) :
    zmodPowReduction₃ (Nat.add_le_add_left h n) (zmodMulPow (Nat.le_add_left m' n) x) = zmodMulPow (Nat.le_add_left m n) (zmodPowReduction₃ h x) := by
  rw [zmodMulPow_apply, map_mul, map_pow, map_natCast, map_natCast, ← ZMod.natCast_zmod_val x, map_natCast,
    zmodMulPow_natCast, ZMod.natCast_zmod_val, Nat.add_sub_cancel, Nat.add_sub_cancel, mul_comm]
theorem red_red {k m n : ℕ} (h : m ≤ k) (h' : n ≤ m) (x : ZMod (p ^ k)) :
    zmodPowReduction₃ h' (zmodPowReduction₃ h x) = zmodPowReduction₃ (h'.trans h) x := by
  rw [← ZMod.natCast_zmod_val x]; simp only [map_natCast]
theorem red_id {k : ℕ} (x : ZMod (p ^ k)) : zmodPowReduction₃ (le_refl k) x = x := by
  rw [← ZMod.natCast_zmod_val x]; simp only [map_natCast]
theorem zmodPowReduction_zmodMulPow_eq_zero (n m : ℕ) (x : ZMod (p ^ m)) :
    zmodPowReduction₃ (Nat.le_add_right n m) (zmodMulPow (Nat.le_add_left m n) x) = 0 := by
  rw [zmodMulPow_apply, map_mul, map_pow, map_natCast, Nat.add_sub_cancel, ← Nat.cast_pow, ZMod.natCast_self,
    zero_mul]

def locallyConstantMulPow {m k : ℕ} (h : m ≤ k) : Lam p m ⟶ Lam p k :=
  letI : Algebra ℤ_[p] (ZMod (p ^ m)) := (PadicInt.toZModPow m).toAlgebra
  letI : Algebra ℤ_[p] (ZMod (p ^ k)) := (PadicInt.toZModPow k).toAlgebra
  { app c := ModuleCat.ofHom (X := LocallyConstant (PrimeSpectrum c.A) (ZMod (p ^ m)))
      (Y := LocallyConstant (PrimeSpectrum c.A) (ZMod (p ^ k)))
      { toFun := fun φ => LocallyConstant.map (zmodMulPow h) φ
        map_add' := fun _ _ => LocallyConstant.ext fun _ => map_add (zmodMulPow h) _ _
        map_smul' := fun a φ => LocallyConstant.ext fun q => zmodMulPow_toZModPow_mul h a (φ q) }
    naturality _ _ _ := rfl }
theorem locallyConstantMulPow_apply {m k : ℕ} (h : m ≤ k) (c : PerfectTestObject p) (φ : LocallyConstant (PrimeSpectrum c.A) (ZMod (p ^ m)))
    (q) : DFunLike.coe (F := LocallyConstant (PrimeSpectrum c.A) (ZMod (p ^ k))) ((locallyConstantMulPow h).app c φ) q =
      zmodMulPow h (φ q) := rfl
theorem locallyConstantReduction_apply {m k : ℕ} (h : m ≤ k) (c : PerfectTestObject p) (φ : LocallyConstant (PrimeSpectrum c.A) (ZMod (p ^ k)))
    (q) : DFunLike.coe (F := LocallyConstant (PrimeSpectrum c.A) (ZMod (p ^ m))) ((Lam.r h).app c φ) q =
      zmodPowReduction₃ h (φ q) := rfl
end
end PerfectRingCohomology.Q
end
section

open CategoryTheory Function
namespace PerfectRingCohomology.Q
noncomputable section
variable {p : ℕ} [Fact p.Prime]

abbrev locallyConstantEval {c : PerfectTestObject p} {m : ℕ} (x : LocallyConstant (PrimeSpectrum c.A) (ZMod (p ^ m))) (q : PrimeSpectrum c.A) :
    ZMod (p ^ m) := x q
theorem lam_ext {m : ℕ} {F : PerfectTestObject p ⥤ ModuleCat.{0} ℤ_[p]} {a b : F ⟶ Lam p m}
    (h : ∀ c x q, DFunLike.coe (F := LocallyConstant (PrimeSpectrum c.A) (ZMod (p ^ m))) (a.app c x) q =
      DFunLike.coe (F := LocallyConstant (PrimeSpectrum c.A) (ZMod (p ^ m))) (b.app c x) q) : a = b :=
  NatTrans.ext (funext fun c => ModuleCat.hom_ext (LinearMap.ext fun x => LocallyConstant.ext fun q => h c x q))
theorem locallyConstantMulPow_comp_reduction (n m : ℕ) : locallyConstantMulPow (p := p) (Nat.le_add_left m n) ≫ Lam.r (Nat.le_add_left m n) =
    ((p : ℤ_[p]) ^ n) • 𝟙 (Lam p m) := lam_ext fun c x q => by
  change zmodPowReduction₃ (Nat.le_add_left m n) (zmodMulPow (Nat.le_add_left m n) (locallyConstantEval x q)) =
    PadicInt.toZModPow m ((p : ℤ_[p]) ^ n) * locallyConstantEval x q
  rw [zmodPowReduction_zmodMulPow, map_pow, map_natCast]
theorem locallyConstantMulPow_comp_reduction_eq (n m : ℕ) : locallyConstantMulPow (p := p) (Nat.le_add_left m n) ≫ Lam.r (Nat.le_add_right n m) = 0 :=
  lam_ext fun c x q => zmodPowReduction_zmodMulPow_eq_zero n m _
theorem locallyConstantReduction_comp {k m n : ℕ} (h : m ≤ k) (h' : n ≤ m) : Lam.r (p := p) h ≫ Lam.r h' = Lam.r (h'.trans h) :=
  lam_ext fun c x q => red_red h h' _
theorem locallyConstantReduction_refl (k : ℕ) : Lam.r (p := p) (le_refl k) = 𝟙 _ := lam_ext fun c x q => red_id _
theorem locallyConstantMulPow_reduction_comm (n : ℕ) {m m' : ℕ} (h : m ≤ m') : locallyConstantMulPow (p := p) (Nat.le_add_left m' n) ≫
    Lam.r (Nat.add_le_add_left h n) = Lam.r h ≫ locallyConstantMulPow (Nat.le_add_left m n) :=
  lam_ext fun c x q => zmodPowReduction_zmodMulPow_comm n h _
end
end PerfectRingCohomology.Q
end
section

open CategoryTheory CategoryTheory.Abelian PadicHodge

namespace PerfectRingCohomology
noncomputable section
variable {p : ℕ} [Fact p.Prime]
namespace G
variable {R : Type} [CommRing R]

theorem nat_ap {C : Type*} [Category C] {F F' : C ⥤ ModuleCat.{0} R} (a : F ⟶ F') {c c' : C} (g : c ⟶ c')
    (x : F.obj c) : a.app c' (F.map g x) = F'.map g (a.app c x) :=
  congrArg (fun f => f.hom x) (a.naturality g)

section
variable {C : Type 1} [Category.{0} C]
theorem functorExtGroup_map_zero {P : Fab C} {G : C ⥤ ModuleCat.{0} R} {q : ℕ} (x : FunctorExtGroup P G q) :
    FunctorExtGroup.map (0 : G ⟶ G) x = 0 := by
  have := FunctorExtGroup.mapA_add (0 : G ⟶ G) 0 x
  rw [add_zero] at this
  exact add_eq_left.1 this.symm

theorem functorExtGroup_smul_eq_zero {P : Fab C} {G : C ⥤ ModuleCat.{0} R} (s : R) (hs : ∀ c (y : G.obj c), s • y = 0)
    {q : ℕ} (x : FunctorExtGroup P G q) : s • x = 0 := by
  rw [FunctorExtGroup.smul_def]
  have : s • 𝟙 G = 0 := by
    ext c y
    exact hs c y
  rw [this]; exact functorExtGroup_map_zero x
end

variable [Algebra (Ainf p) R] {hX : PerfectTestObject p ⥤ Type} {h : hX.Elements ⥤ Type} {B : Pf p}

def jφ (r : CorepresentationOver h B) (F : Pf p ⥤ ModuleCat.{0} R) (b : F.obj B) :
    ∀ c : hX.Elements, (h ⋙ CategoryTheory.uliftFunctor.{1}).obj c → (onE hX F).obj c :=
  fun c z => F.map (r.e c z.down) b
theorem jφ_nat (r : CorepresentationOver h B) (F : Pf p ⥤ ModuleCat.{0} R) (b : F.obj B) {c c' : hX.Elements} (g : c ⟶ c')
    (y : (h ⋙ CategoryTheory.uliftFunctor.{1}).obj c) :
    jφ r F b c' ((h ⋙ CategoryTheory.uliftFunctor.{1}).map g y) = (onE hX F).map g (jφ r F b c y) := by
  change F.map (r.e c' (h.map g y.down)) b = F.map g.1.f (F.map (r.e c y.down) b)
  rw [r.nat, Functor.map_comp]; rfl

def j0 (r : CorepresentationOver h B) (F : Pf p ⥤ ModuleCat.{0} R) :
    F.obj B →ₗ[R] FunctorExtGroup (Z1.obj (h ⋙ CategoryTheory.uliftFunctor.{1})) (onE hX F) 0 where
  toFun b := FunctorExtGroup.mk0 (jφ r F b) (jφ_nat r F b)
  map_add' b b' := FunctorExtGroup.ev_ext fun c y => by
    rw [map_add, FunctorExtGroup.ev_mk0 (jφ r F (b + b')) (jφ_nat r F _), FunctorExtGroup.ev_mk0 (jφ r F b) (jφ_nat r F _),
      FunctorExtGroup.ev_mk0 (jφ r F b') (jφ_nat r F _)]
    exact map_add _ _ _
  map_smul' a b := FunctorExtGroup.ev_ext fun c y => by
    rw [map_smul, FunctorExtGroup.ev_mk0 (jφ r F (a • b)) (jφ_nat r F _), FunctorExtGroup.ev_mk0 (jφ r F b) (jφ_nat r F _)]
    exact map_smul _ _ _

theorem ev_j0' (r : CorepresentationOver h B) (F : Pf p ⥤ ModuleCat.{0} R) (b : F.obj B) (c : hX.Elements)
    (z : (h ⋙ CategoryTheory.uliftFunctor.{1}).obj c) : FunctorExtGroup.ev c z (j0 r F b) = jφ r F b c z :=
  FunctorExtGroup.ev_mk0 (jφ r F b) (jφ_nat r F b) c z

theorem ev_j0 (r : CorepresentationOver h B) (F : Pf p ⥤ ModuleCat.{0} R) (b : F.obj B) (c : hX.Elements) (z : h.obj c) :
    FunctorExtGroup.ev (h := h ⋙ CategoryTheory.uliftFunctor.{1}) c (ULift.up z) (j0 r F b) = F.map (r.e c z) b :=
  ev_j0' r F b c (ULift.up z)

theorem im_j0 (r : CorepresentationOver h B) (F : Pf p ⥤ ModuleCat.{0} R) (b : F.obj B) : r.Im F b (j0 r F b) :=
  fun c z => congrArg ULift.up (ev_j0 r F b c z)

theorem im_unique (r : CorepresentationOver h B) (F : Pf p ⥤ ModuleCat.{0} R) (b : F.obj B)
    (y : FunctorExtGroup (FreeAbelianFunctor.obj h) (onE hX F) 0) (hy : r.Im F b y) : y = j0 r F b :=
  FunctorExtGroup.ev_ext (h := h ⋙ CategoryTheory.uliftFunctor.{1}) fun c z =>
    (congrArg ULift.down (hy c z.down)).trans (ev_j0 r F b c z.down).symm

variable (p) in
def GoodForCanonicalMap (F : Pf p ⥤ ModuleCat.{0} R) : Prop :=
  ∀ (hX : PerfectTestObject p ⥤ Type) (h : hX.Elements ⥤ Type) (B : Pf p) (r : CorepresentationOver h B), B.IsTiltParameterTorsionFree →
    (∀ q, IsAlmostZero p R (FunctorExtGroup (FreeAbelianFunctor.obj h) (onE hX F) (q + 1))) ∧ IsAlmostIso p (j0 r F)

theorem good_iff (F : Pf p ⥤ ModuleCat.{0} R) : Good F ↔ GoodForCanonicalMap p F := by
  constructor
  · intro hF hX h B r hB
    obtain ⟨h1, j, hj, hA⟩ := hF hX h B r hB
    have : j = j0 r F := LinearMap.ext fun b => im_unique r F b _ (hj b)
    exact ⟨h1, this ▸ hA⟩
  · intro hF hX h B r hB
    obtain ⟨h1, hA⟩ := hF hX h B r hB
    exact ⟨h1, j0 r F, im_j0 r F, hA⟩

abbrev wE (hX : PerfectTestObject p ⥤ Type) {F F' : Pf p ⥤ ModuleCat.{0} R} (a : F ⟶ F') : onE hX F ⟶ onE hX F' :=
  Functor.whiskerLeft (CategoryOfElements.π hX ⋙ PerfectTestObject.pf p) a

theorem j0_nat (r : CorepresentationOver h B) {F F' : Pf p ⥤ ModuleCat.{0} R} (a : F ⟶ F') (b : F.obj B) :
    FunctorExtGroup.map (wE hX a) (j0 r F b) = j0 r F' (a.app B b) :=
  FunctorExtGroup.ev_ext (h := h ⋙ CategoryTheory.uliftFunctor.{1}) fun c z => by
    rw [FunctorExtGroup.ev_map, ev_j0', ev_j0']
    exact nat_ap a (r.e c z.down) b
end G
end
end PerfectRingCohomology
end
section

open CategoryTheory CategoryTheory.Abelian PadicHodge

namespace PerfectRingCohomology
noncomputable section
variable {p : ℕ} [Fact p.Prime]
namespace G
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {F F' : C ⥤ ModuleCat.{0} R} (a : F ⟶ F')

def kF : C ⥤ ModuleCat.{0} R where
  obj c := ModuleCat.of R (LinearMap.ker (a.app c).hom)
  map {c c'} g := ModuleCat.ofHom ((F.map g).hom.restrict fun x (hx : x ∈ LinearMap.ker (a.app c).hom) => by
    rw [LinearMap.mem_ker] at hx ⊢
    exact (nat_ap a g x).trans (by rw [show a.app c x = 0 from hx, map_zero]))
  map_id c := by
    ext x; change (F.map (𝟙 c)) x.1 = x.1; rw [F.map_id]; rfl
  map_comp f g := by
    ext x; change (F.map (f ≫ g)) x.1 = (F.map g) ((F.map f) x.1); rw [F.map_comp]; rfl
def iF : C ⥤ ModuleCat.{0} R where
  obj c := ModuleCat.of R (LinearMap.range (a.app c).hom)
  map {c c'} g := ModuleCat.ofHom ((F'.map g).hom.restrict fun x (hx : x ∈ LinearMap.range (a.app c).hom) => by
    obtain ⟨y, rfl⟩ := hx
    exact ⟨F.map g y, nat_ap a g y⟩)
  map_id c := by
    ext x; change (F'.map (𝟙 c)) x.1 = x.1; rw [F'.map_id]; rfl
  map_comp f g := by
    ext x; change (F'.map (f ≫ g)) x.1 = (F'.map g) ((F'.map f) x.1); rw [F'.map_comp]; rfl
def qF : C ⥤ ModuleCat.{0} R where
  obj c := ModuleCat.of R (F'.obj c ⧸ LinearMap.range (a.app c).hom)
  map {c c'} g := ModuleCat.ofHom (Submodule.mapQ _ _ (F'.map g).hom (by
    rintro _ ⟨y, rfl⟩
    exact ⟨F.map g y, nat_ap a g y⟩))
  map_id c := by
    ext x
    change Submodule.Quotient.mk ((F'.map (𝟙 c)) x) = Submodule.Quotient.mk x
    rw [F'.map_id]; rfl
  map_comp f g := by
    ext x
    change Submodule.Quotient.mk ((F'.map (f ≫ g)) x) = Submodule.Quotient.mk ((F'.map g) ((F'.map f) x))
    rw [F'.map_comp]; rfl
def kι : kF a ⟶ F where
  app c := ModuleCat.ofHom (LinearMap.ker (a.app c).hom).subtype
def aπ : F ⟶ iF a where
  app c := ModuleCat.ofHom (a.app c).hom.rangeRestrict
  naturality c c' g := by ext x; exact Subtype.ext (nat_ap a g x)
def iι : iF a ⟶ F' where
  app c := ModuleCat.ofHom (LinearMap.range (a.app c).hom).subtype
def qπ : F' ⟶ qF a where
  app c := ModuleCat.ofHom (LinearMap.range (a.app c).hom).mkQ

theorem fac : aπ a ≫ iι a = a := by ext c x; rfl

theorem shortExact_kernel_image₃ : FunctorShortExact (kι a) (aπ a) where
  inj c := Subtype.val_injective
  ex c y := by
    constructor
    · intro hy
      exact ⟨⟨y, by
        have := congrArg Subtype.val hy
        exact this⟩, rfl⟩
    · rintro ⟨k, rfl⟩
      exact Subtype.ext k.2
  surj c := LinearMap.surjective_rangeRestrict _

theorem shortExact_image_cokernel₂ : FunctorShortExact (iι a) (qπ a) where
  inj c := Subtype.val_injective
  ex c y := by
    constructor
    · intro hy
      have : y ∈ LinearMap.range (a.app c).hom := (Submodule.Quotient.mk_eq_zero _).1 hy
      exact ⟨⟨y, this⟩, rfl⟩
    · rintro ⟨k, rfl⟩
      exact (Submodule.Quotient.mk_eq_zero _).2 k.2
  surj c := Submodule.mkQ_surjective _

theorem isoUp_functorExtGroup_map {P : Fab C} (s t : R) (hk : ∀ c (y : F.obj c), a.app c y = 0 → s • y = 0)
    (hc : ∀ c (z : F'.obj c), ∃ y, a.app c y = t • z) (q : ℕ) :
    IsoUp (s * t) (FunctorExtGroup.map (P := P) (q := q) a) := by
  have kK : ∀ {n} (x : FunctorExtGroup P (kF a) n), s • x = 0 := fun x => functorExtGroup_smul_eq_zero s (fun c (y : (kF a).obj c) => Subtype.ext (hk c y.1 y.2)) x
  have kQ : ∀ {n} (x : FunctorExtGroup P (qF a) n), t • x = 0 := fun x => functorExtGroup_smul_eq_zero t (fun c (z : (qF a).obj c) => by
    induction z using Submodule.Quotient.induction_on with
    | H y =>
      obtain ⟨w, hw⟩ := hc c y
      exact (Submodule.Quotient.mk_eq_zero _).2 ⟨w, hw⟩) x
  have i1 : IsoUp s (FunctorExtGroup.map (P := P) (q := q) (aπ a)) := by
    refine ⟨fun x hx => ?_, fun z => ?_⟩
    · obtain ⟨y, rfl⟩ := ((FunctorExtGroup.ex₂ (shortExact_kernel_image₃ a) P q) x).1 hx
      rw [← map_smul, kK, map_zero]
    · have : FunctorExtGroup.δ (shortExact_kernel_image₃ a) P q (s • z) = 0 := by rw [map_smul, kK]
      exact ((FunctorExtGroup.ex₃ (shortExact_kernel_image₃ a) P q) _).1 this
  have i2 : IsoUp t (FunctorExtGroup.map (P := P) (q := q) (iι a)) := by
    refine ⟨fun x hx => ?_, fun z => ?_⟩
    · cases q with
      | zero => rw [FunctorExtGroup.inj₀ (shortExact_image_cokernel₂ a) P (hx.trans (map_zero _).symm), smul_zero]
      | succ n =>
        obtain ⟨y, rfl⟩ := ((FunctorExtGroup.ex₁ (shortExact_image_cokernel₂ a) P n) x).1 hx
        rw [← map_smul, kQ, map_zero]
    · have : FunctorExtGroup.map (P := P) (q := q) (qπ a) (t • z) = 0 := by rw [map_smul, kQ]
      exact ((FunctorExtGroup.ex₂ (shortExact_image_cokernel₂ a) P q) _).1 this
  have e : FunctorExtGroup.map (P := P) (q := q) a = FunctorExtGroup.map (iι a) ∘ₗ FunctorExtGroup.map (aπ a) := by
    ext x
    conv_lhs => rw [← fac a]
    exact FunctorExtGroup.mapA_comp _ _ x
  rw [e]
  exact isoUp_comp i1 i2
end G
end
end PerfectRingCohomology
end
section

open CategoryTheory CategoryTheory.Abelian PadicHodge

namespace PerfectRingCohomology
noncomputable section
variable {p : ℕ} [Fact p.Prime]
namespace G
variable {R : Type} [CommRing R] [Algebra (Ainf p) R]

variable (R) in
abbrev cx (x : Fl p) : R := algebraMap (Ainf p) R (tm x)
theorem tiltScalar_mul (x y : Fl p) : cx R (x * y) = cx R x * cx R y := by
  simp only [cx, map_mul]

theorem split4 {x : Fl p} (hx : nF x < 1) : ∃ a b c d : Fl p, nF a < 1 ∧ nF b < 1 ∧ nF c < 1 ∧ nF d < 1 ∧
    x = a * b * c * d := by
  obtain ⟨a, b, w, ha, hb, hw, rfl⟩ := split3 hx
  obtain ⟨c, d, hc, hd, rfl⟩ := split hw
  exact ⟨a, b, c, d, ha, hb, hc, hd, by ring⟩

theorem perfectTestObject_torsionFree (c : PerfectTestObject p) : c.toPf.IsTiltParameterTorsionFree := c.tp.td.1

variable {F F' : Pf p ⥤ ModuleCat.{0} R} (a : F ⟶ F')

theorem isoUp_Hq_map (hA : ∀ B : Pf p, B.IsTiltParameterTorsionFree → IsAlmostIso p (a.app B).hom) (hX : PerfectTestObject p ⥤ Type) {P : Fab hX.Elements}
    {y z : Fl p} (hy : nF y < 1) (hz : nF z < 1) (q : ℕ) :
    IsoUp (cx R y * cx R z) (FunctorExtGroup.map (P := P) (q := q) (wE hX a)) :=
  isoUp_functorExtGroup_map (wE hX a) _ _ (fun c v hv => (hA _ (perfectTestObject_torsionFree c.1) y hy).1 v hv) (fun c v => (hA _ (perfectTestObject_torsionFree c.1) z hz).2 v) q

theorem good_target_of_almostIso (hA : ∀ B : Pf p, B.IsTiltParameterTorsionFree → IsAlmostIso p (a.app B).hom) : Good F → Good F' := by
  rw [good_iff, good_iff]
  intro hF hX h B r hB
  obtain ⟨h1, h2⟩ := hF hX h B r hB
  refine ⟨fun q x hx v => ?_, fun x hx => ?_⟩
  · obtain ⟨y, z, w, hy, hz, hw, rfl⟩ := split3 hx
    obtain ⟨u, hu⟩ := (isoUp_Hq_map a hA hX (P := FreeAbelianFunctor.obj h) hy hz (q + 1)).2 v
    change cx R (y * z * w) • v = 0
    rw [tiltScalar_mul, tiltScalar_mul, mul_comm, mul_smul, ← hu, ← map_smul, h1 q w hw u, map_zero]
  · obtain ⟨y, z, w, v, hy, hz, hw, hv, rfl⟩ := split4 hx
    have := sq3 (fun b => (j0_nat r a b).symm) (hA B hB y hy) (isoUp_Hq_map a hA hX hz hw 0) (h2 v hv)
    change IsoUp (cx R (y * z * w * v)) _
    rw [tiltScalar_mul, tiltScalar_mul, tiltScalar_mul]
    convert this using 1; ring

theorem good_source_of_almostIso (hA : ∀ B : Pf p, B.IsTiltParameterTorsionFree → IsAlmostIso p (a.app B).hom) : Good F' → Good F := by
  rw [good_iff, good_iff]
  intro hF hX h B r hB
  obtain ⟨h1, h2⟩ := hF hX h B r hB
  refine ⟨fun q x hx v => ?_, fun x hx => ?_⟩
  · obtain ⟨y, z, w, hy, hz, hw, rfl⟩ := split3 hx
    have e : FunctorExtGroup.map (P := FreeAbelianFunctor.obj h) (wE hX a) (cx R w • v) = 0 := by rw [map_smul]; exact h1 q w hw _
    have := (isoUp_Hq_map a hA hX (P := FreeAbelianFunctor.obj h) hy hz (q + 1)).1 _ e
    change cx R (y * z * w) • v = 0
    rw [tiltScalar_mul, tiltScalar_mul, mul_smul]; exact this
  · obtain ⟨y, z, w, v, hy, hz, hw, hv, rfl⟩ := split4 hx
    have := sq2 (fun b => (j0_nat r a b).symm) (hA B hB y hy) (isoUp_Hq_map a hA hX hz hw 0) (h2 v hv)
    change IsoUp (cx R (y * z * w * v)) _
    rw [tiltScalar_mul, tiltScalar_mul, tiltScalar_mul]
    convert this using 1; ring

theorem almostIso_of_bijective {N N' : Type*} [AddCommGroup N] [Module R N] [AddCommGroup N'] [Module R N']
    (f : N →ₗ[R] N') (hf : Function.Bijective f) : IsAlmostIso p f := fun x _ =>
  ⟨fun y hy => by rw [hf.1 (hy.trans (map_zero f).symm), smul_zero], fun z => hf.2 _⟩
end G

theorem good_almostIso_stable : FunctorDescentStability.AlmostIsoInvariance p := fun F F' a hA => ⟨G.good_target_of_almostIso a hA, G.good_source_of_almostIso a hA⟩

theorem good_iso : FunctorDescentStability.Iso p := fun F F' e hF => (good_almostIso_stable F F' e.hom fun B _ =>
  G.almostIso_of_bijective _ ((ConcreteCategory.bijective_of_isIso (e.app B).hom))).1 hF
end
end PerfectRingCohomology
end
section

open CategoryTheory CategoryTheory.Abelian PadicHodge

namespace PerfectRingCohomology
noncomputable section
variable {p : ℕ} [Fact p.Prime]
namespace G
variable {R : Type} [CommRing R] [Algebra (Ainf p) R]
variable {F₁ F₂ F₃ : Pf p ⥤ ModuleCat.{0} R} (f : F₁ ⟶ F₂) (g : F₂ ⟶ F₃)

theorem shortExact_on_elements (h0 : ∀ B : Pf p, B.IsTiltParameterTorsionFree → Function.Injective (f.app B) ∧
    Function.Exact (f.app B) (g.app B) ∧ Function.Surjective (g.app B)) (hX : PerfectTestObject p ⥤ Type) :
    FunctorShortExact (wE hX f) (wE hX g) :=
  ⟨fun c => (h0 _ (perfectTestObject_torsionFree c.1)).1, fun c => (h0 _ (perfectTestObject_torsionFree c.1)).2.1, fun c => (h0 _ (perfectTestObject_torsionFree c.1)).2.2⟩

theorem ext_good (h0 : ∀ B : Pf p, B.IsTiltParameterTorsionFree → Function.Injective (f.app B) ∧
    Function.Exact (f.app B) (g.app B) ∧ Function.Surjective (g.app B)) :
    Good F₁ → Good F₃ → Good F₂ := by
  rw [good_iff, good_iff, good_iff]
  intro hF₁ hF₃ hX h B r hB
  obtain ⟨a1, b1⟩ := hF₁ hX h B r hB
  obtain ⟨a3, b3⟩ := hF₃ hX h B r hB
  have sW := shortExact_on_elements f g h0 hX
  obtain ⟨i0, e0, s0⟩ := h0 B hB
  refine ⟨fun q x hx v => ?_, fun x hx => ?_⟩
  · obtain ⟨y, z, hy, hz, rfl⟩ := split hx
    have e : FunctorExtGroup.map (P := FreeAbelianFunctor.obj h) (wE hX g) (cx R z • v) = 0 := by rw [map_smul]; exact a3 q z hz _
    obtain ⟨u, hu⟩ := ((FunctorExtGroup.ex₂ sW (FreeAbelianFunctor.obj h) (q + 1)) _).1 e
    change cx R (y * z) • v = 0
    rw [tiltScalar_mul, mul_smul, ← hu, ← map_smul, a1 q y hy u, map_zero]
  · obtain ⟨ya, yb, yc, yd, ha, hb, hc, hd, rfl⟩ := split4 hx
    change IsoUp (cx R (ya * yb * yc * yd)) _
    rw [tiltScalar_mul, tiltScalar_mul, tiltScalar_mul]
    set ca := cx R ya
    set cb := cx R yb
    set cc := cx R yc
    set cd := cx R yd
    refine ⟨fun β hβ => ?_, fun z => ?_⟩
    · have k1 : g.app B (ca • β) = 0 := by
        rw [map_smul]
        refine (b3 ya ha).1 _ ?_
        rw [← j0_nat, hβ, map_zero]
      obtain ⟨β1, hβ1⟩ := (e0 (ca • β)).1 k1
      have k2 : j0 r F₁ β1 = 0 := by
        refine FunctorExtGroup.inj₀ sW _ ?_
        rw [j0_nat, hβ1, map_smul, hβ, smul_zero, map_zero]
      have k3 := (b1 yb hb).1 _ k2
      calc (ca * cb * cc * cd) • β = (cc * cd) • (cb • (ca • β)) := by rw [smul_smul, smul_smul]; ring_nf
        _ = 0 := by rw [← hβ1, ← map_smul, k3, map_zero, smul_zero]
    · obtain ⟨b₃, hb₃⟩ := (b3 yc hc).2 (FunctorExtGroup.map (wE hX g) z)
      obtain ⟨b₂, rfl⟩ := s0 b₃
      have k1 : FunctorExtGroup.map (wE hX g) (cc • z - j0 r F₂ b₂) = 0 := by
        rw [map_sub, j0_nat, hb₃, map_smul, sub_self]
      obtain ⟨w, hw⟩ := ((FunctorExtGroup.ex₂ sW _ 0) _).1 k1
      obtain ⟨b₁, hb₁⟩ := (b1 yd hd).2 w
      refine ⟨(ca * cb) • (cd • b₂ + f.app B b₁), ?_⟩
      rw [map_smul, map_add, map_smul, ← j0_nat, hb₁, map_smul, hw, smul_sub, add_sub_cancel, smul_smul,
        smul_smul]
      congr 1; ring
end G

theorem good_ext : FunctorDescentStability.Ext p := fun F₁ F₂ F₃ f g h0 => G.ext_good f g h0
end
end PerfectRingCohomology
end
section

open CategoryTheory CategoryTheory.Abelian PadicHodge

namespace PerfectRingCohomology
noncomputable section
variable {p : ℕ} [Fact p.Prime]
namespace G
variable {S S' : Type} [CommRing S] [CommRing S'] [Algebra (Ainf p) S] [Algebra (Ainf p) S']
variable {F : Pf p ⥤ ModuleCat.{0} S} {F' : Pf p ⥤ ModuleCat.{0} S'} (e : ∀ B, F.obj B ≃+ F'.obj B)
  (he : ∀ {B C : Pf p} (u : B ⟶ C) x, e C (F.map u x) = F'.map u (e B x))
  (hc : ∀ B (a : Ainf p) x, e B (algebraMap (Ainf p) S a • x) = algebraMap (Ainf p) S' a • e B x)
include he

def eN (hX : PerfectTestObject p ⥤ Type) : (ab S).obj (onE hX F) ⟶ (ab S').obj (onE hX F') where
  app c := AddCommGrpCat.ofHom (AddMonoidHom.mk' (fun x => ULift.up (e c.1.toPf x.down))
    (fun x y => ULift.ext _ _ (map_add (e c.1.toPf) x.down y.down)))
  naturality c c' u := by
    ext x
    exact congrArg ULift.up (he u.1.f x.down)

variable {C : Type 1} [Category.{0} C]
def Φ (hX : PerfectTestObject p ⥤ Type) (P : Fab hX.Elements) (q : ℕ) : FunctorExtGroup P (onE hX F) q →+ FunctorExtGroup P (onE hX F') q where
  toFun x := x.comp (Ext.mk₀ (eN e he hX)) (add_zero q)
  map_zero' := Ext.zero_comp _ _ _ _ _
  map_add' x y := Ext.add_comp x y _ _

theorem he_symm {B C : Pf p} (u : B ⟶ C) (x : F'.obj B) : (e C).symm (F'.map u x) =
    F.map u ((e B).symm x) := by
  apply (e C).injective
  rw [AddEquiv.apply_symm_apply, he, AddEquiv.apply_symm_apply]

theorem natTrans_comp_symm_eq_id (hX : PerfectTestObject p ⥤ Type) : eN e he hX ≫ eN (fun B => (e B).symm) (he_symm e he) hX = 𝟙 _ := by
  ext c y
  exact congrArg ULift.up ((e _).symm_apply_apply _)

theorem eN_symm_comp_eN (hX : PerfectTestObject p ⥤ Type) : eN (fun B => (e B).symm) (he_symm e he) hX ≫ eN e he hX = 𝟙 _ := by
  ext c y
  exact congrArg ULift.up ((e _).apply_symm_apply _)

theorem Φ_bij (hX : PerfectTestObject p ⥤ Type) (P : Fab hX.Elements) (q : ℕ) : Function.Bijective (Φ e he hX P q) := by
  refine Function.bijective_iff_has_inverse.2 ⟨Φ (fun B => (e B).symm) (he_symm e he) hX P q, fun x => ?_, fun x => ?_⟩
  · change (x.comp (Ext.mk₀ _) (add_zero q)).comp (Ext.mk₀ _) (add_zero q) = x
    refine (post_post x _ _).trans ?_
    rw [natTrans_comp_symm_eq_id]; exact Ext.comp_mk₀_id x
  · change (x.comp (Ext.mk₀ _) (add_zero q)).comp (Ext.mk₀ _) (add_zero q) = x
    refine (post_post x _ _).trans ?_
    rw [eN_symm_comp_eN]; exact Ext.comp_mk₀_id x

include hc in
theorem Φ_smul (hX : PerfectTestObject p ⥤ Type) (P : Fab hX.Elements) (q : ℕ) (a : Ainf p) (x : FunctorExtGroup P (onE hX F) q) :
    Φ e he hX P q (algebraMap (Ainf p) S a • x) = algebraMap (Ainf p) S' a • Φ e he hX P q x := by
  change (x.comp (Ext.mk₀ ((ab S).map (_ • 𝟙 _))) (add_zero q)).comp (Ext.mk₀ _) (add_zero q) =
    (x.comp (Ext.mk₀ _) (add_zero q)).comp (Ext.mk₀ ((ab S').map (_ • 𝟙 _))) (add_zero q)
  refine (post_post x _ _).trans (Eq.trans ?_ (post_post x _ _).symm)
  congr 2
  ext c y
  exact congrArg ULift.up (hc _ a y.down)

omit he in
theorem hom_comp {C : Type 1} [Category.{0} C] {P : Fab C} {G : C ⥤ ModuleCat.{0} S}
    {G' : C ⥤ ModuleCat.{0} S'} (u : (ab S).obj G ⟶ (ab S').obj G') (x : FunctorExtGroup P G 0) :
    FunctorExtGroup.hom (F := G') (x.comp (Ext.mk₀ u) (add_zero 0)) = FunctorExtGroup.hom x ≫ u := by
  have : ∀ x' : Abelian.Ext P ((ab S).obj G) 0,
      Abelian.Ext.addEquiv₀ (x'.comp (Abelian.Ext.mk₀ u) (add_zero 0)) = Abelian.Ext.addEquiv₀ x' ≫ u := by
    intro x'
    obtain ⟨v, rfl⟩ := Abelian.Ext.addEquiv₀.symm.surjective x'
    rw [AddEquiv.apply_symm_apply, ← AddEquiv.eq_symm_apply]
    exact Abelian.Ext.mk₀_comp_mk₀ _ _
  exact this x

theorem Φ_j0 {hX : PerfectTestObject p ⥤ Type} {h : hX.Elements ⥤ Type} {B : Pf p} (r : CorepresentationOver h B) (b : F.obj B) :
    Φ e he hX _ 0 (j0 r F b) = j0 r F' (e B b) :=
  FunctorExtGroup.ev_ext (h := h ⋙ CategoryTheory.uliftFunctor.{1}) fun c z => by
    change ((FunctorExtGroup.hom ((j0 r F b).comp (Ext.mk₀ _) (add_zero 0))).app c (FreeAbelianGroup.of z)).down = _
    rw [hom_comp, ev_j0']
    change e _ (FunctorExtGroup.ev c z (j0 r F b)) = _
    rw [ev_j0']
    exact he _ b

include hc in
theorem ring_mp : Good F → Good F' := by
  rw [good_iff, good_iff]
  intro hF hX h B r hB
  obtain ⟨h1, h2⟩ := hF hX h B r hB
  refine ⟨fun q x hx v => ?_, fun x hx => ⟨fun y hy => ?_, fun z => ?_⟩⟩
  · obtain ⟨u, rfl⟩ := (Φ_bij e he hX _ _).2 v
    rw [← Φ_smul e he hc, h1 q x hx u, map_zero]
  · obtain ⟨y0, rfl⟩ := (e B).surjective y
    have k : Φ e he hX _ 0 (j0 r F y0) = Φ e he hX _ 0 0 := by rw [Φ_j0, map_zero]; exact hy
    have := (h2 x hx).1 y0 ((Φ_bij e he hX _ _).1 k)
    rw [← hc, this, map_zero]
  · obtain ⟨z0, rfl⟩ := (Φ_bij e he hX _ _).2 z
    obtain ⟨y, hy⟩ := (h2 x hx).2 z0
    exact ⟨e B y, by rw [← Φ_j0 e he r y, hy, Φ_smul e he hc]⟩
end G

theorem good_ring : FunctorDescentStability.Ring p := fun F F' e he hc =>
  ⟨G.ring_mp e he hc, G.ring_mp (fun B => (e B).symm) (G.he_symm e he) (fun B a x => by
    apply (e B).injective
    rw [AddEquiv.apply_symm_apply, hc, AddEquiv.apply_symm_apply])⟩
end
end PerfectRingCohomology
end
section

open CategoryTheory PadicHodge

namespace PerfectRingCohomology
noncomputable section
variable {p : ℕ} [Fact p.Prime]
namespace G
variable {R : Type} [CommRing R] [Algebra (Ainf p) R]

abbrev sfm {M N : ModuleCat.{0} R} (J : Type) (f : M ⟶ N) : (J →₀ M) →ₗ[R] (J →₀ N) :=
  Finsupp.mapRange.linearMap f.hom

theorem sf_map_eq_sfm {M N : ModuleCat.{0} R} (J : Type) (f : M ⟶ N) (y : J →₀ M) : (sf R J).map f y = sfm J f y := rfl

def zeroPreservingSection {M N : Type*} [Zero M] [Zero N] (f : M → N) : N → M :=
  fun z => by classical exact if z = 0 then 0 else if h : ∃ y, f y = z then Classical.choose h else 0
theorem zeroPreservingSection_zero {M N : Type*} [Zero M] [Zero N] (f : M → N) : zeroPreservingSection f 0 = 0 := by
  simp [zeroPreservingSection]
theorem zeroPreservingSection_spec {M N : Type*} [Zero M] [Zero N] (f : M → N) (hf : f 0 = 0) (z : N) (h : ∃ y, f y = z) :
    f (zeroPreservingSection f z) = z := by
  unfold zeroPreservingSection
  split_ifs with hz
  · rw [hz, hf]
  · exact Classical.choose_spec h

theorem isoUp_fin {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (J : Type)
    (f : M →ₗ[R] N) (c : R) (h : IsoUp c f) : IsoUp c (Finsupp.mapRange.linearMap (α := J) f) := by
  refine ⟨fun y hy => Finsupp.ext fun j => ?_, fun z => ?_⟩
  · have := congrArg (fun w => w j) hy
    simp only [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply, Finsupp.coe_zero, Pi.zero_apply] at this
    rw [Finsupp.smul_apply, Finsupp.zero_apply]
    exact h.1 _ this
  · refine ⟨Finsupp.mapRange (fun w => zeroPreservingSection f (c • w)) (by rw [smul_zero, zeroPreservingSection_zero]) z, Finsupp.ext fun j => ?_⟩
    simp only [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply, Finsupp.coe_smul, Pi.smul_apply]
    exact zeroPreservingSection_spec _ (map_zero _) _ (h.2 _)

theorem finsupp_mapRange_shortExact {M₁ M₂ M₃ : Type*} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup M₃] [Module R M₃] (J : Type) (f : M₁ →ₗ[R] M₂) (g : M₂ →ₗ[R] M₃)
    (i : Function.Injective f) (e : Function.Exact f g) (s : Function.Surjective g) :
    Function.Injective (Finsupp.mapRange.linearMap (α := J) f) ∧
      Function.Exact (Finsupp.mapRange.linearMap (α := J) f) (Finsupp.mapRange.linearMap (α := J) g) ∧
      Function.Surjective (Finsupp.mapRange.linearMap (α := J) g) := by
  refine ⟨Finsupp.mapRange_injective _ (map_zero _) i, fun y => ⟨fun hy => ?_, ?_⟩, fun z => ?_⟩
  · have hy' : ∀ j, g (y j) = 0 := fun j => by
      have := congrArg (fun w => w j) hy
      simpa using this
    refine ⟨Finsupp.mapRange (zeroPreservingSection f) (zeroPreservingSection_zero f) y, Finsupp.ext fun j => ?_⟩
    simp only [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply]
    exact zeroPreservingSection_spec _ (map_zero _) _ ((e _).1 (hy' j))
  · rintro ⟨x, rfl⟩
    ext j
    simp only [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply, Finsupp.coe_zero, Pi.zero_apply]
    exact (e _).2 ⟨_, rfl⟩
  · refine ⟨Finsupp.mapRange (zeroPreservingSection g) (zeroPreservingSection_zero g) z, Finsupp.ext fun j => ?_⟩
    simp only [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply]
    exact zeroPreservingSection_spec _ (map_zero _) _ (s _)

theorem aIso_whiskerRight_sf {F F' : Pf p ⥤ ModuleCat.{0} R} (a : F ⟶ F') (hA : ∀ B : Pf p, B.IsTiltParameterTorsionFree → IsAlmostIso p (a.app B).hom)
    (J : Type) : ∀ B : Pf p, B.IsTiltParameterTorsionFree → IsAlmostIso p (Functor.whiskerRight a (sf R J) |>.app B).hom :=
  fun B hB x hx => isoUp_fin J (a.app B).hom _ (hA B hB x hx)

theorem shortExact_whiskerRight_sf {F₁ F₂ F₃ : Pf p ⥤ ModuleCat.{0} R} (f : F₁ ⟶ F₂) (g : F₂ ⟶ F₃)
    (h0 : ∀ B : Pf p, B.IsTiltParameterTorsionFree → Function.Injective (f.app B) ∧ Function.Exact (f.app B) (g.app B) ∧
      Function.Surjective (g.app B)) (J : Type) :
    ∀ B : Pf p, B.IsTiltParameterTorsionFree → Function.Injective ((Functor.whiskerRight f (sf R J)).app B) ∧
      Function.Exact ((Functor.whiskerRight f (sf R J)).app B) ((Functor.whiskerRight g (sf R J)).app B) ∧
      Function.Surjective ((Functor.whiskerRight g (sf R J)).app B) := fun B hB =>
  finsupp_mapRange_shortExact J (f.app B).hom (g.app B).hom (h0 B hB).1 (h0 B hB).2.1 (h0 B hB).2.2

variable (F : Pf p ⥤ ModuleCat.{0} R)
def unitMap : F ⋙ sf R PUnit ⟶ F where
  app B := ModuleCat.ofHom (Finsupp.LinearEquiv.finsuppUnique R (F.obj B) PUnit).toLinearMap
  naturality B C u := by ext y; rfl

def prodMap (J J' : Type) : F ⋙ sf R (J' × J) ⟶ F ⋙ sf R J ⋙ sf R J' where
  app B := ModuleCat.ofHom (Finsupp.finsuppProdLEquiv R (α := J') (β := J) (M := F.obj B)).toLinearMap
  naturality B C u := by
    ext y
    change (Finsupp.finsuppProdLEquiv R) (Finsupp.mapRange (F.map u) (map_zero _) y) =
      Finsupp.mapRange (Finsupp.mapRange (F.map u) (map_zero _)) Finsupp.mapRange_zero ((Finsupp.finsuppProdLEquiv R) y)
    ext j' j
    simp only [Finsupp.mapRange_apply]
    rfl
end G

theorem good_sum : FunctorDescentStability.Sum p where
  good F hF := (good_almostIso_stable _ _ (G.unitMap F) (fun B _ => G.almostIso_of_bijective _
    (Finsupp.LinearEquiv.finsuppUnique _ (F.obj B) PUnit).bijective)).1 (hF PUnit)
  sum F J hF J' := (good_almostIso_stable _ _ (G.prodMap F J J') (fun B _ => G.almostIso_of_bijective _
    (Finsupp.finsuppProdLEquiv _).bijective)).1 (hF (J' × J))
  ai F F' a hA := ⟨fun hF J => (good_almostIso_stable _ _ (Functor.whiskerRight a _) (G.aIso_whiskerRight_sf a hA J)).1 (hF J),
    fun hF J => (good_almostIso_stable _ _ (Functor.whiskerRight a _) (G.aIso_whiskerRight_sf a hA J)).2 (hF J)⟩
  ext F₁ F₂ F₃ f g h0 h1 h3 J := good_ext _ _ _ (Functor.whiskerRight f _) (Functor.whiskerRight g _)
    (G.shortExact_whiskerRight_sf f g h0 J) (h1 J) (h3 J)
  ring := fun {S S'} _ _ _ _ F F' e he hc => by
    let eS : ∀ (J : Type) (B : Pf p), (F ⋙ sf _ J).obj B ≃+ (F' ⋙ sf _ J).obj B :=
      fun J B => Finsupp.mapRange.addEquiv (e B)
    have he' : ∀ (J : Type) {B C : Pf p} (u : B ⟶ C) x, eS J C ((F ⋙ sf _ J).map u x) =
        (F' ⋙ sf _ J).map u (eS J B x) := by
      intro J B C u x
      refine Finsupp.ext fun j => ?_
      exact he u _
    have hc' : ∀ (J : Type) (B : Pf p) (a : Ainf p) x, eS J B (algebraMap (Ainf p) S a • x) =
        algebraMap (Ainf p) S' a • eS J B x := by
      intro J B a x
      refine Finsupp.ext fun j => ?_
      exact hc B a _
    exact ⟨fun hF J => (good_ring _ _ _ (he' J) (hc' J)).1 (hF J),
      fun hF J => (good_ring _ _ _ (he' J) (hc' J)).2 (hF J)⟩
end
end PerfectRingCohomology
end
section

open CategoryTheory Ideal PadicHodge

namespace PerfectRingCohomology
noncomputable section
variable {p : ℕ} [Fact p.Prime]
namespace G

theorem charP (B : Pf p) [Nontrivial B.T] : CharP B.T p := by
  rw [CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime), ← map_natCast B.s p, CharP.cast_eq_zero, map_zero]

theorem w_sub (B : Pf p) [Subsingleton B.T] : Subsingleton (WittVector p B.T) :=
  ⟨fun x y => WittVector.ext fun _ => Subsingleton.elim _ _⟩

theorem wittVector_eq_zero_of_p_mul_eq_zero (B : Pf p) (x : WittVector p B.T) (h : (p : WittVector p B.T) * x = 0) : x = 0 := by
  rcases subsingleton_or_nontrivial B.T with hs | hs
  · exact (w_sub B).elim _ _
  haveI := charP B
  rw [mul_comm, ← WittVector.verschiebung_frobenius] at h
  ext n
  have h1 := congrArg (fun y => WittVector.coeff y (n + 1)) h
  simp only [WittVector.verschiebung_coeff_succ, WittVector.coeff_frobenius_charP, WittVector.zero_coeff] at h1
  refine B.perf.1 ?_
  simp only [h1, WittVector.zero_coeff, ne_eq, Fact.out (p := p.Prime) |>.ne_zero, not_false_eq_true, zero_pow]

theorem w_dvd (B : Pf p) (x : WittVector p B.T) (h : x.coeff 0 = 0) : ∃ y, x = (p : WittVector p B.T) * y := by
  rcases subsingleton_or_nontrivial B.T with hs | hs
  · exact ⟨0, (w_sub B).elim _ _⟩
  haveI := charP B
  have e := WittVector.eq_iterate_verschiebung (n := 1) (x := x) (fun i hi => by
    rw [Nat.lt_one_iff.1 hi]; exact h)
  let z := x.shift 1
  let z' : WittVector p B.T := WittVector.mk p fun i => (Function.surjInv B.perf.2) (z.coeff i)
  have hz : WittVector.frobenius z' = z := by
    ext i
    rw [WittVector.coeff_frobenius_charP]
    exact Function.surjInv_eq B.perf.2 _
  refine ⟨z', ?_⟩
  rw [mul_comm, ← WittVector.verschiebung_frobenius, hz]
  exact e

theorem w_coeff_p_mul (B : Pf p) (y : WittVector p B.T) : ((p : WittVector p B.T) * y).coeff 0 = 0 := by
  rcases subsingleton_or_nontrivial B.T with hs | hs
  · exact Subsingleton.elim _ _
  haveI := charP B
  rw [mul_comm]; exact WittVector.mul_charP_coeff_zero y

theorem wittVector_eq_zero_of_p_pow_mul_eq_zero (B : Pf p) (k : ℕ) (x : WittVector p B.T) (h : (p : WittVector p B.T) ^ k * x = 0) :
    x = 0 := by
  induction k generalizing x with
  | zero => simpa using h
  | succ k ih => exact ih x (wittVector_eq_zero_of_p_mul_eq_zero B _ (by rw [← mul_assoc, ← pow_succ']; exact h))
end G

namespace G
open Polynomial
variable (B : Pf p)

theorem eq_zero_of_pFlat_pow_mul_eq_zero (hB : B.IsTiltParameterTorsionFree) (k : ℕ) (x : B.T) (h : B.s (pb p) ^ k * x = 0) : x = 0 := by
  induction k generalizing x with
  | zero => simpa using h
  | succ k ih => exact ih x (hB _ (by rw [← mul_assoc, ← pow_succ']; exact h))

theorem wp_inj : Function.Injective (algebraMap (WittVector p B.T) B.WittAwayP) := by
  refine IsLocalization.injective B.WittAwayP (M := Submonoid.powers (p : WittVector p B.T)) ?_
  rintro _ ⟨k, rfl⟩
  exact mem_nonZeroDivisors_iff_left.2 fun x hx => wittVector_eq_zero_of_p_pow_mul_eq_zero B k x hx

theorem p_unit : IsUnit (p : B.WittAwayP) := by
  rw [← map_natCast (algebraMap (WittVector p B.T) B.WittAwayP) p]
  exact IsLocalization.Away.algebraMap_isUnit (p : WittVector p B.T)

theorem pu : (p : B.WittAwayP) * B.u = (algebraMap (WittVector p B.T) B.WittAwayP) (WittVector.teichmuller p (B.s (pb p))) := by
  rw [Pf.u, mul_comm, ← map_natCast (algebraMap (WittVector p B.T) B.WittAwayP) p]
  exact IsLocalization.mk'_spec (M := Submonoid.powers (p : WittVector p B.T)) B.WittAwayP _ _

theorem ev_val (P : Polynomial (WittVector p B.T)) : ((B.ev P : B.M0) : B.WittAwayP) = P.eval₂ (algebraMap (WittVector p B.T) B.WittAwayP) B.u := by
  change B.M0.val (aeval B.u0 P) = _
  rw [← Polynomial.aeval_algHom_apply, Polynomial.aeval_def]; rfl

theorem cc (x : (WittVector p B.T)) : WittVector.constantCoeff x = x.coeff 0 := rfl
theorem ev_surj : Function.Surjective B.ev := by
  have key : ∀ y ∈ B.M0, ∃ P, ((B.ev P : B.M0) : B.WittAwayP) = y := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨x, hx, e⟩ := hy
      rw [B.htI, mem_span_singleton'] at hx
      obtain ⟨b, hb⟩ := hx
      obtain ⟨w, hw⟩ := w_dvd B (x - WittVector.teichmuller p (B.s (pb p)) * WittVector.teichmuller p b) (by
        rw [← cc, map_sub, map_mul, cc, cc, cc, WittVector.teichmuller_coeff_zero,
          WittVector.teichmuller_coeff_zero, ← hb, mul_comm, sub_self])
      refine ⟨C (WittVector.teichmuller p b) * X + C w, ?_⟩
      rw [ev_val]
      refine (p_unit B).mul_left_cancel ?_
      simp only [eval₂_add, eval₂_mul, eval₂_C, eval₂_X]
      rw [e, sub_eq_iff_eq_add] at *
      rw [hw, map_add, map_mul, map_mul, ← pu, map_natCast]
      ring
    | algebraMap r => exact ⟨C r, by rw [ev_val, eval₂_C]⟩
    | add x y _ _ hx hy =>
      obtain ⟨P, hP⟩ := hx
      obtain ⟨Q, hQ⟩ := hy
      exact ⟨P + Q, by rw [map_add, Subalgebra.coe_add, hP, hQ]⟩
    | mul x y _ _ hx hy =>
      obtain ⟨P, hP⟩ := hx
      obtain ⟨Q, hQ⟩ := hy
      exact ⟨P * Q, by rw [map_mul, Subalgebra.coe_mul, hP, hQ]⟩
  intro y
  obtain ⟨P, hP⟩ := key y y.2
  exact ⟨P, Subtype.ext hP⟩

theorem w_p0 : (p : (WittVector p B.T)).coeff 0 = 0 := by simpa using w_coeff_p_mul B 1

theorem lead (hB : B.IsTiltParameterTorsionFree) (n : ℕ) (P : Polynomial (WittVector p B.T)) (hP : P.natDegree ≤ n) (hv : P.eval₂ (algebraMap (WittVector p B.T) B.WittAwayP) B.u = 0) :
    (P.coeff n).coeff 0 = 0 := by
  have h1 := eval₂_eq_sum_range' (algebraMap (WittVector p B.T) B.WittAwayP) (Nat.lt_succ_of_le hP) B.u
  set H : (WittVector p B.T) := ∑ i ∈ Finset.range (n + 1), P.coeff i * WittVector.teichmuller p (B.s (pb p)) ^ i *
    (p : (WittVector p B.T)) ^ (n - i) with hHdef
  have hH : (algebraMap (WittVector p B.T) B.WittAwayP) H = (p : B.WittAwayP) ^ n * P.eval₂ (algebraMap (WittVector p B.T) B.WittAwayP) B.u := by
    rw [h1, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.1 hi)
    rw [map_mul, map_mul, map_pow, map_pow, ← pu, map_natCast, mul_pow]
    conv_rhs => rw [← Nat.sub_add_cancel hi', pow_add]
    ring
  have H0 : H = 0 := wp_inj B (by rw [hH, hv, mul_zero, map_zero])
  have := congrArg WittVector.constantCoeff H0
  rw [hHdef, map_sum, Finset.sum_range_succ, Finset.sum_eq_zero (fun i hi => by
    rw [map_mul, map_mul, map_pow, map_pow, cc B (p : (WittVector p B.T)), w_p0, zero_pow (by
      have := Finset.mem_range.1 hi; omega), mul_zero]), zero_add, Nat.sub_self, pow_zero, mul_one,
    map_mul, map_pow, map_zero, cc B, cc B, WittVector.teichmuller_coeff_zero, mul_comm] at this
  exact eq_zero_of_pFlat_pow_mul_eq_zero B hB n _ this

abbrev q0 : Polynomial (WittVector p B.T) := C (p : (WittVector p B.T)) * X - C (WittVector.teichmuller p (B.s (pb p)))

theorem ev_ker (hB : B.IsTiltParameterTorsionFree) : RingHom.ker B.ev = span {q0 B} := by
  apply le_antisymm
  · have key : ∀ n (P : Polynomial (WittVector p B.T)), P.natDegree ≤ n → P.eval₂ (algebraMap (WittVector p B.T) B.WittAwayP) B.u = 0 → P ∈ span {q0 B} := by
      intro n
      induction n with
      | zero =>
        intro P hP hv
        rw [eq_C_of_natDegree_le_zero hP, eval₂_C] at hv
        rw [eq_C_of_natDegree_le_zero hP, wp_inj B (hv.trans (map_zero _).symm), map_zero]
        exact zero_mem _
      | succ n ih =>
        intro P hP hv
        obtain ⟨b, hb⟩ := w_dvd B _ (lead B hB (n + 1) P hP hv)
        have hd : (P - C b * X ^ n * q0 B).natDegree ≤ n := by
          rw [natDegree_le_iff_coeff_eq_zero]
          intro N hN
          have e : C b * X ^ n * q0 B = C (b * p) * X ^ (n + 1) -
              C (b * WittVector.teichmuller p (B.s (pb p))) * X ^ n := by
            simp only [q0, map_mul, pow_succ]; ring
          rw [e, coeff_sub, coeff_sub, coeff_C_mul_X_pow, coeff_C_mul_X_pow, if_neg (show N ≠ n by omega)]
          rcases Nat.lt_or_ge (n + 1) N with h | h
          · rw [if_neg (show N ≠ n + 1 by omega), coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hP h)]; ring
          · obtain rfl : N = n + 1 := by omega
            rw [if_pos rfl, hb]; ring
        have hv' : (P - C b * X ^ n * q0 B).eval₂ (algebraMap (WittVector p B.T) B.WittAwayP) B.u = 0 := by
          simp only [eval₂_sub, eval₂_mul, eval₂_C, eval₂_X, eval₂_X_pow, eval₂_natCast, hv, map_natCast]
          rw [pu]; ring
        have := ih _ hd hv'
        have e : P = (P - C b * X ^ n * q0 B) + C b * X ^ n * q0 B := by ring
        rw [e]
        exact add_mem this (mem_span_singleton.2 (dvd_mul_left _ _))
    intro P hP
    rw [RingHom.mem_ker] at hP
    exact key _ P le_rfl (by rw [← ev_val, hP]; rfl)
  · rw [span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker]
    apply Subtype.ext
    rw [ev_val]
    simp only [eval₂_sub, eval₂_mul, eval₂_C, eval₂_X, eval₂_natCast, map_natCast]
    rw [pu, sub_self]; rfl
end G
end
end PerfectRingCohomology
end
section

open CategoryTheory Ideal PadicHodge Polynomial

namespace PerfectRingCohomology
noncomputable section
variable {p : ℕ} [Fact p.Prime]
namespace G
variable (B : Pf p)

theorem uncompletedAmax_eq_zero_of_p_mul_eq_zero (y : B.M0) (h : (p : B.M0) * y = 0) : y = 0 := by
  have h' := congrArg B.M0.val h
  rw [map_mul, map_natCast, map_zero] at h'
  exact Subtype.ext (((p_unit B).mul_right_eq_zero).1 h')

theorem smul_eq (y : (PadicCompletionRing₂ p B.M0)) : (p : (PadicCompletionRing₂ p B.M0)) * y = (p : B.M0) • y := by
  rw [Algebra.smul_def, map_natCast]

theorem m_tf' (y : (PadicCompletionRing₂ p B.M0)) (h : (p : (PadicCompletionRing₂ p B.M0)) * y = 0) : y = 0 := by
  rw [smul_eq] at h
  exact tf (uncompletedAmax_eq_zero_of_p_mul_eq_zero B) y h

theorem amax_eq_zero_of_p_mul_eq_zero (y : B.M) (h : (p : B.M) * y = 0) : y = 0 := m_tf' B y h

theorem amax_eq_zero_of_p_pow_mul_eq_zero (k : ℕ) (y : B.M) (h : (p : B.M) ^ k * y = 0) : y = 0 := by
  induction k generalizing y with
  | zero => simpa using h
  | succ k ih => exact ih y (amax_eq_zero_of_p_mul_eq_zero B _ (by rw [← mul_assoc, ← pow_succ']; exact h))

theorem amaxModPow_mk_eq_zero_iff (n : ℕ) (y : B.M) : B.mq n y = 0 ↔ (p : B.M) ^ n ∣ y := by
  change Ideal.Quotient.mk (span {(p : B.M) ^ n}) y = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem, mem_span_singleton]

theorem amaxModPow_mk_eq_iff (n : ℕ) (y z : B.M) : B.mq n y = B.mq n z ↔ (p : B.M) ^ n ∣ y - z := by
  change Ideal.Quotient.mk (span {(p : B.M) ^ n}) y = Ideal.Quotient.mk _ z ↔ _
  rw [Ideal.Quotient.eq, mem_span_singleton]

abbrev ι' : B.M0 →+* (PadicCompletionRing₂ p B.M0) := algebraMap B.M0 (PadicCompletionRing₂ p B.M0)
abbrev ι : B.M0 →+* B.M := algebraMap B.M0 (PadicCompletionRing₂ p B.M0)

theorem ι_val (y : B.M0) (n : ℕ) : (ι' B y).val n = Submodule.mkQ _ y := by
  rw [AdicCompletion.algebraMap_apply]; rfl

theorem near (m : (PadicCompletionRing₂ p B.M0)) : ∃ y : B.M0, ∃ c : (PadicCompletionRing₂ p B.M0), m - ι' B y = (p : (PadicCompletionRing₂ p B.M0)) * c := by
  obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (m.val 1)
  obtain ⟨m', hm'⟩ := dvd (uncompletedAmax_eq_zero_of_p_mul_eq_zero B) (m - ι' B y) 1 (by
    rw [AdicCompletion.val_sub_apply, ι_val, ← hy]; exact sub_self _)
  exact ⟨y, m', by rw [hm', pow_one, smul_eq]⟩

theorem ι_dvd (y : B.M0) (m : (PadicCompletionRing₂ p B.M0)) (hm : ι' B y = (p : (PadicCompletionRing₂ p B.M0)) * m) : (p : B.M0) ∣ y := by
  have := congrArg (fun x : (PadicCompletionRing₂ p B.M0) => x.val 1) hm
  rw [ι_val, smul_eq, AdicCompletion.val_smul_apply] at this
  obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective _ (m.val 1)
  rw [← hz, ← Submodule.Quotient.mk_smul, Submodule.mkQ_apply, Submodule.Quotient.eq, mem_span_pow_smul_top_iff, pow_one,
    smul_eq_mul] at this
  have h2 := dvd_add this (dvd_mul_right (p : B.M0) z)
  simpa using h2

theorem evalModP_eq (P : Polynomial (WittVector p B.T)) : B.ev1 P = B.mq 1 (ι B (B.ev P)) := rfl

theorem ev_C (r : WittVector p B.T) : B.ev (C r) = algebraMap _ _ r := by
  rw [Pf.ev, aeval_C]

theorem evalModP_surjective : Function.Surjective B.ev1 := by
  intro z
  obtain ⟨m, rfl⟩ := B.amaxQuotientMk_surjective 1 z
  obtain ⟨y, c, hc⟩ := near B m
  obtain ⟨P, rfl⟩ := ev_surj B y
  refine ⟨P, ?_⟩
  rw [evalModP_eq]
  refine ((amaxModPow_mk_eq_iff B 1 _ _).2 ⟨c, ?_⟩).symm
  rw [pow_one]; exact hc

theorem ker_evalModP (hB : B.IsTiltParameterTorsionFree) : RingHom.ker B.ev1 = span {C (p : WittVector p B.T),
    C (WittVector.teichmuller p (B.s (pb p)))} := by
  have hq : q0 B ∈ span {C (p : WittVector p B.T), C (WittVector.teichmuller p (B.s (pb p)))} :=
    sub_mem (mul_mem_right _ _ (subset_span (by simp))) (subset_span (by simp))
  have ht : B.ev (C (WittVector.teichmuller p (B.s (pb p)))) = (p : B.M0) * B.ev X := by
    have := (RingHom.mem_ker).1 ((ev_ker B hB).symm ▸ mem_span_singleton_self (q0 B) : q0 B ∈ RingHom.ker B.ev)
    rw [q0, map_sub, sub_eq_zero, map_mul, ev_C, map_natCast] at this
    exact this.symm
  apply le_antisymm
  · intro P hP
    rw [RingHom.mem_ker, evalModP_eq, amaxModPow_mk_eq_zero_iff, pow_one] at hP
    obtain ⟨m, hm⟩ := hP
    have h1 : (p : B.M0) ∣ B.ev P := ι_dvd B _ m hm
    obtain ⟨y, hy⟩ := h1
    obtain ⟨Q, rfl⟩ := ev_surj B y
    have : P - C (p : WittVector p B.T) * Q ∈ RingHom.ker B.ev := by
      rw [RingHom.mem_ker, map_sub, map_mul, ev_C, map_natCast, hy, sub_self]
    rw [ev_ker B hB] at this
    have e : P = (P - C (p : WittVector p B.T) * Q) + C (p : WittVector p B.T) * Q := by ring
    rw [e]
    exact add_mem ((span_singleton_le_iff_mem _).2 hq this) (mul_mem_right _ _ (subset_span (by simp)))
  · rw [span_le]
    rintro P (rfl | rfl) <;> rw [SetLike.mem_coe, RingHom.mem_ker, evalModP_eq, amaxModPow_mk_eq_zero_iff, pow_one]
    · rw [ev_C, map_natCast, map_natCast]
    · rw [ht, map_mul, map_natCast]; exact dvd_mul_right _ _

theorem pm_mq_eq_mq_pow_mul (n m : ℕ) (y : B.M) : B.pm n m (B.mq m y) = B.mq (n + m) ((p : B.M) ^ n * y) := rfl

theorem amaxMulPow_injective (n m : ℕ) : Function.Injective (B.pm n m) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨y, rfl⟩ := B.amaxQuotientMk_surjective m x
  rw [pm_mq_eq_mq_pow_mul, amaxModPow_mk_eq_zero_iff] at hx
  obtain ⟨c, hc⟩ := hx
  rw [amaxModPow_mk_eq_zero_iff]
  exact ⟨c, sub_eq_zero.1 (amax_eq_zero_of_p_pow_mul_eq_zero B n _ (by rw [mul_sub, hc]; ring))⟩

theorem amaxMulPow_exact_reduction (n m : ℕ) : Function.Exact (B.pm n m) (B.Mqr (Nat.le_add_right n m)) := by
  intro x
  obtain ⟨y, rfl⟩ := B.amaxQuotientMk_surjective (n + m) x
  rw [Pf.amaxQuotientReduce_mk, amaxModPow_mk_eq_zero_iff]
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨B.mq m c, pm_mq_eq_mq_pow_mul B n m c⟩
  · rintro ⟨z, hz⟩
    obtain ⟨c, rfl⟩ := B.amaxQuotientMk_surjective m z
    rw [pm_mq_eq_mq_pow_mul, amaxModPow_mk_eq_iff] at hz
    obtain ⟨d, hd⟩ := hz
    exact ⟨c - (p : B.M) ^ m * d, by rw [pow_add] at hd; linear_combination (-1 : B.M) * hd⟩
end G

theorem max_facts : FunctorDescentStability.Max p :=
  ⟨fun B hB => ⟨G.ev_surj B, G.ev_ker B hB, G.amax_eq_zero_of_p_mul_eq_zero B, G.evalModP_surjective B, G.ker_evalModP B hB⟩,
    fun B n m _ => ⟨G.amaxMulPow_injective B n m, G.amaxMulPow_exact_reduction B n m⟩⟩
end
end PerfectRingCohomology
end
