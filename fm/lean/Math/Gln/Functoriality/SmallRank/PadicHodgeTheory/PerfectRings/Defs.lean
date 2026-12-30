import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.Main
section

open CategoryTheory CategoryTheory.Abelian Ideal PadicHodge

namespace PerfectRingCohomology
noncomputable section
def IsTotallyDisconnectedPair {R : Type} [CommRing R] (w : R) : Prop := (∀ x, w * x = 0 → x = 0) ∧
  ∀ (f g : R) (k : ℕ), g ∣ w ^ k → ∃ e, IsIdempotentElem e ∧ g ∣ e * f ∧ f ∣ (1 - e) * g
def IsAbsolutelyIntegrallyClosed₂ (R : Type) [CommRing R] : Prop :=
  ∀ P : Polynomial R, P.Monic → 0 < P.natDegree → ∃ x, P.IsRoot x
variable (p : ℕ) [Fact p.Prime]
structure Pf where
  T : Type
  [cr : CommRing T]
  s : Fl p →+* T
  perf : Function.Bijective fun x : T => x ^ p
  tI : Ideal T
  htI : tI = span {s (pb p)}
attribute [instance] Pf.cr
variable {p}
@[ext] structure Pf.Hom (B C : Pf p) where
  f : B.T →+* C.T
  hs : f.comp B.s = C.s
instance : Category (Pf p) where
  Hom := Pf.Hom
  id B := ⟨RingHom.id _, rfl⟩
  comp a b := ⟨b.f.comp a.f, by rw [RingHom.comp_assoc, a.hs, b.hs]⟩
def Pf.IsTiltParameterTorsionFree (B : Pf p) : Prop := ∀ x, B.s (pb p) * x = 0 → x = 0
structure Pf.IsCompleteTotallyDisconnectedAIC (B : Pf p) : Prop where
  cpl : IsAdicComplete B.tI B.T
  td : IsTotallyDisconnectedPair (B.s (pb p))
  aic : IsAbsolutelyIntegrallyClosed₂ B.T
variable (p) in
structure PerfectTestObject extends Pf p where
  tp : toPf.IsCompleteTotallyDisconnectedAIC
  A : Type
  [crA : CommRing A]
  θ : WittVector p T →+* A
  surj : Function.Surjective θ
  ker : RingHom.ker θ = span {WittVector.map s (xi p)}
  o : PadicComplexIntegers₃ p →+* A
  ho : o.comp (PadicHodge.θ p) = θ.comp (WittVector.map s)
attribute [instance] PerfectTestObject.crA
@[ext] structure PerfectTestObject.Hom (c c' : PerfectTestObject p) where
  f : c.toPf ⟶ c'.toPf
  g : c.A →+* c'.A
  hθ : g.comp c.θ = c'.θ.comp (WittVector.map f.f)
instance : Category (PerfectTestObject p) where
  Hom := PerfectTestObject.Hom
  id c := ⟨𝟙 _, RingHom.id _, by ext x; exact congrArg c.θ (WittVector.ext fun _ => rfl)⟩
  comp a b := ⟨a.f ≫ b.f, b.g.comp a.g, by
    rw [RingHom.comp_assoc, a.hθ, ← RingHom.comp_assoc, b.hθ]
    ext x; exact congrArg _ (WittVector.ext fun _ => rfl)⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
variable (p) in
def PerfectTestObject.pf : PerfectTestObject p ⥤ Pf p where
  obj c := c.toPf
  map a := a.f

section
variable {C : Type 1} [Category.{0} C]
abbrev Fab (C : Type 1) [Category.{0} C] := C ⥤ AddCommGrpCat.{1}
instance : HasExt.{2} (Fab C) := HasExt.standard _
def FreeAbelianFunctor : (C ⥤ Type) ⥤ Fab C :=
  (Functor.whiskeringRight _ _ _).obj (CategoryTheory.uliftFunctor.{1} ⋙ AddCommGrpCat.free)
variable {R : Type} [CommRing R]
def ab (R : Type) [CommRing R] : (C ⥤ ModuleCat.{0} R) ⥤ Fab C := (Functor.whiskeringRight _ _ _).obj
  (forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0} ⋙ AddCommGrpCat.uliftFunctor.{1})
instance : (ab (C := C) R).Additive := by unfold ab; infer_instance
def FunctorExtGroup (P : Fab C) (F : C ⥤ ModuleCat.{0} R) (q : ℕ) : Type 2 := Ext.{2} P ((ab R).obj F) q
variable {P P' : Fab C} {F F' : C ⥤ ModuleCat.{0} R} {q : ℕ}
instance : AddCommGroup (FunctorExtGroup P F q) := inferInstanceAs (AddCommGroup (Ext.{2} _ _ _))
def FunctorExtGroup.mapA (a : F ⟶ F') : FunctorExtGroup P F q →+ FunctorExtGroup P F' q :=
  (Ext.mk₀ ((ab R).map a)).postcomp P (add_zero q)
theorem FunctorExtGroup.mapA_id (x : FunctorExtGroup P F q) : FunctorExtGroup.mapA (𝟙 F) x = x := by
  change Ext.comp x (Ext.mk₀ ((ab R).map (𝟙 F))) (add_zero q) = x
  rw [CategoryTheory.Functor.map_id]; exact Ext.comp_mk₀_id _
theorem FunctorExtGroup.mapA_comp {F'' : C ⥤ ModuleCat.{0} R} (a : F ⟶ F') (b : F' ⟶ F'') (x : FunctorExtGroup P F q) :
    FunctorExtGroup.mapA (a ≫ b) x = FunctorExtGroup.mapA b (FunctorExtGroup.mapA a x) := by
  change Ext.comp x (Ext.mk₀ ((ab R).map (a ≫ b))) (add_zero q) = _
  rw [CategoryTheory.Functor.map_comp, ← Ext.mk₀_comp_mk₀]
  exact (Ext.comp_assoc_of_third_deg_zero _ _ _ (add_zero q)).symm
theorem FunctorExtGroup.mapA_add (a b : F ⟶ F') (x : FunctorExtGroup P F q) :
    FunctorExtGroup.mapA (a + b) x = FunctorExtGroup.mapA a x + FunctorExtGroup.mapA b x := by
  change Ext.comp x (Ext.mk₀ ((ab R).map (a + b))) (add_zero q) = _
  rw [Functor.map_add, Ext.mk₀_add]; exact Ext.comp_add _ _ _ _
instance : Module R (FunctorExtGroup P F q) where
  smul r x := FunctorExtGroup.mapA (r • 𝟙 F) x
  one_smul x := by change FunctorExtGroup.mapA _ x = x; rw [one_smul, FunctorExtGroup.mapA_id]
  mul_smul r s x := by
    change FunctorExtGroup.mapA _ x = FunctorExtGroup.mapA _ (FunctorExtGroup.mapA _ x); rw [← FunctorExtGroup.mapA_comp]; simp [mul_smul, smul_comm r s]
  smul_zero r := map_zero (FunctorExtGroup.mapA _)
  smul_add r := map_add (FunctorExtGroup.mapA _)
  add_smul r s x := by change FunctorExtGroup.mapA _ x = FunctorExtGroup.mapA _ x + FunctorExtGroup.mapA _ x; rw [add_smul, FunctorExtGroup.mapA_add]
  zero_smul x := by
    change Ext.comp x (Ext.mk₀ ((ab R).map ((0 : R) • 𝟙 F))) (add_zero q) = 0
    rw [zero_smul, Functor.map_zero, Ext.mk₀_zero]; exact Ext.comp_zero _ _ _ _ _
def FunctorExtGroup.map (a : F ⟶ F') : FunctorExtGroup P F q →ₗ[R] FunctorExtGroup P F' q where
  toFun := FunctorExtGroup.mapA a
  map_add' := map_add _
  map_smul' r x := by
    change FunctorExtGroup.mapA a (FunctorExtGroup.mapA (r • 𝟙 F) x) = FunctorExtGroup.mapA (r • 𝟙 F') (FunctorExtGroup.mapA a x)
    rw [← FunctorExtGroup.mapA_comp, ← FunctorExtGroup.mapA_comp]; simp
def FunctorExtGroup.pre {a n : ℕ} (e : Ext.{2} P' P a) (h : a + q = n) : FunctorExtGroup P F q →ₗ[R] FunctorExtGroup P' F n where
  toFun := e.precomp ((ab R).obj F) h
  map_add' := map_add _
  map_smul' r x := (Ext.comp_assoc_of_third_deg_zero e x (Ext.mk₀ ((ab R).map (r • 𝟙 F))) h).symm
end

section
variable (R : Type) [CommRing R] [Algebra (Ainf p) R]
variable (p) in
def IsAlmostZero (N : Type*) [AddCommGroup N] [Module R N] : Prop :=
  ∀ x : Fl p, nF x < 1 → ∀ y : N, algebraMap (Ainf p) R (tm x) • y = 0
variable (p) in
def IsAlmostFinitelyGenerated (N : Type*) [AddCommGroup N] [Module R N] : Prop := ∀ x : Fl p, nF x < 1 →
  ∃ N₀ : Submodule R N, N₀.FG ∧ ∀ y : N, algebraMap (Ainf p) R (tm x) • y ∈ N₀
variable {R}
def IsoUp {N N' : Type*} [AddCommGroup N] [Module R N] [AddCommGroup N'] [Module R N']
    (c : R) (f : N →ₗ[R] N') : Prop := (∀ y, f y = 0 → c • y = 0) ∧ ∀ z, ∃ y, f y = c • z
variable (p) in
def IsAlmostIso {N N' : Type*} [AddCommGroup N] [Module R N] [AddCommGroup N'] [Module R N']
    (f : N →ₗ[R] N') : Prop := ∀ x : Fl p, nF x < 1 → IsoUp (algebraMap (Ainf p) R (tm x)) f

structure CorepresentationOver {hX : PerfectTestObject p ⥤ Type} (h : hX.Elements ⥤ Type) (B : Pf p) where
  e : ∀ c : hX.Elements, h.obj c → (B ⟶ c.1.toPf)
  nat : ∀ {c c'} (a : c ⟶ c') y, e c' (h.map a y) = e c y ≫ a.1.f
  bij : ∀ c : PerfectTestObject p, Function.Bijective (β := B ⟶ c.toPf)
    fun z : Σ x : hX.obj c, h.obj ⟨x⟩ => e ⟨z.1⟩ z.2
abbrev onE (hX : PerfectTestObject p ⥤ Type) (F : Pf p ⥤ ModuleCat.{0} R) : hX.Elements ⥤ ModuleCat.{0} R :=
  CategoryOfElements.π hX ⋙ PerfectTestObject.pf p ⋙ F
def CorepresentationOver.Im {hX : PerfectTestObject p ⥤ Type} {h : hX.Elements ⥤ Type} {B : Pf p} (r : CorepresentationOver h B)
    (F : Pf p ⥤ ModuleCat.{0} R) (b : F.obj B) (y : FunctorExtGroup (FreeAbelianFunctor.obj h) (onE hX F) 0) : Prop :=
  ∀ (c : hX.Elements) (z : h.obj c), (Ext.homEquiv₀ y).app c (FreeAbelianGroup.of (ULift.up z)) =
    ULift.up (F.map (r.e c z) b)
def Good (F : Pf p ⥤ ModuleCat.{0} R) : Prop :=
  ∀ (hX : PerfectTestObject p ⥤ Type) (h : hX.Elements ⥤ Type) (B : Pf p) (r : CorepresentationOver h B), B.IsTiltParameterTorsionFree →
    (∀ q, IsAlmostZero p R (FunctorExtGroup (FreeAbelianFunctor.obj h) (onE hX F) (q + 1))) ∧
    ∃ j : F.obj B →ₗ[R] FunctorExtGroup (FreeAbelianFunctor.obj h) (onE hX F) 0, (∀ b, r.Im F b (j b)) ∧ IsAlmostIso p j
end
end
end PerfectRingCohomology
end
section

open CategoryTheory Ideal PadicHodge AlgebraicGeometry

namespace PerfectRingCohomology
noncomputable section
variable {p : ℕ} [Fact p.Prime]
def qf {R : Type} [CommRing R] (I : Ideal R) : ModuleCat.{0} R ⥤ ModuleCat.{0} R where
  obj N := ModuleCat.of R (N ⧸ (I • ⊤ : Submodule R N))
  map f := ModuleCat.ofHom (Submodule.mapQ _ _ f.hom (by
    rw [← Submodule.map_le_iff_le_comap, Submodule.map_smul'']
    exact Submodule.smul_mono le_rfl le_top))
  map_id N := by ext x; rfl
  map_comp f g := by ext x; rfl
def sf (R : Type) [CommRing R] (J : Type) : ModuleCat.{0} R ⥤ ModuleCat.{0} R where
  obj N := ModuleCat.of R (J →₀ N)
  map f := ModuleCat.ofHom (Finsupp.mapRange.linearMap f.hom)
  map_id N := by ext x; simp
  map_comp f g := by ext x; simp
def Pf.W (B : Pf p) : Type := WittVector p B.T
instance (B : Pf p) : CommRing B.W := inferInstanceAs (CommRing (WittVector p B.T))
instance (B : Pf p) : Algebra (Ainf p) B.W := (WittVector.map B.s).toAlgebra
def Pf.WittVectorAlgHom {B C : Pf p} (f : B ⟶ C) : B.W →ₐ[Ainf p] C.W :=
  ⟨WittVector.map f.f, fun _ => WittVector.ext fun _ => RingHom.congr_fun f.hs _⟩
variable (p) in
def WittVectorFunctor : Pf p ⥤ ModuleCat.{0} (Ainf p) where
  obj B := ModuleCat.of _ B.W
  map f := ModuleCat.ofHom (Pf.WittVectorAlgHom f).toLinearMap
  map_id _ := by ext x; exact WittVector.ext fun _ => rfl
  map_comp _ _ := by ext x; exact WittVector.ext fun _ => rfl
variable (p) in
def TiltModTFunctor : Pf p ⥤ ModuleCat.{0} (Ainf p) := WittVectorFunctor p ⋙ qf (span {(p : Ainf p), tm (pb p)})
variable (p) in
def UntiltModPowFunctor (n : ℕ) : Pf p ⥤ ModuleCat.{0} (Ainf p) := WittVectorFunctor p ⋙ qf (span {(p : Ainf p) ^ n, xi p})
def Pf.WittAwayP (B : Pf p) : Type := Localization.Away (p : WittVector p B.T)
instance (B : Pf p) : CommRing B.WittAwayP := inferInstanceAs (CommRing (Localization.Away (p : WittVector p B.T)))
instance (B : Pf p) : Algebra (WittVector p B.T) B.WittAwayP :=
  inferInstanceAs (Algebra _ (Localization.Away (p : WittVector p B.T)))
instance (B : Pf p) : IsLocalization.Away (p : WittVector p B.T) B.WittAwayP :=
  inferInstanceAs (IsLocalization.Away _ (Localization.Away (p : WittVector p B.T)))
def Pf.M0 (B : Pf p) : Subalgebra (WittVector p B.T) B.WittAwayP := Algebra.adjoin _
  {y | ∃ x : WittVector p B.T, x.coeff 0 ∈ B.tI ∧ (p : B.WittAwayP) * y = algebraMap _ _ x}
def Pf.M (B : Pf p) : Type := PadicCompletionRing₂ p B.M0
instance (B : Pf p) : CommRing B.M := inferInstanceAs (CommRing (PadicCompletionRing₂ p B.M0))
instance (B : Pf p) : Algebra (WittVector p B.T) B.M := inferInstanceAs (Algebra _ (PadicCompletionRing₂ p B.M0))
def Pf.mP {B C : Pf p} (f : B.T →+* C.T) : B.WittAwayP →+* C.WittAwayP :=
  IsLocalization.map (M := Submonoid.powers (p : WittVector p B.T))
    (T := Submonoid.powers (p : WittVector p C.T)) _ (WittVector.map f)
    (by rintro _ ⟨n, rfl⟩; exact ⟨n, by simp⟩)
theorem Pf.mP_mem {B C : Pf p} (f : B.T →+* C.T) (h : ∀ x ∈ B.tI, f x ∈ C.tI) :
    ∀ y ∈ B.M0, Pf.mP f y ∈ C.M0 := by
  have e : ∀ r, Pf.mP f (algebraMap _ _ r) = algebraMap _ _ (WittVector.map f r) := fun r =>
    IsLocalization.map_eq _ _
  intro y hy
  induction hy using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨x, hx, e'⟩ := hy
    exact Algebra.subset_adjoin ⟨WittVector.map f x, h _ hx, by
      simpa [e] using congrArg (Pf.mP f) e'⟩
  | algebraMap r => rw [e]; exact Subalgebra.algebraMap_mem _ _
  | add x y _ _ a b => rw [map_add]; exact add_mem a b
  | mul x y _ _ a b => rw [map_mul]; exact mul_mem a b
def Pf.mM {B C : Pf p} (f : B.T →+* C.T) (h : ∀ x ∈ B.tI, f x ∈ C.tI) : B.M →+* C.M :=
  padicCompletionMap₂ p ((Pf.mP f).restrict _ _ (Pf.mP_mem f h))
theorem Pf.Hom.tI {B C : Pf p} (f : B ⟶ C) : ∀ x ∈ B.tI, f.f x ∈ C.tI := by
  intro x hx
  rw [B.htI, mem_span_singleton'] at hx
  obtain ⟨a, rfl⟩ := hx
  rw [C.htI, map_mul, ← f.hs]
  exact mul_mem_left _ _ (mem_span_singleton_self _)
variable (p) in
def Pf.O : Pf p := ⟨Fl p, RingHom.id _, (frobeniusEquiv (Fl p) p).bijective, _, rfl⟩
def Pf.perfectStructureMap (B : Pf p) : Pf.O p ⟶ B := ⟨B.s, rfl⟩
variable (p) in
abbrev AmaxRing : Type := (Pf.O p).M
instance : Algebra (Ainf p) (AmaxRing p) := inferInstanceAs (Algebra (WittVector p (Pf.O p).T) (Pf.O p).M)
instance (B : Pf p) : Algebra (AmaxRing p) B.M := (Pf.mM B.perfectStructureMap.f B.perfectStructureMap.tI).toAlgebra
theorem associated_pb_galois_pb (g : Γ p) : Associated (pb p) (σF g (pb p)) := by
  have h : ∀ g : Γ p, pb p ∣ σF g (pb p) := fun g => by
    rw [((fl1 (p := p)).kum g).1]; exact dvd_mul_left _ _
  refine ⟨(?_ : IsUnit (kummerCocycle₃ g)).unit, by rw [((fl1 (p := p)).kum g).1, mul_comm]; rfl⟩
  refine isUnit_iff_dvd_one.2 (((fl1 (p := p)).dvd _ _).2 ?_)
  simp [nF, ((fl1 (p := p)).kum g).2]
theorem xi_σ (g : Γ p) : Associated (xi p) (σA g (xi p)) := by
  refine ((ai (p := p)).gen _ ?_ ?_).symm
  · rw [θ_σA, show θ p (xi p) = 0 from by
      rw [← RingHom.mem_ker, (ai (p := p)).ker]; exact mem_span_singleton_self _, map_zero]
  · have : (σA g (xi p)).coeff 0 = - σF g (pb p) := by
      change σF g (WittVector.constantCoeff (xi p)) = _
      rw [xi, map_sub, map_natCast, CharP.cast_eq_zero, zero_sub, map_neg]; rfl
    rw [this, (fl1 (p := p)).neg, nF, untilt_σF, (fl1 (p := p)).pb]; simp
def σM (g : Γ p) : AmaxRing p →+* AmaxRing p := Pf.mM (B := Pf.O p) (C := Pf.O p) (σF g) fun x hx => by
  exact mem_span_singleton.2 ((associated_pb_galois_pb g).dvd.trans (map_dvd (σF g) (mem_span_singleton.1 hx)))

def opaqueCopy {α : Type} (a : α) : α := Classical.choose (⟨a, rfl⟩ : ∃ b, b = a)
theorem opaqueCopy_eq {α : Type} (a : α) : opaqueCopy a = a := Classical.choose_spec (⟨a, rfl⟩ : ∃ b, b = a)
@[reducible] def Pf.tw (B : Pf p) (g : Γ p) : Pf p where
  T := B.T
  s := B.s.comp (opaqueCopy (σF g))
  perf := B.perf
  tI := B.tI
  htI := by
    rw [B.htI, opaqueCopy_eq]
    exact le_antisymm (span_singleton_le_span_singleton.2 (map_dvd B.s (associated_pb_galois_pb g).symm.dvd))
      (span_singleton_le_span_singleton.2 (map_dvd B.s (associated_pb_galois_pb g).dvd))
theorem IsTotallyDisconnectedPair.assoc {R : Type} [CommRing R] {w w' : R} (h : Associated w w') (t : IsTotallyDisconnectedPair w) : IsTotallyDisconnectedPair w' := by
  obtain ⟨u, rfl⟩ := h
  refine ⟨fun x hx => by
    have := t.1 (u * x) (by rw [← mul_assoc, hx])
    simpa using this, fun f g k hk => t.2 f g k ?_⟩
  rw [mul_pow, ← Units.val_pow_eq_pow_val] at hk
  exact Units.dvd_mul_right.1 hk
@[reducible] def PerfectTestObject.tw (c : PerfectTestObject p) (g : Γ p) : PerfectTestObject p where
  toPf := c.toPf.tw g
  tp := ⟨c.tp.cpl, c.tp.td.assoc (by
    change Associated _ (c.s (opaqueCopy (σF g) _)); rw [opaqueCopy_eq]; exact (associated_pb_galois_pb g).map c.s), c.tp.aic⟩
  A := c.A
  θ := c.θ
  surj := c.surj
  ker := by
    have e : WittVector.map (c.s.comp (σF g)) (xi p) = WittVector.map c.s (σA g (xi p)) :=
      WittVector.ext fun _ => rfl
    refine c.ker.trans ?_
    change _ = span {WittVector.map (c.s.comp (opaqueCopy (σF g))) (xi p)}
    rw [opaqueCopy_eq, e]
    exact le_antisymm (span_singleton_le_span_singleton.2 (map_dvd _ (xi_σ g).symm.dvd))
      (span_singleton_le_span_singleton.2 (map_dvd _ (xi_σ g).dvd))
  o := c.o.comp (opaqueCopy (σO g))
  ho := by
    ext x
    change c.o (opaqueCopy (σO g) (PadicHodge.θ p x)) = c.θ (WittVector.map (c.s.comp (opaqueCopy (σF g))) x)
    rw [opaqueCopy_eq, opaqueCopy_eq, ← θ_σA]
    exact (RingHom.congr_fun c.ho _).trans (congrArg c.θ (WittVector.ext fun _ => rfl))
theorem PerfectTestObject.Hom.ho {c c' : PerfectTestObject p} (a : c ⟶ c') : a.g.comp c.o = c'.o := by
  ext x
  obtain ⟨y, rfl⟩ := (ai (p := p)).surj x
  have h1 := RingHom.congr_fun c.ho y
  have h2 := RingHom.congr_fun c'.ho y
  have h3 := RingHom.congr_fun a.hθ (WittVector.map c.s y)
  simp only [RingHom.comp_apply] at *
  rw [h1, h2, h3]
  exact congrArg c'.θ (WittVector.ext fun _ => RingHom.congr_fun a.f.hs _)
@[reducible] def twF (g : Γ p) : PerfectTestObject p ⥤ PerfectTestObject p where
  obj c := c.tw g
  map a := ⟨⟨a.f.f, by change a.f.f.comp (RingHom.comp _ _) = _; rw [← RingHom.comp_assoc, a.f.hs]⟩,
    a.g, a.hθ⟩
def pt {R₀ : Type} [CommRing R₀] (ι : R₀ →+* PadicComplexIntegers₃ p) {X : Scheme.{0}}
    (f : X ⟶ Spec (CommRingCat.of R₀)) : PerfectTestObject p ⥤ Type where
  obj c := {x : Spec (CommRingCat.of c.A) ⟶ X // x ≫ f = Spec.map (CommRingCat.ofHom (c.o.comp ι))}
  map a := TypeCat.ofHom fun x => ⟨Spec.map (CommRingCat.ofHom a.g) ≫ x.1, by
    rw [Category.assoc, x.2, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← RingHom.comp_assoc,
      PerfectTestObject.Hom.ho]⟩
  map_id c := by ext x; exact (by change Spec.map (𝟙 _) ≫ _ = _; simp)
  map_comp a b := by
    ext x
    change Spec.map (CommRingCat.ofHom a.g ≫ CommRingCat.ofHom b.g) ≫ _ = _
    rw [Spec.map_comp, Category.assoc]; rfl
variable (p) in
def Lam (n : ℕ) : PerfectTestObject p ⥤ ModuleCat.{0} ℤ_[p] :=
  letI : Algebra ℤ_[p] (ZMod (p ^ n)) := (PadicInt.toZModPow n).toAlgebra
  { obj c := ModuleCat.of _ (LocallyConstant (PrimeSpectrum c.A) (ZMod (p ^ n)))
    map a := ModuleCat.ofHom (LocallyConstant.comapₗ ℤ_[p] ⟨_, PrimeSpectrum.continuous_comap a.g⟩)
    map_id _ := by ext; rfl
    map_comp _ _ := by ext; rfl }
end
end PerfectRingCohomology
end
section

open CategoryTheory Ideal PadicHodge AlgebraicGeometry

namespace PerfectRingCohomology
noncomputable section
variable {p : ℕ} [Fact p.Prime]
structure IsAdicTotallyDisconnectedClosed {R : Type} [CommRing R] (w : R) : Prop where
  cpl : IsAdicComplete (span {w}) R
  td : IsTotallyDisconnectedPair w
  aic : IsAbsolutelyIntegrallyClosed₂ R
def IsExchangeRing (R : Type) [CommRing R] : Prop :=
  ∀ x : R, ∃ e, IsIdempotentElem e ∧ x ∣ e ∧ 1 - x ∣ 1 - e
abbrev Pf.t (B : Pf p) : B.T := B.s (pb p)
theorem Pf.p_zero (B : Pf p) : (p : B.T) = 0 := by
  rw [← map_natCast B.s, CharP.cast_eq_zero, map_zero]
def Pf.frob (B : Pf p) : B.T ≃+* B.T := RingEquiv.ofBijective
  ({ toFun := fun x => x ^ p
     map_one' := one_pow _
     map_mul' := fun _ _ => mul_pow _ _ _
     map_zero' := zero_pow (Fact.out : p.Prime).ne_zero
     map_add' := fun x y => by
      obtain ⟨r, h⟩ := exists_add_pow_prime_eq (Fact.out : p.Prime) x y
      rw [h, B.p_zero]; ring } : B.T →+* B.T) B.perf
def Pf.rt (B : Pf p) (n : ℕ) : B.T →+* B.T := B.frob.symm.toRingHom ^ n
def Pf.Φ (B : Pf p) : WittVector p B.T →+* WittVector p B.T := WittVector.map B.frob.toRingHom
def PerfectTestObject.sh (c : PerfectTestObject p) : c.T →* c.A := c.θ.toMonoidHom.comp (WittVector.teichmuller p)
def PerfectTestObject.Near (c : PerfectTestObject p) {S : Type} [CommRing S] (π : WittVector p c.T →+* S)
    (q : PrimeSpectrum c.A) (x z : S) : Prop := ∃ e : c.T, IsIdempotentElem e ∧ c.sh e ∉ q.asIdeal ∧
  π (WittVector.teichmuller p e) * x = π (WittVector.teichmuller p e) * z
def PerfectTestObject.lc (c : PerfectTestObject p) {S : Type} [CommRing S] (π : WittVector p c.T →+* S) {ι : Type} (z : ι → S)
    (f : LocallyConstant (PrimeSpectrum c.A) ι) : S :=
  Classical.epsilon fun x => ∀ q, c.Near π q x (z (f q))
def PerfectTestObject.Hom.lc {c c' : PerfectTestObject p} (a : c ⟶ c') {ι : Type} (f : LocallyConstant (PrimeSpectrum c.A) ι) :
    LocallyConstant (PrimeSpectrum c'.A) ι :=
  f.comap ⟨PrimeSpectrum.comap a.g, PrimeSpectrum.continuous_comap a.g⟩
abbrev Pf.c0 (B : Pf p) : WittVector p B.T →+* B.T := WittVector.constantCoeff

namespace T
variable (p)
def Untilt : Prop := ∀ B : Pf p, B.IsCompleteTotallyDisconnectedAIC → ∃ c : PerfectTestObject p, c.toPf = B
structure Basic (c : PerfectTestObject p) : Prop where
  tz : IsAdicTotallyDisconnectedClosed (p : c.A)
  modp : ∃ ρ : c.A →+* c.T ⧸ c.tI, Function.Surjective ρ ∧ RingHom.ker ρ = span {(p : c.A)} ∧
    ∀ x, ρ (c.θ x) = Ideal.Quotient.mk _ (x.coeff 0)
  sh_t : c.sh c.t = p
  sh_s : ∀ x, c.sh (c.s x) = c.o x.untilt
  seq : ∀ u : ℕ → c.A, (∀ n, u (n + 1) ^ p = u n) → ∃! τ, ∀ n, c.sh (c.rt n τ) = u n
  sh_surj : Function.Surjective c.sh
  sh_unit : ∀ τ, IsUnit (c.sh τ) ↔ IsUnit τ
  adj : ∀ (B : Pf p) (g : WittVector p B.T →+* c.A),
    ∃! f : B.T →+* c.T, c.θ.comp (WittVector.map f) = g
  adj' : ∀ (B : Pf p) (g : WittVector p B.T →+* c.A),
    g.comp (WittVector.map B.s) = c.o.comp (θ p) →
    ∃! f : B ⟶ c.toPf, c.θ.comp (WittVector.map f.f) = g
  full : ∀ (c' : PerfectTestObject p) (f : c.toPf ⟶ c'.toPf), ∃! a : c ⟶ c', a.f = f
  full' : ∀ (c' : PerfectTestObject p) (g : c.A →+* c'.A), g.comp c.o = c'.o → ∃! a : c ⟶ c', a.g = g
  hom_o : ∀ (c' : PerfectTestObject p) (a : c ⟶ c'), a.g.comp c.o = c'.o
  hom_sh : ∀ (c' : PerfectTestObject p) (a : c ⟶ c') x, a.g (c.sh x) = c'.sh (a.f.f x)
  idem : ∀ e : c.A, IsIdempotentElem e → ∃! ε, IsIdempotentElem ε ∧ c.sh ε = e
  sh_one_sub : ∀ ε, IsIdempotentElem ε → c.sh (1 - ε) = 1 - c.sh ε
structure Gen {R : Type} [CommRing R] (w : R) : Prop where
  exch : IsExchangeRing R
  idem_mod : ∀ (S : Type) [CommRing S] (π : R →+* S), Function.Surjective π →
    RingHom.ker π ≤ span {w} → ∀ e, IsIdempotentElem e → ∃! ε, IsIdempotentElem ε ∧ π ε = e
  loc : ∀ (S : Type) [CommRing S] [Algebra R S] [IsLocalization.Away w S],
    IsExchangeRing S ∧ IsAbsolutelyIntegrallyClosed₂ S ∧ IsIntegrallyClosedIn R S ∧
    ∀ e : S, IsIdempotentElem e → ∃! ε, IsIdempotentElem ε ∧ algebraMap R S ε = e
  cov : ∀ (ι : Type) (V : ι → TopologicalSpace.Opens (PrimeSpectrum R)),
    (∀ q : PrimeSpectrum R, w ∈ q.asIdeal → ∃ i, q ∈ V i) →
    ∃ (n : ℕ) (e : Fin n → R) (k : Fin n → ι), CompleteOrthogonalIdempotents e ∧
      ∀ j, PrimeSpectrum.basicOpen (e j) ≤ V (k j)
  cov' : ∀ (X : Scheme.{0}) (x : Spec (.of R) ⟶ X) (ι : Type) (U : ι → X.Opens),
    (∀ q : PrimeSpectrum R, w ∈ q.asIdeal → ∃ i, x q ∈ U i) →
    ∃ (n : ℕ) (e : Fin n → R) (k : Fin n → ι), CompleteOrthogonalIdempotents e ∧
      ∀ j (S : CommRingCat.{0}) (g : .of R ⟶ S), IsUnit (g (e j)) →
        ∃ y : Spec S ⟶ U (k j), y ≫ (U (k j)).ι = Spec.map g ≫ x
  sol : ∀ (ι : Type) [Fintype ι] (z : ι → R) (N : ℕ), (∀ i j, i ≠ j → z i - z j ∣ w ^ N) →
    ∀ x, ∏ i, (x - z i) = 0 → ∃ e : ι → R, CompleteOrthogonalIdempotents e ∧ x = ∑ i, e i * z i
structure Split (R : Type) [CommRing R] : Prop where
  unit : ∀ (ι : Type) [Fintype ι] (f : ι → R), span (Set.range f) = ⊤ →
    ∃ e : ι → R, CompleteOrthogonalIdempotents e ∧ ∀ i, f i ∣ e i
  sec : ∀ (S : Type) [CommRing S] [Algebra R S] [Algebra.Etale R S],
    Function.Surjective (PrimeSpectrum.comap (algebraMap R S)) → Nonempty (S →ₐ[R] R)
  fam : ∀ (ι : Type) (U : ι → Scheme.{0}) (u : ∀ i, U i ⟶ Spec (.of R)), (∀ i, Etale (u i)) →
    (∀ q, ∃ i y, u i y = q) →
    ∃ (n : ℕ) (e : Fin n → R) (k : Fin n → ι), CompleteOrthogonalIdempotents e ∧
      ∀ j (S : CommRingCat.{0}) (g : .of R ⟶ S), IsUnit (g (e j)) →
        ∃ y : Spec S ⟶ U (k j), y ≫ u (k j) = Spec.map g
  sec' : ∀ (U : Scheme.{0}) (u : U ⟶ Spec (.of R)) [Etale u], Function.Surjective u →
    ∃ y : Spec (.of R) ⟶ U, y ≫ u = 𝟙 _
def GenAll : Prop := ∀ (R : Type) [CommRing R] (w : R), IsAdicTotallyDisconnectedClosed w → Gen w
def SplitAll : Prop := ∀ (R : Type) [CommRing R], IsExchangeRing R → IsAbsolutelyIntegrallyClosed₂ R → Split R
structure LC (c : PerfectTestObject p) : Prop where
  spec : ∀ (S : Type) [CommRing S] (π : WittVector p c.T →+* S) (ι : Type) (z : ι → S) f q,
    c.Near π q (c.lc π z f) (z (f q))
  ext : ∀ (S : Type) [CommRing S] (π : WittVector p c.T →+* S) (x y : S),
    (∀ q, c.Near π q x y) → x = y
  hom : ∀ (S : Type) [CommRing S] (π : WittVector p c.T →+* S) (Λ : Type) [CommRing Λ] (z : Λ →+* S),
    ∃ l : LocallyConstant (PrimeSpectrum c.A) Λ →+* S, ∀ f, l f = c.lc π z f
  monoidHomCondition : ∀ (S : Type) [CommRing S] (π : WittVector p c.T →+* S) (Λ : Type) [AddMonoid Λ] (z : Λ → S),
    z 0 = 1 → (∀ a b, z (a + b) = z a * z b) →
    c.lc π z 0 = 1 ∧ ∀ f g, c.lc π z (f + g) = c.lc π z f * c.lc π z g
  nat : ∀ (c' : PerfectTestObject p) (a : c ⟶ c') (S S' : Type) [CommRing S] [CommRing S']
    (π : WittVector p c.T →+* S) (π' : WittVector p c'.T →+* S') (b : S →+* S'),
    b.comp π = π'.comp (WittVector.map a.f.f) → ∀ (ι : Type) (z : ι → S) f,
    b (c.lc π z f) = c'.lc π' (b ∘ z) (a.lc f)
  mu : ∀ (n : ℕ) (ζ : PadicComplexIntegers₃ p), IsPrimitiveRoot ζ (p ^ n) → ∀ η : c.A, η ^ p ^ n = 1 →
    ∃! f, c.lc c.θ (fun a : ZMod (p ^ n) => c.o ζ ^ a.val) f = η
  mu' : ∀ (n : ℕ) (ζ : PadicComplexIntegers₃ p), IsPrimitiveRoot ζ (p ^ n) →
    ∀ f, c.lc c.θ (fun a : ZMod (p ^ n) => c.o ζ ^ a.val) f ^ p ^ n = 1
structure ArtinSchreierConditions (B : Pf p) : Prop where
  onto : ∀ a b : B.T, ∃ y, y ^ p - a * y = b
  fix : ∀ (k : ℕ) (y : B.T), y ^ p = B.t ^ (k * (p - 1)) * y → ∃ z, z ^ p = z ∧ y = B.t ^ k * z
  lift : ∀ y : B.T, B.t ∣ y ^ p - y → ∃! z, z ^ p = z ∧ B.t ∣ z - y
  ontoW : ∀ x, ∃ y, y - B.Φ y = x
structure Ker (c : PerfectTestObject p) : Prop where
  kerT : ∀ z : ZMod p →+* c.T, Function.Injective (c.lc c.c0 z) ∧
    ∀ y, y ^ p = y ↔ ∃ f, c.lc c.c0 z f = y
  kerTt : ∀ z : ZMod p →+* c.T ⧸ c.tI,
    Function.Injective (c.lc ((Ideal.Quotient.mk c.tI).comp c.c0) z) ∧
    ∀ y, y ^ p = y ↔ ∃ f, c.lc ((Ideal.Quotient.mk c.tI).comp c.c0) z f = y
  kerW : ∀ (n : ℕ) (S : Type) [CommRing S] (π : WittVector p c.T →+* S),
    RingHom.ker π = span {(p : WittVector p c.T) ^ n} → ∀ z : ZMod (p ^ n) →+* S,
    Function.Injective (c.lc π z) ∧ ∀ y, π (c.Φ y) = π y ↔ ∃ f, c.lc π z f = π y
structure Piece : Prop where
  tp : ∀ (B C : Pf p) (f : B ⟶ C) (e : B.T), IsIdempotentElem e → Function.Surjective f.f →
    RingHom.ker f.f = span {e} → B.IsCompleteTotallyDisconnectedAIC → C.IsCompleteTotallyDisconnectedAIC
  pi : ∀ (J : Type) (B : Pf p) (C : J → Pf p) (f : ∀ j, B ⟶ C j),
    Function.Bijective (fun x j => (f j).f x) → (∀ j, (C j).IsCompleteTotallyDisconnectedAIC) → B.IsCompleteTotallyDisconnectedAIC
  ob : ∀ (c : PerfectTestObject p) (e : c.T), IsIdempotentElem e → ∃ (c' : PerfectTestObject p) (a : c ⟶ c'),
    Function.Surjective a.f.f ∧ RingHom.ker a.f.f = span {1 - e} ∧
    Function.Surjective a.g ∧ RingHom.ker a.g = span {1 - c.sh e} ∧
    ∀ (d : PerfectTestObject p) (b : c ⟶ d), b.f.f e = 1 → ∃! b' : c' ⟶ d, a ≫ b' = b
  existsCommonSource : ∀ (J : Type) (c : J → PerfectTestObject p), ∃ (c₀ : PerfectTestObject p) (a : ∀ j, c₀ ⟶ c j),
    Function.Bijective (fun x j => (a j).f.f x) ∧ Function.Bijective (fun x j => (a j).g x) ∧
    ∀ (d : PerfectTestObject p) (b : ∀ j, d ⟶ c j), ∃! b' : d ⟶ c₀, ∀ j, b' ≫ a j = b j
end T
end
end PerfectRingCohomology
end
section

open Ideal Polynomial

namespace PerfectRingCohomology.U
noncomputable section
variable {R : Type} [CommRing R]
structure IdempotentUltrafilter (R : Type) [CommRing R] where
  U : Set R
  idem : ∀ e ∈ U, IsIdempotentElem e
  one : 1 ∈ U
  mul : ∀ e ∈ U, ∀ e' ∈ U, e * e' ∈ U
  tot : ∀ e, IsIdempotentElem e → e ∈ U ∨ 1 - e ∈ U
  nz : 0 ∉ U
def IdempotentUltrafilter.of {T : Type} [CommRing T] (σ : T →* R) (h0 : σ 0 = 0)
    (h : ∀ e, IsIdempotentElem e → σ (1 - e) = 1 - σ e) (q : PrimeSpectrum R) : IdempotentUltrafilter T where
  U := {e | IsIdempotentElem e ∧ σ e ∉ q.asIdeal}
  idem _ h := h.1
  one := ⟨IsIdempotentElem.one, by rw [map_one]; exact (ne_top_iff_one _).1 q.2.ne_top⟩
  mul e a e' b := ⟨a.1.mul b.1, by rw [map_mul]; exact fun h => (q.2.mem_or_mem h).elim a.2 b.2⟩
  tot e he := by
    by_cases h1 : σ e ∈ q.asIdeal
    · refine .inr ⟨he.one_sub, fun h2 => (ne_top_iff_one _).1 q.2.ne_top ?_⟩
      rw [h e he] at h2; simpa using add_mem h1 h2
    · exact .inl ⟨he, h1⟩
  nz h := h.2 (h0 ▸ zero_mem _)
def IdempotentUltrafilter.pr (q : PrimeSpectrum R) : IdempotentUltrafilter R := IdempotentUltrafilter.of (MonoidHom.id R) rfl (fun _ _ => rfl) q
def IdempotentUltrafilter.K (u : IdempotentUltrafilter R) : Ideal R where
  carrier := {x | ∃ e ∈ u.U, e * x = 0}
  zero_mem' := ⟨1, u.one, mul_zero _⟩
  add_mem' := by
    rintro a b ⟨e, he, h⟩ ⟨e', he', h'⟩
    exact ⟨e * e', u.mul _ he _ he', by linear_combination e' * h + e * h'⟩
  smul_mem' := by
    rintro c a ⟨e, he, h⟩
    exact ⟨e, he, by rw [smul_eq_mul]; linear_combination c * h⟩
abbrev IdempotentUltrafilter.S (u : IdempotentUltrafilter R) : Type := R ⧸ u.K
abbrev IdempotentUltrafilter.π (u : IdempotentUltrafilter R) : R →+* u.S := Ideal.Quotient.mk u.K
namespace IdempotentUltrafilter
variable (u : IdempotentUltrafilter R)
theorem eq_iff {x y : R} : u.π x = u.π y ↔ ∃ e ∈ u.U, e * x = e * y := by
  rw [Ideal.Quotient.eq]
  exact exists_congr fun e => and_congr_right fun _ => by rw [mul_sub, sub_eq_zero]
theorem π_one {e : R} (h : e ∈ u.U) : u.π e = 1 :=
  u.eq_iff.2 ⟨e, h, by rw [(u.idem e h).eq, mul_one]⟩
instance : Nontrivial u.S := ⟨0, 1, fun h => by
  obtain ⟨e, he, h⟩ := (u.eq_iff (x := 0) (y := 1)).1 h
  rw [mul_zero, mul_one] at h
  exact u.nz (h ▸ he)⟩
theorem π_idem {e : R} (h : IsIdempotentElem e) : u.π e = 1 ∨ u.π e = 0 :=
  (u.tot e h).imp u.π_one fun h => by
    have := u.π_one h
    rw [map_sub, map_one] at this; linear_combination -this
theorem dvd {x y : R} (h : u.π x ∣ u.π y) : ∃ e ∈ u.U, x ∣ e * y := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
  obtain ⟨e, he, h⟩ := u.eq_iff.1 (hc.trans (map_mul _ _ _).symm)
  exact ⟨e, he, e * c, by rw [h]; ring⟩
theorem nzd {w : R} (h : ∀ x, w * x = 0 → x = 0) (x : u.S) (hx : u.π w * x = 0) : x = 0 := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨e, he, h'⟩ := (u.eq_iff (x := w * x) (y := 0)).1 hx
  exact (u.eq_iff (y := 0)).2 ⟨e, he, by rw [mul_zero]; exact h _ (by linear_combination h')⟩
theorem loc (h : IsExchangeRing R) : IsLocalRing u.S := .of_isUnit_or_isUnit_one_sub_self fun x => by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨e, he, a, b⟩ := h x
  have a' := map_dvd u.π a
  have b' := map_dvd u.π b
  rcases u.π_idem he with h | h
  · rw [h] at a'; exact .inl (isUnit_of_dvd_one a')
  · rw [map_sub, map_sub, h, map_one, sub_zero] at b'; exact .inr (isUnit_of_dvd_one b')
end IdempotentUltrafilter
theorem idem_sup {e e' : R} (h : IsIdempotentElem e) (h' : IsIdempotentElem e') :
    IsIdempotentElem (e + (1 - e) * e') := by
  unfold IsIdempotentElem at *
  linear_combination (1 - 2 * e' + e' * e') * h + (1 - e) * h'
theorem idem_ind (G : R → Prop) (h0 : G 0)
    (hs : ∀ e e', IsIdempotentElem e → IsIdempotentElem e' → G e → G e' → G (e + (1 - e) * e'))
    (hl : ∀ q : PrimeSpectrum R, ∃ e ∈ (IdempotentUltrafilter.pr q).U, G e) : G 1 := by
  let I : Ideal R :=
    { carrier := {x | ∃ e, IsIdempotentElem e ∧ G e ∧ e * x = x}
      zero_mem' := ⟨0, IsIdempotentElem.zero, h0, mul_zero _⟩
      add_mem' := by
        rintro a b ⟨e, he, g, h⟩ ⟨e', he', g', h'⟩
        refine ⟨_, idem_sup he he', hs _ _ he he' g g', ?_⟩
        linear_combination (1 - e') * h + (1 - e) * h'
      smul_mem' := by
        rintro c a ⟨e, he, g, h⟩
        exact ⟨e, he, g, by rw [smul_eq_mul]; linear_combination c * h⟩ }
  by_cases hI : I = ⊤
  · obtain ⟨e, -, g, h⟩ := (eq_top_iff_one _).1 hI
    rw [mul_one] at h; exact h ▸ g
  · obtain ⟨m, hm, le⟩ := exists_le_maximal I hI
    obtain ⟨e, he, g⟩ := hl ⟨m, hm.isPrime⟩
    exact (he.2 (le ⟨e, he.1, g, he.1⟩)).elim
theorem dvd_loc {x y : R} (h : ∀ u : IdempotentUltrafilter R, u.π x ∣ u.π y) : x ∣ y := by
  simpa using idem_ind (fun e => x ∣ e * y) (by simp)
    (fun e e' _ _ a b => by rw [add_mul, mul_assoc]; exact dvd_add a (b.mul_left _))
    fun q => (IdempotentUltrafilter.pr q).dvd (h _)
theorem orth {ι : Type} (P : ι → R → Prop)
    (hP : ∀ i e e', IsIdempotentElem e' → P i e → P i (e' * e))
    (hl : ∀ q : PrimeSpectrum R, ∃ e ∈ (IdempotentUltrafilter.pr q).U, ∃ i, P i e) :
    ∃ (n : ℕ) (e : Fin n → R) (k : Fin n → ι), CompleteOrthogonalIdempotents e ∧
      ∀ j, P (k j) (e j) := by
  have : ∃ (J : Type) (_ : Fintype J) (e : J → R) (k : J → ι), OrthogonalIdempotents e ∧
      ∑ j, e j = 1 ∧ ∀ j, P (k j) (e j) := by
    refine idem_ind (fun x => ∃ (J : Type) (_ : Fintype J) (e : J → R) (k : J → ι),
      OrthogonalIdempotents e ∧ ∑ j, e j = x ∧ ∀ j, P (k j) (e j)) ?_ ?_ fun q => ?_
    · exact ⟨Empty, inferInstance, Empty.elim, Empty.elim, ⟨fun j => j.elim, fun j => j.elim⟩,
        by simp, fun j => j.elim⟩
    · rintro x x' hx - ⟨J, _, e, k, o, s, h⟩ ⟨J', _, e', k', o', s', h'⟩
      have z : ∀ j, e j * (1 - x) = 0 := fun j => by
        rw [← s, mul_sub, mul_one, o.mul_sum_of_mem (Finset.mem_univ j), sub_self]
      refine ⟨J ⊕ J', inferInstance, Sum.elim e fun j => (1 - x) * e' j, Sum.elim k k',
        ⟨?_, ?_⟩, ?_, ?_⟩
      · rintro (j | j)
        exacts [o.idem j, hx.one_sub.mul (o'.idem j)]
      · rintro (i | i) (j | j) ne
        · exact o.ortho fun h => ne (h ▸ rfl)
        · simp only [Sum.elim_inl, Sum.elim_inr]; linear_combination e' j * z i
        · simp only [Sum.elim_inl, Sum.elim_inr]; linear_combination e' i * z j
        · have := o'.ortho (i := i) (j := j) fun h => ne (h ▸ rfl)
          simp only [Sum.elim_inr]; linear_combination (1 - x) ^ 2 * this
      · simp [Fintype.sum_sum_type, s, ← Finset.mul_sum, s']
      · rintro (j | j)
        exacts [h j, hP _ _ _ hx.one_sub (h' j)]
    · obtain ⟨e, he, i, h⟩ := hl q
      exact ⟨e, he, Unit, inferInstance, fun _ => e, fun _ => i,
        ⟨fun _ => he.1, fun _ _ h => (h rfl).elim⟩, by simp, fun _ => h⟩
  obtain ⟨J, _, e, k, o, s, h⟩ := this
  let a := (Fintype.equivFin J).symm
  exact ⟨_, e ∘ a, k ∘ a, (CompleteOrthogonalIdempotents.equiv a).2 ⟨o, s⟩, fun j => h _⟩
theorem orth' {ι : Type} [Fintype ι] (J : ι → Ideal R)
    (hl : ∀ q : PrimeSpectrum R, ∃ e ∈ (IdempotentUltrafilter.pr q).U, ∃ i, e ∈ J i) :
    ∃ e : ι → R, CompleteOrthogonalIdempotents e ∧ ∀ i, e i ∈ J i := by
  obtain ⟨e, o, s, h⟩ := idem_ind (fun x => ∃ e : ι → R, OrthogonalIdempotents e ∧ ∑ j, e j = x ∧
      ∀ i, e i ∈ J i) ⟨0, ⟨fun _ => IsIdempotentElem.zero, fun _ _ _ => by simp⟩, by simp, by simp⟩
    (by
      rintro x x' hx - ⟨e, o, s, h⟩ ⟨e', o', s', h'⟩
      have z : ∀ j, e j * (1 - x) = 0 := fun j => by
        rw [← s, mul_sub, mul_one, o.mul_sum_of_mem (Finset.mem_univ j), sub_self]
      refine ⟨fun j => e j + (1 - x) * e' j, ⟨fun j => ?_, fun i j ne => ?_⟩, ?_,
        fun j => add_mem (h j) (mul_mem_left _ _ (h' j))⟩
      · have a := (o.idem j).eq; have b := (o'.idem j).eq; have c := hx.eq
        change _ * _ = _
        linear_combination a + (1 - x) ^ 2 * b + e' j * c + 2 * e' j * z j
      · linear_combination o.ortho ne + (1 - x) ^ 2 * o'.ortho ne + e' j * z i + e' i * z j
      · simp [Finset.sum_add_distrib, s, ← Finset.mul_sum, s'])
    (fun q => by
      classical
      obtain ⟨e, he, i, h⟩ := hl q
      refine ⟨e, he, Pi.single i e, ⟨fun j => ?_, fun j k ne => ?_⟩, by simp, fun j => ?_⟩
      · by_cases a : j = i
        · subst a; simpa using he.1
        · simpa [a] using IsIdempotentElem.zero
      · by_cases a : j = i
        · subst a; simp [ne.symm]
        · simp [a]
      · by_cases a : j = i
        · subst a; simpa using h
        · simp [a])
  exact ⟨e, ⟨o, s⟩, h⟩

theorem AbsolutelyIntegrallyClosed.quot {S : Type} [CommRing S] (h : IsAbsolutelyIntegrallyClosed₂ R) (π : R →+* S) (s : Function.Surjective π) :
    IsAbsolutelyIntegrallyClosed₂ S := fun P hP hd => by
  have : Nontrivial S := by
    by_contra hn
    rw [not_nontrivial_iff_subsingleton] at hn
    rw [Subsingleton.elim P 0] at hd; simp at hd
  obtain ⟨Q, rfl, e, hQ⟩ := lifts_and_natDegree_eq_and_monic (f := π)
    ((mem_lifts P).2 (map_surjective π s P)) hP
  obtain ⟨x, hx⟩ := h Q hQ (e ▸ hd)
  exact ⟨π x, hx.map⟩
theorem AbsolutelyIntegrallyClosed.splits (h : IsAbsolutelyIntegrallyClosed₂ R) : ∀ (d : ℕ) (P : R[X]), P.Monic → P.natDegree = d →
    ∃ z : Fin d → R, P = ∏ i, (X - C (z i))
  | 0, P, m, e => ⟨Fin.elim0, by simpa using (m.natDegree_eq_zero).1 e⟩
  | d + 1, P, m, e => by
    have : Nontrivial R := by
      by_contra hn
      rw [not_nontrivial_iff_subsingleton] at hn
      rw [Subsingleton.elim P 0] at e; simp at e
    obtain ⟨x, hx⟩ := h P m (by omega)
    obtain ⟨Q, rfl⟩ := dvd_iff_isRoot.2 hx
    have mQ := (monic_X_sub_C x).of_mul_monic_left m
    rw [(monic_X_sub_C x).natDegree_mul mQ, natDegree_X_sub_C] at e
    obtain ⟨z, rfl⟩ := AbsolutelyIntegrallyClosed.splits h d Q mQ (by omega)
    exact ⟨Fin.cons x z, by rw [Fin.prod_univ_succ]; rfl⟩
end
end PerfectRingCohomology.U
end
section

open Function
universe u u' u''
namespace PerfectRingCohomology
noncomputable section
variable {R : Type} [CommRing R] {R' : Type} [CommRing R'] {R'' : Type} [CommRing R'']
def IsoUpS {σ : R →+* R'} {N N' : Type*} [AddCommGroup N] [Module R N] [AddCommGroup N']
    [Module R' N'] (c : R) (f : N →ₛₗ[σ] N') : Prop :=
  (∀ y, f y = 0 → c • y = 0) ∧ ∀ z, ∃ y, f y = σ c • z
theorem isoUpS_iff {N N' : Type*} [AddCommGroup N] [Module R N] [AddCommGroup N'] [Module R N']
    (c : R) (f : N →ₗ[R] N') : IsoUpS c f ↔ IsoUp c f := Iff.rfl
theorem isoUpS_one {σ : R →+* R'} {N N' : Type*} [AddCommGroup N] [Module R N] [AddCommGroup N']
    [Module R' N'] (f : N →ₛₗ[σ] N') : IsoUpS 1 f ↔ Bijective f := by
  simp only [IsoUpS, one_smul, map_one, Bijective, injective_iff_map_eq_zero, Surjective]

structure Cx (R : Type) [CommRing R] where
  X : ℕ → Type u
  [ag : ∀ n, AddCommGroup (X n)]
  [md : ∀ n, Module R (X n)]
  d : ∀ n, X n →ₗ[R] X (n + 1)
  dd : ∀ n x, d (n + 1) (d n x) = 0
attribute [instance] Cx.ag Cx.md
namespace Cx
variable (K : Cx.{u} R) {K' : Cx.{u'} R'} {K'' : Cx.{u''} R''}
abbrev Z (n : ℕ) : Submodule R (K.X n) := LinearMap.ker (K.d n)
def B : ∀ n, Submodule R (K.X n)
  | 0 => ⊥
  | n + 1 => LinearMap.range (K.d n)
abbrev H (n : ℕ) : Type u := K.Z n ⧸ (K.B n).submoduleOf (K.Z n)
abbrev cl (n : ℕ) : K.Z n →ₗ[R] K.H n := Submodule.mkQ _
theorem cl_eq_zero {n : ℕ} (z : K.Z n) : K.cl n z = 0 ↔ z.1 ∈ K.B n :=
  Submodule.Quotient.mk_eq_zero _
theorem cl_surj (n : ℕ) : Surjective (K.cl n) := Submodule.mkQ_surjective _
theorem B_le (n : ℕ) : K.B n ≤ K.Z n := by
  cases n with
  | zero => exact bot_le
  | succ n => rintro _ ⟨x, rfl⟩; exact K.dd n x
structure Hom (σ : R →+* R') (K : Cx.{u} R) (K' : Cx.{u'} R') where
  f : ∀ n, K.X n →ₛₗ[σ] K'.X n
  comm : ∀ n x, f (n + 1) (K.d n x) = K'.d n (f n x)
variable {K} {σ : R →+* R'}
def Hom.z (φ : Hom σ K K') (n : ℕ) : K.Z n →ₛₗ[σ] K'.Z n :=
  ((φ.f n).domRestrict _).codRestrict _ fun x => by
    have : K.d n x.1 = 0 := x.2
    change K'.d n (φ.f n x.1) = 0
    rw [← φ.comm, this, map_zero]
theorem Hom.mem_B (φ : Hom σ K K') {n : ℕ} {x : K.X n} (h : x ∈ K.B n) : φ.f n x ∈ K'.B n := by
  cases n with
  | zero => rw [show x = 0 from h, map_zero]; exact zero_mem _
  | succ n => obtain ⟨y, rfl⟩ := h; exact ⟨_, (φ.comm n y).symm⟩
def Hom.H (φ : Hom σ K K') (n : ℕ) : K.H n →ₛₗ[σ] K'.H n :=
  Submodule.mapQ _ _ (φ.z n) fun _ h => φ.mem_B h
theorem Hom.H_cl (φ : Hom σ K K') (n : ℕ) (z : K.Z n) : φ.H n (K.cl n z) = K'.cl n (φ.z n z) := rfl
end Cx

structure Couple (R : Type) [CommRing R] where
  E : ℕ → ℕ → Type u
  A : ℕ → ℕ → Type u
  [agE : ∀ q a, AddCommGroup (E q a)]
  [mdE : ∀ q a, Module R (E q a)]
  [agA : ∀ q a, AddCommGroup (A q a)]
  [mdA : ∀ q a, Module R (A q a)]
  r : ∀ q a, E q a →ₗ[R] A q a
  s : ∀ q a, A q a →ₗ[R] E q (a + 1)
  δ : ∀ q a, E q (a + 1) →ₗ[R] E (q + 1) a
  exA : ∀ q a, Exact (r q a) (s q a)
  exS : ∀ q a, Exact (s q a) (δ q a)
  exD : ∀ q a, Exact (δ q a) (r (q + 1) a)
  inj : ∀ a, Injective (r 0 a)
attribute [instance] Couple.agE Couple.mdE Couple.agA Couple.mdA
namespace Couple
variable (K : Couple.{u} R) {K' : Couple.{u'} R'} {K'' : Couple.{u''} R''}
def row (q : ℕ) : Cx.{u} R where
  X a := K.A q a
  d a := K.r q (a + 1) ∘ₗ K.s q a
  dd _ _ := by
    change K.r _ _ (K.s _ _ (K.r _ _ _)) = 0
    rw [(K.exA _ _).apply_apply_eq_zero, map_zero]
def D : ∀ (a q n : ℕ), q + a = n → (K.E q a →ₗ[R] K.E n 0)
  | 0, _, _, h => h ▸ LinearMap.id
  | a + 1, q, n, h => D a (q + 1) n (by omega) ∘ₗ K.δ q a
def B (q : ℕ) : ∀ a, Submodule R (K.E q a)
  | 0 => ⊥
  | a + 1 => LinearMap.range (K.s q a)
def rz (q a : ℕ) : K.E q a →ₗ[R] (K.row q).Z a := (K.r q a).codRestrict _ fun x => by
  change K.r _ _ (K.s _ _ (K.r _ _ _)) = 0
  rw [(K.exA _ _).apply_apply_eq_zero, map_zero]
def cyc (a : ℕ) : K.E 0 a ≃ₗ[R] (K.row 0).Z a := LinearEquiv.ofBijective (K.rz 0 a)
  ⟨fun _ _ h => K.inj a (congrArg Subtype.val h), fun z => by
    obtain ⟨e, he⟩ := (K.exA 0 a z.1).1 (K.inj (a + 1) (z.2.trans (map_zero _).symm))
    exact ⟨e, Subtype.ext he⟩⟩
theorem D_B {a q n : ℕ} (h : q + a = n) {x : K.E q a} (hx : x ∈ K.B q a) : K.D a q n h x = 0 := by
  cases a with
  | zero => rw [show x = 0 from hx, map_zero]
  | succ a =>
    obtain ⟨y, rfl⟩ := hx
    change K.D a _ _ _ (K.δ _ _ (K.s _ _ y)) = 0
    rw [(K.exS _ _).apply_apply_eq_zero, map_zero]
def edge (a : ℕ) : (K.row 0).H a →ₗ[R] K.E a 0 :=
  Submodule.liftQ _ (K.D a 0 a (zero_add a) ∘ₗ (K.cyc a).symm.toLinearMap) fun z hz => by
    obtain ⟨e, rfl⟩ := (K.cyc a).surjective z
    change K.D a 0 a _ ((K.cyc a).symm (K.cyc a e)) = 0
    rw [LinearEquiv.symm_apply_apply]
    refine K.D_B _ ?_
    cases a with
    | zero => exact K.inj 0 ((show K.r 0 0 e = 0 from hz).trans (map_zero _).symm)
    | succ a => obtain ⟨y, hy⟩ := hz; exact ⟨y, K.inj _ hy⟩
theorem edge_cl (a : ℕ) (e : K.E 0 a) :
    K.edge a ((K.row 0).cl a (K.rz 0 a e)) = K.D a 0 a (zero_add a) e :=
  congrArg (K.D a 0 a (zero_add a)) ((K.cyc a).symm_apply_apply e)
structure Hom (σ : R →+* R') (K : Couple.{u} R) (K' : Couple.{u'} R') where
  e : ∀ q a, K.E q a →ₛₗ[σ] K'.E q a
  f : ∀ q a, K.A q a →ₛₗ[σ] K'.A q a
  hr : ∀ q a x, f q a (K.r q a x) = K'.r q a (e q a x)
  hs : ∀ q a x, e q (a + 1) (K.s q a x) = K'.s q a (f q a x)
  hδ : ∀ q a x, e (q + 1) a (K.δ q a x) = K'.δ q a (e q (a + 1) x)
variable {K} {σ : R →+* R'} {σ' : R' →+* R''} {σ'' : R →+* R''}
def Hom.comp [RingHomCompTriple σ σ' σ''] (φ : Hom σ K K') (ψ : Hom σ' K' K'') : Hom σ'' K K'' where
  e q a := (ψ.e q a).comp (φ.e q a)
  f q a := (ψ.f q a).comp (φ.f q a)
  hr q a x := by simp [φ.hr, ψ.hr]
  hs q a x := by simp [φ.hs, ψ.hs]
  hδ q a x := by simp [φ.hδ, ψ.hδ]
def Hom.row (φ : Hom σ K K') (q : ℕ) : Cx.Hom σ (K.row q) (K'.row q) where
  f a := φ.f q a
  comm a x := (φ.hr _ _ _).trans (congrArg _ (φ.hs _ _ _))
theorem Hom.D (φ : Hom σ K K') (a : ℕ) : ∀ q n (h : q + a = n) x,
    φ.e n 0 (K.D a q n h x) = K'.D a q n h (φ.e q a x) := by
  induction a with
  | zero => rintro q _ rfl x; rfl
  | succ a ih => intro q n h x; exact (ih _ _ _ _).trans (congrArg _ (φ.hδ _ _ _))
theorem Hom.edge (φ : Hom σ K K') (a : ℕ) (x : (K.row 0).H a) :
    φ.e a 0 (K.edge a x) = K'.edge a ((φ.row 0).H a x) := by
  obtain ⟨z, rfl⟩ := (K.row 0).cl_surj a x
  obtain ⟨e, rfl⟩ := (K.cyc a).surjective z
  refine (congrArg _ (K.edge_cl a e)).trans ((φ.D _ _ _ _ _).trans ?_)
  rw [← K'.edge_cl]
  exact congrArg (fun z => K'.edge a ((K'.row 0).cl a z)) (Subtype.ext (φ.hr _ _ _).symm)
section
open TensorProduct
variable (K) (S : Type) [CommRing S] [Algebra R S] (M : Type) [AddCommGroup M] [Module R M]
  [Module S M] [IsScalarTower R S M] [Module.Flat R M]
def tensor : Couple.{u} S where
  E q a := M ⊗[R] K.E q a
  A q a := M ⊗[R] K.A q a
  r q a := AlgebraTensorModule.lTensor S M (K.r q a)
  s q a := AlgebraTensorModule.lTensor S M (K.s q a)
  δ q a := AlgebraTensorModule.lTensor S M (K.δ q a)
  exA q a := Module.Flat.lTensor_exact M (K.exA q a)
  exS q a := Module.Flat.lTensor_exact M (K.exS q a)
  exD q a := Module.Flat.lTensor_exact M (K.exD q a)
  inj a := Module.Flat.lTensor_preserves_injective_linearMap _ (K.inj a)
end
end Couple

def semilinearExtend {S : Type} [CommRing S] [Algebra R S] {N N' : Type*} [AddCommGroup N] [Module R N]
    [AddCommGroup N'] [Module S N'] (f : N →ₛₗ[algebraMap R S] N') :
    TensorProduct R S N →ₗ[S] N' where
  toFun := TensorProduct.liftAddHom
    (AddMonoidHom.mk' (fun s => AddMonoidHom.mk' (fun x => s • f x) (by simp))
      (fun s t => by ext x; simp [add_smul]))
    (fun r s x => by simp [Algebra.smul_def, mul_smul, smul_comm s])
  map_add' := map_add _
  map_smul' s x := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul t x => simp [TensorProduct.smul_tmul', mul_smul]
    | add x y a b => simp only [smul_add, map_add, a, b]
theorem semilinearExtend_tmul {S : Type} [CommRing S] [Algebra R S] {N N' : Type*} [AddCommGroup N] [Module R N]
    [AddCommGroup N'] [Module S N'] (f : N →ₛₗ[algebraMap R S] N') (s : S) (x : N) :
    semilinearExtend f (s ⊗ₜ x) = s • f x := rfl
theorem semilinearExtend_comm {S : Type} [CommRing S] [Algebra R S] {N N' L L' : Type*} [AddCommGroup N]
    [Module R N] [AddCommGroup N'] [Module S N'] [AddCommGroup L] [Module R L] [AddCommGroup L']
    [Module S L'] {f : N →ₛₗ[algebraMap R S] N'} {f' : L →ₛₗ[algebraMap R S] L'} {g : N →ₗ[R] L}
    {g' : N' →ₗ[S] L'} (h : ∀ x, f' (g x) = g' (f x)) (x) :
    semilinearExtend f' (TensorProduct.AlgebraTensorModule.lTensor S S g x) = g' (semilinearExtend f x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul t x => exact (congrArg (t • ·) (h x)).trans (map_smul _ _ _).symm
  | add x y a b => simp only [map_add, a, b]
def Couple.Hom.ext {S : Type} [CommRing S] [Algebra R S] [Module.Flat R S] {K : Couple.{u} R}
    {K' : Couple.{u'} S} (φ : Couple.Hom (algebraMap R S) K K') :
    Couple.Hom (RingHom.id S) (K.tensor S S) K' where
  e q a := semilinearExtend (φ.e q a)
  f q a := semilinearExtend (φ.f q a)
  hr q a := semilinearExtend_comm (φ.hr q a)
  hs q a := semilinearExtend_comm (φ.hs q a)
  hδ q a := semilinearExtend_comm (φ.hδ q a)

structure Serre (R : Type) [CommRing R] where
  P : ∀ (N : Type u) [AddCommGroup N] [Module R N], Prop
  zero : ∀ (N : Type u) [AddCommGroup N] [Module R N], Subsingleton N → P N
  ext : ∀ {N₁ N₂ N₃ : Type u} [AddCommGroup N₁] [Module R N₁] [AddCommGroup N₂] [Module R N₂]
    [AddCommGroup N₃] [Module R N₃] (f : N₁ →ₗ[R] N₂) (g : N₂ →ₗ[R] N₃),
    Exact f g → P N₁ → P N₃ → P N₂
end
end PerfectRingCohomology
end
section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Function
namespace PerfectRingCohomology
noncomputable section
variable {C : Type 1} [Category.{0} C] {C' : Type 1} [Category.{0} C']
variable {R : Type} [CommRing R] {R' : Type} [CommRing R']
theorem exact_iff_app (S : ShortComplex (Fab C)) :
    S.Exact ↔ ∀ c y, S.g.app c y = 0 → ∃ x, S.f.app c x = y := by
  refine ⟨fun h c => (ShortComplex.ab_exact_iff _).1 (h.map ((evaluation _ _).obj c)), fun h => ?_⟩
  rw [ShortComplex.exact_iff_isZero_homology]
  refine Functor.isZero _ fun c => IsZero.of_iso ?_ (S.mapHomologyIso ((evaluation _ _).obj c)).symm
  rw [← ShortComplex.exact_iff_isZero_homology]
  exact (ShortComplex.ab_exact_iff _).2 (h c)
theorem mono_iff_app {P₁ P₂ : Fab C} (f : P₁ ⟶ P₂) : Mono f ↔ ∀ c, Injective (f.app c) := by
  rw [NatTrans.mono_iff_mono_app]; exact forall_congr' fun c => AddCommGrpCat.mono_iff_injective _
theorem epi_iff_app {P₁ P₂ : Fab C} (f : P₁ ⟶ P₂) : Epi f ↔ ∀ c, Surjective (f.app c) := by
  rw [NatTrans.epi_iff_epi_app]; exact forall_congr' fun c => AddCommGrpCat.epi_iff_surjective _
theorem shortExact_of {P₁ P₂ P₃ : Fab C} (f : P₁ ⟶ P₂) (g : P₂ ⟶ P₃) (w : f ≫ g = 0)
    (hf : ∀ c, Injective (f.app c)) (hg : ∀ c, Surjective (g.app c))
    (h : ∀ c y, g.app c y = 0 → ∃ x, f.app c x = y) : (ShortComplex.mk f g w).ShortExact :=
  { exact := (exact_iff_app _).2 h, mono_f := (mono_iff_app _).2 hf, epi_g := (epi_iff_app _).2 hg }
structure FunctorShortExact {F₁ F₂ F₃ : C ⥤ ModuleCat.{0} R} (f : F₁ ⟶ F₂) (g : F₂ ⟶ F₃) : Prop where
  inj : ∀ c, Injective (f.app c)
  ex : ∀ c, Exact (f.app c) (g.app c)
  surj : ∀ c, Surjective (g.app c)
section
variable {F₁ F₂ F₃ G₁ G₂ G₃ F : C ⥤ ModuleCat.{0} R} {f : F₁ ⟶ F₂} {g : F₂ ⟶ F₃} {P P' : Fab C}
theorem FunctorShortExact.w (h : FunctorShortExact f g) : (ab R).map f ≫ (ab R).map g = 0 := by
  ext c x; exact congrArg ULift.up ((h.ex c).apply_apply_eq_zero x.down)
theorem FunctorShortExact.se (h : FunctorShortExact f g) : (ShortComplex.mk _ _ h.w).ShortExact :=
  shortExact_of _ _ _ (fun c _ _ e => ULift.ext _ _ (h.inj c (congrArg ULift.down e)))
    (fun c y => (h.surj c y.down).elim fun x e => ⟨⟨x⟩, congrArg ULift.up e⟩)
    (fun c y e => ((h.ex c y.down).1 (congrArg ULift.down e)).elim fun x e =>
      ⟨⟨x⟩, congrArg ULift.up e⟩)
def Semi (σ : R →+* R') {F : C ⥤ ModuleCat.{0} R} {F' : C ⥤ ModuleCat.{0} R'}
    (a : (ab R).obj F ⟶ (ab R').obj F') : Prop :=
  ∀ r, (ab R).map (r • 𝟙 F) ≫ a = a ≫ (ab R').map (σ r • 𝟙 F')
def semiMk {σ : R →+* R'} {F : C ⥤ ModuleCat.{0} R} {F' : C ⥤ ModuleCat.{0} R'}
    (a : ∀ c, F.obj c →ₛₗ[σ] F'.obj c)
    (h : ∀ {c c'} (u : c ⟶ c') x, a c' (F.map u x) = F'.map u (a c x)) :
    (ab R).obj F ⟶ (ab R').obj F' where
  app c := AddCommGrpCat.ofHom (AddMonoidHom.mk' (fun x => ULift.up (a c x.down))
    fun x y => congrArg ULift.up (map_add (a c) x.down y.down))
  naturality _ _ u := by ext x; exact congrArg ULift.up (h u x.down)
theorem semiMk_semi {σ : R →+* R'} {F : C ⥤ ModuleCat.{0} R} {F' : C ⥤ ModuleCat.{0} R'}
    (a : ∀ c, F.obj c →ₛₗ[σ] F'.obj c)
    (h : ∀ {c c'} (u : c ⟶ c') x, a c' (F.map u x) = F'.map u (a c x)) : Semi σ (semiMk a h) :=
  fun r => by ext c x; exact congrArg ULift.up ((a c).map_smulₛₗ r x.down)
theorem post_post {P X Y Z : Fab C} {q : ℕ} (x : Ext.{2} P X q) (u : X ⟶ Y) (v : Y ⟶ Z) :
    (x.comp (Ext.mk₀ u) (add_zero q)).comp (Ext.mk₀ v) (add_zero q) =
      x.comp (Ext.mk₀ (u ≫ v)) (add_zero q) := by
  rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀]
def FunctorExtGroup.semilinearMap₂ {σ : R →+* R'} {F' : C ⥤ ModuleCat.{0} R'} (a : (ab R).obj F ⟶ (ab R').obj F')
    (h : Semi σ a) {q : ℕ} : FunctorExtGroup P F q →ₛₗ[σ] FunctorExtGroup P F' q where
  toFun x := Ext.comp x (Ext.mk₀ a) (add_zero q)
  map_add' x y := Ext.add_comp x y _ _
  map_smul' r x := (post_post (P := P) x _ _).trans ((congrArg (fun u => Ext.comp (X := P) x (Ext.mk₀ u)
    (add_zero q)) (h r)).trans (post_post (P := P) x _ _).symm)
theorem FunctorShortExact.nat {G₁ G₂ G₃ : C ⥤ ModuleCat.{0} R'} {f' : G₁ ⟶ G₂} {g' : G₂ ⟶ G₃}
    (h : FunctorShortExact f g) (h' : FunctorShortExact f' g') (a₁ : (ab R).obj F₁ ⟶ (ab R').obj G₁)
    (a₂ : (ab R).obj F₂ ⟶ (ab R').obj G₂) (a₃ : (ab R).obj F₃ ⟶ (ab R').obj G₃)
    (e₁ : a₁ ≫ (ab R').map f' = (ab R).map f ≫ a₂) (e₂ : a₂ ≫ (ab R').map g' = (ab R).map g ≫ a₃)
    {q : ℕ} (x : Ext.{2} P ((ab R).obj F₃) q) :
    (x.comp h.se.extClass rfl).comp (Ext.mk₀ a₁) (add_zero _) =
      (x.comp (Ext.mk₀ a₃) (add_zero _)).comp h'.se.extClass rfl := by
  rw [Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_second_deg_zero]
  exact congrArg (x.comp · rfl)
    (ShortComplex.ShortExact.extClass_naturality h.se h'.se ⟨a₁, a₂, a₃, e₁, e₂⟩)
def FunctorExtGroup.δ (h : FunctorShortExact f g) (P : Fab C) (q : ℕ) : FunctorExtGroup P F₃ q →ₗ[R] FunctorExtGroup P F₁ (q + 1) where
  toFun x := Ext.comp x h.se.extClass rfl
  map_add' x y := Ext.add_comp x y _ _
  map_smul' r x := (FunctorShortExact.nat h h _ ((ab R).map (r • 𝟙 _)) _
    (by simp [← Functor.map_comp]) (by simp [← Functor.map_comp]) x).symm
theorem FunctorExtGroup.δ_nat {f' : G₁ ⟶ G₂} {g' : G₂ ⟶ G₃} (h : FunctorShortExact f g) (h' : FunctorShortExact f' g') (a₁ : F₁ ⟶ G₁)
    (a₂ : F₂ ⟶ G₂) (a₃ : F₃ ⟶ G₃) (e₁ : a₁ ≫ f' = f ≫ a₂) (e₂ : a₂ ≫ g' = g ≫ a₃) {q : ℕ}
    (x : FunctorExtGroup P F₃ q) : FunctorExtGroup.map a₁ (FunctorExtGroup.δ h P q x) = FunctorExtGroup.δ h' P q (FunctorExtGroup.map a₃ x) :=
  FunctorShortExact.nat h h' _ ((ab R).map a₂) _ (by simp only [← Functor.map_comp, e₁])
    (by simp only [← Functor.map_comp, e₂]) x
theorem FunctorExtGroup.δ_pre (h : FunctorShortExact f g) {a q n : ℕ} (e : Ext.{2} P' P a) (hn : a + q = n) (x : FunctorExtGroup P F₃ q) :
    FunctorExtGroup.δ h P' n (FunctorExtGroup.pre e hn x) = FunctorExtGroup.pre e (n := n + 1) (by omega) (FunctorExtGroup.δ h P q x) :=
  Ext.comp_assoc e x _ hn rfl (by omega)
theorem FunctorExtGroup.map_pre (u : F₁ ⟶ F₂) {a q n : ℕ} (e : Ext.{2} P' P a) (hn : a + q = n) (x : FunctorExtGroup P F₁ q) :
    FunctorExtGroup.map u (FunctorExtGroup.pre e hn x) = FunctorExtGroup.pre e hn (FunctorExtGroup.map u x) :=
  Ext.comp_assoc_of_third_deg_zero e x _ hn
theorem FunctorExtGroup.ex₂ (h : FunctorShortExact f g) (P : Fab C) (q : ℕ) : Exact (FunctorExtGroup.map (P := P) (q := q) f) (FunctorExtGroup.map g) :=
  fun x => ⟨fun e => Ext.covariant_sequence_exact₂ P h.se x e, by
    rintro ⟨y, rfl⟩
    refine (post_post (P := P) y _ _).trans ?_
    rw [h.w, Ext.mk₀_zero]; exact Ext.comp_zero _ _ _ _ _⟩
theorem FunctorExtGroup.ex₃ (h : FunctorShortExact f g) (P : Fab C) (q : ℕ) : Exact (FunctorExtGroup.map g) (FunctorExtGroup.δ h P q) :=
  fun x => ⟨fun e => Ext.covariant_sequence_exact₃ P h.se x rfl e, by
    rintro ⟨y, rfl⟩
    refine (Ext.comp_assoc_of_second_deg_zero (X := P) y _ h.se.extClass rfl).trans ?_
    exact (congrArg (Ext.comp y · rfl) h.se.comp_extClass).trans (Ext.comp_zero _ _ _ _ _)⟩
theorem FunctorExtGroup.ex₁ (h : FunctorShortExact f g) (P : Fab C) (q : ℕ) : Exact (FunctorExtGroup.δ h P q) (FunctorExtGroup.map f) :=
  fun x => ⟨fun e => Ext.covariant_sequence_exact₁ P h.se x e rfl, by
    rintro ⟨y, rfl⟩
    refine (Ext.comp_assoc_of_third_deg_zero (X := P) y h.se.extClass _ rfl).trans ?_
    exact (congrArg (Ext.comp y · rfl) h.se.extClass_comp).trans (Ext.comp_zero _ _ _ _ _)⟩
theorem FunctorExtGroup.inj₀ (h : FunctorShortExact f g) (P : Fab C) : Injective (FunctorExtGroup.map (P := P) (q := 0) f) :=
  have := h.se.mono_f; Ext.postcomp_mk₀_injective_of_mono P ((ab R).map f)
abbrev FunctorExtGroup.pb (u : P' ⟶ P) {q : ℕ} : FunctorExtGroup P F q →ₗ[R] FunctorExtGroup P' F q := FunctorExtGroup.pre (Ext.mk₀ u) (zero_add q)
theorem FunctorExtGroup.pullback_pullback₂ {P'' : Fab C} (u : P' ⟶ P) (v : P'' ⟶ P') {q : ℕ} (x : FunctorExtGroup P F q) :
    FunctorExtGroup.pb v (FunctorExtGroup.pb u x) = FunctorExtGroup.pb (v ≫ u) x := Ext.mk₀_comp_mk₀_assoc v u x
theorem FunctorExtGroup.pullback_id₂ {q : ℕ} (x : FunctorExtGroup P F q) : FunctorExtGroup.pb (𝟙 P) x = x := Ext.mk₀_id_comp x
abbrev FunctorExtGroup.δP {S : ShortComplex (Fab C)} (h : S.ShortExact) (q : ℕ) :
    FunctorExtGroup S.X₁ F q →ₗ[R] FunctorExtGroup S.X₃ F (q + 1) := FunctorExtGroup.pre h.extClass (add_comm 1 q)
variable {S : ShortComplex (Fab C)} (h : S.ShortExact) (F) (q : ℕ)
include h
theorem FunctorExtGroup.exP₂ : Exact (FunctorExtGroup.pb (F := F) (q := q) S.g) (FunctorExtGroup.pb S.f) :=
  fun x => ⟨fun e => Ext.contravariant_sequence_exact₂ h _ x e, by
    rintro ⟨y, rfl⟩
    rw [FunctorExtGroup.pullback_pullback₂, S.zero]
    exact (congrArg (Ext.comp · y (zero_add q)) (Ext.mk₀_zero _ _)).trans (Ext.zero_comp _ _ _ _ _)⟩
theorem FunctorExtGroup.exP₁ : Exact (FunctorExtGroup.pb (F := F) S.f) (FunctorExtGroup.δP h q) :=
  fun x => ⟨fun e => Ext.contravariant_sequence_exact₁ h _ x (add_comm 1 q) e, by
    rintro ⟨y, rfl⟩; exact h.extClass_comp_assoc y (h := add_comm 1 q)⟩
theorem FunctorExtGroup.exP₃ : Exact (FunctorExtGroup.δP (F := F) h q) (FunctorExtGroup.pb S.g) :=
  fun x => ⟨fun e => Ext.contravariant_sequence_exact₃ h _ x e (add_comm 1 q), by
    rintro ⟨y, rfl⟩; exact h.comp_extClass_assoc y (add_comm 1 q)⟩
theorem FunctorExtGroup.injP₀ : Injective (FunctorExtGroup.pb (F := F) (q := 0) S.g) :=
  have := h.epi_g; Ext.precomp_mk₀_injective_of_epi _ S.g
end

abbrev wh (G : C' ⥤ C) : Fab C ⥤ Fab C' := (Functor.whiskeringLeft _ _ _).obj G
def extWhiskerHom (G : C' ⥤ C) {P Y : Fab C} {q : ℕ} : Ext.{2} P Y q →+ Ext.{2} (G ⋙ P) (G ⋙ Y) q :=
  (wh G).mapExtAddHom P Y q
theorem extWhiskerHom_comp (G : C' ⥤ C) {P Y Z : Fab C} {a b n : ℕ} (x : Ext.{2} P Y a) (y : Ext.{2} Y Z b)
    (h : a + b = n) : extWhiskerHom G (x.comp y h) = (extWhiskerHom G x).comp (extWhiskerHom G y) h :=
  Ext.mapExactFunctor_comp (wh G) x y h
theorem extWhiskerHom_mk_zero (G : C' ⥤ C) {P Y : Fab C} (u : P ⟶ Y) :
    extWhiskerHom G (Ext.mk₀ u) = Ext.mk₀ (Functor.whiskerLeft G u) := Ext.mapExactFunctor_mk₀ (wh G) u
theorem extWhiskerHom_extClass (G : C' ⥤ C) {S : ShortComplex (Fab C)} (h : S.ShortExact) :
    extWhiskerHom G h.extClass = (h.map_of_exact (wh G)).extClass := Ext.mapExactFunctor_extClass (wh G) h
theorem extWhiskerHom_postcomp (G : C' ⥤ C) {P Y Z : Fab C} {a : ℕ} (x : Ext.{2} P Y a) (u : Y ⟶ Z) :
    extWhiskerHom G (x.comp (Ext.mk₀ u) (add_zero a)) =
      (extWhiskerHom G x).comp (Ext.mk₀ (Functor.whiskerLeft G u)) (add_zero a) := by
  rw [extWhiskerHom_comp, extWhiskerHom_mk_zero]
def FunctorExtGroup.res (G : C' ⥤ C) {P : Fab C} {F : C ⥤ ModuleCat.{0} R} {q : ℕ} :
    FunctorExtGroup P F q →ₗ[R] FunctorExtGroup (G ⋙ P) (G ⋙ F) q where
  toFun x := extWhiskerHom G (P := P) (Y := (ab R).obj F) x
  map_add' x y := map_add (extWhiskerHom G (P := P) (Y := (ab R).obj F)) x y
  map_smul' r x := extWhiskerHom_postcomp G (P := P) x ((ab R).map (r • 𝟙 F))
theorem FunctorExtGroup.res_pre (G : C' ⥤ C) {P P' : Fab C} {F : C ⥤ ModuleCat.{0} R} {a q n : ℕ}
    (e : Ext.{2} P' P a) (hn : a + q = n) (x : FunctorExtGroup P F q) :
    FunctorExtGroup.res G (FunctorExtGroup.pre e hn x) = FunctorExtGroup.pre (extWhiskerHom G e) hn (FunctorExtGroup.res G x) := extWhiskerHom_comp G e x hn
theorem FunctorExtGroup.res_pullback (G : C' ⥤ C) {P P' : Fab C} {F : C ⥤ ModuleCat.{0} R} {q : ℕ}
    (u : P' ⟶ P) (x : FunctorExtGroup P F q) :
    FunctorExtGroup.res G (FunctorExtGroup.pb u x) = FunctorExtGroup.pb (Functor.whiskerLeft G u) (FunctorExtGroup.res G x) := by
  rw [FunctorExtGroup.res_pre, extWhiskerHom_mk_zero]
theorem Semi.wh (G : C' ⥤ C) {F : C ⥤ ModuleCat.{0} R} {σ : R →+* R'}
    {F' : C ⥤ ModuleCat.{0} R'} {a : (ab R).obj F ⟶ (ab R').obj F'} (h : Semi σ a) :
    Semi σ (F := G ⋙ F) (F' := G ⋙ F') (Functor.whiskerLeft G a) :=
  fun r => congrArg (Functor.whiskerLeft G) (h r)
theorem FunctorExtGroup.res_semilinearMap (G : C' ⥤ C) {P : Fab C} {F : C ⥤ ModuleCat.{0} R} {σ : R →+* R'}
    {F' : C ⥤ ModuleCat.{0} R'} (a : (ab R).obj F ⟶ (ab R').obj F') (h : Semi σ a) {q : ℕ}
    (x : FunctorExtGroup P F q) : FunctorExtGroup.res G (FunctorExtGroup.semilinearMap₂ a h x) = FunctorExtGroup.semilinearMap₂ _ (h.wh G) (FunctorExtGroup.res G x) :=
  extWhiskerHom_postcomp G (P := P) x a
theorem FunctorExtGroup.res_map (G : C' ⥤ C) {P : Fab C} {F F' : C ⥤ ModuleCat.{0} R} (a : F ⟶ F') {q : ℕ}
    (x : FunctorExtGroup P F q) : FunctorExtGroup.res G (FunctorExtGroup.map a x) = FunctorExtGroup.map (Functor.whiskerLeft G a) (FunctorExtGroup.res G x) :=
  extWhiskerHom_postcomp G (P := P) x ((ab R).map a)
theorem FunctorShortExact.wh {F₁ F₂ F₃ : C ⥤ ModuleCat.{0} R} {f : F₁ ⟶ F₂} {g : F₂ ⟶ F₃} (h : FunctorShortExact f g)
    (G : C' ⥤ C) : FunctorShortExact (Functor.whiskerLeft G f) (Functor.whiskerLeft G g) :=
  ⟨fun _ => h.inj _, fun _ => h.ex _, fun _ => h.surj _⟩
theorem FunctorExtGroup.res_δ (G : C' ⥤ C) {P : Fab C} {F₁ F₂ F₃ : C ⥤ ModuleCat.{0} R} {f : F₁ ⟶ F₂}
    {g : F₂ ⟶ F₃} (h : FunctorShortExact f g) {q : ℕ} (x : FunctorExtGroup P F₃ q) :
    FunctorExtGroup.res G (FunctorExtGroup.δ h P q x) = FunctorExtGroup.δ (h.wh G) _ q (FunctorExtGroup.res G x) :=
  (extWhiskerHom_comp G (P := P) x h.se.extClass rfl).trans
    (congrArg (fun e => (extWhiskerHom G (P := P) x).comp e rfl) (extWhiskerHom_extClass G h.se))
abbrev FunctorExtGroup.hom {P : Fab C} {F : C ⥤ ModuleCat.{0} R} : FunctorExtGroup P F 0 ≃+ (P ⟶ (ab R).obj F) :=
  Ext.addEquiv₀
theorem FunctorExtGroup.proj {P : Fab C} [Projective P] {F : C ⥤ ModuleCat.{0} R} {q : ℕ}
    (x : FunctorExtGroup P F (q + 1)) : x = 0 := Ext.eq_zero_of_projective x
theorem FunctorExtGroup.smul_def {P : Fab C} {F : C ⥤ ModuleCat.{0} R} {q : ℕ} (r : R) (x : FunctorExtGroup P F q) :
    r • x = FunctorExtGroup.map (r • 𝟙 F) x := rfl
end
end PerfectRingCohomology
end
section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Function
namespace PerfectRingCohomology
noncomputable section
variable {C : Type 1} [Category.{0} C] {C' : Type 1} [Category.{0} C']
variable {R : Type} [CommRing R] {R' : Type} [CommRing R']
variable (C) in
structure Res where
  X : ℕ → Fab C
  Z : ℕ → Fab C
  π : ∀ a, X a ⟶ Z a
  ι : ∀ a, Z (a + 1) ⟶ X a
  w : ∀ a, ι a ≫ π a = 0
  ex : ∀ a, (ShortComplex.mk _ _ (w a)).ShortExact
def objectwiseKernel {P P' : Fab C} (f : P ⟶ P') : Fab C where
  obj c := AddCommGrpCat.of (f.app c).hom.ker
  map {c c'} u := AddCommGrpCat.ofHom (((P.map u).hom.comp (f.app c).hom.ker.subtype).codRestrict
    (f.app c').hom.ker fun x => by
    change f.app _ (P.map u x.1) = 0
    rw [NatTrans.naturality_apply, show f.app _ x.1 = 0 from x.2, map_zero])
  map_id c := by ext x; simp
  map_comp u v := by ext x; simp
def kerι {P P' : Fab C} (f : P ⟶ P') : objectwiseKernel f ⟶ P where
  app c := AddCommGrpCat.ofHom (f.app c).hom.ker.subtype
  naturality _ _ _ := rfl
def objectwiseKernelLift {P P' Q : Fab C} (f : P ⟶ P') (g : Q ⟶ P) (h : g ≫ f = 0) : Q ⟶ objectwiseKernel f where
  app c := AddCommGrpCat.ofHom ((g.app c).hom.codRestrict (f.app c).hom.ker fun x =>
    congrArg (fun u : Q ⟶ P' => u.app c x) h)
  naturality _ _ u := by ext x; exact Subtype.ext (NatTrans.naturality_apply g u x)
namespace Res
variable (r : Res C) {r' r'' : Res C}
def d (a : ℕ) : r.X (a + 1) ⟶ r.X a := r.π (a + 1) ≫ r.ι a
def Proj : Prop := ∀ a, Projective (r.X a)
def resolutionCouple (F : C ⥤ ModuleCat.{0} R) : Couple.{2} R where
  E q a := FunctorExtGroup (r.Z a) F q
  A q a := FunctorExtGroup (r.X a) F q
  r _ a := FunctorExtGroup.pb (r.π a)
  s _ a := FunctorExtGroup.pb (r.ι a)
  δ q a := FunctorExtGroup.δP (r.ex a) q
  exA q a := FunctorExtGroup.exP₂ F (r.ex a) q
  exS q a := FunctorExtGroup.exP₁ F (r.ex a) q
  exD q a := FunctorExtGroup.exP₃ F (r.ex a) q
  inj a := fun _ _ h => FunctorExtGroup.injP₀ F (r.ex a) h
theorem resolutionCouple_row_d (F : C ⥤ ModuleCat.{0} R) (q a : ℕ) (x : FunctorExtGroup (r.X a) F q) :
    ((r.resolutionCouple F).row q).d a x = FunctorExtGroup.pb (r.d a) x := FunctorExtGroup.pullback_pullback₂ (r.ι a) (r.π (a + 1)) x
def resolutionOfComplex (X : ℕ → Fab C) (T : Fab C) (d : ∀ a, X (a + 1) ⟶ X a) (ε : X 0 ⟶ T) (dε : d 0 ≫ ε = 0)
    (dd : ∀ a, d (a + 1) ≫ d a = 0) (hε : ∀ c, Surjective (ε.app c))
    (h0 : ∀ c y, ε.app c y = 0 → ∃ x, (d 0).app c x = y)
    (h : ∀ a c y, (d a).app c y = 0 → ∃ x, (d (a + 1)).app c x = y) : Res C where
  X := X
  Z a := match a with | 0 => T | 1 => objectwiseKernel ε | a + 2 => objectwiseKernel (d a)
  π a := match a with | 0 => ε | 1 => objectwiseKernelLift _ _ dε | a + 2 => objectwiseKernelLift _ _ (dd a)
  ι a := match a with | 0 => kerι ε | a + 1 => kerι (d a)
  w a := match a with
    | 0 => by ext c x; exact x.2
    | 1 => by ext c x; exact Subtype.ext x.2
    | a + 2 => by ext c x; exact Subtype.ext x.2
  ex a := match a with
    | 0 => shortExact_of _ _ _ (fun _ => Subtype.val_injective) hε fun _ y e => ⟨⟨y, e⟩, rfl⟩
    | 1 => shortExact_of _ _ _ (fun _ => Subtype.val_injective)
        (fun c y => (h0 c y.1 y.2).imp fun _ e => Subtype.ext e)
        fun _ y e => ⟨⟨y, congrArg Subtype.val e⟩, rfl⟩
    | a + 2 => shortExact_of _ _ _ (fun _ => Subtype.val_injective)
        (fun c y => (h a c y.1 y.2).imp fun _ e => Subtype.ext e)
        fun _ y e => ⟨⟨y, congrArg Subtype.val e⟩, rfl⟩
theorem resolutionOfComplex_d (X : ℕ → Fab C) (T d ε dε dd hε h0 h) (a : ℕ) :
    (resolutionOfComplex X T d ε dε dd hε h0 h).d a = d a := by cases a <;> rfl
def wh (G : C' ⥤ C) : Res C' where
  X a := G ⋙ r.X a
  Z a := G ⋙ r.Z a
  π a := Functor.whiskerLeft G (r.π a)
  ι a := Functor.whiskerLeft G (r.ι a)
  w a := congrArg (Functor.whiskerLeft G) (r.w a)
  ex a := (r.ex a).map_of_exact (PerfectRingCohomology.wh G)
structure Hom (r' r : Res C) where
  x : ∀ a, r'.X a ⟶ r.X a
  z : ∀ a, r'.Z a ⟶ r.Z a
  hπ : ∀ a, r'.π a ≫ z a = x a ≫ r.π a
  hι : ∀ a, z (a + 1) ≫ r.ι a = r'.ι a ≫ x a
variable {r}
def step {a : ℕ} (x : r'.X a ⟶ r.X a) (z : r'.Z a ⟶ r.Z a) (h : r'.π a ≫ z = x ≫ r.π a) :
    {l : r'.Z (a + 1) ⟶ r.Z (a + 1) // l ≫ r.ι a = r'.ι a ≫ x} :=
  have := (r.ex a).mono_f
  have e : (r'.ι a ≫ x) ≫ r.π a = 0 := by
    rw [Category.assoc, ← h, ← Category.assoc, r'.w, zero_comp]
  ⟨(r.ex a).exact.lift _ e, (r.ex a).exact.lift_f _ e⟩
def zOf (x : ∀ a, r'.X a ⟶ r.X a) (z₀ : r'.Z 0 ⟶ r.Z 0) (h₀ : r'.π 0 ≫ z₀ = x 0 ≫ r.π 0)
    (h : ∀ a, r'.d a ≫ x a = x (a + 1) ≫ r.d a) : ∀ a, {z // r'.π a ≫ z = x a ≫ r.π a}
  | 0 => ⟨z₀, h₀⟩
  | a + 1 => ⟨(step _ _ (zOf x z₀ h₀ h a).2).1, by
    have : Mono (r.ι a) := (r.ex a).mono_f
    rw [← cancel_mono (r.ι a), Category.assoc, (step _ _ _).2, ← Category.assoc, Category.assoc (x _)]
    exact h a⟩
def Hom.mk' (x : ∀ a, r'.X a ⟶ r.X a) (z₀ : r'.Z 0 ⟶ r.Z 0) (h₀ : r'.π 0 ≫ z₀ = x 0 ≫ r.π 0)
    (h : ∀ a, r'.d a ≫ x a = x (a + 1) ≫ r.d a) : Hom r' r :=
  ⟨x, fun a => (zOf x z₀ h₀ h a).1, fun a => (zOf x z₀ h₀ h a).2, fun a => (step _ _ (zOf x z₀ h₀ h a).2).2⟩
theorem Hom.mk'_z (x : ∀ a, r'.X a ⟶ r.X a) (z₀ h₀ h) : (Hom.mk' x z₀ h₀ h).z 0 = z₀ := rfl
theorem Proj.hom (hp : r'.Proj) (z₀ : r'.Z 0 ⟶ r.Z 0) : ∃ φ : Hom r' r, φ.z 0 = z₀ := by
  have e : ∀ a (z : r'.Z a ⟶ r.Z a), ∃ x, r'.π a ≫ z = x ≫ r.π a := fun a z =>
    have := hp a; have : Epi (r.π a) := (r.ex a).epi_g
    ⟨_, (Projective.factorThru_comp _ _).symm⟩
  choose x hx using e
  let z : ∀ a, r'.Z a ⟶ r.Z a := fun a => Nat.rec z₀ (fun a z => (step _ _ (hx a z)).1) a
  exact ⟨⟨fun a => x a (z a), z, fun a => hx a _, fun a => (step _ _ (hx a (z a))).2⟩, rfl⟩
def Hom.resolutionCouplePullback (φ : Hom r' r) (F : C ⥤ ModuleCat.{0} R) :
    Couple.Hom (RingHom.id R) (r.resolutionCouple F) (r'.resolutionCouple F) where
  e _ a := FunctorExtGroup.pb (φ.z a)
  f _ a := FunctorExtGroup.pb (φ.x a)
  hr _ a y := (FunctorExtGroup.pullback_pullback₂ _ _ y).trans ((congrArg (FunctorExtGroup.pb · y) (φ.hπ a).symm).trans
    (FunctorExtGroup.pullback_pullback₂ _ _ y).symm)
  hs _ a y := (FunctorExtGroup.pullback_pullback₂ _ _ y).trans ((congrArg (FunctorExtGroup.pb · y) (φ.hι a)).trans (FunctorExtGroup.pullback_pullback₂ _ _ y).symm)
  hδ q a y := by
    refine (Ext.comp_assoc _ (r.ex a).extClass y (zero_add 1) (add_comm 1 q) (by omega)).symm.trans
      (Eq.trans ?_ (Ext.comp_assoc_of_second_deg_zero (r'.ex a).extClass _ y (add_comm 1 q)))
    exact congrArg (Ext.comp · y (add_comm 1 q)) (ShortComplex.ShortExact.extClass_naturality
      (r'.ex a) (r.ex a) ⟨φ.z (a + 1), φ.x a, φ.z a, φ.hι a, (φ.hπ a).symm⟩).symm
variable (r)
def resolutionCoupleMapSemilinear {σ : R →+* R'} {F : C ⥤ ModuleCat.{0} R} {F' : C ⥤ ModuleCat.{0} R'}
    (u : (ab R).obj F ⟶ (ab R').obj F') (h : Semi σ u) : Couple.Hom σ (r.resolutionCouple F) (r.resolutionCouple F') where
  e _ _ := FunctorExtGroup.semilinearMap₂ u h
  f _ _ := FunctorExtGroup.semilinearMap₂ u h
  hr q _ y := Ext.comp_assoc_of_third_deg_zero _ y _ (zero_add q)
  hs q _ y := Ext.comp_assoc_of_third_deg_zero _ y _ (zero_add q)
  hδ q _ y := Ext.comp_assoc_of_third_deg_zero _ y _ (add_comm 1 q)
def coupleMapLinear {F F' : C ⥤ ModuleCat.{0} R} (u : F ⟶ F') :
    Couple.Hom (RingHom.id R) (r.resolutionCouple F) (r.resolutionCouple F') where
  e _ _ := FunctorExtGroup.map u
  f _ _ := FunctorExtGroup.map u
  hr _ _ y := FunctorExtGroup.map_pre u _ _ y
  hs _ _ y := FunctorExtGroup.map_pre u _ _ y
  hδ _ _ y := FunctorExtGroup.map_pre u _ _ y
def resolutionCoupleRestrict (G : C' ⥤ C) (F : C ⥤ ModuleCat.{0} R) :
    Couple.Hom (RingHom.id R) (r.resolutionCouple F) ((r.wh G).resolutionCouple (G ⋙ F)) where
  e _ _ := FunctorExtGroup.res G
  f _ _ := FunctorExtGroup.res G
  hr _ _ y := FunctorExtGroup.res_pullback G _ y
  hs _ _ y := FunctorExtGroup.res_pullback G _ y
  hδ q a y := (FunctorExtGroup.res_pre G _ _ y).trans
    (congrArg (fun e => FunctorExtGroup.pre e (add_comm 1 q) (FunctorExtGroup.res G y)) (extWhiskerHom_extClass G (r.ex a)))
end Res

variable (C R) in
structure CoRes where
  I : ℕ → C ⥤ ModuleCat.{0} R
  Z : ℕ → C ⥤ ModuleCat.{0} R
  ι : ∀ a, Z a ⟶ I a
  π : ∀ a, I a ⟶ Z (a + 1)
  ex : ∀ a, FunctorShortExact (ι a) (π a)
namespace CoRes
variable (s : CoRes C R) {s' : CoRes C R'}
def d (a : ℕ) : s.I a ⟶ s.I (a + 1) := s.π a ≫ s.ι (a + 1)
def coresolutionCouple (P : Fab C) : Couple.{2} R where
  E q a := FunctorExtGroup P (s.Z a) q
  A q a := FunctorExtGroup P (s.I a) q
  r _ a := FunctorExtGroup.map (s.ι a)
  s _ a := FunctorExtGroup.map (s.π a)
  δ q a := FunctorExtGroup.δ (s.ex a) P q
  exA q a := FunctorExtGroup.ex₂ (s.ex a) P q
  exS q a := FunctorExtGroup.ex₃ (s.ex a) P q
  exD q a := FunctorExtGroup.ex₁ (s.ex a) P q
  inj a := FunctorExtGroup.inj₀ (s.ex a) P
theorem coresolutionCouple_row_d (P : Fab C) (q a : ℕ) (x : FunctorExtGroup P (s.I a) q) :
    ((s.coresolutionCouple P).row q).d a x = FunctorExtGroup.map (s.d a) x := (FunctorExtGroup.mapA_comp _ _ x).symm
def wh (G : C' ⥤ C) : CoRes C' R :=
  ⟨fun a => G ⋙ s.I a, fun a => G ⋙ s.Z a, _, _, fun a => (s.ex a).wh G⟩
def coresolutionCoupleRestrict (G : C' ⥤ C) (P : Fab C) :
    Couple.Hom (RingHom.id R) (s.coresolutionCouple P) ((s.wh G).coresolutionCouple (G ⋙ P)) where
  e _ _ := FunctorExtGroup.res G
  f _ _ := FunctorExtGroup.res G
  hr _ _ y := FunctorExtGroup.res_map G _ y
  hs _ _ y := FunctorExtGroup.res_map G _ y
  hδ _ a y := FunctorExtGroup.res_δ G (s.ex a) y
def couplePullback {P P' : Fab C} (u : P' ⟶ P) : Couple.Hom (RingHom.id R) (s.coresolutionCouple P) (s.coresolutionCouple P') where
  e _ _ := FunctorExtGroup.pb u
  f _ _ := FunctorExtGroup.pb u
  hr _ _ y := (FunctorExtGroup.map_pre _ _ _ y).symm
  hs _ _ y := (FunctorExtGroup.map_pre _ _ _ y).symm
  hδ _ a y := (FunctorExtGroup.δ_pre (s.ex a) _ _ y).symm
structure Hom (σ : R →+* R') (s : CoRes C R) (s' : CoRes C R') where
  i : ∀ a, (ab R).obj (s.I a) ⟶ (ab R').obj (s'.I a)
  z : ∀ a, (ab R).obj (s.Z a) ⟶ (ab R').obj (s'.Z a)
  si : ∀ a, Semi σ (i a)
  sz : ∀ a, Semi σ (z a)
  hι : ∀ a, z a ≫ (ab R').map (s'.ι a) = (ab R).map (s.ι a) ≫ i a
  hπ : ∀ a, i a ≫ (ab R').map (s'.π a) = (ab R).map (s.π a) ≫ z (a + 1)
variable {s}
def Hom.coresolutionCoupleMap {σ : R →+* R'} (φ : Hom σ s s') (P : Fab C) : Couple.Hom σ (s.coresolutionCouple P) (s'.coresolutionCouple P) where
  e _ a := FunctorExtGroup.semilinearMap₂ _ (φ.sz a)
  f _ a := FunctorExtGroup.semilinearMap₂ _ (φ.si a)
  hr q a y := (post_post (P := P) y _ _).trans ((congrArg (fun u => Ext.comp (X := P) y (Ext.mk₀ u)
    (add_zero q)) (φ.hι a).symm).trans (post_post (P := P) y _ _).symm)
  hs q a y := (post_post (P := P) y _ _).trans ((congrArg (fun u => Ext.comp (X := P) y (Ext.mk₀ u)
    (add_zero q)) (φ.hπ a).symm).trans (post_post (P := P) y _ _).symm)
  hδ _ a y := FunctorShortExact.nat (s.ex a) (s'.ex a) _ _ _ (φ.hι a) (φ.hπ a) y
end CoRes
def objectwiseModuleKernel {F F' : C ⥤ ModuleCat.{0} R} (f : F ⟶ F') : C ⥤ ModuleCat.{0} R where
  obj c := ModuleCat.of R (LinearMap.ker (f.app c).hom)
  map u := ModuleCat.ofHom (((F.map u).hom.domRestrict _).codRestrict _ fun x => by
    change f.app _ (F.map u x.1) = 0
    rw [NatTrans.naturality_apply, show f.app _ x.1 = 0 from x.2, map_zero])
  map_id c := by ext x; simp
  map_comp u v := by ext x; simp
def kerMι {F F' : C ⥤ ModuleCat.{0} R} (f : F ⟶ F') : objectwiseModuleKernel f ⟶ F where
  app c := ModuleCat.ofHom (Submodule.subtype _)
def objectwiseModuleKernelLift {F F' Q : C ⥤ ModuleCat.{0} R} (f : F ⟶ F') (g : Q ⟶ F)
    (h : ∀ c x, f.app c (g.app c x) = 0) : Q ⟶ objectwiseModuleKernel f where
  app c := ModuleCat.ofHom ((g.app c).hom.codRestrict _ (h c))
  naturality _ _ u := by ext x; exact Subtype.ext (NatTrans.naturality_apply g u x)
def CoRes.coresolutionOfComplex (F : C ⥤ ModuleCat.{0} R) (I : ℕ → C ⥤ ModuleCat.{0} R) (η : F ⟶ I 0)
    (d : ∀ a, I a ⟶ I (a + 1)) (hη : ∀ c, Injective (η.app c))
    (h0 : ∀ c, Exact (η.app c) ((d 0).app c))
    (h : ∀ a c, Exact ((d a).app c) ((d (a + 1)).app c)) : CoRes C R where
  I := I
  Z a := match a with | 0 => F | a + 1 => objectwiseModuleKernel (d (a + 1))
  ι a := match a with | 0 => η | a + 1 => kerMι _
  π a := objectwiseModuleKernelLift _ (d a) fun c => (h a c).apply_apply_eq_zero
  ex a := match a with
    | 0 => ⟨hη, fun c y => Subtype.ext_iff.trans (h0 c y),
        fun c y => ((h 0 c y.1).1 y.2).imp fun _ e => Subtype.ext e⟩
    | a + 1 => ⟨fun _ => Subtype.val_injective, fun _ y => Subtype.ext_iff.trans
        ⟨fun e => ⟨⟨y, e⟩, rfl⟩, by rintro ⟨z, rfl⟩; exact z.2⟩,
        fun c y => ((h (a + 1) c y.1).1 y.2).imp fun _ e => Subtype.ext e⟩
theorem CoRes.coresolutionOfComplex_d (F : C ⥤ ModuleCat.{0} R) (I η d hη h0 h) (a : ℕ) :
    (CoRes.coresolutionOfComplex F I η d hη h0 h).d a = d a := rfl
end
end PerfectRingCohomology
end
section

open CategoryTheory Function
universe u
namespace PerfectRingCohomology
noncomputable section
variable {R : Type} [CommRing R]
theorem alt_sq {G : Type*} [AddCommGroup G] {n : ℕ} (g : Fin (n + 3) → Fin (n + 2) → G)
    (h : ∀ i j : Fin (n + 2), i ≤ j → g j.succ i = g i.castSucc j) :
    ∑ j : Fin (n + 3), (-1 : ℤ) ^ (j : ℕ) • ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • g j i = 0 := by
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm, ← Finset.sum_product']
  let P := Fin (n + 2) × Fin (n + 3)
  let S : Finset P := {ij : P | (ij.2 : ℕ) ≤ (ij.1 : ℕ)}
  rw [Finset.univ_product_univ, ← Finset.sum_add_sum_compl S, ← eq_neg_iff_add_eq_zero,
    ← Finset.sum_neg_distrib]
  let φ : ∀ ij : P, ij ∈ S → P := fun ij hij =>
    (Fin.castLT ij.2 (lt_of_le_of_lt (Finset.mem_filter.mp hij).right (Fin.is_lt ij.1)), ij.1.succ)
  apply Finset.sum_bij φ
  · intro ij hij
    simp_rw [S, φ, Finset.compl_filter, Finset.mem_filter_univ, Fin.val_succ,
      Fin.val_castLT] at hij ⊢
    lia
  · rintro ⟨i, j⟩ hij ⟨i', j'⟩ hij' h
    rw [Prod.mk_inj]
    exact ⟨by simpa [φ] using! congr_arg Prod.snd h,
      by simpa [φ, Fin.castSucc_castLT] using! congr_arg Fin.castSucc (congr_arg Prod.fst h)⟩
  · rintro ⟨i', j'⟩ hij'
    simp_rw [S, Finset.compl_filter, Finset.mem_filter_univ, not_le] at hij'
    refine ⟨(j'.pred <| ?_, Fin.castSucc i'), ?_, ?_⟩
    · rintro rfl
      simp only [Fin.val_zero, not_lt_zero] at hij'
    · simpa [S] using! Nat.le_sub_one_of_lt hij'
    · simp only [φ, Fin.castLT_castSucc, Fin.succ_pred]
  · rintro ⟨i, j⟩ hij
    have hij' : (j : ℕ) ≤ i := by simpa [S] using! hij
    simp only [φ, smul_smul, ← neg_smul, Fin.val_succ, Fin.val_castLT]
    rw [h _ i hij', Fin.castSucc_castLT]
    congr 1; ring
theorem sA_sA {n : ℕ} {i j : Fin (n + 2)} (H : i ≤ j) (k : Fin (n + 1)) :
    j.succ.succAbove (i.succAbove k) = i.castSucc.succAbove (j.succAbove k) := by
  apply Fin.ext
  simp only [Fin.succAbove]
  rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩; rcases k with ⟨k, hk⟩
  simp only [Fin.le_def] at H
  simp only [Fin.lt_def, Fin.castSucc_mk, Fin.succ_mk, Fin.val_castSucc]
  split_ifs <;> simp_all only [Fin.val_succ, Fin.val_castSucc] <;> omega
def Cx.alt (X : ℕ → Type u) [∀ n, AddCommGroup (X n)] [∀ n, Module R (X n)]
    (f : ∀ n, Fin (n + 2) → (X n →ₗ[R] X (n + 1)))
    (h : ∀ n (i j : Fin (n + 2)), i ≤ j → ∀ x, f (n + 1) j.succ (f n i x) =
      f (n + 1) i.castSucc (f n j x)) : Cx.{u} R where
  X := X
  d n := ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • f n i
  dd n x := by
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_zsmul]
    rw [← alt_sq (fun j i => f (n + 1) j (f n i x)) fun i j e => h n i j e x]
    simp only [Finset.smul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => smul_comm _ _ _
theorem Cx.alt_d {X : ℕ → Type u} [∀ n, AddCommGroup (X n)] [∀ n, Module R (X n)]
    (f : ∀ n, Fin (n + 2) → (X n →ₗ[R] X (n + 1))) (h) (n : ℕ) (x : X n) :
    (Cx.alt X f h).d n x = ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • f n i x := by
  change (∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • f n i) x = _
  simp only [LinearMap.sum_apply, LinearMap.smul_apply]
def Cx.altMap {R' : Type} [CommRing R'] {σ : R →+* R'} {X : ℕ → Type u} [∀ n, AddCommGroup (X n)]
    [∀ n, Module R (X n)] {X' : ℕ → Type*} [∀ n, AddCommGroup (X' n)] [∀ n, Module R' (X' n)]
    {f : ∀ n, Fin (n + 2) → (X n →ₗ[R] X (n + 1))} {h}
    {f' : ∀ n, Fin (n + 2) → (X' n →ₗ[R'] X' (n + 1))} {h'} (u : ∀ n, X n →ₛₗ[σ] X' n)
    (e : ∀ n i x, u (n + 1) (f n i x) = f' n i (u n x)) :
    Cx.Hom σ (Cx.alt X f h) (Cx.alt X' f' h') where
  f := u
  comm n x := by
    refine (congrArg (u (n + 1)) (Cx.alt_d f h n x)).trans (Eq.trans ?_ (Cx.alt_d f' h' n _).symm)
    simp only [map_sum, map_zsmul]
    exact Finset.sum_congr rfl fun i _ => congrArg _ (e n i x)

section Cech
variable {ι : Type} [LinearOrder ι] (G : Finset ι ⥤ ModuleCat.{u} R)
theorem img_face {n : ℕ} (s : Fin (n + 2) → ι) (j : Fin (n + 2)) :
    Finset.univ.image (s ∘ j.succAbove) ≤ Finset.univ.image s := by
  intro x hx
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hx
  exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
variable (Q : ∀ n, (Fin (n + 1) → ι) → Prop)
    (hQ : ∀ n s (j : Fin (n + 2)), Q (n + 1) s → Q n (s ∘ j.succAbove))
abbrev cechCochains (n : ℕ) : Type u := ∀ s : {s // Q n s}, G.obj (Finset.univ.image s.1)
def cechFace (n : ℕ) (j : Fin (n + 2)) : cechCochains G Q n →ₗ[R] cechCochains G Q (n + 1) :=
  LinearMap.pi fun s => (G.map (homOfLE (img_face s.1 j))).hom ∘ₗ
    LinearMap.proj (⟨s.1 ∘ j.succAbove, hQ n _ j s.2⟩ : {s // Q n s})
theorem cechFace_apply (n j x s) : cechFace G Q hQ n j x s =
    G.map (homOfLE (img_face s.1 j)) (x ⟨s.1 ∘ j.succAbove, hQ n _ j s.2⟩) := rfl
theorem cechFace_cechFace (n) (i j : Fin (n + 2)) (e : i ≤ j) (x) :
    cechFace G Q hQ (n + 1) j.succ (cechFace G Q hQ n i x) =
      cechFace G Q hQ (n + 1) i.castSucc (cechFace G Q hQ n j x) := by
  funext s
  have key : ∀ (t t' : {s // Q n s}) (_ : t = t') (S S' T : Finset ι)
      (a : Finset.univ.image t.1 ⟶ S) (b : S ⟶ T) (a' : Finset.univ.image t'.1 ⟶ S') (b' : S' ⟶ T),
      G.map b (G.map a (x t)) = G.map b' (G.map a' (x t')) := by
    rintro t _ rfl S S' T a b a' b'
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← G.map_comp, ← G.map_comp]
    rw [Subsingleton.elim (a ≫ b) (a' ≫ b')]
  rw [cechFace_apply, cechFace_apply, cechFace_apply, cechFace_apply]
  exact key ⟨(s.1 ∘ j.succ.succAbove) ∘ i.succAbove, hQ _ _ _ (hQ _ _ _ s.2)⟩
    ⟨(s.1 ∘ i.castSucc.succAbove) ∘ j.succAbove, hQ _ _ _ (hQ _ _ _ s.2)⟩
    (Subtype.ext (funext fun k => congrArg s.1 (sA_sA e k))) _ _ _ _ _ _ _
def cech : Cx.{u} R := Cx.alt (cechCochains G Q) (cechFace G Q hQ) (cechFace_cechFace G Q hQ)
def unorderedCech : Cx.{u} R := cech G (fun _ _ => True) fun _ _ _ _ => trivial
def orderedCech : Cx.{u} R :=
  cech G (fun _ s => StrictMono s) fun _ _ j h => h.comp (Fin.strictMono_succAbove j)
def cechOrderedProjection : Cx.Hom (RingHom.id R) (unorderedCech G) (orderedCech G) :=
  Cx.altMap (h := cechFace_cechFace G _ _) (h' := cechFace_cechFace G _ _) (fun _ => LinearMap.pi fun s => LinearMap.proj (R := R)
    (φ := fun s : {_s // True} => G.obj (Finset.univ.image s.1)) ⟨s.1, trivial⟩) fun _ _ _ => rfl
def cechMap {R' : Type} [CommRing R'] {σ : R →+* R'} {G' : Finset ι ⥤ ModuleCat R'}
    (f : ∀ S, G.obj S →ₛₗ[σ] G'.obj S)
    (e : ∀ {S T} (a : S ⟶ T) x, f T (G.map a x) = G'.map a (f S x)) :
    Cx.Hom σ (cech G Q hQ) (cech G' Q hQ) :=
  Cx.altMap (h := cechFace_cechFace G _ _) (h' := cechFace_cechFace G' _ _) (fun _ => ⟨⟨fun φ s => f _ (φ s), fun _ _ => funext fun _ => map_add (f _) _ _⟩,
    fun _ _ => funext fun _ => (f _).map_smulₛₗ _ _⟩) fun _ _ _ => funext fun _ => e _ _
end Cech

section Koszul
variable {d : ℕ} {N : Type u} [AddCommGroup N] [Module R N]
def sgn (j : Fin d) (S : Finset (Fin d)) : ℤ := (-1) ^ (S.filter (· < j)).card
variable (R d N) in
def KX (n : ℕ) : Submodule R (Finset (Fin d) → N) where
  carrier := {φ | ∀ S, S.card ≠ n → φ S = 0}
  add_mem' a b S h := by simp [a S h, b S h]
  zero_mem' _ _ := rfl
  smul_mem' c _ a S h := by simp [a S h]
def totalKoszulDifferential (D : Fin d → Module.End R N) : Module.End R (Finset (Fin d) → N) :=
  LinearMap.pi fun S => ∑ j ∈ S, sgn j S • D j ∘ₗ LinearMap.proj (S.erase j)
theorem koszulDifferential_apply (D : Fin d → Module.End R N) (φ : Finset (Fin d) → N) (S) :
    totalKoszulDifferential D φ S = ∑ j ∈ S, sgn j S • D j (φ (S.erase j)) := by simp [totalKoszulDifferential]
theorem sgn_erase {i j : Fin d} {S : Finset (Fin d)} (hi : i ∈ S) :
    sgn j (S.erase i) = if i < j then -sgn j S else sgn j S := by
  unfold sgn
  rw [Finset.filter_erase]
  split_ifs with h
  · rw [← Finset.card_erase_add_one (Finset.mem_filter.2 ⟨hi, h⟩ : i ∈ S.filter (· < j))]; ring
  · rw [Finset.erase_eq_of_notMem (by simp [h])]
theorem koszulDifferential_sq (D : Fin d → Module.End R N) (h : ∀ i j, Commute (D i) (D j)) (φ) :
    totalKoszulDifferential D (totalKoszulDifferential D φ) = 0 := by
  funext S
  simp only [koszulDifferential_apply, map_sum, map_zsmul, Finset.smul_sum, smul_smul, Finset.sum_sigma']
  refine Finset.sum_involution (fun x _ => ⟨x.2, x.1⟩) ?_ ?_ ?_ fun _ _ => rfl
  · rintro ⟨j, i⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_erase] at hx
    obtain ⟨hj, hij, hi⟩ := hx
    have := LinearMap.congr_fun (h i j).eq (φ ((S.erase j).erase i))
    simp only [Module.End.mul_apply] at this
    dsimp only
    rw [Finset.erase_right_comm (a := i), this, ← add_smul, sgn_erase hi, sgn_erase hj]
    rcases lt_or_gt_of_ne hij with e | e <;> simp [e, e.not_gt, mul_comm]
  · rintro ⟨j, i⟩ hx _ e
    simp only [Finset.mem_sigma, Finset.mem_erase] at hx
    exact hx.2.1 (congrArg Sigma.fst e)
  · rintro ⟨j, i⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_erase] at hx ⊢
    exact ⟨hx.2.2, fun e => hx.2.1 e.symm, hx.1⟩
def kos (D : Fin d → Module.End R N) (h : ∀ i j, Commute (D i) (D j)) : Cx.{u} R where
  X n := KX R d N n
  d n := ((totalKoszulDifferential D).domRestrict _).codRestrict _ fun φ S hS => by
    change totalKoszulDifferential D φ.1 S = 0
    rw [koszulDifferential_apply]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [φ.2 _ fun e => hS (by rw [← e, Finset.card_erase_add_one hj]), map_zero, smul_zero]
  dd _ x := Subtype.ext (koszulDifferential_sq D h x.1)
def kosMap {R' : Type} [CommRing R'] {σ : R →+* R'} {N' : Type*} [AddCommGroup N'] [Module R' N']
    {D : Fin d → Module.End R N} {D' : Fin d → Module.End R' N'} (h h') (f : N →ₛₗ[σ] N')
    (e : ∀ j x, f (D j x) = D' j (f x)) : Cx.Hom σ (kos D h) (kos D' h') where
  f _ := ⟨⟨fun φ => ⟨fun S => f (φ.1 S), fun S hS => (congrArg f (φ.2 S hS)).trans (map_zero f)⟩,
    fun _ _ => Subtype.ext (funext fun _ => map_add f _ _)⟩,
    fun _ _ => Subtype.ext (funext fun _ => f.map_smulₛₗ _ _)⟩
  comm _ x := Subtype.ext (funext fun S => by
    change f (totalKoszulDifferential D x.1 S) = totalKoszulDifferential D' (fun S => f (x.1 S)) S
    simp only [koszulDifferential_apply, map_sum, map_zsmul, e])
end Koszul

section Cont
variable (R) (Γ : Type) [AddCommGroup Γ] [TopologicalSpace Γ]
structure Sm where
  N : Type u
  [ag : AddCommGroup N]
  [md : Module R N]
  ρ : Multiplicative Γ →* Module.End R N
  sm : ∀ x, IsOpen {g : Γ | ρ (.ofAdd g) x = x}
attribute [instance] Sm.ag Sm.md
variable {R Γ} (N : Sm.{u} R Γ)
def Sm.HomogeneousLocallyConstantCochains (a : ℕ) : Submodule R (LocallyConstant (Fin (a + 1) → Γ) N.N) where
  carrier := {φ | ∀ g y, φ (fun i => g + y i) = N.ρ (.ofAdd g) (φ y)}
  add_mem' a b g y := by simp [a g y, b g y]
  zero_mem' _ _ := by simp
  smul_mem' c _ a g y := by simp [a g y]
def Sm.F (a : ℕ) (j : Fin (a + 2)) : N.HomogeneousLocallyConstantCochains a →ₗ[R] N.HomogeneousLocallyConstantCochains (a + 1) :=
  ((LocallyConstant.comapₗ R ⟨fun y => y ∘ j.succAbove, by fun_prop⟩).domRestrict
    _).codRestrict _ fun φ g y => φ.2 g (y ∘ j.succAbove)
theorem Sm.ff (a) (i j : Fin (a + 2)) (e : i ≤ j) (x) :
    N.F (a + 1) j.succ (N.F a i x) = N.F (a + 1) i.castSucc (N.F a j x) :=
  Subtype.ext (LocallyConstant.ext fun y => congrArg x.1 (funext fun k => congrArg y (sA_sA e k)))
def Sm.cont : Cx.{u} R := Cx.alt (fun a => N.HomogeneousLocallyConstantCochains a) N.F N.ff
variable {N} {R' : Type} [CommRing R'] {σ : R →+* R'} {N' : Sm R' Γ}
def Sm.contMap (f : N.N →ₛₗ[σ] N'.N) (e : ∀ g x, f (N.ρ g x) = N'.ρ g (f x)) :
    Cx.Hom σ N.cont N'.cont :=
  Cx.altMap (h := N.ff) (h' := N'.ff) (fun _ => ⟨⟨fun φ => ⟨φ.1.map f, fun g y => (congrArg f (φ.2 g y)).trans (e _ _)⟩,
    fun _ _ => Subtype.ext (LocallyConstant.ext fun _ => map_add f _ _)⟩,
    fun _ _ => Subtype.ext (LocallyConstant.ext fun _ => f.map_smulₛₗ _ _)⟩) fun _ _ _ => rfl
end Cont
variable {p : ℕ} [Fact p.Prime] {d : ℕ}
def Sm.D (N : Sm.{u} R (Fin d → ℤ_[p])) (j : Fin d) : Module.End R N.N :=
  N.ρ (.ofAdd (Pi.single j 1)) - 1
theorem Sm.D_comm (N : Sm.{u} R (Fin d → ℤ_[p])) (i j : Fin d) : Commute (N.D i) (N.D j) :=
  (((Commute.all _ _).map N.ρ).sub_right (Commute.one_right _)).sub_left (Commute.one_left _)
def Sm.kos (N : Sm.{u} R (Fin d → ℤ_[p])) : Cx.{u} R := PerfectRingCohomology.kos N.D N.D_comm
end
end PerfectRingCohomology
end
section

open CategoryTheory Limits Ideal PadicHodge

namespace PerfectRingCohomology
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable (p) in
def Pf.U : Pf p ⥤ CommRingCat.{0} where
  obj B := CommRingCat.of B.T
  map f := CommRingCat.ofHom f.f
structure Pf.IsRat {B B' : Pf p} (a : B ⟶ B') (R : Set (B.T × B.T)) : Prop where
  dvd : ∀ r ∈ R, a.f r.1 ∣ a.f r.2
  univ : ∀ D : Pf p, D.IsTiltParameterTorsionFree → ∀ b : B ⟶ D, (∀ r ∈ R, b.f r.1 ∣ b.f r.2) → ∃! c : B' ⟶ D, a ≫ c = b
structure Pf.LaurentCoverData (B : Pf p) where
  f : B.T
  g : B.T
  k : ℕ
  hg : g ∣ B.s (pb p) ^ k
  B1 : Pf p
  B2 : Pf p
  B12 : Pf p
  a1 : B ⟶ B1
  a2 : B ⟶ B2
  b1 : B1 ⟶ B12
  b2 : B2 ⟶ B12
  w : a1 ≫ b1 = a2 ≫ b2
  r1 : Pf.IsRat a1 {(g, f)}
  r2 : Pf.IsRat a2 {(f, g)}
  r12 : Pf.IsRat (a1 ≫ b1) {(g, f), (f, g)}
structure Pf.AlmostExact {B B1 B2 B12 : Pf p} (a1 : B ⟶ B1) (a2 : B ⟶ B2) (b1 : B1 ⟶ B12)
    (b2 : B2 ⟶ B12) (x : Fl p) : Prop where
  inj : ∀ c, a1.f c ∈ B1.tI → a2.f c ∈ B2.tI → B.s x * c ∈ B.tI
  mid : ∀ c1 c2, b1.f c1 - b2.f c2 ∈ B12.tI →
    ∃ c, B1.s x * c1 - a1.f c ∈ B1.tI ∧ B2.s x * c2 - a2.f c ∈ B2.tI
  surj : ∀ z, ∃ c1 c2, B12.s x * z - (b1.f c1 - b2.f c2) ∈ B12.tI
structure Pf.IsAlmostIsoModT {B B' : Pf p} (u : B ⟶ B') : Prop where
  surj : ∀ y, ∃ b, y - u.f b ∈ B'.tI
  inj : ∀ x : Fl p, nF x < 1 → ∀ b, u.f b ∈ B'.tI → B.s x * b ∈ B.tI
structure Pf.Closed (P : ∀ {B B' : Pf p}, (B ⟶ B') → Prop) : Prop where
  comp : ∀ {A B C : Pf p} (u : A ⟶ B) (v : B ⟶ C), P u → P v → P (u ≫ v)
  push : ∀ {A B C D : Pf p} {u : A ⟶ B} {f : A ⟶ C} {g : B ⟶ D} {v : C ⟶ D},
    IsPushout u f g v → P u → P v
  filt : ∀ {J : Type} [SmallCategory J] [IsFiltered J] (D : J ⥤ Pf p) (c : Cocone D),
    IsColimit c → ∀ {B : Pf p} (u : (Functor.const J).obj B ⟶ D) (v : B ⟶ c.pt),
    (∀ j, u.app j ≫ c.ι.app j = v) → (∀ j, P (u.app j)) → P v
  laurentCoverClosed : ∀ {B Y : Pf p} (u : B ⟶ Y) (L : B.LaurentCoverData) (y1 : Y ⟶ L.B1) (y2 : Y ⟶ L.B2),
    u ≫ y1 = L.a1 → u ≫ y2 = L.a2 → P u
  ff : ∀ {B B' : Pf p} (u : B ⟶ B'), u.f.FaithfullyFlat → P u
  ai : ∀ {B B' : Pf p} (u : B ⟶ B'), Pf.IsAlmostIsoModT u → P u

namespace D
variable (p)
def Col : Prop := HasColimits (Pf p) ∧ PreservesColimitsOfShape WalkingSpan (Pf.U p) ∧
  PreservesFilteredColimits (Pf.U p)
def RatPush : Prop := ∀ {B B' C C' : Pf p} {a : B ⟶ B'} {f : B ⟶ C} {g : B' ⟶ C'} {a' : C ⟶ C'}
  {R : Set (B.T × B.T)}, IsPushout a f g a' → Pf.IsRat a R → Pf.IsRat a' (Prod.map f.f f.f '' R)
def MayerVietoris₄ : Prop := ∀ (B : Pf p) (L : B.LaurentCoverData) (x : Fl p), nF x < 1 → Pf.AlmostExact L.a1 L.a2 L.b1 L.b2 x
def UniversalMayerVietoris : Prop := ∀ (B : Pf p) (L : B.LaurentCoverData) {C C1 C2 C12 : Pf p} {f : B ⟶ C} {f1 : L.B1 ⟶ C1}
  {f2 : L.B2 ⟶ C2} {f12 : L.B12 ⟶ C12} {a1 : C ⟶ C1} {a2 : C ⟶ C2} {b1 : C1 ⟶ C12}
  {b2 : C2 ⟶ C12}, IsPushout L.a1 f f1 a1 → IsPushout L.a2 f f2 a2 →
  IsPushout (L.a1 ≫ L.b1) f f12 (a1 ≫ b1) → a1 ≫ b1 = a2 ≫ b2 →
  ∀ x : Fl p, nF x < 1 → Pf.AlmostExact a1 a2 b1 b2 x
def Bar : Prop := ∀ B : Pf p, ∃ (B' : Pf p) (u : B ⟶ B'), B'.IsTiltParameterTorsionFree ∧ Function.Surjective u.f ∧
  (∀ b, u.f b = 0 → ∀ x : Fl p, nF x < 1 → B.s x * b = 0) ∧ Pf.IsAlmostIsoModT u ∧ Pf.IsRat u ∅
def Tau : Prop := ∀ B : Pf p, ∃ (T : Pf p) (u : B ⟶ T), T.IsCompleteTotallyDisconnectedAIC ∧
  (∀ T' : Pf p, T'.IsCompleteTotallyDisconnectedAIC → ∀ b : B ⟶ T', ∃ c, u ≫ c = b) ∧
  ∀ P : ∀ {B B' : Pf p}, (B ⟶ B') → Prop, Pf.Closed P → P u
end D
end
end PerfectRingCohomology
end
