import Mathlib

noncomputable section

namespace ArtinSoluble

class IsFiniteZpModule (p : outParam ℕ) (G : Type) [CommGroup G] [TopologicalSpace G] : Prop where
  prime : p.Prime
  isTopologicalGroup : IsTopologicalGroup G
  compactSpace : CompactSpace G
  totallyDisconnectedSpace : TotallyDisconnectedSpace G
  pow_mem : ∀ (U : OpenSubgroup G) (g : G), ∃ n : ℕ, g ^ p ^ n ∈ U
  fg : ∃ s : Finset G, Dense (Subgroup.closure (s : Set G) : Set G)

attribute [instance 50] IsFiniteZpModule.isTopologicalGroup IsFiniteZpModule.compactSpace IsFiniteZpModule.totallyDisconnectedSpace

class PComplete (p : ℕ) (A : Type) [CommRing A] : Prop where
  out : IsAdicComplete (Ideal.span {(p : A)}) A

namespace Iwasawa

variable (A : Type) [CommRing A] {G : Type} [CommGroup G] [TopologicalSpace G]

abbrev Level (U : OpenSubgroup G) : Type := MonoidAlgebra A (G ⧸ U.toSubgroup)

def transition {U V : OpenSubgroup G} (h : U ≤ V) : Level A U →ₐ[A] Level A V :=
  MonoidAlgebra.mapDomainAlgHom A A (QuotientGroup.map U.toSubgroup V.toSubgroup (MonoidHom.id G) h)

@[simp] theorem transition_single {U V : OpenSubgroup G} (h : U ≤ V) (g : G) (a : A) :
    transition A h (MonoidAlgebra.single (g : G ⧸ U.toSubgroup) a) = MonoidAlgebra.single (g : G ⧸ V.toSubgroup) a :=
  MonoidAlgebra.mapDomain_single

variable (G) in
def subalgebra : Subalgebra A (∀ U : OpenSubgroup G, Level A U) where
  carrier := {x | ∀ (U V : OpenSubgroup G) (h : U ≤ V), transition A h (x U) = x V}
  mul_mem' hx hy U V h := by simp [hx U V h, hy U V h]
  add_mem' hx hy U V h := by simp [hx U V h, hy U V h]
  algebraMap_mem' a U V h := AlgHom.commutes _ a

end Iwasawa

def Iwasawa (A : Type) [CommRing A] (G : Type) [CommGroup G] [TopologicalSpace G] : Type :=
  Iwasawa.subalgebra A G

namespace Iwasawa

variable {R A B C G H K : Type} [CommRing A] [CommRing B] [CommRing C] [CommGroup G] [TopologicalSpace G]
  [CommGroup H] [TopologicalSpace H] [CommGroup K] [TopologicalSpace K]

instance instCommRing : CommRing (Iwasawa A G) := inferInstanceAs (CommRing (subalgebra A G))

instance instAlgebra [CommSemiring R] [Algebra R A] : Algebra R (Iwasawa A G) := inferInstanceAs (Algebra R (subalgebra A G))

def proj (U : OpenSubgroup G) : Iwasawa A G →ₐ[A] Level A U where
  toFun x := (show subalgebra A G from x).1 U
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

def mk (x : ∀ U : OpenSubgroup G, Level A U) (h : ∀ (U V : OpenSubgroup G) (h : U ≤ V), transition A h (x U) = x V) :
    Iwasawa A G := (⟨x, h⟩ : subalgebra A G)

@[simp] theorem proj_mk (x : ∀ U : OpenSubgroup G, Level A U) (h) (U : OpenSubgroup G) : proj U (mk x h) = x U := rfl

@[simp] theorem transition_proj {U V : OpenSubgroup G} (h : U ≤ V) (x : Iwasawa A G) :
    transition A h (proj U x) = proj V x := (show subalgebra A G from x).2 U V h

theorem ext {x y : Iwasawa A G} (h : ∀ U, proj U x = proj U y) : x = y := Subtype.ext (funext h)

theorem algebraMap_apply [CommSemiring R] [Algebra R A] (r : R) :
    algebraMap R (Iwasawa A G) r = algebraMap A (Iwasawa A G) (algebraMap R A r) := rfl

instance instIsScalarTower {R' : Type} [CommSemiring R] [CommSemiring R'] [Algebra R R'] [Algebra R A] [Algebra R' A]
    [IsScalarTower R R' A] : IsScalarTower R R' (Iwasawa A G) :=
  IsScalarTower.of_algebraMap_eq fun r => by
    rw [algebraMap_apply (R := R), algebraMap_apply (R := R'), ← IsScalarTower.algebraMap_apply R R' A]

@[elab_as_elim] theorem Level.induction {U : OpenSubgroup G} {P : Level A U → Prop} (x : Level A U)
    (single : ∀ (g : G) (a : A), P (MonoidAlgebra.single (g : G ⧸ U.toSubgroup) a))
    (add : ∀ x y, P x → P y → P (x + y)) : P x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simpa using single 1 0
  | add x y hx hy => exact add x y hx hy
  | single g a => exact QuotientGroup.induction_on g fun g => single g a

def limitHom (F : ∀ U : OpenSubgroup G, B →+* Level A U)
    (h : ∀ (b : B) (U V : OpenSubgroup G) (h : U ≤ V), transition A h (F U b) = F V b) : B →+* Iwasawa A G where
  toFun b := mk (fun U => F U b) (h b)
  map_one' := ext fun U => by simp
  map_mul' _ _ := ext fun U => by simp
  map_zero' := ext fun U => by simp
  map_add' _ _ := ext fun U => by simp

@[simp] theorem proj_limitHom (F : ∀ U : OpenSubgroup G, B →+* Level A U) (h) (U : OpenSubgroup G) (b : B) :
    proj U (limitHom F h b) = F U b := rfl

variable (A) in
def of : G →* Iwasawa A G where
  toFun g := mk (fun U => MonoidAlgebra.single (g : G ⧸ U.toSubgroup) 1) (by simp)
  map_one' := ext fun U => by simp [MonoidAlgebra.one_def]
  map_mul' _ _ := ext fun U => by simp

@[simp] theorem proj_of (U : OpenSubgroup G) (g : G) :
    proj U (of A g) = MonoidAlgebra.single (g : G ⧸ U.toSubgroup) 1 := rfl

theorem proj_algebraMap (U : OpenSubgroup G) (a : A) :
    proj U (algebraMap A (Iwasawa A G) a) = MonoidAlgebra.single ((1 : G) : G ⧸ U.toSubgroup) a := by simp

variable (A G) in
def univChar : G →* (Iwasawa A G)ˣ := (of A).toHomUnits

@[simp] theorem coe_univChar (g : G) : (univChar A G g : Iwasawa A G) = of A g := rfl

variable (G) in
def mapCoeff (f : A →+* B) : Iwasawa A G →+* Iwasawa B G :=
  limitHom (fun U => (MonoidAlgebra.mapRingHom _ f).comp (proj U).toRingHom) fun x U V h => by
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← transition_proj h x]
    induction proj U x using Level.induction <;> simp_all

@[simp] theorem proj_mapCoeff (f : A →+* B) (U : OpenSubgroup G) (x : Iwasawa A G) :
    proj U (mapCoeff G f x) = MonoidAlgebra.mapRingHom _ f (proj U x) := rfl

@[simp] theorem mapCoeff_of (f : A →+* B) (g : G) : mapCoeff G f (of A g) = of B g := ext fun U => by simp

@[simp] theorem mapCoeff_algebraMap (f : A →+* B) (a : A) :
    mapCoeff G f (algebraMap A _ a) = algebraMap B _ (f a) := ext fun U => by simp

@[simp] theorem mapCoeff_id (x : Iwasawa A G) : mapCoeff G (RingHom.id A) x = x := ext fun U => by simp

theorem mapCoeff_mapCoeff (f : A →+* B) (f' : B →+* C) (x : Iwasawa A G) :
    mapCoeff G f' (mapCoeff G f x) = mapCoeff G (f'.comp f) x := ext fun U => by
  simp only [proj_mapCoeff]
  induction proj U x using Level.induction <;> simp_all

variable (A) in
def levelMap (φ : G →ₜ* H) (U : OpenSubgroup G) (V : OpenSubgroup H) (h : ∀ g ∈ U, φ g ∈ V) :
    Level A U →ₐ[A] Level A V :=
  MonoidAlgebra.mapDomainAlgHom A A (QuotientGroup.map U.toSubgroup V.toSubgroup φ.toMonoidHom h)

@[simp] theorem levelMap_single (φ : G →ₜ* H) (U : OpenSubgroup G) (V : OpenSubgroup H) (h) (g : G) (a : A) :
    levelMap A φ U V h (MonoidAlgebra.single (g : G ⧸ U.toSubgroup) a) =
      MonoidAlgebra.single (φ g : H ⧸ V.toSubgroup) a := MonoidAlgebra.mapDomain_single

theorem mem_of_mem_comap (φ : G →ₜ* H) (V : OpenSubgroup H) : ∀ g ∈ V.comap φ.toMonoidHom φ.continuous, φ g ∈ V :=
  fun _ h => h

theorem levelMap_proj (φ : G →ₜ* H) (U : OpenSubgroup G) (V : OpenSubgroup H) (h) (x : Iwasawa A G) :
    levelMap A φ U V h (proj U x) = levelMap A φ _ V (mem_of_mem_comap φ V) (proj _ x) := by
  rw [← transition_proj (show U ≤ V.comap φ.toMonoidHom φ.continuous from h) x]
  induction proj U x using Level.induction with
  | single g a => rw [transition_single, levelMap_single, levelMap_single]
  | add x y hx hy => simp only [map_add, hx, hy]

variable (A) in
def push (φ : G →ₜ* H) : Iwasawa A G →ₐ[A] Iwasawa A H where
  toRingHom := limitHom (fun V => ((levelMap A φ _ V (mem_of_mem_comap φ V)).comp (proj _)).toRingHom)
    fun x U V h => by
      change transition A h (levelMap A φ _ U _ (proj _ x)) = levelMap A φ _ V _ (proj _ x)
      rw [← levelMap_proj φ (U.comap φ.toMonoidHom φ.continuous) V (fun _ hg => h hg)]
      induction proj (U.comap φ.toMonoidHom φ.continuous) x using Level.induction with
      | single g a => rw [levelMap_single, levelMap_single, transition_single]
      | add x y hx hy => simp only [map_add, hx, hy]
  commutes' a := ext fun V => ((levelMap A φ _ V (mem_of_mem_comap φ V)).comp (proj _)).commutes a

theorem proj_push (φ : G →ₜ* H) (U : OpenSubgroup G) (V : OpenSubgroup H) (h : ∀ g ∈ U, φ g ∈ V) (x : Iwasawa A G) :
    proj V (push A φ x) = levelMap A φ U V h (proj U x) := (levelMap_proj φ U V h x).symm

theorem exists_level (φ : G →ₜ* H) (V : OpenSubgroup H) : ∃ U : OpenSubgroup G, ∀ g ∈ U, φ g ∈ V :=
  ⟨V.comap φ.toMonoidHom φ.continuous, fun _ h => h⟩

@[simp] theorem push_of (φ : G →ₜ* H) (g : G) : push A φ (of A g) = of A (φ g) := ext fun V => by
  obtain ⟨U, h⟩ := exists_level φ V
  simp [proj_push φ U V h]

@[simp] theorem push_id (x : Iwasawa A G) : push A (ContinuousMonoidHom.id G) x = x := ext fun V => by
  rw [proj_push _ V V (fun _ h => h)]
  induction proj V x using Level.induction with
  | single g a => exact levelMap_single ..
  | add x y hx hy => simp only [map_add, hx, hy]

theorem push_push (φ : G →ₜ* H) (ψ : H →ₜ* K) (x : Iwasawa A G) :
    push A ψ (push A φ x) = push A (ψ.comp φ) x := ext fun W => by
  obtain ⟨V, hV⟩ := exists_level ψ W
  obtain ⟨U, hU⟩ := exists_level φ V
  have hW : ∀ g ∈ U, ψ.comp φ g ∈ W := fun g h => hV _ (hU g h)
  rw [proj_push ψ V W hV, proj_push φ U V hU, proj_push (ψ.comp φ) U W hW]
  induction proj U x using Level.induction with
  | single g a => rw [levelMap_single, levelMap_single, levelMap_single]; rfl
  | add x y hx hy => simp only [map_add, hx, hy]

theorem push_mapCoeff (φ : G →ₜ* H) (f : A →+* B) (x : Iwasawa A G) :
    push B φ (mapCoeff G f x) = mapCoeff H f (push A φ x) := ext fun V => by
  obtain ⟨U, h⟩ := exists_level φ V
  simp only [proj_push φ U V h, proj_mapCoeff]
  induction proj U x using Level.induction <;> simp_all

def evalLevel (f : A →+* B) (χ : G →* Bˣ) (U : OpenSubgroup G) (h : ∀ g ∈ U, χ g = 1) : Level A U →+* B :=
  MonoidAlgebra.liftNCRingHom f ((Units.coeHom B).comp (QuotientGroup.lift U.toSubgroup χ h)) fun _ _ => .all _ _

@[simp] theorem evalLevel_single (f : A →+* B) (χ : G →* Bˣ) (U : OpenSubgroup G) (h) (g : G) (a : A) :
    evalLevel f χ U h (MonoidAlgebra.single (g : G ⧸ U.toSubgroup) a) = f a * χ g :=
  MonoidAlgebra.liftNCRingHom_single ..

theorem evalLevel_proj (f : A →+* B) (χ : G →* Bˣ) (U V : OpenSubgroup G) (hU) (hV) (x : Iwasawa A G) :
    evalLevel f χ U hU (proj U x) = evalLevel f χ V hV (proj V x) := by
  rw [← transition_proj (inf_le_left : U ⊓ V ≤ U), ← transition_proj (inf_le_right : U ⊓ V ≤ V)]
  induction proj (U ⊓ V) x using Level.induction with
  | single g a => rw [transition_single, transition_single, evalLevel_single, evalLevel_single]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem map_evalLevel (f : A →+* B) (f' : B →+* C) (χ : G →* Bˣ) (U : OpenSubgroup G) (h) (x : Level A U) :
    f' (evalLevel f χ U h x) =
      evalLevel (f'.comp f) ((Units.map f'.toMonoidHom).comp χ) U (fun g hg => by simp [h g hg]) x := by
  induction x using Level.induction with
  | single g a => rw [evalLevel_single, evalLevel_single]; simp
  | add x y hx hy => simp only [map_add, hx, hy]

variable (A G) in
def aug : Iwasawa A G →ₐ[A] A where
  toRingHom := (evalLevel (RingHom.id A) (1 : G →* Aˣ) ⊤ (fun _ _ => rfl)).comp (proj ⊤).toRingHom
  commutes' a := by
    change evalLevel _ _ _ _ (proj ⊤ (algebraMap A (Iwasawa A G) a)) = a
    rw [proj_algebraMap, evalLevel_single]; simp

theorem aug_eq (U : OpenSubgroup G) (x : Iwasawa A G) :
    aug A G x = evalLevel (RingHom.id A) (1 : G →* Aˣ) U (fun _ _ => rfl) (proj U x) := evalLevel_proj ..

@[simp] theorem aug_of (g : G) : aug A G (of A g) = 1 := by
  rw [aug_eq ⊤, proj_of, evalLevel_single]; simp

def AdicCont (J : Ideal B) (χ : G →* Bˣ) : Prop := ∀ n : ℕ, ∃ U : OpenSubgroup G, ∀ g ∈ U, (χ g : B) - 1 ∈ J ^ n

def evalMod (f : A →+* B) (I : Ideal B) (χ : G →* Bˣ) (U : OpenSubgroup G) (h : ∀ g ∈ U, (χ g : B) - 1 ∈ I) :
    Level A U →+* B ⧸ I :=
  evalLevel ((Ideal.Quotient.mk I).comp f) ((Units.map (Ideal.Quotient.mk I).toMonoidHom).comp χ) U
    fun g hg => Units.ext (Ideal.Quotient.eq.2 (h g hg))

@[simp] theorem evalMod_single (f : A →+* B) (I : Ideal B) (χ : G →* Bˣ) (U : OpenSubgroup G) (h) (g : G) (a : A) :
    evalMod f I χ U h (MonoidAlgebra.single (g : G ⧸ U.toSubgroup) a) = Ideal.Quotient.mk I (f a * χ g) :=
  evalLevel_single ..

theorem evalMod_proj (f : A →+* B) (I : Ideal B) (χ : G →* Bˣ) (U V : OpenSubgroup G) (hU) (hV) (x : Iwasawa A G) :
    evalMod f I χ U hU (proj U x) = evalMod f I χ V hV (proj V x) := evalLevel_proj ..

theorem factor_evalMod (f : A →+* B) {I I' : Ideal B} (hI : I ≤ I') (χ : G →* Bˣ) (U V : OpenSubgroup G) (hU) (hV)
    (x : Iwasawa A G) :
    Ideal.Quotient.factor hI (evalMod f I χ U hU (proj U x)) = evalMod f I' χ V hV (proj V x) := by
  rw [evalMod_proj f I' χ V U hV fun g hg => hI (hU g hg)]
  induction proj U x using Level.induction with
  | single g a => rw [evalMod_single, evalMod_single]; rfl
  | add x y hx hy => simp only [map_add, hx, hy]

def eval (f : A →+* B) (J : Ideal B) [IsAdicComplete J B] (χ : G →* Bˣ) (hχ : AdicCont J χ) : Iwasawa A G →+* B :=
  IsAdicComplete.liftRingHom J (fun n => (evalMod f (J ^ n) χ _ (hχ n).choose_spec).comp (proj _).toRingHom)
    fun {m n} hle => RingHom.ext fun x => 
      factor_evalMod f (Ideal.pow_le_pow_right hle) χ _ _ (hχ n).choose_spec (hχ m).choose_spec x

theorem mk_eval (f : A →+* B) (J : Ideal B) [IsAdicComplete J B] (χ : G →* Bˣ) (hχ : AdicCont J χ) (n : ℕ)
    (U : OpenSubgroup G) (h : ∀ g ∈ U, (χ g : B) - 1 ∈ J ^ n) (x : Iwasawa A G) :
    Ideal.Quotient.mk (J ^ n) (eval f J χ hχ x) = evalMod f (J ^ n) χ U h (proj U x) := by
  rw [eval, IsAdicComplete.mk_liftRingHom]
  · exact evalMod_proj f _ χ _ U (hχ n).choose_spec h x
  · exact fun {m n} hle => RingHom.ext fun x =>
      factor_evalMod f (Ideal.pow_le_pow_right hle) χ _ _ (hχ n).choose_spec (hχ m).choose_spec x

theorem eq_of_forall_mk_eq (J : Ideal B) [IsHausdorff J B] {x y : B}
    (h : ∀ n : ℕ, Ideal.Quotient.mk (J ^ n) x = Ideal.Quotient.mk (J ^ n) y) : x = y :=
  (IsHausdorff.eq_iff_smodEq (I := J)).2 fun n => by
    rw [SModEq.sub_mem]; simpa using Ideal.Quotient.eq.1 (h n)

@[simp] theorem eval_of (f : A →+* B) (J : Ideal B) [IsAdicComplete J B] (χ : G →* Bˣ) (hχ : AdicCont J χ) (g : G) :
    eval f J χ hχ (of A g) = χ g := eq_of_forall_mk_eq J fun n => by
  obtain ⟨U, h⟩ := hχ n
  rw [mk_eval f J χ hχ n U h, proj_of, evalMod_single]; simp

@[simp] theorem eval_algebraMap (f : A →+* B) (J : Ideal B) [IsAdicComplete J B] (χ : G →* Bˣ) (hχ : AdicCont J χ)
    (a : A) : eval f J χ hχ (algebraMap A _ a) = f a := eq_of_forall_mk_eq J fun n => by
  obtain ⟨U, h⟩ := hχ n
  rw [mk_eval f J χ hχ n U h, proj_algebraMap, evalMod_single]; simp

variable (A) in
def augIdeal (s : Set G) : Ideal (Iwasawa A G) := Ideal.span ((fun g => of A g - 1) '' s)

variable (G) in
def adicIdeal (J : Ideal A) : Ideal (Iwasawa A G) := J.map (algebraMap A _) ⊔ augIdeal A (Set.univ : Set G)

end Iwasawa

def IsFreeFamily (p : ℕ) [Fact p.Prime] {G ι : Type} [CommGroup G] [TopologicalSpace G] (g : ι → G) : Prop :=
  ∀ i, ∃ π : G →ₜ* Multiplicative ℤ_[p], π (g i) = Multiplicative.ofAdd 1 ∧ ∀ j, j ≠ i → π (g j) = 1

end ArtinSoluble
