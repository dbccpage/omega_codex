import Gln.ArtinConjecture.AllFields.GammaSpaces.Duality.BorelConstruction
import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.Spaces.FiniteDimension
open CategoryTheory Limits Opposite MonoidalCategory ArtinAllFields.Tr
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.Dual

variable {A : Type} [CommGroup A] {m n : SimplexCategoryᵒᵖ} {K L : FinPt} {X X' Y Y' : Space A} {E E' : Action GSp A} {R R' : Action SimplicialGammaGroup A}

variable (A) in
def Stuck {S : Type} [MulAction A S] (s : S) : Prop := ∃ a : A, a ≠ 1 ∧ a • s = s

lemma Stuck.map {S T : Type} [MulAction A S] [MulAction A T] {s : S} (h : Stuck A s) (f : S → T)
    (hf : ∀ (a : A) s, f (a • s) = a • f s) : Stuck A (f s) := h.imp fun a h => ⟨h.1, by rw [← hf, h.2]⟩

inductive Rel (S : Type) [MulAction A S] (E : Action GSp A) (n K) : S × GammaElement E.V n K → S × GammaElement E.V n K → Prop where
  | smul (a : A) (s e) : Rel S E n K (a • s, e) (s, a • e)
  | stuck (s e) : Stuck A s → Rel S E n K (s, basePointUnder e) (s, e)

def smashQuotientMap {S T : Type} [MulAction A S] [MulAction A T] (f : S → T) (g : GammaElement E.V m K → GammaElement E'.V n L) (hf : ∀ (a : A) s, f (a • s) = a • f s)
    (hg : ∀ (a : A) e, g (a • e) = a • g e) (h : ∀ e, g (basePointUnder e) = basePointUnder (g e)) : Quot (Rel S E m K) → Quot (Rel T E' n L) :=
  Quot.map (fun x => (f x.1, g x.2)) (by
    rintro _ _ (⟨a, s, e⟩ | ⟨s, e, hs⟩)
    · simp only [hf, hg]; exact .smul ..
    · simp only [h]; exact .stuck _ _ (hs.map f hf))

variable (Y E) in
def smashV : GSp :=
  gammaSpaceMk (fun n K => Quot (Rel (Y.V.obj n) E n K)) (fun θ => smashQuotientMap (fun y => Y.V.map θ y) (fc θ) (face_smul θ) (simplicialOp_smul θ) (fc_nul_comm θ))
    (fun u => smashQuotientMap id (gm u) (fun _ _ => rfl) (gm_smul u) (gm_nul_comm u)) (by rintro n K ⟨x⟩; simp [smashQuotientMap, Quot.map])

def smashHom (f : Y ⟶ Y') (g : E ⟶ E') : smashV Y E ⟶ smashV Y' E' :=
  mkHom _ _ (smashQuotientMap (fun y => f.hom.app _ y) (ap g.hom) (hom_smul f) (ap_smul g) (ap_nul_comm _))
    (by rintro m n K θ ⟨x⟩; exact congrArg (Quot.mk _) (Prod.ext (NatTrans.naturality_apply f.hom θ x.1) (app_simplicialOp _ _ _)))
    (by rintro n K L u ⟨x⟩; exact congrArg (Quot.mk _) (Prod.ext rfl (ap_gm _ _ _)))

def scalar {C : Type*} [Category* C] (E : Action C A) (a : A) : E ⟶ E := ⟨E.ρ a, fun b => ((Commute.all a b).map E.ρ).eq⟩

variable (Y E) in
def smash : Action GSp A where
  V := smashV Y E
  ρ := { toFun a := smashHom (𝟙 Y) (scalar E a)
         map_one' := ap_ext (by rintro n K ⟨x⟩; exact congrArg (Quot.mk _) (Prod.ext rfl (one_smul A x.2)))
         map_mul' a b := ap_ext (by rintro n K ⟨x⟩; exact congrArg (Quot.mk _) (Prod.ext rfl (mul_smul a b x.2))) }

def pair (y : Y.V.obj n) (e : GammaElement E.V n K) : GammaElement (smash Y E).V n K := Quot.mk _ (y, e)

@[elab_as_elim] lemma pair_ind {P : GammaElement (smash Y E).V n K → Prop} (h : ∀ y e, P (pair y e)) (x) : P x := Quot.ind (fun x => h x.1 x.2) x

@[simp] lemma fc_pair_eq_pair_map (θ : m ⟶ n) (y : Y.V.obj m) (e : GammaElement E.V m K) : fc θ (pair y e) = pair (Y.V.map θ y) (fc θ e) := rfl
@[simp] lemma gm_pair (u : K ⟶ L) (y : Y.V.obj n) (e : GammaElement E.V n K) : gm u (pair y e) = pair y (gm u e) := rfl
@[simp] lemma nul_pair_eq_pair_nul (y : Y.V.obj n) (e : GammaElement E.V n K) : basePointUnder (pair y e) = pair y (basePointUnder e) := rfl
@[simp] lemma pair_smul (a : A) (y : Y.V.obj n) (e : GammaElement E.V n K) : pair y (a • e) = a • pair y e := rfl
@[simp] lemma smul_pair (a : A) (y : Y.V.obj n) (e : GammaElement E.V n K) : pair (a • y) e = a • pair y e := Quot.sound (.smul a y e)
lemma pair_stuck {y : Y.V.obj n} (h : Stuck A y) (e : GammaElement E.V n K) : pair y (basePointUnder e) = pair y e := Quot.sound (.stuck y e h)

def pairLift {T : Sort*} (f : Y.V.obj n → GammaElement E.V n K → T) (h : ∀ (a : A) y e, f (a • y) e = f y (a • e))
    (h' : ∀ y e, Stuck A y → f y (basePointUnder e) = f y e) : GammaElement (smash Y E).V n K → T :=
  Quot.lift (fun x => f x.1 x.2) (by rintro _ _ (⟨a, s, e⟩ | ⟨s, e, hs⟩); exacts [h a s e, h' s e hs])

@[simp] lemma pairLift_pair {T : Sort*} (f : Y.V.obj n → GammaElement E.V n K → T) (h h' y e) : pairLift f h h' (pair y e) = f y e := rfl

lemma smash_ext {Z : GSp} {f g : (smash Y E).V ⟶ Z} (h : ∀ n K y (e : GammaElement E.V n K), ap f (pair y e) = ap g (pair y e)) : f = g :=
  ap_ext fun n K => pair_ind (h n K)

def smashMap (f : Y ⟶ Y') (g : E ⟶ E') : smash Y E ⟶ smash Y' E' :=
  ⟨smashHom f g, fun a => smash_ext fun _ _ y e => congrArg (pair (f.hom.app _ y)) (ap_smul g a e)⟩

@[simp] lemma smashMap_pair (f : Y ⟶ Y') (g : E ⟶ E') (y : Y.V.obj n) (e : GammaElement E.V n K) :
    ap (smashMap f g).hom (pair y e) = pair (f.hom.app n y) (ap g.hom e) := rfl

@[simp] lemma smashMap_id : smashMap (𝟙 Y) (𝟙 E) = 𝟙 _ := Action.hom_ext _ _ (smash_ext fun _ _ _ _ => rfl)

lemma smashMap_comp {Y'' : Space A} {E'' : Action GSp A} (f : Y ⟶ Y') (f' : Y' ⟶ Y'') (g : E ⟶ E') (g' : E' ⟶ E'') :
    smashMap f g ≫ smashMap f' g' = smashMap (f ≫ f') (g ≫ g') := Action.hom_ext _ _ (smash_ext fun _ _ _ _ => rfl)

section maps
variable (X) (U : ∀ n, Set (X.V.obj n)) (R)

def mapsSub (n K) : Subgroup (∀ m, (n ⟶ m) → X.V.obj m → GammaElement (un.obj R).V m K) where
  carrier := {φ | (∀ m l (θ : m ⟶ l) α x, fc θ (φ m α x) = φ l (α ≫ θ) (X.V.map θ x)) ∧ (∀ m α (a : A) x, φ m α (a • x) = a • φ m α x) ∧
    ∀ m α x, Stuck A x ∨ x ∈ U m → φ m α x = 1}
  one_mem' := by simp
  mul_mem' h h' := ⟨by simp [h.1, h'.1], by simp [h.2.1, h'.2.1], fun m α x e => by simp [h.2.2 m α x e, h'.2.2 m α x e]⟩
  inv_mem' h := ⟨by simp [h.1], by simp [h.2.1], fun m α x e => by simp [h.2.2 m α x e]⟩

variable {X U R}

lemma sub_ext {φ ψ : mapsSub X R U n K} (h : ∀ m α x, φ.1 m α x = ψ.1 m α x) : φ = ψ := Subtype.ext (funext₃ h)

def post (g : ∀ {m}, GammaElement (un.obj R).V m K → GammaElement (un.obj R').V m L) (h₁ : ∀ m (x y : GammaElement _ m K), g (x * y) = g x * g y)
    (h₂ : ∀ m l (θ : m ⟶ l) x, fc θ (g x) = g (fc θ x)) (h₃ : ∀ m (a : A) (x : GammaElement _ m K), g (a • x) = a • g x) :
    GrpCat.of (mapsSub X R U n K) ⟶ .of (mapsSub X R' U n L) :=
  GrpCat.ofHom <| MonoidHom.mk' (fun φ => ⟨fun m α x => g (φ.1 m α x), by simp [h₂, φ.2.1], by simp [h₃, φ.2.2.1],
    fun m α x e => by simpa [φ.2.2.2 m α x e] using h₁ m 1 1⟩) fun _ _ => sub_ext fun _ _ _ => h₁ ..

def pre {U' : ∀ n, Set (X'.V.obj n)} (θ : m ⟶ n) (f : X' ⟶ X) (h : ∀ n, ∀ x ∈ U' n, f.hom.app n x ∈ U n) :
    GrpCat.of (mapsSub X R U m K) ⟶ .of (mapsSub X' R U' n K) :=
  GrpCat.ofHom <| MonoidHom.mk' (fun φ => ⟨fun l α x => φ.1 l (θ ≫ α) (f.hom.app l x), by simp [φ.2.1], by simp [hom_smul, φ.2.2.1],
    fun l α x e => φ.2.2.2 _ _ _ (e.imp (·.map (fun x => f.hom.app l x) (hom_smul f)) (h l x))⟩) fun _ _ => rfl

variable (X U R) in
def mappingGammaGroup : SimplicialGammaGroup where
  obj n :=
    { obj K := .of (mapsSub X R U n K)
      map u := post (gm u) (by simp) (by simp) (by simp)
      map_id _ := GrpCat.ext fun _ => sub_ext fun _ _ _ => gm_id _
      map_comp _ _ := GrpCat.ext fun _ => sub_ext fun _ _ _ => (gm_gm ..).symm }
  map θ := { app _ := pre θ (𝟙 X) fun _ _ h => h, naturality _ _ _ := rfl }
  map_id _ := NatTrans.ext (funext fun _ => GrpCat.ext fun φ => sub_ext fun m α x => congrArg (φ.1 m · x) (Category.id_comp α))
  map_comp _ _ := rfl

lemma mappingGammaGroup_hom_ext {G : SimplicialGammaGroup} {f g : G ⟶ mappingGammaGroup X R U} (h : ∀ n K φ m α x, ((f.app n).app K φ).1 m α x = ((g.app n).app K φ).1 m α x) :
    f = g := NatTrans.ext (funext fun n => NatTrans.ext (funext fun K => GrpCat.ext fun φ => sub_ext (h n K φ)))

def mapsHom (g : R ⟶ R') : mappingGammaGroup X R U ⟶ mappingGammaGroup X R' U where
  app n := { app K := post (ap (un.map g).hom) (by simp) (by simp) (by simp)
             naturality _ _ u := GrpCat.ext fun φ => sub_ext fun m α x => ap_gm (un.map g).hom u (φ.1 m α x) }
  naturality _ _ _ := rfl

variable (X U R) in
def maps : Action SimplicialGammaGroup A where
  V := mappingGammaGroup X R U
  ρ := { toFun a := mapsHom (scalar R a)
         map_one' := mappingGammaGroup_hom_ext fun _ _ φ m α x => one_smul A (φ.1 m α x)
         map_mul' a b := mappingGammaGroup_hom_ext fun _ _ φ m α x => mul_smul a b (φ.1 m α x) }

def mapsMap (g : R ⟶ R') : maps X R U ⟶ maps X R' U :=
  ⟨mapsHom g, fun a => mappingGammaGroup_hom_ext fun _ _ φ m α x => ap_smul (un.map g) a (φ.1 m α x)⟩

variable (R) in
def res' {U' : ∀ n, Set (X'.V.obj n)} (f : X' ⟶ X) (h : ∀ n, ∀ x ∈ U' n, f.hom.app n x ∈ U n) : maps X R U ⟶ maps X' R U' where
  hom := { app n := { app K := pre (𝟙 n) f h, naturality _ _ _ := rfl }, naturality _ _ _ := rfl }
  comm _ := rfl

variable (R) in
abbrev res (f : X' ⟶ X) : maps X R ⊥ ⟶ maps X' R ⊥ := res' R f fun _ _ h => h

def val (φ : GammaElement (un.obj (maps X R U)).V n K) (α : n ⟶ m) (x : X.V.obj m) : GammaElement (un.obj R).V m K := φ.1 m α x

def ofVal (φ : ∀ m, (n ⟶ m) → X.V.obj m → GammaElement (un.obj R).V m K) (h₁ : ∀ m l (θ : m ⟶ l) α x, fc θ (φ m α x) = φ l (α ≫ θ) (X.V.map θ x))
    (h₂ : ∀ m α (a : A) x, φ m α (a • x) = a • φ m α x) (h₃ : ∀ m α x, Stuck A x ∨ x ∈ U m → φ m α x = 1) :
    GammaElement (un.obj (maps X R U)).V n K := ⟨φ, h₁, h₂, h₃⟩

variable {l : SimplexCategoryᵒᵖ} (φ : GammaElement (un.obj (maps X R U)).V n K) (α : n ⟶ m) (x : X.V.obj m)

lemma val_ext {φ ψ : GammaElement (un.obj (maps X R U)).V n K} (h : ∀ m (α : n ⟶ m) x, val φ α x = val ψ α x) : φ = ψ := sub_ext h
@[simp] lemma val_ofVal (φ h₁ h₂ h₃) : val (ofVal (R := R) (U := U) (K := K) φ h₁ h₂ h₃) α x = φ m α x := rfl
@[simp] lemma simplicialOp_val (θ : m ⟶ l) : fc θ (val φ α x) = val φ (α ≫ θ) (X.V.map θ x) := φ.2.1 ..
@[simp] lemma val_smul (a : A) : val φ α (a • x) = a • val φ α x := φ.2.2.1 ..
lemma val_eq_one (h : Stuck A x ∨ x ∈ U m) : val φ α x = 1 := φ.2.2.2 _ _ _ h
@[simp] lemma val_simplicialOp (θ : n ⟶ l) (α : l ⟶ m) : val (fc θ φ) α x = val φ (θ ≫ α) x := rfl
@[simp] lemma val_gm (u : K ⟶ L) : val (gm u φ) α x = gm u (val φ α x) := rfl
@[simp] lemma val_nul_eq_nul_val : val (basePointUnder φ) α x = basePointUnder (val φ α x) := rfl
@[simp] lemma smul_val (a : A) : val (a • φ) α x = a • val φ α x := rfl
@[simp] lemma val_one : val (1 : GammaElement (un.obj (maps X R U)).V n K) α x = 1 := rfl
@[simp] lemma val_mapsMap (g : R ⟶ R') : val (ap (un.map (mapsMap g)).hom φ) α x = ap (un.map g).hom (val φ α x) := rfl
@[simp] lemma val_res {U' : ∀ n, Set (X'.V.obj n)} (f : X' ⟶ X) (h : ∀ n, ∀ x ∈ U' n, f.hom.app n x ∈ U n) (x) :
    val (ap (un.map (res' R f h)).hom φ) α x = val φ α (f.hom.app m x) := congrArg (val φ · _) (Category.id_comp α)

end maps

structure Fib where
  Q : GSp ⥤ SimplicialGammaGroup
  η : 𝟭 GSp ⟶ Q ⋙ ofGrp
  special : ∀ X, Special (ofGrp.obj (Q.obj X))
  terms : ∀ X n, IsEqv ℤ (disc.map ((η.app X).app n))

variable (Q : Fib)

def Fib.on : Action GSp A ⥤ Action SimplicialGammaGroup A := Q.Q.mapAction A

def Fib.into (E : Action GSp A) : E ⟶ un.obj (Q.on.obj E) := ⟨Q.η.app E.V, fun a => Q.η.naturality (E.ρ a)⟩

@[simp] lemma Fib.map_into (f : E ⟶ E') (x : GammaElement E.V n K) :
    ap (un.map (Q.on.map f)).hom (ap (Q.into E).hom x) = ap (Q.into E').hom (ap f.hom x) := (ap_congr (Q.η.naturality f.hom) x).symm

lemma Fib.into_eq_one {x : GammaElement E.V n K} (h : basePointUnder x = x) : ap (Q.into E).hom x = 1 := by
  rw [← h, ap_nul_comm]; exact nul_eq_one_of_reduced (R := Q.on.obj E) (Q.special _).1 _

variable (R) (X Y)

abbrev TT (U : ∀ n, Set (X.V.obj n) := ⊥) : GSp := (smash Y (un.obj (maps X R U))).V
abbrev MM (U : ∀ n, Set (X.V.obj n) := ⊥) : GSp := (un.obj (maps X (Q.on.obj (smash Y (un.obj R))) U)).V

def mu (U : ∀ n, Set (X.V.obj n) := ⊥) : TT X Y R U ⟶ MM X Y R Q U :=
  mkHom _ _ (pairLift (fun y φ => ofVal (fun _ α x => ap (Q.into _).hom (pair (Y.V.map α y) (val φ α x)))
      (fun _ _ _ _ _ => by rw [← app_simplicialOp, fc_pair_eq_pair_map]; simp) (by simp)
      fun _ α x h => Q.into_eq_one (by simp [val_eq_one φ α x h]))
    (fun a y φ => val_ext (by simp [face_smul]))
    fun y φ h => val_ext fun _ α x => by simp [pair_stuck (h.map (fun y => Y.V.map α y) (face_smul α))])
    (fun θ => pair_ind fun y φ => val_ext (by simp))
    fun u => pair_ind fun y φ => val_ext fun _ α x => ap_gm (Q.into _).hom u (pair (Y.V.map α y) (val φ α x))

def unit : (un.obj R).V ⟶ MM X X R Q :=
  mkHom _ _ (fun r => ofVal (fun _ α x => ap (Q.into _).hom (pair x (fc α r))) (fun _ _ _ _ _ => by rw [← app_simplicialOp, fc_pair_eq_pair_map, fc_fc_eq_fc_comp]) (by simp)
      fun _ α x h => Q.into_eq_one (pair_stuck (h.resolve_right id) _))
    (fun θ r => val_ext (by simp)) fun u r => val_ext fun _ α x => by simp only [val_ofVal, val_gm, ← ap_gm, gm_pair, fc_gm_comm]

variable {X} in
def eval (F : X ⟶ X) : TT X X R ⟶ (un.obj R).V :=
  mkHom _ _ (pairLift (fun x φ => val φ (𝟙 _) (F.hom.app _ x)) (by simp [hom_smul])
    fun x φ h => by simp [val_eq_one φ _ _ (.inl (h.map (fun x => F.hom.app _ x) (hom_smul F)))])
    (fun θ => pair_ind fun y φ => show val (fc θ φ) (𝟙 _) (F.hom.app _ (X.V.map θ y)) = fc θ (val φ (𝟙 _) (F.hom.app _ y)) by simp)
    fun u => pair_ind fun _ _ => rfl

variable {R X Y}

@[simp] lemma val_mu {U} (y : Y.V.obj n) (φ : GammaElement (un.obj (maps X R U)).V n K) (α : n ⟶ m) (x) :
    val (ap (mu X Y R Q U) (pair y φ)) α x = ap (Q.into _).hom (pair (Y.V.map α y) (val φ α x)) := rfl
@[simp] lemma val_unit (r : GammaElement (un.obj R).V n K) (α : n ⟶ m) (x) :
    val (ap (unit X R Q) r) α x = ap (Q.into _).hom (pair x (fc α r)) := rfl
@[simp] lemma eval_pair (F : X ⟶ X) (x : X.V.obj n) (φ : GammaElement (un.obj (maps X R ⊥)).V n K) :
    ap (eval R F) (pair x φ) = val φ (𝟙 _) (F.hom.app _ x) := rfl

end ArtinAllFields.GammaSpaceModel.Dual
