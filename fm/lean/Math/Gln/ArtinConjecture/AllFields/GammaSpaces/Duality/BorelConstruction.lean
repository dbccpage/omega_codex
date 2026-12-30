import Gln.ArtinConjecture.AllFields.GammaSpaces.Foundations.Operations
open CategoryTheory Limits Simplicial Opposite MonoidalCategory
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.Dual

variable {E E' E'' : GSp} {l m n : SimplexCategoryᵒᵖ} {K L M : FinPt}

def GammaElement (E : GSp) (n : SimplexCategoryᵒᵖ) (K : FinPt) : Type := (E.obj n).obj K
def fc (θ : m ⟶ n) (x : GammaElement E m K) : GammaElement E n K := (E.map θ).app K x
def gm (u : K ⟶ L) (x : GammaElement E n K) : GammaElement E n L := (E.obj n).map u x
def ap (f : E ⟶ E') (x : GammaElement E n K) : GammaElement E' n K := (f.app n).app K x
def basePointUnder (x : GammaElement E n K) : GammaElement E n K := gm (FinPt.null K K) x

@[simp] lemma simplicialOp_id (x : GammaElement E n K) : fc (𝟙 n) x = x := by rw [fc, E.map_id]; rfl
@[simp] lemma fc_fc_eq_fc_comp (θ : l ⟶ m) (η : m ⟶ n) (x : GammaElement E l K) : fc η (fc θ x) = fc (θ ≫ η) x := by unfold fc; rw [E.map_comp]; rfl
@[simp] lemma gm_id (x : GammaElement E n K) : gm (𝟙 K) x = x := by rw [gm, (E.obj n).map_id]; rfl
@[simp] lemma gm_gm (u : K ⟶ L) (v : L ⟶ M) (x : GammaElement E n K) : gm v (gm u x) = gm (u ≫ v) x := by
  unfold gm; rw [(E.obj n).map_comp]; rfl
@[simp] lemma fc_gm_comm (θ : m ⟶ n) (u : K ⟶ L) (x : GammaElement E m K) : fc θ (gm u x) = gm u (fc θ x) := NatTrans.naturality_apply (E.map θ) u x
@[simp] lemma ap_gm (f : E ⟶ E') (u : K ⟶ L) (x : GammaElement E n K) : ap f (gm u x) = gm u (ap f x) := NatTrans.naturality_apply (f.app n) u x
@[simp] lemma app_simplicialOp (f : E ⟶ E') (θ : m ⟶ n) (x : GammaElement E m K) : ap f (fc θ x) = fc θ (ap f x) :=
  congrArg (fun g : E.obj m ⟶ E'.obj n => g.app K x) (f.naturality θ)
@[simp] lemma ap_id (x : GammaElement E n K) : ap (𝟙 E) x = x := rfl
@[simp] lemma ap_comp (f : E ⟶ E') (g : E' ⟶ E'') (x : GammaElement E n K) : ap (f ≫ g) x = ap g (ap f x) := rfl
@[simp] lemma ap_nul_comm (f : E ⟶ E') (x : GammaElement E n K) : ap f (basePointUnder x) = basePointUnder (ap f x) := ap_gm _ _ _
@[simp] lemma fc_nul_comm (θ : m ⟶ n) (x : GammaElement E m K) : fc θ (basePointUnder x) = basePointUnder (fc θ x) := fc_gm_comm _ _ _
@[simp] lemma gm_nul_comm (u : K ⟶ L) (x : GammaElement E n K) : gm u (basePointUnder x) = basePointUnder (gm u x) := by
  simp only [basePointUnder, gm_gm]
  exact congrArg (gm · x) (FinPt.hom_ext fun k => by simp [FinPt.null])
@[simp] lemma nul_idempotent (x : GammaElement E n K) : basePointUnder (basePointUnder x) = basePointUnder x := gm_gm _ _ _

lemma ap_ext {f g : E ⟶ E'} (h : ∀ n K (x : GammaElement E n K), ap f x = ap g x) : f = g := GSp.hom_ext h
lemma ap_congr {f g : E ⟶ E'} (h : f = g) (x : GammaElement E n K) : ap f x = ap g x := h ▸ rfl

def gammaSpaceMk (S : SimplexCategoryᵒᵖ → FinPt → Type) (F : ∀ {m n K}, (m ⟶ n) → S m K → S n K) (G : ∀ {n K L}, (K ⟶ L) → S n K → S n L)
    (h : ∀ n K (x : S n K), F (𝟙 n) x = x ∧ G (𝟙 K) x = x ∧ (∀ m l (θ : n ⟶ m) (η : m ⟶ l), F (θ ≫ η) x = F η (F θ x)) ∧
      (∀ L M (u : K ⟶ L) (v : L ⟶ M), G (u ≫ v) x = G v (G u x)) ∧ ∀ m L (θ : n ⟶ m) (u : K ⟶ L), F θ (G u x) = G u (F θ x)) : GSp where
  obj n :=
    { obj := S n, map u := ↾G u
      map_id _ := ConcreteCategory.hom_ext _ _ fun x => (h _ _ x).2.1
      map_comp _ _ := ConcreteCategory.hom_ext _ _ fun x => (h _ _ x).2.2.2.1 .. }
  map θ := { app _ := ↾F θ, naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun x => (h _ _ x).2.2.2.2 .. }
  map_id _ := GammaSet₂.hom_ext fun _ x => (h _ _ x).1
  map_comp _ _ := GammaSet₂.hom_ext fun _ x => (h _ _ x).2.2.1 ..

variable (E E') in
def mkHom (f : ∀ {n K}, GammaElement E n K → GammaElement E' n K) (h : ∀ {m n K} (θ : m ⟶ n) (x : GammaElement E m K), f (fc θ x) = fc θ (f x))
    (h' : ∀ {n K L} (u : K ⟶ L) (x : GammaElement E n K), f (gm u x) = gm u (f x)) : E ⟶ E' where
  app n := { app K := ↾(@f n K), naturality _ _ u := ConcreteCategory.hom_ext _ _ (h' u) }
  naturality _ _ θ := GammaSet₂.hom_ext fun _ => h θ

def Inj (f : E ⟶ E') : Prop := ∀ n K, Function.Injective (ap (n := n) (K := K) f)
def Surj (f : E ⟶ E') : Prop := ∀ n K, Function.Surjective (ap (n := n) (K := K) f)

lemma Inj.mono {f : E ⟶ E'} (h : Inj f) : Mono f := ⟨fun _ _ e => ap_ext fun n K x => h n K (ap_congr e x)⟩

lemma Inj.isIso {f : E ⟶ E'} (h : Inj f) (h' : Surj f) : IsIso f := by
  simp only [NatTrans.isIso_iff_isIso_app, isIso_iff_bijective]
  exact fun n K => ⟨h n K, h' n K⟩

section act
variable {G Γ : Type} [Group G] [Group Γ] {E E' : Action GSp G}

instance : MulAction G (GammaElement E.V n K) where
  smul g x := ap (E.ρ g) x
  one_smul x := ap_congr (map_one E.ρ) x
  mul_smul a b x := ap_congr (map_mul E.ρ a b) x

@[simp] lemma simplicialOp_smul (θ : m ⟶ n) (g : G) (x : GammaElement E.V m K) : fc θ (g • x) = g • fc θ x := (app_simplicialOp _ _ _).symm
@[simp] lemma gm_smul (u : K ⟶ L) (g : G) (x : GammaElement E.V n K) : gm u (g • x) = g • gm u x := (ap_gm _ _ _).symm
@[simp] lemma nul_smul_comm (g : G) (x : GammaElement E.V n K) : basePointUnder (g • x) = g • basePointUnder x := gm_smul _ _ _
@[simp] lemma ap_smul (f : E ⟶ E') (g : G) (x : GammaElement E.V n K) : ap f.hom (g • x) = g • ap f.hom x := ap_congr (f.comm g) x

def edgeFromZero (σ : (nerve (SingleObj G)).obj n) (i : Fin (n.unop.len + 1)) : G := CategoryTheory.Functor.map σ (homOfLE (Fin.zero_le i))

@[simp] lemma nerve_vertex_zero (σ : (nerve (SingleObj G)).obj n) : edgeFromZero σ 0 = 1 := CategoryTheory.Functor.map_id σ 0

lemma edgeFromZero_map_mul (θ : m ⟶ n) (σ : (nerve (SingleObj G)).obj m) (i) :
    edgeFromZero ((nerve (SingleObj G)).map θ σ) i * edgeFromZero σ (θ.unop.toOrderHom 0) = edgeFromZero σ (θ.unop.toOrderHom i) :=
  (Functor.map_comp σ _ _).symm

variable (E) in
def borel₂ : GSp :=
  gammaSpaceMk (fun n K => (nerve (SingleObj G)).obj n × GammaElement E.V n K)
    (fun θ x => ((nerve (SingleObj G)).map θ x.1, edgeFromZero x.1 (θ.unop.toOrderHom 0) • fc θ x.2)) (fun u x => (x.1, gm u x.2))
    fun n K x => ⟨Prod.ext rfl (by simp), by simp, fun _ _ θ η => Prod.ext rfl (by
      dsimp only; rw [simplicialOp_smul, smul_smul, edgeFromZero_map_mul, fc_fc_eq_fc_comp]; rfl), by simp, by simp⟩

def borelMap (f : E ⟶ E') : borel₂ E ⟶ borel₂ E' :=
  mkHom _ _ (fun x => (x.1, ap f.hom x.2)) (fun θ x => Prod.ext rfl ((ap_smul f _ _).trans (congrArg _ (app_simplicialOp _ _ _))))
    fun _ _ => Prod.ext rfl (ap_gm _ _ _)

def borelRestrict (s : Γ →* G) (E : Action GSp G) : borel₂ ((Action.res _ s).obj E) ⟶ borel₂ E :=
  mkHom _ _ (fun x => ((nerveMap s.toFunctor).app _ x.1, x.2)) (fun _ _ => rfl) fun _ _ => rfl

def borelIn {R : GSp} (E : Action GSp G) (f : R ⟶ E.V) (h : ∀ g, f ≫ E.ρ g = f) : cst.obj (nerve (SingleObj G)) ⊗ R ⟶ borel₂ E :=
  mkHom _ _ (fun x => (x.1, ap f x.2))
    (fun θ x => Prod.ext rfl ((ap_congr (h (edgeFromZero x.1 (θ.unop.toOrderHom 0))) _).symm.trans (congrArg (ap (E.ρ _)) (app_simplicialOp f θ x.2))))
    fun u x => Prod.ext rfl (ap_gm f u x.2)

def borelOut {R : GSp} (E : Action GSp G) (f : E.V ⟶ R) (h : ∀ g, E.ρ g ≫ f = f) : borel₂ E ⟶ cst.obj (nerve (SingleObj G)) ⊗ R :=
  mkHom _ _ (fun x => (x.1, ap f x.2)) (fun θ x => Prod.ext rfl ((ap_congr (h _) _).trans (app_simplicialOp f θ x.2)))
    fun u x => Prod.ext rfl (ap_gm f u x.2)

structure Layered (π : G →* G) (f : E ⟶ E') where
  inj : Inj f.hom
  top : ℕ
  rk : ∀ {n K}, GammaElement E'.V n K → ℕ
  col : ∀ {n K}, GammaElement E'.V n K → G
  rk_le : ∀ {n K} (x : GammaElement E'.V n K), rk x ≤ top
  rk_ap : ∀ {n K} (x : GammaElement E.V n K), rk (ap f.hom x) = 0
  rk_zero : ∀ {n K} (x : GammaElement E'.V n K), rk x = 0 → basePointUnder x = x ∨ ∃ y, ap f.hom y = x
  rk_smul : ∀ {n K} (g : G) (x : GammaElement E'.V n K), rk (g • x) = rk x
  rk_gm : ∀ {n K L} (u : K ⟶ L) (x : GammaElement E'.V n K), rk (gm u x) = rk x
  rank_face_le : ∀ {m n K} (θ : m ⟶ n) (x : GammaElement E'.V m K), rk (fc θ x) ≤ rk x
  col_gm : ∀ {n K L} (u : K ⟶ L) (x : GammaElement E'.V n K), col (gm u x) = col x
  colour_face : ∀ {m n K} (θ : m ⟶ n) (x : GammaElement E'.V m K), rk x ≠ 0 → rk (fc θ x) = rk x → col (fc θ x) = col x
  col_smul : ∀ {n K} (g : G) (x : GammaElement E'.V n K), rk x ≠ 0 → π (col (g • x)) = π (g * col x)

def un : Action SimplicialGammaGroup G ⥤ Action GSp G := ofGrp.mapAction G

variable {R R' : Action SimplicialGammaGroup G}

instance : Group (GammaElement (un.obj R).V n K) := ((R.V.obj n).obj K).str

instance : MulDistribMulAction G (GammaElement (un.obj R).V n K) where
  smul_mul g := map_mul (((R.ρ g).app n).app K).hom
  smul_one g := map_one (((R.ρ g).app n).app K).hom

@[simp] lemma simplicialOp_mul (θ : m ⟶ n) (x y : GammaElement (un.obj R).V m K) : fc θ (x * y) = fc θ x * fc θ y := map_mul ((R.V.map θ).app K).hom x y
@[simp] lemma simplicialOp_inv (θ : m ⟶ n) (x : GammaElement (un.obj R).V m K) : fc θ x⁻¹ = (fc θ x)⁻¹ := map_inv ((R.V.map θ).app K).hom x
@[simp] lemma fc_one_eq_one (θ : m ⟶ n) : fc θ (1 : GammaElement (un.obj R).V m K) = 1 := map_one ((R.V.map θ).app K).hom
@[simp] lemma gm_mul (u : K ⟶ L) (x y : GammaElement (un.obj R).V n K) : gm u (x * y) = gm u x * gm u y := map_mul ((R.V.obj n).map u).hom x y
@[simp] lemma gm_one (u : K ⟶ L) : gm u (1 : GammaElement (un.obj R).V n K) = 1 := map_one ((R.V.obj n).map u).hom
@[simp] lemma basePointUnder_one : basePointUnder (1 : GammaElement (un.obj R).V n K) = 1 := gm_one _
@[simp] lemma ap_mul (f : R ⟶ R') (x y : GammaElement (un.obj R).V n K) :
    ap (un.map f).hom (x * y) = ap (un.map f).hom x * ap (un.map f).hom y := map_mul ((f.hom.app n).app K).hom x y
@[simp] lemma ap_one (f : R ⟶ R') : ap (un.map f).hom (1 : GammaElement (un.obj R).V n K) = 1 := map_one ((f.hom.app n).app K).hom

lemma nul_eq_one_of_reduced (h : Reduced (un.obj R).V) (x : GammaElement (un.obj R).V n K) : basePointUnder x = 1 := by
  have : Unique (GammaElement (un.obj R).V n .nil) := (h n).some
  rw [← gm_one (FinPt.null .nil K), Subsingleton.elim 1 (gm (FinPt.null K .nil) x), gm_gm]; rfl

end act
end ArtinAllFields.GammaSpaceModel.Dual
