import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.TotalComplex
noncomputable section
namespace ArtinAllFields.EF.Sh
open CategoryTheory Limits CochainComplex
variable {𝒞 𝒟 : Type*} [Category 𝒞] [Preadditive 𝒞] [Category 𝒟] [Preadditive 𝒟] {A : Type} [CommRing A]

structure AsCone {V W : CochainComplex 𝒞 ℤ} (f : V ⟶ W) (K : CochainComplex 𝒞 ℤ) where
  inr : W ⟶ K
  inl : ∀ i j, V.X i ⟶ K.X j
  d : ∀ i j k, i + 1 = j → j + 1 = k → f.f j ≫ inr.f j = V.d j k ≫ inl k j + inl j i ≫ K.d i j
  split : ∀ i j, i + 1 = j → ∃ p q, inl j i ≫ p = 𝟙 _ ∧ inr.f i ≫ q = 𝟙 _ ∧ inl j i ≫ q = 0 ∧ inr.f i ≫ p = 0 ∧ p ≫ inl j i + q ≫ inr.f i = 𝟙 _

namespace AsCone
section
variable {V W K V' W' K' : CochainComplex 𝒞 ℤ} {f : V ⟶ W} {f' : V' ⟶ W'} (c : AsCone f K) {c' : AsCone f' K'} {a : V ⟶ V'} {b : W ⟶ W'} {g : K ⟶ K'}

variable (c' a b g) in
def Hom : Prop := c.inr ≫ g = b ≫ c'.inr ∧ ∀ i j, i + 1 = j → c.inl j i ≫ g.f i = a.f j ≫ c'.inl j i

section
variable [HasBinaryBiproducts 𝒞]

variable (f) in
def std : AsCone f (mappingCone f) where
  inr := mappingCone.inr f
  inl j i := if h : i + 1 = j then (mappingCone.inl f).v j i (by omega) else 0
  d i j k h h' := by simp [h, h', mappingCone.inl_v_d f j i k (by omega) (by omega)]
  split i j h := ⟨(mappingCone.fst f).1.v i j h, (mappingCone.snd f).v i i (by simp), by simpa [h] using mappingCone.id_X f i j h⟩

theorem std_hom (h : f ≫ b = a ≫ f') : (std f).Hom (std f') a b (mappingCone.map f f' a b h) :=
  ⟨by simp [std, mappingCone.map], fun i j e => by simp [std, e, mappingCone.map]⟩
end

theorem ext_X {i} {Z : 𝒞} {u v : K.X i ⟶ Z} (h : c.inl (i + 1) i ≫ u = c.inl _ i ≫ v) (h' : c.inr.f i ≫ u = c.inr.f i ≫ v) : u = v := by
  obtain ⟨p, q, -, -, -, -, e⟩ := c.split i _ rfl
  rw [← Category.id_comp u, ← Category.id_comp v, ← e]
  simp [h, h']

theorem exists_hom (c' : AsCone f K') : ∃ g, c.Hom c' (𝟙 _) (𝟙 _) g := by
  have k (i) : ∃ g : K.X i ⟶ K'.X i, c.inl (i + 1) i ≫ g = c'.inl _ i ∧ c.inr.f i ≫ g = c'.inr.f i := by
    obtain ⟨p, q, h₁, h₂, h₃, h₄, -⟩ := c.split i _ rfl
    exact ⟨p ≫ c'.inl _ i + q ≫ c'.inr.f i, by simp [reassoc_of% h₁, reassoc_of% h₂, reassoc_of% h₃, reassoc_of% h₄]⟩
  choose g l r using k
  refine ⟨⟨g, ?_⟩, by ext; simp [r], by rintro i _ rfl; simp [l]⟩
  rintro i _ rfl
  refine c.ext_X ?_ (by simp [reassoc_of% r, r])
  simpa [l, r, reassoc_of% l, c'.d i _ _ rfl rfl] using c.d i _ _ rfl rfl =≫ g _

variable {c} in
theorem Hom.unique {a' b' g'} (h : c.Hom c' a b g) (h' : c.Hom c' a' b' g') (ea : a = a') (eb : b = b') : g = g' := by
  subst ea eb
  exact HomologicalComplex.hom_ext _ _ fun i => c.ext_X ((h.2 i _ rfl).trans (h'.2 i _ rfl).symm) congr($(h.1.trans h'.1.symm).f i)

variable {c} in
theorem Hom.comp {V'' W'' K''} {f'' : V'' ⟶ W''} {c'' : AsCone f'' K''} {a' b' g'} (h : c.Hom c' a b g) (h' : c'.Hom c'' a' b' g') :
    c.Hom c'' (a ≫ a') (b ≫ b') (g ≫ g') := ⟨by simp [reassoc_of% h.1, h'.1], fun i j e => by simp [reassoc_of% h.2 i j e, h'.2 i j e]⟩

theorem exists_iso (c' : AsCone f K') : ∃ e : K ≅ K', c.Hom c' (𝟙 _) (𝟙 _) e.hom := by
  obtain ⟨g, h⟩ := c.exists_hom c'
  obtain ⟨g', h'⟩ := c'.exists_hom c
  have o {K} (c : AsCone f K) : c.Hom c (𝟙 _ ≫ 𝟙 _) (𝟙 _ ≫ 𝟙 _) (𝟙 _) := by simp [Hom]
  exact ⟨⟨g, g', (h.comp h').unique (o c) rfl rfl, (h'.comp h).unique (o c') rfl rfl⟩, h⟩

section
variable [HasBinaryBiproducts 𝒞]

def iso : K ≅ mappingCone f := (c.exists_iso (std f)).choose

theorem iso_hom : c.Hom (std f) (𝟙 _) (𝟙 _) c.iso.hom := (c.exists_iso (std f)).choose_spec

theorem inr_iso : c.inr ≫ c.iso.hom = mappingCone.inr f := c.iso_hom.1.trans (Category.id_comp _)

variable {c} in
theorem Hom.iso (h : c.Hom c' a b g) (e : f ≫ b = a ≫ f') : g ≫ c'.iso.hom = c.iso.hom ≫ mappingCone.map f f' a b e :=
  (h.comp c'.iso_hom).unique (c.iso_hom.comp (std_hom e)) (by simp) (by simp)
end

def map (F : 𝒞 ⥤ 𝒟) [F.Additive] : AsCone ((onComplexes F).map f) ((onComplexes F).obj K) where
  inr := (onComplexes F).map c.inr
  inl i j := F.map (c.inl i j)
  d i j k h h' := by
    have := congrArg F.map (c.d i j k h h')
    simp only [F.map_comp, F.map_add] at this; exact this
  split i j h := by
    obtain ⟨p, q, h₁, h₂, h₃, h₄, h₅⟩ := c.split i j h
    apply_fun F.map at h₁ h₂ h₃ h₄ h₅
    simp only [F.map_comp, F.map_add, F.map_id, F.map_zero] at h₁ h₂ h₃ h₄ h₅
    exact ⟨_, _, h₁, h₂, h₃, h₄, h₅⟩

variable {c} in
theorem Hom.map (h : c.Hom c' a b g) (F : 𝒞 ⥤ 𝒟) [F.Additive] : (c.map F).Hom (c'.map F) ((onComplexes F).map a) ((onComplexes F).map b) ((onComplexes F).map g) :=
  ⟨((CommSq.mk h.1).map (onComplexes F)).w, fun i j e => ((CommSq.mk (h.2 i j e)).map F).w⟩

variable (Φ : 𝒞 ⥤ ArtinAllFields.OperatorCalculus.Cx A) [Φ.Additive]

protected def tot : AsCone ((tot Φ).map f) ((tot Φ).obj K) where
  inr := (tot Φ).map c.inr
  inl := totMat Φ c.inl
  d i j k h h' := by simpa using totMat_d Φ (f := f ≫ c.inr) (g := 0) (h := c.inl) (fun i j k h h' => by simpa using c.d i j k h h') i j k h h'
  split i j h := by
    choose p q h₁ h₂ h₃ h₄ h₅ using fun i => c.split i _ rfl
    have ex {M} {u v : ((tot Φ).obj V).X j ⟶ M} (k : ∀ a b, a + b = i → totOf Φ V (a + 1) b j ≫ u = totOf Φ V _ b j ≫ v) : u = v :=
      tot_ext ((add_right_surjective 1).forall.2 fun a b e => k a b (by omega))
    refine ⟨totDesc Φ i fun a b => (Φ.map (p a)).f b ≫ totOf Φ _ _ b j, totDesc Φ i fun a b => (Φ.map (q a)).f b ≫ totOf Φ _ _ b i,
      ex ?_, tot_ext ?_, ex ?_, tot_ext ?_, tot_ext ?_⟩ <;> intro a b e <;> have e' : a + 1 + b = j := (by omega)
    · simpa [totOf_desc e, totOf_mat_assoc e' e] using congr((Φ.map $(h₁ a)).f b ≫ totOf Φ _ _ b j)
    · simpa [totOf_desc e] using congr((Φ.map $(h₂ a)).f b ≫ totOf Φ _ _ b i)
    · simpa [totOf_desc e, totOf_mat_assoc e' e] using congr((Φ.map $(h₃ a)).f b ≫ totOf Φ _ _ b i)
    · simpa [totOf_desc e] using congr((Φ.map $(h₄ a)).f b ≫ totOf Φ _ _ b j)
    · simpa [totOf_desc_assoc e, totOf_mat e' e] using congr((Φ.map $(h₅ a)).f b ≫ totOf Φ _ _ b i)

variable {c} in
protected theorem Hom.tot (h : c.Hom c' a b g) : (c.tot Φ).Hom (c'.tot Φ) ((tot Φ).map a) ((tot Φ).map b) ((tot Φ).map g) :=
  ⟨((CommSq.mk h.1).map (tot Φ)).w, fun i j k => tot_ext fun u v e => by
    have e' : u - 1 + v = i := by omega
    simpa [AsCone.tot, totOf_mat e e', totOf_mat_assoc e e'] using congr((Φ.map $(h.2 (u - 1) u (by simp))).f v ≫ totOf Φ _ _ v i)⟩

variable {Φ} in
theorem hom_totMap {Ψ : 𝒞 ⥤ ArtinAllFields.OperatorCalculus.Cx A} [Ψ.Additive] (T : Φ ⟶ Ψ) :
    (c.tot Φ).Hom (c.tot Ψ) ((totMap T).app _) ((totMap T).app _) ((totMap T).app _) :=
  ⟨(totMap T).naturality _, fun i j k => tot_ext fun u v e => by
    have e' : u - 1 + v = i := by omega
    simpa [AsCone.tot, totOf_mat e e', totOf_mat_assoc e e', -NatTrans.naturality] using
      congr($(T.naturality (c.inl u (u - 1))).f v ≫ totOf Ψ _ _ v i)⟩
end

open ArtinAllFields.OperatorCalculus (piMap piMod)
variable {I : Type} {B : I → Type} [∀ i, CommRing (B i)] {V W K V' W' K' : ∀ i, ArtinAllFields.OperatorCalculus.Cx (B i)} {f : ∀ i, V i ⟶ W i} {f' : ∀ i, V' i ⟶ W' i}

theorem pi_eq {M N : ∀ i, ModuleCat.{0} (B i)} {f g : ∀ i, M i ⟶ N i} (h : ∀ i, f i = g i) : ArtinAllFields.OperatorCalculus.CoefficientChange.piHom M N f = ArtinAllFields.OperatorCalculus.CoefficientChange.piHom M N g :=
  congrArg _ (funext h)

def pi (c : ∀ i, AsCone (f i) (K i)) : AsCone (piMap f) (ArtinAllFields.OperatorCalculus.pi K) where
  inr := piMap fun n => (c n).inr
  inl i j := ArtinAllFields.OperatorCalculus.CoefficientChange.piHom _ _ fun n => (c n).inl i j
  d i j k h h' := (pi_eq fun n => (c n).d i j k h h' :)
  split i j h := by
    choose p q h₁ h₂ h₃ h₄ h₅ using fun n => (c n).split i j h
    exact ⟨ArtinAllFields.OperatorCalculus.CoefficientChange.piHom _ _ p, ArtinAllFields.OperatorCalculus.CoefficientChange.piHom _ _ q, (pi_eq h₁ :), (pi_eq h₂ :), (pi_eq h₃ :), (pi_eq h₄ :), (pi_eq h₅ :)⟩

theorem hom_pi {c : ∀ i, AsCone (f i) (K i)} {c' : ∀ i, AsCone (f' i) (K' i)} {a : ∀ i, V i ⟶ V' i} {b : ∀ i, W i ⟶ W' i} {g : ∀ i, K i ⟶ K' i}
    (h : ∀ i, (c i).Hom (c' i) (a i) (b i) (g i)) : (pi c).Hom (pi c') (piMap a) (piMap b) (piMap g) :=
  ⟨(congrArg (piMap (Y := W) (Y' := K')) (funext fun i => (h i).1) :), fun i j e => (pi_eq fun n => (h n).2 i j e :)⟩

end AsCone

namespace Tot
variable {I ι : Type} {κ : Type 1} {𝒞 : I → Type 1} [∀ i, Category.{0} (𝒞 i)] [∀ i, Preadditive (𝒞 i)] [∀ i, HasBinaryBiproducts (𝒞 i)]
  (P : (∀ i, CochainComplex (𝒞 i) ℤ) ⥤ ArtinAllFields.OperatorCalculus.Cx A) (τ : κ → (P ⟶ P))

structure Cones where
  e : ∀ {V W : ∀ i, CochainComplex (𝒞 i) ℤ} (f : V ⟶ W), P.obj (fun i => mappingCone (f i)) ≅ mappingCone (P.map f)
  inr : ∀ {V W : ∀ i, CochainComplex (𝒞 i) ℤ} (f : V ⟶ W), P.map (X := W) (fun i => mappingCone.inr (f i)) ≫ (e f).hom = mappingCone.inr _
  op : ∀ {V W : ∀ i, CochainComplex (𝒞 i) ℤ} (f : V ⟶ W) T, (τ T).app _ ≫ (e f).hom = (e f).hom ≫ mappingCone.map _ _ _ _ ((τ T).naturality f)
  nat : ∀ {V W V' W' : ∀ i, CochainComplex (𝒞 i) ℤ} (f : V ⟶ W) (f' : V' ⟶ W') (a : V ⟶ V') (b : W ⟶ W') (h : ∀ i, f i ≫ b i = a i ≫ f' i),
    P.map (X := fun i => mappingCone (f i)) (Y := fun i => mappingCone (f' i)) (fun i => mappingCone.map _ _ _ _ (h i)) ≫ (e f').hom =
      (e f).hom ≫ mappingCone.map _ _ _ _ ((CommSq.mk (f := f) (g := a) (h := b) (i := f') (funext h)).map P).w

def onKos (Z : ∀ i, Kos ι (𝒞 i)) : Kos ι (ModuleCat.{0} A) :=
  ⟨P.obj fun i => (Z i).C, fun a => P.map fun i => (Z i).U a, fun a b =>
    (P.map_comp _ _).symm.trans (.trans (congrArg P.map (funext fun i => (Z i).comm a b)) (P.map_comp _ _))⟩

def kosMap {Z Z' : ∀ i, Kos ι (𝒞 i)} (φ : ∀ i, Z i ⟶ Z' i) : onKos P Z ⟶ onKos P Z' :=
  ⟨P.map fun i => (φ i).1, fun a => (P.map_comp _ _).symm.trans (.trans (congrArg P.map (funext fun i => (φ i).2 a)) (P.map_comp _ _))⟩

variable {P τ}

def kosOp (T : P ⟶ P) (Z : ∀ i, Kos ι (𝒞 i)) : onKos P Z ⟶ onKos P Z := ⟨T.app _, fun _ => T.naturality _⟩

theorem Cones.kos (c : Cones P τ) (l : List ι) :
    ∃ e : ∀ Z : ∀ i, Kos ι (𝒞 i), onKos P (fun i => (Kos.cones l).obj (Z i)) ≅ (Kos.cones l).obj (onKos P Z),
      (∀ Z T, kosOp (τ T) _ ≫ (e Z).hom = (e Z).hom ≫ (Kos.cones l).map (kosOp (τ T) Z)) ∧
      ∀ (Z Z' : ∀ i, Kos ι (𝒞 i)) (φ : ∀ i, Z i ⟶ Z' i),
        kosMap P (fun i => (Kos.cones l).map (φ i)) ≫ (e Z').hom = (e Z).hom ≫ (Kos.cones l).map (kosMap P φ) := by
  induction l with
  | nil => exact ⟨fun Z => .refl (onKos P Z), fun Z T => (Category.comp_id (kosOp (τ T) Z)).trans (Category.id_comp _).symm,
      fun _ _ φ => (Category.comp_id (kosMap P φ)).trans (Category.id_comp _).symm⟩
  | cons k l ih =>
    obtain ⟨e, h₁, h₂⟩ := ih
    let U (Z : ∀ i, Kos ι (𝒞 i)) (a) : (fun i => (Z i).C) ⟶ fun i => (Z i).C := fun i => (Z i).U a
    let mk {Z Z' : Kos ι (ModuleCat.{0} A)} (e : Z.C ≅ Z'.C) (h : ∀ a, Z.U a ≫ e.hom = e.hom ≫ Z'.U a) : Z ≅ Z' :=
      ⟨⟨e.hom, h⟩, ⟨e.inv, fun a => (CommSq.mk (h a)).vert_inv.w⟩, Subtype.ext e.hom_inv_id, Subtype.ext e.inv_hom_id⟩
    obtain ⟨s, s₁, s₂⟩ : ∃ e : ∀ Z : ∀ i, Kos ι (𝒞 i), onKos P (fun i => (Kos.cone k).obj (Z i)) ≅ (Kos.cone k).obj (onKos P Z),
        (∀ Z T, kosOp (τ T) _ ≫ (e Z).hom = (e Z).hom ≫ (Kos.cone k).map (kosOp (τ T) Z)) ∧
        ∀ (Z Z' : ∀ i, Kos ι (𝒞 i)) (φ : ∀ i, Z i ⟶ Z' i),
          kosMap P (fun i => (Kos.cone k).map (φ i)) ≫ (e Z').hom = (e Z).hom ≫ (Kos.cone k).map (kosMap P φ) :=
      ⟨fun Z => mk (c.e (U Z k)) fun a => c.nat (U Z k) (U Z k) (U Z a) (U Z a) fun i => (Z i).comm k a, fun Z T => Subtype.ext (c.op (U Z k) T),
        fun Z Z' φ => Subtype.ext (c.nat (U Z k) (U Z' k) (fun i => (φ i).1) (fun i => (φ i).1) fun i => (φ i).2 k)⟩
    exact ⟨fun Z => (s _ ≪≫ (Kos.cone k).mapIso (e Z) :), fun Z T => (((CommSq.mk (s₁ _ T)).vert_comp ((CommSq.mk (h₁ Z T)).map (Kos.cone k))).w :),
      fun Z Z' φ => (((CommSq.mk (s₂ _ _ _)).vert_comp ((CommSq.mk (h₂ Z Z' φ)).map (Kos.cone k))).w :)⟩

def cones {R : ℕ → Type} [∀ j, CommRing (R j)] {𝒞 : StageIndex₂ → Type 1} [∀ i, Category.{0} (𝒞 i)] [∀ i, Preadditive (𝒞 i)] [∀ i, HasBinaryBiproducts (𝒞 i)]
    (x : StageRingProduct R →+* A) (Φ : ∀ i : StageIndex₂, 𝒞 i ⥤ ArtinAllFields.OperatorCalculus.Cx (R i.1)) [∀ i, (Φ i).Additive] (τ : κ → ∀ i, Φ i ⟶ Φ i) :
    Cones (Functor.pi (fun i => tot (Φ i)) ⋙ patchingFunctor x) fun T => Functor.whiskerRight (NatTrans.pi fun i => totMap (τ T i)) _ :=
  let c {V W : ∀ i, CochainComplex (𝒞 i) ℤ} (f : V ⟶ W) := (AsCone.pi fun i => (AsCone.std (f i)).tot (Φ i)).map (ArtinAllFields.OperatorCalculus.tens x).F
  { e f := (c f).iso
    inr f := (c f).inr_iso
    op f T := ((AsCone.hom_pi fun i => (AsCone.std (f i)).hom_totMap (τ T i)).map (ArtinAllFields.OperatorCalculus.tens x).F).iso _
    nat _ _ _ _ h := ((AsCone.hom_pi fun i => (AsCone.std_hom (h i)).tot (Φ i)).map (ArtinAllFields.OperatorCalculus.tens x).F).iso _ }

end Tot
end ArtinAllFields.EF.Sh
