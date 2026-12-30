import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.FixedFieldDefs
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.TotalComplexLimit
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Operators
noncomputable section
namespace ArtinAllFields.EF.MC.Th
open CategoryTheory Limits MonoidalCategory Sh CochainComplex
variable {A ι : Type} [CommRing A]

section
variable {𝒞 : Type*} [Category 𝒞] {Φ : 𝒞 ⥤ ArtinAllFields.OperatorCalculus.Cx A} {T T' : Φ ⟶ Φ} {V W Y : 𝒞} {U : ι → (V ⟶ V)}
  {a : Homotopy (T.app V) 0} {b : Homotopy (T.app W) 0} {c : Homotopy (T.app Y) 0} {f f' : V ⟶ W} {g : W ⟶ Y}

variable (a b f) in
def CommutesWithHomotopy : Prop := ∀ i j, (Φ.map f).f i ≫ b.hom i j = a.hom i j ≫ (Φ.map f).f j

variable (T V U) in
def NullOn : Prop := ∃ h : Homotopy (T.app V) 0, ∀ u, CommutesWithHomotopy h h (U u)

theorem NullOn.nullOn_of_naturalHomotopy (h : NaturallyHomotopic T 0) : NullOn T V U := h.elim fun h k => ⟨h V, fun _ => k _ _ _⟩

theorem NullOn.add : NullOn T V U → NullOn T' V U → NullOn (T + T') V U := fun ⟨a, h⟩ ⟨b, k⟩ =>
  ⟨⟨a.hom + b.hom, (a.add b).zero, fun i => ((a.add b).comm i).trans (congrArg _ (add_zero 0))⟩, fun u i j => by simp [h u i j, k u i j]⟩

variable (T') in
theorem NullOn.comp : NullOn T V U → NullOn (T ≫ T') V U := fun ⟨a, h⟩ =>
  ⟨⟨_, (a.compRight (T'.app V)).zero, fun i => ((a.compRight (T'.app V)).comm i).trans (congrArg _ zero_comp)⟩, fun u i j => by
    simpa [reassoc_of% h u i j, -NatTrans.naturality] using congr(a.hom i j ≫ ($(T'.naturality (U u))).f j)⟩

variable [Preadditive 𝒞] [Φ.Additive]

theorem NullOn.of_zero (z : IsZero V) : NullOn T V U := ⟨.ofEq ((Φ.map_isZero z).eq_of_src _ _), fun _ _ _ => by simp⟩

theorem CommutesWithHomotopy.zero : CommutesWithHomotopy a b 0 := fun i j => by simp
theorem CommutesWithHomotopy.neg (h : CommutesWithHomotopy a b f) : CommutesWithHomotopy a b (-f) := fun i j => by simp [h i j]
theorem CommutesWithHomotopy.add (h : CommutesWithHomotopy a b f) (k : CommutesWithHomotopy a b f') : CommutesWithHomotopy a b (f + f') := fun i j => by simp [h i j, k i j]
theorem CommutesWithHomotopy.comp (h : CommutesWithHomotopy a b f) (k : CommutesWithHomotopy b c g) : CommutesWithHomotopy a c (f ≫ g) := fun i j => by simp [reassoc_of% h i j, k i j]

variable (a b) in
theorem CommutesWithHomotopy.split {l : V ⟶ Y} {r : W ⟶ Y} {p q} (h₁ : l ≫ p = 𝟙 _) (h₂ : r ≫ q = 𝟙 _) (h₃ : l ≫ q = 0) (h₄ : r ≫ p = 0) (h : p ≫ l + q ≫ r = 𝟙 _) :
    ∃ c : Homotopy (T.app Y) 0, CommutesWithHomotopy a c l ∧ CommutesWithHomotopy b c r ∧ CommutesWithHomotopy c a p ∧ CommutesWithHomotopy c b q := by
  have m {V W Y : 𝒞} (f : V ⟶ W) (g : W ⟶ Y) (i) : (Φ.map f).f i ≫ (Φ.map g).f i = (Φ.map (f ≫ g)).f i := by simp
  refine ⟨(Homotopy.ofEq (by simpa [-NatTrans.naturality] using congr(T.app Y ≫ Φ.map $h.symm))).trans
    ((((a.compRight (Φ.map l)).compLeft (Φ.map p)).add ((b.compRight (Φ.map r)).compLeft (Φ.map q))).trans (.ofEq (by simp))), ?_, ?_, ?_, ?_⟩ <;>
  intro i j <;> simp [m, reassoc_of% m, h₁, h₂, h₃, h₄]

variable (T) in
def NullKos (K : Kos ι 𝒞) : Prop := ∃ h : ∀ a, Homotopy (T.app (K.C.X a)) 0, (∀ a, CommutesWithHomotopy (h _) (h _) (K.C.d a (a + 1))) ∧ ∀ a u, CommutesWithHomotopy (h a) (h a) ((K.U u).f a)

theorem NullKos.cone [HasBinaryBiproducts 𝒞] {K : Kos ι 𝒞} (h : NullKos T K) (k) : NullKos T ((Kos.cone k).obj K) := by
  obtain ⟨h, d, u⟩ := h
  choose c l r p q using fun a => CommutesWithHomotopy.split (h (a + 1)) (h a) (by simp) (by simp) (by simp) (by simp) (mappingCone.id_X (K.U k) a _ rfl)
  have mat {a b} (f : (mappingCone (K.U k)).X a ⟶ (mappingCone (K.U k)).X b) (x : CommutesWithHomotopy (c a) (h _) (f ≫ (mappingCone.fst (K.U k)).1.v b _ rfl))
      (y : CommutesWithHomotopy (c a) (h b) (f ≫ (mappingCone.snd (K.U k)).v b b (add_zero b))) : CommutesWithHomotopy (c a) (c b) f := by
    have := (x.comp (l b)).add (y.comp (r b))
    rwa [Category.assoc, Category.assoc, ← Preadditive.comp_add, mappingCone.id_X, Category.comp_id] at this
  refine ⟨c, fun a => mat ((mappingCone (K.U k)).d a (a + 1)) ?_ ?_, fun a v => mat ((mappingCone.map _ _ _ _ (K.comm k v)).f a) ?_ ?_⟩
  · rw [mappingCone.d_fst_v _ _ _ _ rfl]; exact ((p a).comp (d _)).neg
  · rw [mappingCone.d_snd_v _ _ _ rfl]; exact ((p a).comp (u _ _)).add ((q a).comp (d _))
  · convert (p a).comp (u _ v) using 1; simp [mappingCone.ext_from_iff _ (a + 1) a rfl, mappingCone.map]
  · convert (q a).comp (u _ v) using 1; simp [mappingCone.ext_from_iff _ (a + 1) a rfl, mappingCone.map]

theorem NullKos.cones [HasBinaryBiproducts 𝒞] {K : Kos ι 𝒞} (h : NullKos T K) : ∀ l, NullKos T ((Kos.cones l).obj K)
  | [] => h
  | k :: l => (h.cones l).cone k

theorem NullKos.tot {K : Kos ι 𝒞} (h : NullKos T K) : ArtinAllFields.OperatorCalculus.Htpy ((totMap T).app K.C) 0 := by
  obtain ⟨h, nat, -⟩ := h
  unfold CommutesWithHomotopy at nat
  obtain ⟨H, e⟩ : ∃ H : ∀ n n', ((Sh.tot Φ).obj K.C).X n ⟶ ((Sh.tot Φ).obj K.C).X n', ∀ {a b b' n n'}, a + b = n → a + b' = n' →
      totOf Φ K.C a b n ≫ H n n' = a.negOnePow • (h _).hom b b' ≫ totOf Φ K.C a b' n' :=
    ⟨fun n n' => totDesc Φ n fun a b => a.negOnePow • (h _).hom b (n' - a) ≫ totOf Φ K.C a _ n', fun {a b b' n n'} s t => by
      obtain rfl : b' = n' - a := by omega
      exact totOf_desc s _⟩
  refine Tot.htpy_iff.2 ⟨H, fun i j k hi hk => tot_ext fun a b s => ?_⟩
  obtain ⟨c, rfl⟩ : ∃ c, c + 1 = b := ⟨b - 1, by simp⟩
  have s₁ : a + c = i := by omega
  rw [totOf_totMap, (h _).comm, dNext_eq (i' := c + 1 + 1) _ rfl, prevD_eq (j' := c) _ rfl]
  simp [totOf_d_assoc s rfl rfl hk, reassoc_of% e s s₁, totOf_d s₁ rfl rfl hi, e (show a + (c + 1 + 1) = k by omega) s,
    e (show a + 1 + (c + 1) = k by omega) (show a + 1 + c = j by omega), Int.negOnePow_succ, smul_smul, reassoc_of% nat]
  abel

theorem NullOn.sharp [HasBinaryBiproducts 𝒞] [HasZeroObject 𝒞] [Linear A 𝒞] [MonoidalCategory 𝒞] [MonoidalPreadditive 𝒞] [MonoidalLinear A 𝒞] [Fintype ι]
    (h : NullOn T (V ⊗ W) fun φ : W ⟶ W => V ◁ φ) (U : ι → (W ⟶ W)) (c) (s : ι → A) : ArtinAllFields.OperatorCalculus.Htpy ((totMap T).app (kos.obj ((Kos.ofNat (Φ := onComplexes (tensorRight W))
      (fun u => NatTrans.mapHomologicalComplex ((tensoringRight 𝒞).map (U u)) _) c s).obj ((HomologicalComplex.single _ _ 0).obj V)))) 0 := by
  have (a : ℤ) : NullOn T (((HomologicalComplex.single _ (.up ℤ) 0).obj V).X a ⊗ W) fun φ : W ⟶ W => _ ◁ φ := by
    obtain rfl | z := eq_or_ne a 0
    exacts [h, .of_zero ((tensorRight W).map_isZero (HomologicalComplex.isZero_single_obj_X _ _ _ _ z))]
  choose h k using this
  have z {V V' : 𝒞} (a : Homotopy (T.app (V ⊗ W)) 0) (b) : CommutesWithHomotopy a b ((0 : V ⟶ V') ▷ W) := by simpa using CommutesWithHomotopy.zero
  have e (V : 𝒞) (u) : V ◁ (U u - s u • 𝟙 _) = V ◁ U u - s u • 𝟙 _ := ((tensorLeft V).map_sub).trans (congrArg (V ◁ U u - ·) (show V ◁ (s u • 𝟙 W) = _ by simp))
  refine (NullKos.cones ?_ _).tot
  exact ⟨h, fun a => z (h a) (h _), fun a u => (congrArg (CommutesWithHomotopy (h a) (h a)) (e _ u)).mp (k a _)⟩
end

theorem htpy_of_retract {Y Y' : ArtinAllFields.OperatorCalculus.Cx A} {c : Y ⟶ Y'} {g f f'} (h : ArtinAllFields.OperatorCalculus.Htpy (c ≫ g) (𝟙 _)) (e : f ≫ c = c ≫ f') (z : ArtinAllFields.OperatorCalculus.Htpy f' 0) : ArtinAllFields.OperatorCalculus.Htpy f 0 :=
  ⟨(h.some.compLeftId f).symm.trans ((Homotopy.ofEq (by rw [reassoc_of% e])).trans (((z.some.compRight g).compLeft c).trans (.ofEq (by simp))))⟩

theorem htpy_patF_map_zero_of_eventually {R : ℕ → Type} [∀ j, CommRing (R j)] {x : StageRingProduct R →+* A} (ae : FactorsThroughGerm x) {Y : ∀ i : StageIndex₂, ArtinAllFields.OperatorCalculus.Cx (R i.1)} {f : ∀ i, Y i ⟶ Y i}
    (h : ∀ᶠ i in StageUltrafilter₃, ArtinAllFields.OperatorCalculus.Htpy (f i) 0) : ArtinAllFields.OperatorCalculus.Htpy ((patchingFunctor x).map (X := Y) (Y := Y) f) 0 := by
  rw [← show (patchingFunctor x).map (X := Y) (Y := Y) (fun _ => 0) = 0 from (ArtinAllFields.OperatorCalculus.tens x).cx.map_zero (ArtinAllFields.OperatorCalculus.pi Y) (ArtinAllFields.OperatorCalculus.pi Y)]
  first | exact ae.map_htpy h | exact Tot.map_htpy ae h | exact?

theorem homotopy_of_chainHomotopy {p N : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] {X : ArtinAllFields.Cx.Side p K} {L} {Z : Oper N A X L} {C} (h : Ch.Htpy A 0 (Z.ch C) 0) :
    ArtinAllFields.OperatorCalculus.Htpy (Z.1 C) 0 := by
  obtain ⟨H, deg, e⟩ := h
  exact (ExactFreeChains.exists_homotopy (ExactFreeChains.dg C) (a := Z.1 C) deg fun i x => (Z.chainMap_val C i x).symm.trans (by simpa using e _)).nonempty

end ArtinAllFields.EF.MC.Th
