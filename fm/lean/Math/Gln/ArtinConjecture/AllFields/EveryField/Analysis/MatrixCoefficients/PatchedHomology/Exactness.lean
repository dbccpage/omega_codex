import Gln.ArtinConjecture.AllFields.EveryField.Analysis.TestComplex.Existence
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Slope.Koszul
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Complexes.PrincipalSeriesTriangle
noncomputable section
open scoped Classical Polynomial TensorProduct
namespace ArtinAllFields.EF.An.Find.GradedPieceDevissage
open ArtinSoluble.L ArtinSoluble.L.Loc CategoryTheory CochainComplex Sh Function
open KosBC (E d_E map_E)
variable {R G : Type} [CommRing R] [Group G] {u v : R}

section
variable {A B C A' B' C' : Type} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
  [AddCommGroup A'] [Module R A'] [AddCommGroup B'] [Module R B'] [AddCommGroup C'] [Module R C'] {f : A → B} {g : B → C} {f' : A' → B'} {g' : B' → C'}

variable (u v f g) in
def ExactUpToScalars : Prop := (∀ x, v • g (f x) = 0) ∧ (∀ x, f x = 0 → u • x = 0) ∧ (∀ y, v • g y = 0 → ∃ x, f x = u • y) ∧ ∀ z, ∃ y, g y = v • z

theorem ex_congr (a : A ≃ₗ[R] A') (b : B ≃ₗ[R] B') (c : C ≃ₗ[R] C') (h : ∀ x, f' (a x) = b (f x)) (k : ∀ x, g' (b x) = c (g x)) : ExactUpToScalars u v f' g' ↔ ExactUpToScalars u v f g := by
  simp only [ExactUpToScalars, a.surjective.forall, b.surjective.forall, c.surjective.forall, a.surjective.exists, b.surjective.exists, h, k, ← LinearEquiv.map_smul,
    LinearEquiv.map_eq_zero_iff, EmbeddingLike.apply_eq_iff_eq]

theorem ExactUpToScalars.prod (h : ExactUpToScalars u v f g) (k : ExactUpToScalars u v f' g') : ExactUpToScalars u v (Prod.map f f') (Prod.map g g') :=
  ⟨fun _ => Prod.ext (h.1 _) (k.1 _), fun _ z => Prod.ext (h.2.1 _ congr($z.1)) (k.2.1 _ congr($z.2)),
    fun y z => (h.2.2.1 y.1 congr($z.1)).elim fun a e => (k.2.2.1 y.2 congr($z.2)).elim fun b e' => ⟨(a, b), Prod.ext e e'⟩,
    fun y => (h.2.2.2 y.1).elim fun a e => (k.2.2.2 y.2).elim fun b e' => ⟨(a, b), Prod.ext e e'⟩⟩

theorem ExactUpToScalars.left (h : ExactUpToScalars u v f g) : ExactUpToScalars u v (Prod.map (@id A') f) (g ·.2) :=
  ⟨fun _ => h.1 _, fun _ z => Prod.ext (smul_eq_zero_of_right u congr($z.1)) (h.2.1 _ congr($z.2)),
    fun y z => (h.2.2.1 y.2 z).elim fun a e => ⟨(u • y.1, a), Prod.ext rfl e⟩, fun y => (h.2.2.2 y).elim fun a e => ⟨(0, a), e⟩⟩

theorem ExactUpToScalars.finsupp (h : ExactUpToScalars u v f g) (ι : Type) (a b) : ExactUpToScalars u v (Finsupp.mapRange (α := ι) f a) (Finsupp.mapRange g b) :=
  ⟨fun _ => Finsupp.ext fun _ => h.1 _, fun x z => Finsupp.ext fun i => h.2.1 (x i) congr($z i),
    fun y z => (Set.ext_iff.1 (Finsupp.range_mapRange f a) (u • y)).2 fun i => h.2.2.1 (y i) congr($z i), fun y => (Set.ext_iff.1 (Finsupp.range_mapRange g b) (v • y)).2 fun i => h.2.2.2 (y i)⟩
end

section
variable {ι : Type} [Fintype ι] {A B C : ι → Type} [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)] [∀ i, AddCommGroup (B i)] [∀ i, Module R (B i)]
  [∀ i, AddCommGroup (C i)] [∀ i, Module R (C i)] (f : ∀ i, A i →ₗ[R] B i) (g : ∀ i, B i →ₗ[R] C i)
open PiTensorProduct

theorem map_map (x) : map g (map f x) = map (fun i => g i ∘ₗ f i) x := (LinearMap.congr_fun (map_comp g f) x).symm

theorem map_inv (s : ∀ i, B i →ₗ[R] A i) (c : ι → R) (h : ∀ i x, s i (f i x) = c i • x) (x) : map s (map f x) = (∏ i, c i) • x :=
  LinearMap.congr_fun (f := map s ∘ₗ map f) (g := (∏ i, c i) • .id) (by ext; simp [h, MultilinearMap.map_smul_univ]) x

theorem ex_isog (c : ι → R) (h : ∀ i, ∃ s : B i →ₗ[R] A i, (∀ x, s (f i x) = c i • x) ∧ ∀ x, f i (s x) = c i • x) : ExactUpToScalars (∏ i, c i) 0 (map f) (map g) := by
  choose s a b using h
  exact ⟨fun _ => zero_smul .., fun x z => by rw [← map_inv f s c a, z, map_zero], fun y _ => ⟨_, map_inv s f c b y⟩, fun _ => ⟨0, by simp⟩⟩

theorem ex_tensor (fr : ∀ i, Module.Free R (C i)) (k) (inj : ∀ i, Function.Injective (f i)) (su : ∀ i, Surjective (g i)) (ex : Exact (f k) (g k))
    (off : ∀ i ≠ k, Surjective (f i) ∧ Function.Injective (g i)) : ExactUpToScalars (1 : R) 1 (map f) (map g) := by
  choose t gt using fun i => Module.projective_lifting_property (g i) .id (su i)
  have (i : ι) : ∃ s : B i →ₗ[R] A i, f i ∘ₗ s = update (fun i => (.id : B i →ₗ[R] B i)) k (.id - t k ∘ₗ g k) i := by
    have (y : B i) : ∃ x, f i x = update (fun i => (.id : B i →ₗ[R] B i)) k (.id - t k ∘ₗ g k) i y := by
      obtain rfl | n := eq_or_ne i k
      · exact (ex _).1 (by rw [update_self]; exact (map_sub ..).trans (sub_eq_zero.2 (LinearMap.congr_fun (gt i) (g i y)).symm))
      · exact (off i n).1 _
    choose s e using this
    exact ⟨⟨⟨s, fun _ _ => inj i (by simp [e])⟩, fun _ _ => inj i (by simp [e])⟩, LinearMap.ext e⟩
  choose s fs using this
  have sf := map_inv f s (fun _ => 1) fun i x => inj i ((LinearMap.congr_fun (fs i) _).trans (by obtain rfl | n := eq_or_ne i k; simp [ex.apply_apply_eq_zero]; simp [n]))
  rw [Finset.prod_const_one] at sf
  refine ⟨fun x => ?_, fun x z => by rw [← sf, z, map_zero], fun y z => ⟨map s y, ?_⟩, fun z => ⟨map t z, by simp [map_map, gt]⟩⟩
  · rw [one_smul, map_map]; exact LinearMap.congr_fun ((mapMultilinear R A C).map_coord_zero (m := fun i => g i ∘ₗ f i) k ex.linearMap_comp_eq_zero) x
  have e : update (fun i => (.id : B i →ₗ[R] B i)) k (t k ∘ₗ g k) = fun i => t i ∘ₗ g i :=
    update_eq_iff.2 ⟨rfl, fun i n => LinearMap.ext fun y => (off i n).2 (LinearMap.congr_fun (gt i) (g i y)).symm⟩
  have := (mapMultilinear R B B).map_update_sub (fun _ => .id) k .id (t k ∘ₗ g k)
  simp only [mapMultilinear_apply, e, update_eq_self] at this
  rw [one_smul] at z ⊢
  rw [map_map, funext fs, this, LinearMap.sub_apply, ← map_map, z]; simp
end

section
variable {X A B C : RepCochainComplex R G} {f : A ⟶ B} {g : B ⟶ C}

variable (u v f g) in
structure ComplexExactUpToScalars : Prop where
  out : ∀ i, ExactUpToScalars u v (f.f i).hom (g.f i).hom

theorem ComplexExactUpToScalars.cone (h : ComplexExactUpToScalars u v f g) (a b c x y) : ComplexExactUpToScalars u v (mappingCone.map a b f f x) (mappingCone.map b c g g y) :=
  ⟨fun i => (ex_congr (E a i) (E b i) (E c i) (fun _ => map_E ..) fun _ => map_E ..).2 ((h.1 _).prod (h.1 _))⟩

theorem ComplexExactUpToScalars.cones {ι : Type} {A B C : Kos ι (Rep.{0} R G)} {f : A ⟶ B} {g : B ⟶ C} (h : ComplexExactUpToScalars u v f.1 g.1) : ∀ l, ComplexExactUpToScalars u v ((Kos.cones l).map f).1 ((Kos.cones l).map g).1
  | [] => h
  | k :: l => (h.cones l).cone _ _ _ (((Kos.cones l).map f).2 k) (((Kos.cones l).map g).2 k)

theorem ComplexExactUpToScalars.kos {ι : Type} [Fintype ι] {A B C : Kos ι (Rep.{0} R G)} (f : A ⟶ B) (g : B ⟶ C) (h : ComplexExactUpToScalars u v f.1 g.1) : ComplexExactUpToScalars u v (kos.map f) (kos.map g) := h.cones _

theorem ExactUpToScalars.one {A B C : Rep.{0} R G} {f : A ⟶ B} {g : B ⟶ C} (h : ExactUpToScalars u v f.hom g.hom) : ComplexExactUpToScalars u v (Sh.one.map f) (Sh.one.map g) := ⟨fun i => by
  obtain rfl | n := eq_or_ne i 0; exact h
  have := fun U : Rep.{0} R G => KosBC.subsingleton U n
  exact ⟨fun _ => Subsingleton.elim .., fun _ _ => Subsingleton.elim .., fun _ _ => ⟨0, Subsingleton.elim ..⟩, fun _ => ⟨0, Subsingleton.elim ..⟩⟩⟩

theorem ComplexExactUpToScalars.zero (h : ComplexExactUpToScalars u 1 f g) : f ≫ g = 0 := by ext i x; exact (one_smul R _).symm.trans ((h.1 i).1 x)

theorem exists_desc (z : f ≫ g = 0) : ∃ q : mappingCone f ⟶ C, ∀ i x, (q.f i).hom (E f i x) = (g.f i).hom x.2 := by
  have e : HomComplex.δ (-1) 0 0 = HomComplex.Cochain.ofHom (f ≫ g) := by simp [z]
  refine ⟨mappingCone.desc f 0 g e, fun i x => ?_⟩
  rw [KosBC.E_apply, map_add]
  exact (congrArg₂ (· + ·) (KosBC.ap (mappingCone.inl_v_desc_f f 0 g e (i + 1) i (by omega)) x.1) (KosBC.ap (mappingCone.inr_f_desc_f f 0 g e i) x.2)).trans (zero_add _)

theorem ComplexExactUpToScalars.under (h : ComplexExactUpToScalars u 1 f g) (a : X ⟶ A) {b} (e : a ≫ f = b) : ∃ (f : mappingCone a ⟶ mappingCone b) (g : _ ⟶ C), ComplexExactUpToScalars u 1 f g := by
  obtain ⟨q, k⟩ := exists_desc (f := b) (g := g) (by simp [← e, h.zero])
  exact ⟨mappingCone.map a b (𝟙 _) f (by simpa), q, ⟨fun i => (ex_congr (E a i) (E b i) (.refl R _) (fun _ => map_E ..) (g := ((g.f i).hom ·.2)) (k i)).2 (h.1 i).left⟩⟩

theorem qIsog_of {C : ℤ → Rep.{0} R G} {g : ∀ i, B.X i → C i} (h : ∀ i, ExactUpToScalars u 0 (f.f i).hom (g i)) : IsIsogenyQuasiIsoUpToScalar (u ^ 2) f := fun i x y _ e => by
  obtain ⟨a, k⟩ := (h i).2.2.1 y (zero_smul ..)
  have := (h _).2.1 (u • x - (A.d _ _).hom a) (by simp [← SmallSlope.d_f, e, k])
  exact ⟨u • a, 0, by simpa [sq, mul_smul, smul_sub, sub_eq_zero] using this, by simp [sq, mul_smul, k]⟩

theorem ComplexExactUpToScalars.under₀ (h : ComplexExactUpToScalars u 0 f g) (a : X ⟶ A) {b} (e : a ≫ f = b) : ∃ f : mappingCone a ⟶ mappingCone b, IsIsogenyQuasiIsoUpToScalar (u ^ 2) f :=
  ⟨mappingCone.map a b (𝟙 _) f (by simpa), qIsog_of (C := C.X) (g := fun i x => (g.f i).hom ((E b i).symm x).2) fun i =>
    (ex_congr (E a i) (E b i) (.refl R _) (fun _ => map_E ..) (g := ((g.f i).hom ·.2)) (by simp)).2 (h.1 i).left⟩

theorem ComplexExactUpToScalars.desc (h : ComplexExactUpToScalars (1 : R) 1 f g) : ∃ q : mappingCone f ⟶ C, IsIsogenyQuasiIsoUpToScalar (1 : R) q := (exists_desc h.zero).imp fun q k i x y => by
  replace h := h.1
  simp only [ExactUpToScalars, one_smul] at h ⊢
  obtain ⟨⟨a, b⟩, rfl⟩ := (E f _).surjective x
  obtain ⟨b₀, rfl⟩ := (h i).2.2.2 y
  rw [d_E, k, LinearEquiv.map_eq_zero_iff, Prod.mk_eq_zero]
  intro z e
  obtain ⟨a₀, s⟩ := (h _).2.2.1 (b - (B.d _ _).hom b₀) (by rw [map_sub, e, SmallSlope.d_f, sub_self])
  refine ⟨E f i (a₀, b₀), 0, ?_, by rw [k, map_zero, add_zero]⟩
  rw [d_E, s, sub_add_cancel]
  refine congrArg (fun a => E f _ (a, b)) (eq_neg_of_add_eq_zero_left ((h _).2.1 _ ?_))
  rw [map_add, ← SmallSlope.d_f, s, map_sub, ← add_sub_assoc, z.2, zero_sub, neg_eq_zero]
  exact KosBC.ap (B.d_comp_d ..) b₀
end

variable {p N : ℕ} [Fact p.Prime] [NeZero N] {K : Type} [Field K] [NumberField K]

theorem ExactUpToScalars.compactInduction_exactUpToScalars {T} {J : Subgroup (ArtinAllFields.Cx.GA K N)} (co : IsCompactOpenSubgroupAt T J) {A B C : Rep.{0} R J} {f : A ⟶ B} {g : B ⟶ C} (a : IsSmoothRep A) (b : IsSmoothRep B) (c : IsSmoothRep C) (h : ExactUpToScalars u v f.hom g.hom) :
    ComplexExactUpToScalars u v (Sh.one.map ((compactInductionFunctor R T J).map f)) (Sh.one.map ((compactInductionFunctor R T J).map g)) := by
  obtain ⟨I, e⟩ := Sh.Par.exists_sum co
  choose e k using e R
  exact ExactUpToScalars.one <| (ex_congr (e A a) (e B b) (e C c) (fun _ => Finsupp.ext fun _ => by rw [Finsupp.mapRange_apply, k, k]; rfl)
    fun _ => Finsupp.ext fun _ => by rw [Finsupp.mapRange_apply, k, k]; rfl).1 (h.finsupp _ (map_zero _) (map_zero _))

variable {V : An.Places p K} {A B C : ∀ u, LocalMonoidModule N R (V.𝒦 u)} {f : ∀ u, (A u).M →ₗ[R] (B u).M} {g : ∀ u, (B u).M →ₗ[R] (C u).M}

variable (f) in
structure IsMap : Prop where
  src : V.Good A
  tgt : V.Good B
  act : ∀ u, ∀ g ∈ An.mon _ N, f u ∘ₗ (A u).A g = (B u).A g ∘ₗ f u

theorem IsMap.lin (h : IsMap f) : ⇑(Sh.lin (V.rep A) (V.rep B) (PiTensorProduct.map f)).hom = PiTensorProduct.map f :=
  lin_apply (V := V.rep A) (V' := V.rep B) (PiTensorProduct.map f) fun g v => by
    rw [h.1.rep_apply, h.2.rep_apply]
    exact (map_map ..).trans ((congrArg (PiTensorProduct.map · v) (funext fun u => h.3 u _ (iwahori_le_monoid (V.loc_J g⁻¹ u)))).trans (map_map ..).symm)

theorem ExactUpToScalars.test (h : ExactUpToScalars u v (PiTensorProduct.map f) (PiTensorProduct.map g)) (a : IsMap f) (b : IsMap g) (r) : ComplexExactUpToScalars u v (V.map 0 r f) (V.map 0 r g) := by
  obtain ⟨F, x, x'⟩ := a.1.map_eq 0 r a.2 a.3
  obtain ⟨G, y, y'⟩ := b.1.map_eq 0 r b.2 b.3
  rw [x', y']
  refine ComplexExactUpToScalars.kos F G ?_
  rw [x, y]
  exact ExactUpToScalars.compactInduction_exactUpToScalars V.isCompactOpenSubgroupAt_J a.1.isSm_rep a.2.isSm_rep b.2.isSm_rep (by rw [a.lin, b.lin]; exact h)

theorem IsMap.comp (a : IsMap f) (b : IsMap g) {h} (c : IsMap h) (e : ∀ u, g u ∘ₗ f u = h u) (r) : V.map 0 r f ≫ V.map 0 r g = V.map 0 r h := by
  obtain ⟨F, x, x'⟩ := a.1.map_eq 0 r a.2 a.3
  obtain ⟨G, y, y'⟩ := b.1.map_eq 0 r b.2 b.3
  obtain ⟨H, z, z'⟩ := c.1.map_eq 0 r c.2 c.3
  have k {A B C : Rep.{0} R (V.J N)} {f : A ⟶ B} {g : B ⟶ C} {h : A ⟶ C} (e : ∀ x, g.hom (f.hom x) = h.hom x) : f ≫ g = h := by ext; exact e _
  have : V.indMap f ≫ V.indMap g = V.indMap h :=
    (Functor.map_comp ..).symm.trans (congrArg (Sh.compactInductionFunctor R V.set (V.J N)).map (k (by rw [a.lin, b.lin, c.lin, ← funext e]; exact map_map f g)))
  obtain rfl : F ≫ G = H := Subtype.ext (show F.1 ≫ G.1 = _ by rw [x, y, z, ← this, Functor.map_comp]; rfl)
  rw [x', y', z']; exact (kos.map_comp F G).symm

end ArtinAllFields.EF.An.Find.GradedPieceDevissage
