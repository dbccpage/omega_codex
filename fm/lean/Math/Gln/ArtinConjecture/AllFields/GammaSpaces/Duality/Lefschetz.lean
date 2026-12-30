import Gln.ArtinConjecture.AllFields.GammaSpaces.Duality.EquivariantForms
import Gln.ArtinConjecture.AllFields.GammaSpaces.Duality.PerfectSimplicialModules
open CategoryTheory Limits Opposite MonoidalCategory ArtinAllFields.Tr AlgebraicTopology Simplicial
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.Dual

variable {A Λ : Type} [CommGroup A] [CommRing Λ] {χ : A →* Λ} {C L M T : SimplicialModule₂ Λ} {q : ℕ} {c : Λ}

def htpyLeft (C : SimplicialModule₂ Λ) {f g : L ⟶ M} (h : SimplicialObjectHomotopy f g) : SimplicialObjectHomotopy (C ◁ f) (C ◁ g) where
  h n α := C.obj n ◁ h.h n α
  nat θ α := ModuleCat.MonoidalCategory.tensor_ext fun x y => congrArg (C.map θ x ⊗ₜ[Λ] ·) (ConcreteCategory.congr_hom (h.nat θ α) y)
  h₀ n := congrArg (C.obj n ◁ ·) (h.h₀ n)
  h₁ n := congrArg (C.obj n ◁ ·) (h.h₁ n)

lemma partial_trace {C L T P : ModuleCat.{0} Λ} (hP : IsFiniteFree P) (hL : IsFiniteFree L) (e : (C ⟶ C) →+ (T ⟶ L)) (m : C ⊗ T ⟶ C ⊗ L)
    (h : ∀ (l : C →ₗ[Λ] Λ) (x : C) (t : T), e (ModuleCat.ofHom (l.smulRight x)) t = TensorProduct.lid Λ L (l.rTensor L (m (x ⊗ₜ t))))
    (v : P ⟶ C) (u : C ⟶ P) (z : L ⟶ T) : trc ((v ⊗ₘ z) ≫ m ≫ u ▷ L) = trc (z ≫ e (u ≫ v)) := by
  classical
  obtain ⟨⟨_, _⟩, _, _⟩ := hP, hL
  let b := Module.Free.chooseBasis Λ P
  let b' := Module.Free.chooseBasis Λ L
  have tr {V : ModuleCat.{0} Λ} {ι : Type} [Fintype ι] (b : Module.Basis ι Λ V) (f : V ⟶ V) : trc f = ∑ i, b.repr (f (b i)) i :=
    (LinearMap.trace_eq_matrix_trace Λ b f.hom).trans (by simp [Matrix.trace, LinearMap.toMatrix_apply])
  have : u ≫ v = ∑ i, (ModuleCat.ofHom ((b.coord i ∘ₗ u.hom).smulRight (v (b i))) : C ⟶ C) := by
    ext x
    refine (congrArg v (b.sum_repr (u x)).symm).trans ?_
    rw [map_sum]; simp
  rw [this, map_sum, Preadditive.comp_sum, map_sum, tr (V := P ⊗ L) (b.tensorProduct b'), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => (Finset.sum_congr rfl fun j _ => ?_).trans (tr b' _).symm
  have k (y : TensorProduct Λ C L) : (b.tensorProduct b').repr (u.hom.rTensor L y) (i, j) =
      b'.repr (TensorProduct.lid Λ L ((b.coord i ∘ₗ u.hom).rTensor L y)) j := by
    induction y <;> simp [*, mul_comm]
  refine (congrArg (fun t => (b.tensorProduct b').repr (((v ⊗ₘ z) ≫ m ≫ u ▷ L) t) (i, j)) (b.tensorProduct_apply b' i j)).trans ?_
  exact (k (m (v (b i) ⊗ₜ z (b' j)))).trans (congrArg (b'.repr · j) (h _ _ _).symm)

lemma lefschetz_str_comp_eq_mul (hq : 0 < q) (h0 : (q : Λ) = 0) (hL : Perf L) {F : C ⟶ C} (hF : Dom F c)
    (e : ∀ n, (C.obj n ⟶ C.obj n) →+ (T.obj n ⟶ L.obj n)) (m : C ⊗ T ⟶ C ⊗ L)
    (nat : ∀ {k n} (θ : k ⟶ n) g g', g ≫ C.map θ = C.map θ ≫ g' → e k g ≫ L.map θ = T.map θ ≫ e n g')
    (h : ∀ n (l : C.obj n →ₗ[Λ] Λ) x t, e n (ModuleCat.ofHom (l.smulRight x)) t = TensorProduct.lid Λ _ (l.rTensor (L.obj n) (m.app n (x ⊗ₜ t))))
    (z : L ⟶ T) (r : L ⟶ L) (hz : SimplicialObjectHomotopy (C ◁ z ≫ m) (C ◁ r)) (ε : T ⟶ L) (hε : ∀ n, e n (F.app n) = ε.app n) : str (z ≫ ε) = c * str r := by
  obtain ⟨P, u, v, hP, ⟨H⟩, rfl⟩ := hF
  let ε' : T ⟶ L := ⟨fun n => e n ((F ≫ u ≫ v).app n), fun _ _ θ => (nat θ _ _ ((F ≫ u ≫ v).naturality θ).symm).symm⟩
  have H : SimplicialObjectHomotopy (F ≫ u ≫ v) F := H.conj F (𝟙 _)
  have H' : SimplicialObjectHomotopy ε' ε := ⟨fun n α => e n (H.h n α), fun θ α => nat θ _ _ (H.nat θ α), fun n => congrArg _ (H.h₀ n),
    fun n => (congrArg _ (H.h₁ n)).trans (hε n)⟩
  have inv {L : SimplicialModule₂ Λ} (hL : Bdd L) {f g : L ⟶ L} (H : SimplicialObjectHomotopy f g) : str f = str g := hL.str_eq H.toHomotopy.toChainHomotopy
  have e1 : str (z ≫ ε') = str (z ≫ ε) := inv hL.bdd (H'.conj z (𝟙 _))
  have e2 := inv (hP.tensor hL) (hz.conj (v ▷ L) ((F ≫ u) ▷ L))
  rw [Category.assoc, ← tensorHom_def_assoc, whisker_exchange, ← comp_whiskerRight_assoc, ← MonoidalCategory.tensorHom_def] at e2
  obtain ⟨j, h1, h2, h3, h4, h5⟩ := ((hL.bdd.eventually_trace_app_eq_supertrace hq h0 (z ≫ ε')).and <| (hL.bdd.eventually_trace_app_eq_supertrace hq h0 r).and <|
    (hP.bdd.eventually_trace_app_eq_supertrace hq h0 (v ≫ F ≫ u)).and <| ((hP.tensor hL).eventually_trace_app_eq_supertrace hq h0 ((v ⊗ₘ z) ≫ m ≫ (F ≫ u) ▷ L)).and
    ((hP.tensor hL).eventually_trace_app_eq_supertrace hq h0 ((v ≫ F ≫ u) ⊗ₘ r))).exists
  rw [← h4, ← h5] at e2
  rw [← e1, ← h1, ← h2, ← h3]
  generalize big j = n at e2 ⊢
  obtain ⟨⟨_, _⟩, _, _⟩ := hP.ff n, hL.ff n
  exact (partial_trace (hP.ff n) (hL.ff n) (e n) (m.app n) (h n) (v.app n) ((F ≫ u).app n) (z.app n)).symm.trans
    (e2.trans (LinearMap.trace_tensorProduct' ((v ≫ F ≫ u).app n).hom (r.app n).hom))

variable {X : Space A} {R : Action SimplicialGammaGroup A}

lemma gen_lm_ext {E : GSp} {n} {V : ModuleCat Λ} {f g : ((linearize χ).obj X ⊗ (sl Λ).obj E).obj n ⟶ V}
    (h : ∀ x e, f (gen χ x ⊗ₜ lm Λ e) = g (gen χ x ⊗ₜ lm Λ e)) : f = g :=
  ModuleCat.hom_ext (TensorProduct.ext (gen_ext fun x => lm_ext (h x)))

lemma exists_dual {w : (sl Λ).obj (un.obj R).V ⟶ L} (hw : IsEquivariantForm₄ χ w) (X : Space A) :
    ∃ d : ∀ {n}, GammaElement (un.obj (maps X R ⊥)).V n .one → ((linearize χ).obj X).obj n →ₗ[Λ] L.obj n,
      (∀ n φ (x : X.V.obj n), d φ (gen χ x) = w.app n (lm Λ (val φ (𝟙 _) x))) ∧
      ∀ n (φ : GammaElement _ n _), d (gm boolFoldMap φ) = d (gm (ipr true) φ) + d (gm (ipr false) φ) := by
  choose d hd using fun n (φ : GammaElement (un.obj (maps X R ⊥)).V n .one) =>
    exists_gen χ (fun x => w.app n (lm Λ (val φ (𝟙 _) x))) (by simp [hw n])
  exact ⟨d _, hd, fun n φ => gen_ext (by simp [hd])⟩

lemma exists_pairing {w : (sl Λ).obj (un.obj R).V ⟶ L} (hw : IsEquivariantForm₄ χ w) (X : Space A) :
    ∃ m : (linearize χ).obj X ⊗ (sl Λ).obj (un.obj (maps X R ⊥)).V ⟶ L,
      ∀ n x φ, m.app n (gen χ x ⊗ₜ lm Λ φ) = w.app n (lm Λ (val φ (𝟙 _) x)) := by
  obtain ⟨d, h1, h2⟩ := exists_dual hw X
  choose g hg using fun n => exists_lm Λ (@d n) (h2 n)
  refine ⟨⟨fun n => ModuleCat.ofHom (TensorProduct.lift (g n).flip), fun k n θ => gen_lm_ext fun x φ => ?_⟩, fun n x φ => ?_⟩
  · change g n (((sl Λ).obj _).map θ (lm Λ φ)) (((linearize χ).obj X).map θ (gen χ x)) = L.map θ (g k (lm Λ φ) (gen χ x))
    rw [map_lm, map_gen, hg, hg, h1, h1, ← form_app_simplicialOp]; simp
  · change g n (lm Λ φ) (gen χ x) = _
    rw [hg, h1]

variable (Q : Fib)

def Fib.Extends (χ : A →* Λ) : Prop := ∀ (E : Action GSp A) (L : SimplicialModule₂ Λ) (w : (sl Λ).obj E.V ⟶ L), IsEquivariantForm₄ χ w →
  ∃ w', IsEquivariantForm₄ χ w' ∧ (sl Λ).map (Q.into E).hom ≫ w' = w

theorem lefschetz_str_comp_eval_eq_mul (hq : 0 < q) (h0 : (q : Λ) = 0) (hχ : Faithful χ) (hQ : Q.Extends χ) (hL : Perf L) {F : X ⟶ X}
    (hF : Dom ((linearize χ).map F) c) {w : (sl Λ).obj (un.obj R).V ⟶ L} (hw : IsEquivariantForm₄ χ w) (z : L ⟶ (sl Λ).obj (TT X X R))
    (r : L ⟶ (sl Λ).obj (un.obj R).V) (H : SimplicialObjectHomotopy (z ≫ (sl Λ).map (mu X X R Q)) (r ≫ (sl Λ).map (unit X R Q))) :
    str (z ≫ (sl Λ).map (eval R F) ≫ w) = c * str (r ≫ w) := by
  obtain ⟨w', hw', e'⟩ := hQ _ _ _ (hw.smash hχ X)
  have e' (n) (x : X.V.obj n) (e) : w'.app n (lm Λ (ap (Q.into _).hom (pair x e))) = gen χ x ⊗ₜ[Λ] w.app n (lm Λ e) := by
    rw [← smashForm_pair hχ hw, ← e', ← app_lm]; rfl
  obtain ⟨m, hm⟩ := exists_pairing hw' X
  have hm {E : GSp} (f : E ⟶ MM X X R Q) (n x e) : (_ ◁ (sl Λ).map f ≫ m).app n (gen χ x ⊗ₜ lm Λ e) = w'.app n (lm Λ (val (ap f e) (𝟙 _) x)) := by
    rw [← hm, ← app_lm]; rfl
  have hu : _ ◁ (sl Λ).map (unit X R Q) ≫ m = _ ◁ w := NatTrans.ext <| funext fun n => gen_lm_ext fun x e => by
    rw [hm, val_unit, e', simplicialOp_id]; rfl
  have H := (htpyLeft ((linearize χ).obj X) H).conj (𝟙 _) m
  simp only [Category.id_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc, hu] at H
  rw [← MonoidalCategory.whiskerLeft_comp _ r] at H
  have hμ (n x y φ) := hm (mu X X R Q) n x (pair y φ)
  simp only [val_mu, e'] at hμ
  generalize _ ◁ (sl Λ).map (mu X X R Q) ≫ m = m' at H hμ
  obtain ⟨d, h1, h2⟩ := exists_dual hw X
  have h3 (n) (a : A) (φ) : @d n (a • φ) = χ a • d φ := gen_ext (by simp [h1, hw n])
  choose e he using fun n (g : ((linearize χ).obj X).obj n ⟶ ((linearize χ).obj X).obj n) =>
    exists_pair hχ (fun x φ => d φ (g (gen χ x))) (by simp) (by simp [h3]) (by simp [h2])
  refine lefschetz_str_comp_eq_mul hq h0 hL hF (fun n => .mk' (fun g => ModuleCat.ofHom (e n g))
    fun _ _ => ModuleCat.hom_ext (lm_ext (pair_ind (by simp [he])))) m' ?_ ?_ z _ H _ ?_
  · refine fun {k n} θ g g' h => ModuleCat.hom_ext (lm_ext (pair_ind fun x φ => ?_))
    have : (L.map θ).hom ∘ₗ d φ = d (fc θ φ) ∘ₗ (((linearize χ).obj X).map θ).hom := gen_ext fun x => by simp [h1, ← form_app_simplicialOp]
    change L.map θ (e k g (lm Λ _)) = e n g' (((sl Λ).obj _).map θ (lm Λ _))
    rw [map_lm, fc_pair_eq_pair_map, he, he, ← map_gen, ← ModuleCat.comp_apply _ g', ← h]
    exact LinearMap.congr_fun this _
  · intro n l x
    refine LinearMap.congr_fun (f := e n _) (g := (TensorProduct.lid Λ _).toLinearMap ∘ₗ l.rTensor (L.obj n) ∘ₗ (m'.app n).hom ∘ₗ
      TensorProduct.mk Λ _ _ x) (lm_ext (pair_ind fun y φ => ?_))
    have : (m'.app n).hom ∘ₗ (TensorProduct.mk Λ _ _).flip (lm Λ (pair y φ)) = TensorProduct.mk Λ _ _ (gen χ y) ∘ₗ d φ :=
      gen_ext fun x => (hμ n x y φ).trans (congrArg₂ (gen χ · ⊗ₜ[Λ] ·) (by simp) (h1 _ _ _).symm)
    refine Eq.trans ?_ (congrArg (fun t => TensorProduct.lid Λ _ (l.rTensor (L.obj n) t)) (LinearMap.congr_fun this x).symm)
    exact (he _ _ _ _).trans (map_smul (d φ) (l (gen χ y)) x)
  · exact fun n => ModuleCat.hom_ext (lm_ext (pair_ind fun x φ => by simp [he, h1]))

def dd (L : SimplicialModule₂ Λ) (i j : ℕ) : L _⦋i⦌ ⟶ L _⦋j⦌ := (AlternatingFaceComplex.obj L).d i j

lemma dd_app_comm (f : L ⟶ M) (i j : ℕ) (x) : dd M i j (f.app _ x) = f.app _ (dd L i j x) := ConcreteCategory.congr_hom ((AlternatingFaceComplex.map f).comm i j) x

open HomologicalComplex in
set_option backward.isDefEq.respectTransparency false in
lemma exists_sphere (N : ℕ) (μ : T ⟶ M) (u : C ⟶ M) (z : T _⦋N⦌) (r : C _⦋N⦌) (y : M _⦋N + 1⦌) (hz : ∀ j, dd T N j z = 0)
    (hr : ∀ j, dd C N j r = 0) (hy : μ.app _ z = dd M _ _ y + u.app _ r) (l : C _⦋N⦌ →ₗ[Λ] Λ) (hl : ∀ x, l (dd C (N + 1) N x) = 0) :
    ∃ (L : SimplicialModule₂ Λ) (z' : L ⟶ T) (r' : L ⟶ C) (w : C ⟶ L), Perf L ∧ Nonempty (SimplicialObjectHomotopy (z' ≫ μ) (r' ≫ u)) ∧ str (r' ≫ w) = (-1) ^ N * l r ∧
      (∀ e : T ⟶ C, str (z' ≫ e ≫ w) = (-1) ^ N * l (e.app _ z)) ∧ ∀ (g : C ⟶ C) (a : Λ), (∀ x, l (g.app _ x) = a • l x) → g ≫ w = a • w := by
  let S := (single (ModuleCat.{0} Λ) (.down ℕ) N).obj (.of Λ Λ)
  let ι : S.X N ≅ .of Λ Λ := singleObjXSelf _ _ _
  have zero (i) (h : i ≠ N) : IsZero (S.X i) := isZero_single_obj_X _ _ _ _ h
  have ff (i) : IsFiniteFree (S.X i) := by
    rcases eq_or_ne i N with rfl | h
    · exact ⟨.of_equiv ι.toLinearEquiv.symm, .equiv ι.toLinearEquiv.symm⟩
    · have := ModuleCat.subsingleton_of_isZero (zero i h)
      exact ⟨inferInstance, inferInstance⟩
  obtain ⟨L, i, j, hL, -, hs⟩ := exists_perf (S := S)
    ⟨fun i => (ff i).1, fun i => (ff i).2, N + 1, fun i h => ModuleCat.subsingleton_of_isZero (zero i (by omega))⟩
  obtain ⟨l', hl'⟩ : ∃ l' : AlternatingFaceComplex.obj C ⟶ S, l'.f N = ModuleCat.ofHom l ≫ ι.inv :=
    ⟨mkHomToSingle (ModuleCat.ofHom l) (by rintro _ rfl; exact ModuleCat.hom_ext (LinearMap.ext hl)), mkHomToSingle_f ..⟩
  obtain ⟨w, hw⟩ := doldKan_full (l' ≫ i)
  have cyc {T : SimplicialModule₂ Λ} (z : T _⦋N⦌) (hz : ∀ j, dd T N j z = 0) : ∃ (z₀ : S ⟶ AlternatingFaceComplex.obj T) (z' : L ⟶ T), (∀ x, z₀.f N x = ι.hom x • z) ∧
      Nonempty (Homotopy (AlternatingFaceComplex.map z') (j ≫ z₀)) ∧ ∀ e : T ⟶ C, str (z' ≫ e ≫ w) = (-1) ^ N * l (e.app _ z) := by
    obtain ⟨z₀, h⟩ : ∃ z₀ : S ⟶ AlternatingFaceComplex.obj T, z₀.f N = ι.hom ≫ ModuleCat.ofHom (LinearMap.toSpanSingleton Λ _ z) :=
      ⟨mkHomFromSingle (ModuleCat.ofHom (LinearMap.toSpanSingleton Λ _ z)) fun k _ => ModuleCat.hom_ext <| LinearMap.ext_ring <|
        (congrArg (dd T N k) (one_smul Λ z)).trans (hz k), mkHomFromSingle_f ..⟩
    obtain ⟨z', ⟨H⟩⟩ := doldKan_full_up_to_homotopy (j ≫ z₀)
    refine ⟨z₀, z', fun x => by rw [h]; rfl, ⟨H⟩, fun e => ?_⟩
    rw [hs (z' ≫ e ≫ w) (z₀ ≫ AlternatingFaceComplex.map e ≫ l') (H.comp ((doldKanHomotopy hw).compLeft (AlternatingFaceComplex.map e))), alternatingTrace,
      finsum_eq_single _ N fun k hk => by rw [(zero k hk).eq_of_src (Hom.f _ k) 0]; simp]
    congr 1
    rw [comp_f, comp_f, h, hl', Category.assoc, moduleTrace_comp_comm (ff N) ⟨inferInstance, inferInstance⟩]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have (f : Λ →ₗ[Λ] Λ) : LinearMap.trace Λ Λ f = f 1 := by
      simp [LinearMap.trace_eq_matrix_trace Λ (.singleton Unit Λ), Matrix.trace]
    exact (this _).trans (congrArg (fun x => l (e.app _ x)) (one_smul Λ z))
  obtain ⟨z₀, z', z1, ⟨z2⟩, z3⟩ := cyc z hz
  obtain ⟨r₀, r', r1, ⟨r2⟩, r3⟩ := cyc r hr
  refine ⟨L, z', r', w, hL, doldKan_homotopy ?_, r3 (𝟙 _), z3, fun g a h => doldKan_ext ?_⟩
  · have (k : ℕ) : ∃ s : S.X k ⟶ (AlternatingFaceComplex.obj M).X (k + 1), (z₀ ≫ AlternatingFaceComplex.map μ).f k = s ≫ (AlternatingFaceComplex.obj M).d _ _ + (r₀ ≫ AlternatingFaceComplex.map u).f k := by
      rcases eq_or_ne k N with rfl | h
      · refine ⟨ι.hom ≫ ModuleCat.ofHom (LinearMap.toSpanSingleton Λ _ y), ModuleCat.hom_ext (LinearMap.ext fun x => ?_)⟩
        change μ.app _ (z₀.f k x) = dd M _ _ (ι.hom x • y) + u.app _ (r₀.f k x)
        rw [z1, r1, map_smul, map_smul, map_smul, hy, smul_add]
      · exact ⟨0, (zero k h).eq_of_src _ _⟩
    choose s hs using this
    have H : Homotopy (z₀ ≫ AlternatingFaceComplex.map μ) (r₀ ≫ AlternatingFaceComplex.map u) :=
      ⟨fun k => Pi.single (k + 1) (s k), fun _ _ h => Pi.single_eq_of_ne' h _, fun k => by
        rw [Homotopy.prevD_chainComplex, Pi.single_eq_same, add_assoc, ← hs, right_eq_add]; simp [dNext, S]⟩
    exact (z2.compRight (AlternatingFaceComplex.map μ)).trans ((H.compLeft j).trans (r2.compRight (AlternatingFaceComplex.map u)).symm)
  · have : AlternatingFaceComplex.map g ≫ l' = a • l' := to_single_hom_ext <| by
      rw [comp_f, smul_f_apply, hl']
      exact ModuleCat.hom_ext (LinearMap.ext fun x => (congrArg ι.inv (h x)).trans (map_smul ι.inv.hom a (l x)))
    rw [Functor.map_comp, ← reassoc_of% doldKan_naturality g, show AlternatingFaceComplex.map (a • w) = a • AlternatingFaceComplex.map w from rfl, Linear.comp_smul, hw, reassoc_of% doldKan_naturality g,
      Category.assoc, reassoc_of% this, Linear.smul_comp, Linear.comp_smul]

theorem lefschetz_cocycle_eval_eq_mul (hq : 0 < q) (h0 : (q : Λ) = 0) (hχ : Faithful χ) (hQ : Q.Extends χ) {F : X ⟶ X} (hF : Dom ((linearize χ).map F) c)
    {N : ℕ} (z : (sl Λ).obj (TT X X R) _⦋N⦌) (r : (sl Λ).obj (un.obj R).V _⦋N⦌) (y) (hz : ∀ j, dd _ N j z = 0) (hr : ∀ j, dd _ N j r = 0)
    (hy : ((sl Λ).map (mu X X R Q)).app _ z = dd _ (N + 1) N y + ((sl Λ).map (unit X R Q)).app _ r)
    (l : (sl Λ).obj (un.obj R).V _⦋N⦌ →ₗ[Λ] Λ) (hl : ∀ x, l (dd _ (N + 1) N x) = 0) (ha : ∀ (a : A) x, l (lm Λ (a • x)) = χ a • l (lm Λ x)) :
    l (((sl Λ).map (eval R F)).app _ z) = c * l r := by
  obtain ⟨L, z', r', w, hL, ⟨H⟩, h1, h2, h3⟩ := exists_sphere N _ _ z r y hz hr hy l hl
  have hw : IsEquivariantForm₄ χ w := fun n a x => by
    have : l ∘ₗ (((sl Λ).map ((un.obj R).ρ a)).app _).hom = χ a • l := lm_ext fun x => (congrArg l (app_lm _ x)).trans (ha a x)
    exact (congrArg (w.app n) (app_lm _ x).symm).trans (congrArg (·.app n (lm Λ x)) (h3 _ _ (LinearMap.congr_fun this)))
  have := lefschetz_str_comp_eval_eq_mul Q hq h0 hχ hQ hL hF hw z' r' H
  rw [h1, h2, mul_left_comm] at this
  exact (isUnit_neg_one.pow N).mul_left_cancel this

end ArtinAllFields.GammaSpaceModel.Dual
