import Gln.ArtinConjecture.AllFields.GammaSpaces.TensorProduct.DayConvolution
import Gln.ArtinConjecture.AllFields.GammaSpaces.SphericalLifts.Comparison
open CategoryTheory MonoidalCategory
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.LiftTensorProduct
open Ch ArtinAllFields.SphereSpectrum
open SphericalLifts (lm isMap_comp)

variable {p : ℕ} [Fact p.Prime] {I : Type} [SmallCategory I] {X Y X' Y' X'' Y'' P Q : Cx p I} {e e' n : ℤ}

structure IsSphericalQuasiIso (a : GammaLift X) (b : GammaLift Y) (f : ∀ i, X.M i → Y.M i) : Prop where
  sph : GSph a b 0 f
  qis : ∀ i, IsQuasiIsomorphism (f i)

section
variable {a : GammaLift X} {b : GammaLift Y} {a' : GammaLift X'} {b' : GammaLift Y'}

theorem IsSphericalQuasiIso.cx {f} (h : IsSphericalQuasiIso a b f) : IsDiagramQuasiIso X Y f := ⟨h.1.isMap, h.2⟩
theorem IsSphericalQuasiIso.id (a : GammaLift X) : IsSphericalQuasiIso a a fun _ x => x := ⟨.id a, (IsDiagramQuasiIso.id X).2⟩

omit [Fact p.Prime] in
theorem sph_congr {f g} (h : GSph a b e f) (k : ∀ i x, f i x = g i x) (s : e = e' := by omega) : GSph a b e' g := by
  rwa [← s, ← funext₂ k]

theorem sq_target {u v f g} (hu : GSph a a' 0 u) (hv : IsSphericalQuasiIso b b' v) (hf : IsChainMapOverId X Y e f) (hg : GSph a' b' e g)
    (h : ∀ i x, g i (u i x) = v i (f i x)) : GSph a b e f := .cancel_target hf hv.1 hv.2 (sph_congr (hu.comp hg) h)

theorem sq_source {u v f g} (hu : IsSphericalQuasiIso a a' u) (hv : GSph b b' 0 v) (hf : GSph a b e f) (hg : IsChainMapOverId X' Y' e g)
    (h : ∀ i x, g i (u i x) = v i (f i x)) : GSph a' b' e g := .cancel_source hu.1 hu.2 hg (sph_congr (hf.comp hv) fun i x => (h i x).symm)

theorem sq_iff {u v f g} (hu : IsSphericalQuasiIso a a' u) (hv : IsSphericalQuasiIso b b' v) (hf : IsChainMapOverId X Y e f) (hg : IsChainMapOverId X' Y' e g)
    (h : ∀ i x, g i (u i x) = v i (f i x)) : GSph a b e f ↔ GSph a' b' e g := ⟨(sq_source hu hv.1 · hg h), (sq_target hu.1 hv hf · h)⟩

theorem sph_symm {a b : GammaLift X} (h : GSph a b 0 fun _ x => x) : GSph b a 0 fun _ x => x :=
  sq_source ⟨h, (IsDiagramQuasiIso.id X).2⟩ (.id a) (.id a) (mp_id X) fun _ _ => rfl
end

variable (p) in
def fl (A : FlatGammaDiagram I) : GammaLift (lc p A) := .ofFlat p _ (FlatGammaDiagram.flat A)

theorem spherical_flat_chain_map {A B : FlatGammaDiagram I} (φ : A ⟶ B) : GSph (fl p A) (fl p B) 0 (lf p φ) := .flat (FlatGammaDiagram.flat A) (FlatGammaDiagram.flat B) (FlatGammaDiagram.ι.map φ)

theorem exists_flat (a : GammaLift X) : ∃ (A : FlatGammaDiagram I) (P : Cx p I) (w : GammaLift P) (s t : _), IsSphericalQuasiIso w (fl p A) s ∧ IsSphericalQuasiIso w a t :=
  ⟨FlatGammaDiagram.res.obj a.sp, _, a.onMid, a.toSp, a.toCx, ⟨(GSph.toSp a).comp (sph_symm (X := stableChainComplex p a.sp) (GSph.flatResolution a.sp)), a.quasiIso_toSpace.2⟩, .toCx a, a.quasiIso_toComplex.2⟩

structure TM (w : GammaLift (auxComplex X Y)) (w' : GammaLift (auxComplex X' Y')) (e : ℤ) (f : ∀ i, X.M i → X'.M i) (g : ∀ i, Y.M i → Y'.M i) : Prop where
  l : IsChainMapOverId X X' 0 f
  r : IsChainMapOverId Y Y' e g
  sph : GSph w w' e (tensorComplexMap l.1 r.1)

section
variable {w : GammaLift (auxComplex X Y)} {w' : GammaLift (auxComplex X' Y')} {w'' : GammaLift (auxComplex X'' Y'')} {f : ∀ i, X.M i → X'.M i} {g : ∀ i, Y.M i → Y'.M i}
  {f' : ∀ i, X'.M i → X''.M i} {g' : ∀ i, Y'.M i → Y''.M i}

theorem tensorComplexMap_comp (a : IsChainMapOverId X X' 0 f) (b : IsChainMapOverId Y Y' e g) (a' : IsChainMapOverId X' X'' 0 f') (b' : IsChainMapOverId Y' Y'' e' g') (s : e + e' = n) (i z) :
    tensorComplexMap a'.1 b'.1 i (tensorComplexMap a.1 b.1 i z) = tensorComplexMap (isMap_comp a a' (add_zero 0)).1 (isMap_comp b b' s).1 i z := TensorProduct.map_map ..

theorem TM.comp (h : TM w w' e f g) (k : TM w' w'' e' f' g') (s : e + e' = n := by omega) : TM w w'' n (fun i x => f' i (f i x)) fun i x => g' i (g i x) :=
  ⟨isMap_comp h.l k.l, isMap_comp h.r k.r s, sph_congr (h.sph.comp k.sph) (tensorComplexMap_comp h.l h.r k.l k.r s) s⟩

theorem TM.target (k : TM w' w'' e' f' g') (q : ∀ i, IsQuasiIsomorphism (f' i)) (r : ∀ i, IsQuasiIsomorphism (g' i)) (a : IsChainMapOverId X X' 0 f) (b : IsChainMapOverId Y Y' e g)
    (h : TM w w'' (e + e') (fun i x => f' i (f i x)) fun i x => g' i (g i x)) : TM w w' e f g :=
  ⟨a, b, .cancel_target (mp_tensorMap a b) k.sph (quasiIso_tensorMap k.l k.r q r) (sph_congr h.sph fun i z => (tensorComplexMap_comp a b k.l k.r rfl i z).symm)⟩

theorem TM.source (k : TM w w' e f g) (q : ∀ i, IsQuasiIsomorphism (f i)) (r : ∀ i, IsQuasiIsomorphism (g i)) (a : IsChainMapOverId X' X'' 0 f') (b : IsChainMapOverId Y' Y'' e' g')
    (h : TM w w'' (e + e') (fun i x => f' i (f i x)) fun i x => g' i (g i x)) : TM w' w'' e' f' g' :=
  ⟨a, b, .cancel_source k.sph (quasiIso_tensorMap k.l k.r q r) (mp_tensorMap a b) (sph_congr h.sph fun i z => (tensorComplexMap_comp k.l k.r a b rfl i z).symm)⟩

theorem TM.sq (h : TM w w' 0 f g) (q : ∀ i, IsQuasiIsomorphism (f i)) (r : ∀ i, IsQuasiIsomorphism (g i)) : IsSphericalQuasiIso w w' (tensorComplexMap h.l.1 h.r.1) := ⟨h.sph, quasiIso_tensorMap h.l h.r q r⟩

theorem TM.swap_iff {v v'} (h : TM w w' 0 f g) (k : TM v v' 0 g f) (q : ∀ i, IsQuasiIsomorphism (f i)) (r : ∀ i, IsQuasiIsomorphism (g i)) :
    GSph w v 0 (swp X Y) ↔ GSph w' v' 0 (swp X' Y') := sq_iff (h.sq q r) (k.sq r q) mp_tensorSwap mp_tensorSwap fun i x => (tensorMap_tensorSwap h.l h.r i x).symm
end

theorem transport (w : GammaLift (auxComplex X Y)) {f g f' g'} (a : IsDiagramQuasiIso P X f) (b : IsDiagramQuasiIso Q Y g) (a' : IsDiagramQuasiIso P X' f') (b' : IsDiagramQuasiIso Q Y' g') :
    ∃ v w', TM v w 0 f g ∧ TM v w' 0 f' g' := by
  obtain ⟨v, h⟩ := GSph.exists_source w (mp_tensorMap a.1 b.1) (quasiIso_tensorMap a.1 b.1 a.2 b.2)
  exact ⟨v, _, ⟨a.1, b.1, h⟩, a'.1, b'.1, .push v ⟨mp_tensorMap a'.1 b'.1, quasiIso_tensorMap a'.1 b'.1 a'.2 b'.2⟩⟩

theorem extend (S : ∀ B, GammaLift (auxComplex X (stableChainComplex p B))) (str : ∀ {A B} (φ : A ⟶ B), TM (S A) (S B) 0 (fun _ x => x) (chFn p φ))
    (sq : ∀ {A E} (s : SuspSq p A E) {Y : Cx p I} {w : GammaLift (auxComplex X Y)} {f l r}, TM w (S A) 0 (fun _ x => x) f →
      Fills Y (stableChainComplex p s.L) (fun i x => chFn p s.toL i (f i x)) l → Fills Y (stableChainComplex p s.R) (fun i x => chFn p s.toR i (f i x)) r →
      (IsChainMapOverId Y (stableChainComplex p E) 1 fun i x => chFn p s.ofL i (l i x) - chFn p s.ofR i (r i x)) →
      TM w (S E) 1 (fun _ x => x) fun i x => chFn p s.ofL i (l i x) - chFn p s.ofR i (r i x)) :
    ∃ T : ∀ Y, GammaLift Y → GammaLift (auxComplex X Y), (∀ B, TM (T _ (.self p B)) (S B) 0 (fun _ x => x) fun _ x => x) ∧
      ∀ {Y Y' b b' e g}, GSph b b' e g → TM (T Y b) (T Y' b') e (fun _ x => x) g := by
  choose V T hs ht using fun Y (b : GammaLift Y) => transport (S b.sp) (.id X) b.quasiIso_toSpace (.id X) b.quasiIso_toComplex
  have q (X : Cx p I) := (IsDiagramQuasiIso.id X).2
  have m := mp_id X
  have mid {Y} (b : GammaLift Y) : TM (T _ b.onMid) (S b.sp) 0 (fun _ x => x) b.toSp := (ht _ b.onMid).source (q X) (q b.mid) m b.quasiIso_toSpace.1 (hs _ b.onMid)
  have to' (B) : TM (T _ (.self p B)) (S B) 0 (fun _ x => x) fun _ x => x := mid (.self p B)
  refine ⟨T, to', fun h => ?_⟩
  induction h with
  | toCx b => exact ((hs _ b).target (q X) b.quasiIso_toSpace.2 m (mp_id _) (mid b)).comp (ht _ b)
  | toSp b => exact (to' _).target (q X) (q _) m b.quasiIso_toSpace.1 (mid b)
  | strict φ => exact (to' _).target (q X) (q _) m (str φ).r ((to' _).comp (str φ))
  | square s h l r ih =>
    have k := (GSph.square s h l r).isMap
    exact (to' _).target (q X) (q _) m k (sq s (ih.comp (to' _)) l r k)
  | htpy h n ih => exact ⟨m, (h.htpy n).isMap, ih.sph.htpy (null_tensorMap_sub X h.isMap (h.htpy n).isMap n)⟩
  | comp _ _ a b => exact a.comp b
  | cancel_target k _ r _ a b => exact a.target (q X) r m k b
  | cancel_source _ r k _ a b => exact a.source (q X) r m k b

theorem acyclic_tensor (A L : FlatGammaDiagram I) (h : ∀ i (y : (lc p L).M i), d y = 0 → ∃ z, d z = y) (i) : Acyclic (ZMod p) ((FlatGammaDiagram.ι.obj (A ⊗ L)).obj i) := by
  have z (X Y : Cx p I) : IsChainMapOverId X Y 0 fun _ _ => 0 :=
    ⟨⟨fun _ _ _ => (add_zero _).symm, fun _ _ _ _ => zero_mem _, fun _ _ => (map_zero _).symm⟩, fun _ _ => map_zero _⟩
  have q := IsDiagramQuasiIso.comp ⟨mp_tensorMap (mp_id _) (z _ _), quasiIso_tensorComplexMap_right (lc p A) (z (lc p L) (lc p L)) fun i =>
    ⟨fun x _ c _ => h i x c, fun y c => let ⟨w, e⟩ := h i y c; ⟨0, -w, map_zero _, by simp [e]⟩⟩⟩ (isDiagramQuasiIso_sh p A L)
  have k (y : (lc p (A ⊗ L)).M i) (c : d y = 0) : ∃ z, d z = y := by
    obtain ⟨x, w, -, e⟩ := (q.2 i).surj y c
    exact ⟨-w, (map_neg ..).trans (neg_eq_of_add_eq_zero_left (e.symm.trans (ext_tmul q.1 (z _ _)
      (fun i x y => (congrArg _ (TensorProduct.tmul_zero _ x)).trans (map_zero (lm (isDiagramQuasiIso_sh p A L).1.1 i))) i x)))⟩
  refine (acyclic_iff_tot _).2 fun (y : (lc p (FlatGammaDiagram.res.obj (FlatGammaDiagram.ι.obj (A ⊗ L)))).M i) c => ?_
  have m := isChainMapOverId_flat_chain_map p (FlatGammaDiagram.eval (A ⊗ L))
  obtain ⟨w, e⟩ := k _ ((m.comm i y).trans ((congrArg _ c).trans (map_zero (lm m.1 i))))
  exact (quasiIso_lf_eval p (A ⊗ L) i).inj y w c e

omit [Fact p.Prime] in
theorem fills_comp {f l g k} (h : Fills X Y f l) (m : IsChainMapOverId Y P 0 g) (e : ∀ i x, k i x = g i (f i x)) : Fills X P k fun i x => g i (l i x) :=
  ⟨SphericalLifts.nat_comp h.1 m.1, fun i n x hx => (m.comm i _).trans (by
    rw [h.d_eq i n x hx, e]
    exact (m.add ..).trans (congrArg _ (map_zsmul (lm m.1 i) n.negOnePow _)))⟩

section
variable {A : FlatGammaDiagram I} {S : ∀ B, GammaLift (auxComplex (lc p A) (lc p B))} (hS : ∀ B, GSph (S B) (fl p (A ⊗ B)) 0 (sh p A B))

theorem fills_sh (A : FlatGammaDiagram I) {B L : FlatGammaDiagram I} (a : B ⟶ L) {f l} (h : IsChainMapOverId Y (lc p B) 0 f) (hl : Fills Y (lc p L) (fun i x => lf p a i (f i x)) l) :
    Fills _ (lc p (A ⊗ L)) (fun i x => lf p (A ◁ a) i (sh p A B i (tensorComplexMap (mp_id _).1 h.1 i x))) fun i x => sh p A L i (tensorComplexMap (mp_id _).1 hl.1 i x) := by
  have m := mp_id (lc p A)
  have n := isMap_comp h (isChainMapOverId_flat_chain_map p a) (add_zero 0)
  refine fills_comp (fills_tensorMap (lc p A) n hl) (isDiagramQuasiIso_sh p A L).1 (ext_tmul (isMap_comp (isMap_comp (mp_tensorMap m h) (isDiagramQuasiIso_sh p A B).1 rfl) (isChainMapOverId_flat_chain_map p (A ◁ a)) rfl)
    (isMap_comp (mp_tensorMap m n) (isDiagramQuasiIso_sh p A L).1 rfl) fun i x y => ?_)
  rw [tensorComplexMap_tmul, tensorComplexMap_tmul, sh_whisker]

theorem sph_square {B L R E : FlatGammaDiagram I} {a : B ⟶ L} {b : B ⟶ R} (u : L ⟶ E) (v : R ⟶ E)
    (hL : ∀ i, Acyclic (ZMod p) ((FlatGammaDiagram.ι.obj L).obj i)) (hR : ∀ i, Acyclic (ZMod p) ((FlatGammaDiagram.ι.obj R).obj i)) {w : GammaLift Y} {f l r} (h : GSph w (fl p B) 0 f)
    (hl : Fills Y (lc p L) (fun i x => lf p a i (f i x)) l) (hr : Fills Y (lc p R) (fun i x => lf p b i (f i x)) r) (c : a ≫ u = b ≫ v) :
    GSph w (fl p E) 1 fun i x => lf p u i (l i x) - lf p v i (r i x) := by
  have := GSph.square_flat ⟨_, _, FlatGammaDiagram.ι.map a, FlatGammaDiagram.ι.map b, FlatGammaDiagram.ι.map u, FlatGammaDiagram.ι.map v, by simp only [← Functor.map_comp, c], hL, hR⟩
    (FlatGammaDiagram.flat B) (FlatGammaDiagram.flat E) (FlatGammaDiagram.flat L) (FlatGammaDiagram.flat R) (f := f) (l := l) (r := r) h hl hr
  exact this

theorem TM.of_comp {w : GammaLift (auxComplex X Y)} {w' : GammaLift (auxComplex X Y')} {c : GammaLift P} {s g k} (q : IsSphericalQuasiIso w' c s) (hg : IsChainMapOverId Y Y' e g) (h : GSph w c e k)
    (c : ∀ i x y, k i (x ⊗ₜ y) = s i (x ⊗ₜ g i y)) : TM w w' e (fun _ x => x) g :=
  have m := mp_tensorMap (mp_id X) hg
  ⟨mp_id X, hg, sq_target (.id w) q m h (ext_tmul h.isMap (isMap_comp m q.cx.1 rfl) c)⟩

include hS
theorem left_strict {B B'} (φ : B ⟶ B') : TM (S B) (S B') 0 (fun _ x => x) (lf p φ) :=
  .of_comp ⟨hS B', (isDiagramQuasiIso_sh p A B').2⟩ (isChainMapOverId_flat_chain_map p φ) ((hS B).comp (spherical_flat_chain_map (A ◁ φ))) (sh_whisker p A φ)

theorem left_square {B L R E : FlatGammaDiagram I} (a : B ⟶ L) (b : B ⟶ R) (u : L ⟶ E) (v : R ⟶ E) (c : a ≫ u = b ≫ v)
    (hL : ∀ i (y : (lc p L).M i), d y = 0 → ∃ z, d z = y) (hR : ∀ i (y : (lc p R).M i), d y = 0 → ∃ z, d z = y)
    (w : GammaLift (auxComplex (lc p A) Y)) (f l r) (h : TM w (S B) 0 (fun _ x => x) f)
    (hl : Fills Y (lc p L) (fun i x => lf p a i (f i x)) l) (hr : Fills Y (lc p R) (fun i x => lf p b i (f i x)) r)
    (k : IsChainMapOverId Y (lc p E) 1 fun i x => lf p u i (l i x) - lf p v i (r i x)) :
    TM w (S E) 1 (fun _ x => x) fun i x => lf p u i (l i x) - lf p v i (r i x) := by
  have := sph_square (A ◁ u) (A ◁ v) (acyclic_tensor A L hL) (acyclic_tensor A R hR) (h.sph.comp (hS B)) (fills_sh A a h.r hl) (fills_sh A b h.r hr)
    (by simp only [← MonoidalCategory.whiskerLeft_comp, c])
  refine .of_comp ⟨hS E, (isDiagramQuasiIso_sh p A E).2⟩ k this fun i x y => ?_
  rw [TensorProduct.tmul_sub, tensorComplexMap_tmul, tensorComplexMap_tmul, sh_whisker, sh_whisker]
  exact (map_sub (lm (isDiagramQuasiIso_sh p A E).1.1 i) (x ⊗ₜ lf p u i (l i y)) (x ⊗ₜ lf p v i (r i y))).symm

theorem left_extend : ∃ T : ∀ Y, GammaLift Y → GammaLift (auxComplex (lc p A) Y),
    (∀ B, TM (Y' := stableChainComplex p B) (T _ (.self p B)) (S (FlatGammaDiagram.res.obj B)) 0 (fun _ x => x) fun _ x => x) ∧
    ∀ {Y Y' b b' e g}, GSph b b' e g → TM (T Y b) (T Y' b') e (fun _ x => x) g := by
  refine extend (X := lc p A) (fun B => S (FlatGammaDiagram.res.obj B)) (fun φ => ?_) fun s Y w f l r => ?_
  · have := left_strict hS (FlatGammaDiagram.res.map φ)
    exact this
  · have := left_square hS (FlatGammaDiagram.res.map s.toL) (FlatGammaDiagram.res.map s.toR) (FlatGammaDiagram.res.map s.ofL) (FlatGammaDiagram.res.map s.ofR) (by simp only [← Functor.map_comp, s.comm])
      (fun i => (acyclic_iff_tot (s.L.obj i)).1 (s.acyclicL i)) (fun i => (acyclic_iff_tot (s.R.obj i)).1 (s.acyclicR i)) w f l r
    exact this
end

theorem exists_left (A : FlatGammaDiagram I) : ∃ T : ∀ Y, GammaLift Y → GammaLift (auxComplex (lc p A) Y), (∀ B, GSph (T _ (fl p B)) (fl p (A ⊗ B)) 0 (sh p A B)) ∧
    ∀ {Y Y' b b' e g}, GSph b b' e g → TM (T Y b) (T Y' b') e (fun _ x => x) g := by
  choose S hS using fun B => GSph.exists_source (fl p (A ⊗ B)) (isDiagramQuasiIso_sh p A B).1 (isDiagramQuasiIso_sh p A B).2
  obtain ⟨T, h, k⟩ := left_extend hS
  refine ⟨T, fun B => ?_, k⟩
  obtain ⟨b, u, v⟩ : ∃ b, GSph b (fl p B) 0 (lf p (FlatGammaDiagram.eval B)) ∧ TM (T _ b) (S (FlatGammaDiagram.res.obj (FlatGammaDiagram.ι.obj B))) 0 (fun _ x => x) fun _ x => x :=
    ⟨.self p (FlatGammaDiagram.ι.obj B), (GSph.push (.self p (FlatGammaDiagram.ι.obj B)) (isDiagramQuasiIso_toLin p (FlatGammaDiagram.flat B)) :), h (FlatGammaDiagram.ι.obj B)⟩
  have t := (k u).source (IsDiagramQuasiIso.id _).2 (quasiIso_lf_eval p B) (mp_id _) (mp_id _) (v.comp (left_strict hS (FlatGammaDiagram.eval B)))
  exact sph_congr (t.sph.comp (hS B)) fun i z => congrArg (sh p A B i) (ext_tmul t.sph.isMap (mp_id _) (fun _ _ _ => tensorComplexMap_tmul ..) i z)

variable (p I) in
theorem exists_tens : ∃ T : ∀ X Y : Cx p I, GammaLift X → GammaLift Y → GammaLift (auxComplex X Y),
    (∀ A B, GSph (T _ _ (fl p A) (fl p B)) (fl p (A ⊗ B)) 0 (sh p A B)) ∧ (∀ X Y a b, GSph (T X Y a b) (T Y X b a) 0 (swp X Y)) ∧
    ∀ {X Y Y'} a {b b' e g}, GSph b b' e g → TM (T X Y a b) (T X Y' a b') e (fun _ x => x) g := by
  choose L hL fL using exists_left (p := p) (I := I)
  choose A P w s t hs ht using fun X : Cx p I => exists_flat (X := X)
  choose V T vs vt using fun X Y a b => transport (L (A X a) Y b) (hs X a).cx (.id Y) (ht X a).cx (.id Y)
  have q (X : Cx p I) := (IsDiagramQuasiIso.id X).2
  have fT {X Y Y'} (a) {b b' e g} (h : GSph b b' e g) : TM (T X Y a b) (T X Y' a b') e (fun _ x => x) g :=
    have k := (vs X Y' a b').target (hs X a).2 (q _) (mp_id _) h.isMap ((vs X Y a b).comp (fL _ h))
    (vt X Y a b).source (ht X a).2 (q _) (mp_id _) h.isMap (k.comp (vt X Y' a b'))
  have s1 (A B) : GSph (L A _ (fl p B)) (L B _ (fl p A)) 0 (swp _ _) :=
    sq_target (hL A B) ⟨hL B A, (isDiagramQuasiIso_sh p B A).2⟩ mp_tensorSwap (spherical_flat_chain_map (β_ A B).hom) (sh_swap p A B)
  have s2 (X a B) : GSph (T X _ a (fl p B)) (L B X a) 0 (swp _ _) :=
    ((vt X _ a _).swap_iff (fL B (ht X a).1) (ht X a).2 (q _)).1 (((vs X _ a _).swap_iff (fL B (hs X a).1) (hs X a).2 (q _)).2 (s1 _ _))
  exact ⟨T, fun A B => sph_congr (((s2 _ _ B).comp (s1 B A)).comp (hL A B)) fun i z => congrArg _ (tensor_swap_swap i z), fun X Y a b =>
    ((fT a (ht Y b).1).swap_iff (vt Y X b a) (q _) (ht Y b).2).1 (((fT a (hs Y b).1).swap_iff (vs Y X b a) (q _) (hs Y b).2).2 (s2 _ _ _)), fT⟩

end ArtinAllFields.GammaSpaceModel.LiftTensorProduct
