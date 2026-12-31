import Gln.ArtinConjecture.AllFields.GammaSpaces.Foundations.Defs
open CategoryTheory Limits Simplicial Opposite AlgebraicTopology MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
noncomputable section
namespace ArtinAllFields.GammaSpaceModel

variable {C E : Type*} [Category* C] [Category* E]

structure SimplicialObjectHomotopy {X Y : SimplicialObject C} (f g : X ⟶ Y) where
  h (n : SimplexCategoryᵒᵖ) (α : Fin (n.unop.len + 1) →o Bool) : X.obj n ⟶ Y.obj n
  nat {n m} (θ : n ⟶ m) (α) : h n α ≫ Y.map θ = X.map θ ≫ h m (α.comp θ.unop.toOrderHom)
  h₀ (n) : h n (OrderHom.const _ false) = f.app n
  h₁ (n) : h n (OrderHom.const _ true) = g.app n

namespace SimplicialObjectHomotopy
variable {W X Y Z : SimplicialObject C} {f g : X ⟶ Y} (T : SimplicialObjectHomotopy f g)

def step (n a : ℕ) : X _⦋n⦌ ⟶ Y _⦋n⦌ :=
  T.h _ ⟨fun k => decide (a ≤ k.1), fun _ _ h => Bool.le_iff_imp.2 fun e => decide_eq_true ((of_decide_eq_true e).trans h)⟩

lemma step_δ {n : ℕ} (i : Fin (n + 2)) {a : ℕ} (b : ℕ) (h : a ≤ i ∧ b = a ∨ i < a ∧ b + 1 = a) :
    T.step (n + 1) a ≫ Y.δ i = X.δ i ≫ T.step n b := by
  refine (T.nat _ _).trans (congrArg (X.δ i ≫ T.h _ ·) (OrderHom.ext _ _ (funext fun (k : Fin (n + 1)) => decide_eq_decide.2 ?_)))
  change a ≤ (i.succAbove k).1 ↔ b ≤ k.1
  unfold Fin.succAbove
  split_ifs with e <;> simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at e ⊢ <;> omega

lemma step_σ {n : ℕ} (i : Fin (n + 1)) {a : ℕ} (b : ℕ) (h : a ≤ i ∧ b = a ∨ i < a ∧ b = a + 1) :
    T.step n a ≫ Y.σ i = X.σ i ≫ T.step (n + 1) b := by
  refine (T.nat _ _).trans (congrArg (X.σ i ≫ T.h _ ·) (OrderHom.ext _ _ (funext fun (k : Fin (n + 2)) => decide_eq_decide.2 ?_)))
  change a ≤ (i.predAbove k).1 ↔ b ≤ k.1
  unfold Fin.predAbove
  split_ifs with e <;> simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_pred, Fin.coe_castPred] at e ⊢ <;> omega

def toHomotopy : SimplicialObject.Homotopy f g where
  h {n} i := X.σ i ≫ T.step (n + 1) (i + 1)
  h_zero_comp_δ_zero n := by
    rw [Category.assoc, T.step_δ _ 0 (by simp), X.δ_comp_σ_self'_assoc (by simp), ← T.h₁]
    exact congrArg (T.h _) (OrderHom.ext _ _ (funext fun k => decide_eq_true (Nat.zero_le k.1)))
  h_last_comp_δ_last n := by
    rw [Category.assoc, T.step_δ _ (n + 1) (by simp), X.δ_comp_σ_succ'_assoc (by simp), ← T.h₀]
    exact congrArg (T.h _) (OrderHom.ext _ _ (funext fun k => decide_eq_false (not_le.2 k.2)))
  h_succ_comp_δ_castSucc_of_lt i j h := by
    have : i.1 ≤ j.1 := h
    rw [Category.assoc, T.step_δ _ (j + 1) (by simp; omega), X.δ_comp_σ_of_le_assoc h]
  h_succ_comp_δ_castSucc_succ j := by
    rw [Category.assoc, T.step_δ _ (j + 1) (by simp), Category.assoc, T.step_δ _ (j + 1) (by simp),
      X.δ_comp_σ_self'_assoc (by rfl), X.δ_comp_σ_succ'_assoc (by rfl)]
  h_castSucc_comp_δ_succ_of_lt i j h := by
    have : j.1 < i.1 := h
    rw [Category.assoc, T.step_δ _ (j + 1) (by simp; omega), X.δ_comp_σ_of_gt_assoc h]
  h_comp_σ_castSucc_of_le i j h := by
    rw [Category.assoc, T.step_σ _ (j.succ + 1) (by simp; omega), X.σ_comp_σ_assoc h]
  h_comp_σ_succ_of_lt i j h := by
    rw [Category.assoc, T.step_σ _ (j.castSucc + 1) (by simp; omega), X.σ_comp_σ_assoc h]

def whisker (F : C ⥤ E) : SimplicialObjectHomotopy (Functor.whiskerRight f F) (Functor.whiskerRight g F) where
  h n α := F.map (T.h n α)
  nat θ α := by simp only [Functor.comp_map, ← F.map_comp, T.nat]
  h₀ n := congrArg F.map (T.h₀ n)
  h₁ n := congrArg F.map (T.h₁ n)

def conj (u : W ⟶ X) (v : Y ⟶ Z) : SimplicialObjectHomotopy (u ≫ f ≫ v) (u ≫ g ≫ v) where
  h n α := u.app n ≫ T.h n α ≫ v.app n
  nat θ α := by rw [Category.assoc, Category.assoc, ← v.naturality, reassoc_of% T.nat θ α, u.naturality_assoc]
  h₀ n := by simp [T.h₀]
  h₁ n := by simp [T.h₁]

def diag {X Y : SimplicialObject (SimplicialObject C)} {f g : X ⟶ Y} (T : SimplicialObjectHomotopy f g) :
    SimplicialObjectHomotopy ((diagonal C).map f) ((diagonal C).map g) where
  h n α := (T.h n α).app n
  nat {n m} θ α := by
    change _ ≫ (Y.map θ).app n ≫ (Y.obj m).map θ = ((X.map θ).app n ≫ (X.obj m).map θ) ≫ _
    rw [← NatTrans.comp_app_assoc, T.nat, Category.assoc, NatTrans.naturality, NatTrans.comp_app_assoc]
  h₀ n := by rw [T.h₀]; rfl
  h₁ n := by rw [T.h₁]; rfl
end SimplicialObjectHomotopy

def diagonalConst : Functor.const SimplexCategoryᵒᵖ ⋙ diagonal C ≅ 𝟭 _ :=
  NatIso.ofComponents (fun X => NatIso.ofComponents (fun _ => Iso.refl _) (by simp [diagonal]))
    fun f => by ext; simp [diagonal]

def diagonalFlip : flipFunctor _ _ _ ⋙ diagonal C ≅ diagonal C :=
  NatIso.ofComponents (fun X => NatIso.ofComponents (fun _ => Iso.refl _) (by simp [diagonal]))
    fun f => by ext; simp [diagonal]

namespace DiagonalLemma
def cons {n m : ℕ} (f : Fin (n + 1) → Fin (m + 1)) (hf : Monotone f) : ⦋n + 1⦌ ⟶ ⦋m⦌ :=
  SimplexCategory.mkHom ⟨Matrix.vecCons 0 f, hf.vecCons (Fin.zero_le _)⟩

lemma ext {n : ℕ} {m : SimplexCategory} {f g : ⦋n + 1⦌ ⟶ m} (h : f.toOrderHom 0 = g.toOrderHom 0)
    (h' : ∀ i : Fin (n + 1), f.toOrderHom i.succ = g.toOrderHom i.succ) : f = g :=
  SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext (Fin.cases h h')))

def dec : SimplexCategory ⥤ SimplexCategory where
  obj n := ⦋n.len + 1⦌
  map f := cons (fun i => (f.toOrderHom i).succ) (Fin.strictMono_succ.monotone.comp f.toOrderHom.monotone)
  map_id _ := ext rfl fun _ => rfl
  map_comp _ _ := ext rfl fun _ => rfl

variable (X : SimplicialObject C)

lemma sq {a b c d : SimplexCategoryᵒᵖ} {f : a ⟶ b} {g : b ⟶ d} {u : a ⟶ c} {v : c ⟶ d}
    (h : g.unop ≫ f.unop = v.unop ≫ u.unop) : X.map f ≫ X.map g = X.map u ≫ X.map v := by
  rw [← X.map_comp, ← X.map_comp]; exact congrArg X.map (Quiver.Hom.unop_inj h)

def pr : dec.op ⋙ X ⟶ X where
  app n := X.δ (n := n.unop.len) 0
  naturality _ _ _ := sq X rfl

def aug : dec.op ⋙ X ⟶ (Functor.const _).obj (X _⦋0⦌) where
  app n := X.map (SimplexCategory.const ⦋0⦌ (dec.obj n.unop) 0).op
  naturality _ _ _ := (X.map_comp _ _).symm.trans (Category.comp_id _).symm

def sec : (Functor.const _).obj (X _⦋0⦌) ⟶ dec.op ⋙ X where
  app n := X.map (SimplexCategory.const (dec.obj n.unop) ⦋0⦌ 0).op
  naturality n _ θ := (Category.id_comp _).trans (X.map_comp (SimplexCategory.const (dec.obj n.unop) ⦋0⦌ 0).op (dec.op.map θ))

lemma sec_aug : sec X ≫ aug X = 𝟙 _ :=
  NatTrans.ext (funext fun _ => (X.map_comp _ _).symm.trans
    ((congrArg X.map (Quiver.Hom.unop_inj (SimplexCategory.hom_zero_zero _))).trans (X.map_id _)))

def cut (n : SimplexCategory) (α : Fin (n.len + 1) →o Bool) : dec.obj n ⟶ dec.obj n :=
  cons (fun i => bif α i then i.succ else 0) fun i j h => by
    cases e : α i
    · simp [e]
    · simp [e, Bool.le_iff_imp.1 (α.monotone h) e, h]

def htpy : SimplicialObjectHomotopy (aug X ≫ sec X) (𝟙 _) where
  h n α := X.map (cut n.unop α).op
  nat {n m} θ α := sq X <| ext rfl fun i => by
    change (bif α (θ.unop.toOrderHom i) then (θ.unop.toOrderHom i).succ else 0) =
      (dec.map θ.unop).toOrderHom (bif α (θ.unop.toOrderHom i) then i.succ else 0)
    cases α (θ.unop.toOrderHom i) <;> rfl
  h₀ n := by
    refine Eq.trans ?_ (X.map_comp _ _)
    exact congrArg X.map (Quiver.Hom.unop_inj (ext rfl fun _ => rfl))
  h₁ n := by
    refine Eq.trans ?_ (X.map_id _)
    exact congrArg X.map (Quiver.Hom.unop_inj (ext rfl fun _ => rfl))
end DiagonalLemma

variable [Abelian C]
open HomologicalComplex

lemma SimplicialObjectHomotopy.homologyMap_eq {X Y : SimplicialObject C} {f g : X ⟶ Y} (T : SimplicialObjectHomotopy f g) (i : ℕ) :
    homologyMap ((alternatingFaceMapComplex C).map f) i = homologyMap ((alternatingFaceMapComplex C).map g) i :=
  T.toHomotopy.toChainHomotopy.homologyMap_eq i

lemma SimplicialObjectHomotopy.quasiIso {X Y : SimplicialObject C} {f : X ⟶ Y} (s : Y ⟶ X) (h : s ≫ f = 𝟙 _)
    (T : SimplicialObjectHomotopy (f ≫ s) (𝟙 _) ⊕ SimplicialObjectHomotopy (𝟙 _) (f ≫ s)) : QuasiIso ((alternatingFaceMapComplex C).map f) := by
  refine ⟨fun i => (quasiIsoAt_iff_isIso_homologyMap _ _).2 ⟨homologyMap ((alternatingFaceMapComplex C).map s) i, ?_, ?_⟩⟩
  all_goals rw [← homologyMap_comp, ← Functor.map_comp, ← homologyMap_id, ← CategoryTheory.Functor.map_id]
  · rcases T with T | T
    exacts [T.homologyMap_eq i, (T.homologyMap_eq i).symm]
  · rw [h]

structure ConnMap (c : ℕ) {K L : ChainComplex C ℕ} (f : K ⟶ L) : Prop where
  epi : ∀ i < c, Epi (homologyMap f i)
  mono : ∀ i, i + 1 < c → Mono (homologyMap f i)

namespace ConnMap
variable {c d : ℕ} {K L K' L' : ChainComplex C ℕ} {f : K ⟶ L} {g : K' ⟶ L'}

lemma of_le (h : ConnMap c f) (e : d ≤ c) : ConnMap d f := ⟨fun i _ => h.epi i (by omega), fun i _ => h.mono i (by omega)⟩

lemma isIso (h : ConnMap c f) (i : ℕ) (hi : i + 1 < c) : IsIso (homologyMap f i) :=
  have := h.epi i (by omega); have := h.mono i hi; isIso_of_mono_of_epi _

lemma of_isIso (h : ∀ i < c, IsIso (homologyMap f i)) : ConnMap c f :=
  ⟨fun i hi => have := h i hi; inferInstance, fun i hi => have := h i (by omega); inferInstance⟩

lemma of_quasiIso (_ : QuasiIso f) : ConnMap c f := of_isIso fun _ _ => inferInstance

lemma quasiIso (h : ∀ c, ConnMap c f) : QuasiIso f :=
  ⟨fun i => (quasiIsoAt_iff_isIso_homologyMap _ _).2 ((h (i + 2)).isIso i (by omega))⟩

lemma of_homology (h : ConnMap c g) (r : ∀ i, RetractArrow (homologyMap f i) (homologyMap g i)) : ConnMap c f :=
  ⟨fun i hi => MorphismProperty.of_retract (P := .epimorphisms C) (r i) (h.epi i hi),
    fun i hi => MorphismProperty.of_retract (P := .monomorphisms C) (r i) (h.mono i hi)⟩

lemma of_retract (h : ConnMap c g) (r : RetractArrow f g) : ConnMap c f :=
  h.of_homology fun i => r.map (homologyFunctor C _ i)

lemma of_natIso {F G : E ⥤ ChainComplex C ℕ} (e : F ≅ G) {X Y : E} {f : X ⟶ Y} (h : ConnMap c (F.map f)) : ConnMap c (G.map f) :=
  h.of_retract (Arrow.isoOfNatIso e.symm (Arrow.mk f)).retract

lemma of_square (h : ConnMap c g) (u : K ⟶ K') (v : L ⟶ L') (_ : QuasiIso u) (_ : QuasiIso v) (w : u ≫ g = f ≫ v) : ConnMap c f :=
  h.of_homology fun i => (Arrow.isoMk' _ _ (asIso (homologyMap u i)) (asIso (homologyMap v i))
    (by simp only [asIso_hom, ← homologyMap_comp, w])).retract

lemma τ₃ {S T : ShortComplex (ChainComplex C ℕ)} (φ : S ⟶ T) (hS : S.ShortExact) (hT : T.ShortExact)
    (h₁ : ConnMap c φ.τ₁) (h₂ : ConnMap (c + 1) φ.τ₂) : ConnMap (c + 1) φ.τ₃ :=
  ⟨fun i hi => HomologySequence.epi_homologyMap_τ₃ φ hS hT i (h₂.epi i hi) (fun j (e : j + 1 = i) => h₁.epi j (by omega))
    fun j (e : j + 1 = i) => h₂.mono j (by omega),
   fun i hi => HomologySequence.mono_homologyMap_τ₃ φ hS hT i (h₁.epi i (by omega)) (h₂.mono i hi)
    fun j (e : j + 1 = i) => h₁.mono j (by omega)⟩

lemma zero_iff : ConnMap c (0 : K ⟶ K) ↔ ∀ i < c, IsZero (K.homology i) := by
  refine ⟨fun h i hi => ?_, fun h => of_isIso fun i hi => (h i hi).isIso (h i hi) _⟩
  have := h.epi i hi
  exact IsZero.of_epi_eq_zero (homologyMap (0 : K ⟶ K) i) (by simp)
end ConnMap

instance additive_diagonal : (diagonal C).Additive := ⟨rfl⟩

lemma shortExact_diagonal {S : ShortComplex (SimplicialObject (SimplicialObject C))} (h : S.ShortExact) :
    (S.map (diagonal C ⋙ alternatingFaceMapComplex C)).ShortExact :=
  shortExact_of_degreewise_shortExact _ fun n =>
    (h.map_of_exact ((evaluation _ _).obj (op ⦋n⦌))).map_of_exact ((evaluation _ _).obj (op ⦋n⦌))

def DiagonalLemma.retract {S T : ShortComplex C} (φ : S ⟶ T) (hS : S.ShortExact) (hT : T.ShortExact) (s : S.X₃ ⟶ S.X₂) (t : T.X₃ ⟶ T.X₂)
    (hs : s ≫ S.g = 𝟙 _) (ht : t ≫ T.g = 𝟙 _) (w : s ≫ φ.τ₂ = φ.τ₃ ≫ t) : RetractArrow φ.τ₁ φ.τ₂ :=
  let a := ShortComplex.Splitting.ofExactOfSection S hS.exact s hs hS.mono_f
  let b := ShortComplex.Splitting.ofExactOfSection T hT.exact t ht hT.mono_f
  { i := Arrow.homMk' S.f T.f φ.comm₁₂.symm
    r := Arrow.homMk' a.r b.r (by
      have := hT.mono_f
      have w' : a.s ≫ φ.τ₂ = φ.τ₃ ≫ b.s := w
      rw [← cancel_mono T.f]
      simp [φ.comm₁₂, a.r_f_assoc, b.r_f, w', φ.comm₂₃_assoc])
    retract := Arrow.hom_ext _ _ a.f_r b.f_r }

lemma DiagonalLemma.shortExact (X : SimplicialObject C) : (ShortComplex.kernelSequence (DiagonalLemma.pr X)).ShortExact where
  exact := ShortComplex.kernelSequence_exact _
  epi_g := (NatTrans.epi_iff_epi_app _).2 fun n => SplitEpi.epi ⟨X.σ (n := n.unop.len) 0, X.δ_comp_σ_self (i := 0)⟩

def DiagonalLemma.seqMap {X Y : SimplicialObject C} (f : X ⟶ Y) :
    ShortComplex.kernelSequence (DiagonalLemma.pr X) ⟶ ShortComplex.kernelSequence (DiagonalLemma.pr Y) :=
  have w : DiagonalLemma.pr X ≫ f = Functor.whiskerLeft _ f ≫ DiagonalLemma.pr Y := NatTrans.ext (funext fun _ => f.naturality _)
  ⟨kernel.map _ _ _ _ w, Functor.whiskerLeft _ f, f, kernel.lift_ι _ _ _, w.symm⟩

def DiagonalLemma.retractApp {X Y : SimplicialObject C} (f : X ⟶ Y) (a : ℕ) :
    RetractArrow ((DiagonalLemma.seqMap f).τ₁.app (op ⦋a⦌)) (f.app (op ⦋a + 1⦌)) :=
  DiagonalLemma.retract (((evaluation _ C).obj (op ⦋a⦌)).mapShortComplex.map (DiagonalLemma.seqMap f)) ((DiagonalLemma.shortExact X).map_of_exact _)
    ((DiagonalLemma.shortExact Y).map_of_exact _) (X.σ (n := a) 0) (Y.σ (n := a) 0) (X.δ_comp_σ_self (i := 0)) (Y.δ_comp_σ_self (i := 0))
    (f.naturality _)

theorem connMap_diagonal {X Y : SimplicialObject (SimplicialObject C)} (f : X ⟶ Y) (c : ℕ)
    (h : ∀ a, ConnMap (c - a) ((alternatingFaceMapComplex C).map (f.app (op ⦋a⦌)))) :
    ConnMap c ((diagonal C ⋙ alternatingFaceMapComplex C).map f) := by
  induction c generalizing X Y with
  | zero => exact ⟨by simp, by simp⟩
  | succ c ih =>
    refine ConnMap.τ₃ ((diagonal C ⋙ alternatingFaceMapComplex C).mapShortComplex.map (DiagonalLemma.seqMap f))
      (shortExact_diagonal (DiagonalLemma.shortExact X)) (shortExact_diagonal (DiagonalLemma.shortExact Y)) ?_ ?_
    · exact ih (DiagonalLemma.seqMap f).τ₁ fun a => ((h (a + 1)).of_retract ((DiagonalLemma.retractApp f a).map _)).of_le (by omega)
    · have q (X : SimplicialObject (SimplicialObject C)) : QuasiIso ((diagonal C ⋙ alternatingFaceMapComplex C).map (DiagonalLemma.aug X)) :=
        SimplicialObjectHomotopy.quasiIso ((diagonal C).map (DiagonalLemma.sec X)) (congrArg (diagonal C).map (DiagonalLemma.sec_aug X)) (.inl (DiagonalLemma.htpy X).diag)
      have w : CommSq (DiagonalLemma.aug X) (Functor.whiskerLeft _ f) ((Functor.const _).map (f.app _)) (DiagonalLemma.aug Y) :=
        ⟨NatTrans.ext (funext fun _ => f.naturality _)⟩
      exact (ConnMap.of_natIso (Functor.isoWhiskerRight diagonalConst.symm (alternatingFaceMapComplex C)) (h 0)).of_square _ _ (q X) (q Y)
        (w.map (diagonal C ⋙ alternatingFaceMapComplex C)).w

theorem connMap_diagonal' {X Y : SimplicialObject (SimplicialObject C)} (f : X ⟶ Y) (c : ℕ)
    (h : ∀ a, ConnMap (c - a) ((alternatingFaceMapComplex C).map (((flipFunctor _ _ _).map f).app (op ⦋a⦌)))) :
    ConnMap c ((diagonal C ⋙ alternatingFaceMapComplex C).map f) :=
  .of_natIso (Functor.isoWhiskerRight diagonalFlip _) (connMap_diagonal _ c h)

theorem isZero_homology_diagonal (W : SimplicialObject (SimplicialObject C)) (c : ℕ)
    (h : ∀ a j, a + j < c → IsZero (((alternatingFaceMapComplex C).obj (W _⦋a⦌)).homology j)) :
    ∀ i < c, IsZero (((diagonal C ⋙ alternatingFaceMapComplex C).obj W).homology i) :=
  ConnMap.zero_iff.1 (connMap_diagonal (0 : W ⟶ W) c fun a => ConnMap.zero_iff.2 fun j _ => h a j (by omega))

section colim
variable (J : Type*) [Category* J] [HasColimitsOfShape J C] [HasExactColimitsOfShape J C]

instance preservesColimits_shortHomology : PreservesColimitsOfShape J (ShortComplex.homologyFunctor C) := by
  refine ⟨fun {F} => preservesColimit_of_preserves_colimit_cocone (ShortComplex.isColimitColimitCocone F) ?_⟩
  let S : ShortComplex (J ⥤ C) := (ShortComplex.FunctorEquivalence.inverse J C).obj F
  let e : F ⋙ ShortComplex.homologyFunctor C ≅ S.homology := NatIso.ofComponents (fun j => S.mapHomologyIso ((evaluation J C).obj j))
    fun u => ((Iso.eq_inv_comp _).1 (NatTrans.app_homology ((evaluation J C).map u) (S := S))).symm
  refine (IsColimit.equivOfNatIsoOfIso e _ (colimit.cocone _) ?_).symm (colimit.isColimit _)
  refine Cocone.ext (S.mapHomologyIso colim) fun j => ?_
  let τ : (evaluation J C).obj j ⟶ colim := { app G := colimit.ι G j }
  exact (Category.assoc _ _ _).trans (NatTrans.app_homology τ (S := S)).symm

instance preservesColimits_homology {ι : Type*} (c : ComplexShape ι) (i : ι) : PreservesColimitsOfShape J (homologyFunctor C c i) :=
  have : PreservesColimitsOfShape J (shortComplexFunctor C c i) := ⟨⟨fun h => ⟨ShortComplex.isColimitOfIsColimitπ _
    (isColimitOfPreserves (eval C c _) h) (isColimitOfPreserves (eval C c _) h) (isColimitOfPreserves (eval C c _) h)⟩⟩⟩
  inferInstanceAs (PreservesColimitsOfShape J (shortComplexFunctor C c i ⋙ ShortComplex.homologyFunctor C))

variable {J} in
lemma ConnMap.colimit {F G : J ⥤ ChainComplex C ℕ} (φ : F ⟶ G) {s : Cocone F} {t : Cocone G} (hs : IsColimit s) (ht : IsColimit t)
    (f : s.pt ⟶ t.pt) (w : ∀ j, s.ι.app j ≫ f = φ.app j ≫ t.ι.app j) {c : ℕ} (h : ∀ j, ConnMap c (φ.app j)) : ConnMap c f := by
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · have (j : J) : Epi ((Functor.whiskerRight φ (homologyFunctor C _ i)).app j) := (h j).epi i hi
    exact colim.map_epi' (Functor.whiskerRight φ (homologyFunctor C _ i)) ((homologyFunctor C _ i).mapCocone s)
      (isColimitOfPreserves _ ht) _ fun j => ((CommSq.mk (w j)).map (homologyFunctor C _ i)).w
  · have : Mono (Functor.whiskerRight φ (homologyFunctor C _ i)) := (NatTrans.mono_iff_mono_app _).2 fun j => (h j).mono i hi
    exact colim.map_mono' (Functor.whiskerRight φ (homologyFunctor C _ i)) (isColimitOfPreserves _ hs)
      (isColimitOfPreserves _ ht) _ fun j => ((CommSq.mk (w j)).map (homologyFunctor C _ i)).w
end colim

section exact
variable {S : ShortComplex (ChainComplex C ℕ)} (hS : S.ShortExact)
include hS

lemma epi_homologyMap_zero : Epi (homologyMap S.g 0) :=
  have := hS.epi_g; epi_homologyMap_of_epi_of_not_rel _ _ (by simp)

lemma quasiIso_g_iff : QuasiIso S.g ↔ ∀ i, IsZero (S.X₁.homology i) := by
  refine ⟨fun h i => ?_, fun h => ConnMap.quasiIso fun c => ⟨fun i _ => ?_, fun i _ => ?_⟩⟩
  · exact (hS.homology_exact₁ (i + 1) i rfl).isZero_X₂ (zero_of_epi_comp _ (hS.comp_δ (i + 1) i rfl))
      (zero_of_comp_mono (homologyMap S.g i) (S.map (homologyFunctor C _ i)).zero)
  · cases i with
    | zero => exact epi_homologyMap_zero hS
    | succ i => exact (hS.homology_exact₃ (i + 1) i rfl).epi_f ((h i).eq_of_tgt _ _)
  · exact (hS.homology_exact₂ i).mono_g ((h i).eq_of_src _ _)

lemma connMap_f_iff (c : ℕ) : ConnMap c S.f ↔ ∀ i < c, IsZero (S.X₃.homology i) := by
  refine ⟨fun h i hi => ?_, fun h => ⟨fun i hi => (hS.homology_exact₂ i).epi_f ((h i hi).eq_of_tgt _ _),
    fun i hi => (hS.homology_exact₁ (i + 1) i rfl).mono_g ((h _ hi).eq_of_src _ _)⟩⟩
  have := h.epi i hi
  have e : homologyMap S.g i = 0 := zero_of_epi_comp (homologyMap S.f i) (S.map (homologyFunctor C _ i)).zero
  cases i with
  | zero => have := epi_homologyMap_zero hS; exact IsZero.of_epi_eq_zero _ e
  | succ i =>
    have := h.mono i hi
    exact (hS.homology_exact₃ (i + 1) i rfl).isZero_X₂ e (zero_of_comp_mono _ (hS.δ_comp (i + 1) i rfl))

lemma quasiIso_f_iff : QuasiIso S.f ↔ ∀ i, IsZero (S.X₃.homology i) :=
  ⟨fun h i => (connMap_f_iff hS (i + 1)).1 (.of_quasiIso h) i (by omega),
    fun h => ConnMap.quasiIso fun c => (connMap_f_iff hS c).2 fun i _ => h i⟩
end exact

end ArtinAllFields.GammaSpaceModel
