import Gln.ArtinConjecture.AllFields.GammaSpaces.StableRange.Cone
import Gln.ArtinConjecture.AllFields.GammaSpaces.Simplicial.DiagonalLemma
open CategoryTheory Limits Simplicial Opposite AlgebraicTopology MonoidalCategory
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.StableRange

section
variable {𝒞 𝒜 : Type*} [Category* 𝒞] [Category* 𝒜] [Preadditive 𝒜]

def Kill (F : 𝒞 ⥤ 𝒜) {A : 𝒞} (a b : A ⟶ A) : Prop := (𝟙 _ - F.map a) ≫ (𝟙 _ - F.map b) = 0

lemma Kill.conj {F : 𝒞 ⥤ 𝒜} {A B : 𝒞} {a b : B ⟶ B} (h : Kill F a b) (i : A ⟶ B) (r : B ⟶ A) :
    F.map (i ≫ r) = F.map (i ≫ a ≫ r) + (F.map (i ≫ b ≫ r) - F.map (i ≫ a ≫ b ≫ r)) := by
  rw [← sub_eq_zero, ← sub_sub]
  simpa using F.map i ≫= h =≫ F.map r

lemma Kill.retract {F : 𝒞 ⥤ 𝒜} {A B : 𝒞} {a b : B ⟶ B} (h : Kill F a b) {a' b' : A ⟶ A} (i : A ⟶ B) (r : B ⟶ A) (e : i ≫ r = 𝟙 _)
    (ha : i ≫ a = a' ≫ i) (hb : i ≫ b = b' ≫ i) : Kill F a' b' := by
  have := h.conj i r
  simp only [reassoc_of% ha, reassoc_of% hb, e] at this
  rw [← sub_eq_zero, ← sub_sub] at this
  simpa [Kill] using this

lemma kill_comp {ℬ : Type*} [Category* ℬ] [Preadditive ℬ] (F : 𝒞 ⥤ 𝒜) (G : 𝒜 ⥤ ℬ) [G.Additive] {A : 𝒞} (a b : A ⟶ A) :
    Kill (F ⋙ G) a b ↔ G.map ((𝟙 _ - F.map a) ≫ (𝟙 _ - F.map b)) = 0 := by simp [Kill]

lemma exists_killObj [IsIdempotentComplete 𝒜] (ℬ : Type*) [Category* ℬ] [Preadditive ℬ] (F : 𝒞 ⥤ 𝒜) {A : 𝒞} {a b : A ⟶ A}
    (ha : a ≫ a = a) (hb : b ≫ b = b) (hab : b ≫ a = a ≫ b) : ∃ C, ∀ (G : 𝒜 ⥤ ℬ) [G.Additive], Kill (F ⋙ G) a b ↔ IsZero (G.obj C) := by
  obtain ⟨C, i, r, h, h'⟩ := IsIdempotentComplete.idempotents_split _ ((𝟙 _ - F.map a) ≫ (𝟙 _ - F.map b))
    (by simp [← F.map_comp, -Functor.map_comp, ha, hb, hab, reassoc_of% ha, reassoc_of% hab])
  refine ⟨C, fun G _ => ?_⟩
  rw [kill_comp, ← h']
  refine ⟨fun e => ?_, fun e => by rw [G.map_comp, e.eq_of_src (G.map i) 0, comp_zero]⟩
  rw [IsZero.iff_id_eq_zero, ← G.map_id, show 𝟙 C = i ≫ (r ≫ i) ≫ r by simp [h], G.map_comp, G.map_comp, e, zero_comp, comp_zero]

abbrev eL (K L : FinPt) : wd K L ⟶ wd K L := wedgeDesc (winl K L) (FinPt.null _ _)
abbrev eR (K L : FinPt) : wd K L ⟶ wd K L := wedgeDesc (FinPt.null _ _) (winr K L)

def HasNoCrossEffect (F : FinPt ⥤ 𝒜) : Prop := ∀ K L, Kill F (eL K L) (eR K L)

open scoped Classical in
lemma HasNoCrossEffect.isIso {F G : FinPt ⥤ 𝒜} (hF : HasNoCrossEffect F) (hG : HasNoCrossEffect G) (φ : F ⟶ G) (h : IsIso (φ.app .one)) (K) : IsIso (φ.app K) := by
  let Good (u : K ⟶ K) := ∃ g, φ.app K ≫ g = F.map u ∧ g ≫ φ.app K = G.map u
  have one (a : K ⟶ .one) (b) {u} (e : a ≫ b = u) : Good u :=
    ⟨G.map a ≫ inv (φ.app .one) ≫ F.map b, by rw [← φ.naturality_assoc]; simp [← e], by simp [← e]⟩
  let res (s : Set K) : K ⟶ K := ⟨fun k => if k ∈ s then some k else none⟩
  suffices ∀ s, s.Finite → Good (res s) from
    ⟨by simpa [Good, show res .univ = 𝟙 _ from FinPt.hom_ext (by simp [res])] using this _ Set.finite_univ⟩
  intro s hs
  induction s, hs using Set.Finite.induction_on with
  | empty => exact one (FinPt.null _ _) (FinPt.null _ _) (FinPt.hom_ext (by simp [res, FinPt.null]))
  | @insert a s ha _ ih =>
    let i : K ⟶ wd K K := ⟨fun k => if k = a then some (.inl k) else if k ∈ s then some (.inr k) else none⟩
    have key {F : FinPt ⥤ 𝒜} (hF : HasNoCrossEffect F) :
        F.map (res (insert a s)) = F.map (FinPt.ind {a} ≫ pnt (some a)) + (F.map (res s) - F.map (FinPt.null _ _)) := by
      convert (hF K K).conj i (wedgeDesc (𝟙 K) (𝟙 K)) using 1
      on_goal 2 => refine congrArg₂ _ ?_ (congrArg₂ _ ?_ ?_)
      all_goals
        refine congrArg _ (FinPt.hom_ext fun k => ?_)
        obtain rfl | h := eq_or_ne k a
        · simp only [res, i, FinPt.comp_fn, FinPt.ind, FinPt.hom_fn, Set.mem_insert_iff, Set.mem_singleton_iff, ha]; rfl
        · by_cases h' : k ∈ s <;> simp only [res, i, FinPt.comp_fn, FinPt.ind, FinPt.hom_fn, Set.mem_insert_iff, Set.mem_singleton_iff, h, h'] <;> rfl
    obtain ⟨g₁, h₁⟩ := one (FinPt.ind {a}) (pnt (some a)) rfl
    obtain ⟨g₂, h₂⟩ := ih
    obtain ⟨g₃, h₃⟩ := one (FinPt.null _ _) (FinPt.null _ _) (null_comp _)
    exact ⟨g₁ + (g₂ - g₃), by simp [key hF, key hG, h₁, h₂, h₃]⟩
end

variable (R : Type) [CommRing R]

abbrev SimplicialModuleHomology (j : ℕ) : SimplicialObject (ModuleCat.{0} R) ⥤ ModuleCat.{0} R :=
  alternatingFaceMapComplex _ ⋙ HomologicalComplex.homologyFunctor _ _ j

def SimplicialSetHomology (j : ℕ) : SSet.{0} ⥤ ModuleCat.{0} R := each _ (ModuleCat.free R) ⋙ SimplicialModuleHomology R j

def AddBelow (c : ℕ) (X : GSp) : Prop := ∀ j < c, HasNoCrossEffect (Functor.flip X ⋙ SimplicialSetHomology R j)

def diagIso {𝒜 : Type*} [Category* 𝒜] (C : SimplexCategoryᵒᵖ × FinPt ⥤ 𝒜) (S : SimplicialObject FinPt) :
    Functor.prod' (𝟭 _) S ⋙ C ≅ (diagonal _).obj (S ⋙ (Functor.curry.obj C).flip) :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun {n m} θ => (Category.comp_id _).trans <| Eq.trans
    ((congrArg C.map (Prod.ext (Category.id_comp θ).symm (Category.comp_id (S.map θ)).symm)).trans
      (C.map_comp ((Prod.sectR n _).map (S.map θ)) ((Prod.sectL _ (S.obj m)).map θ))) (Category.id_comp _).symm

lemma kill_whisker {J : Type*} [Category* J] {M : J ⥤ Type} (a b : M ⟶ M) (γ : SimplexCategoryᵒᵖ ⥤ J) (F : Type ⥤ ModuleCat.{0} R)
    (G : SimplicialObject (ModuleCat.{0} R) ⥤ ModuleCat.{0} R) : Kill (each _ F ⋙ G) (γ.whiskerLeft a) (γ.whiskerLeft b) ↔
      Kill ((Functor.whiskeringRight _ _ _).obj F ⋙ (Functor.whiskeringLeft _ _ _).obj γ ⋙ G) a b := Iff.rfl

open Functor in
lemma kill_step {M : SimplexCategoryᵒᵖ × FinPt ⥤ Type} (a b : M ⟶ M) (ha : a ≫ a = a) (hb : b ≫ b = b) (hab : b ≫ a = a ≫ b)
    (S : SimplicialObject FinPt) {c N : ℕ}
    (h0 : ∀ k < N, whiskerLeft (Prod.sectL _ (S _⦋k⦌)) a = 𝟙 _ ∨ whiskerLeft (Prod.sectL _ (S _⦋k⦌)) b = 𝟙 _)
    (h : ∀ K, ∀ j < c, Kill (SimplicialSetHomology R j) (whiskerLeft (Prod.sectL _ K) a) (whiskerLeft (Prod.sectL _ K) b)) :
    ∀ j < c + N, Kill (SimplicialSetHomology R j) (whiskerLeft (prod' (𝟭 _) S) a) (whiskerLeft (prod' (𝟭 _) S) b) := by
  obtain ⟨C, hC⟩ := exists_killObj (ModuleCat.{0} R) ((whiskeringRight _ _ _).obj (ModuleCat.free R)) ha hb hab
  have key (γ) (j) : Kill (SimplicialSetHomology R j) (Functor.whiskerLeft γ a) (Functor.whiskerLeft γ b) ↔ IsZero ((SimplicialModuleHomology R j).obj (γ ⋙ C)) :=
    have : ((whiskeringLeft _ _ (ModuleCat.{0} R)).obj γ).Additive := ⟨rfl⟩
    (kill_whisker R a b γ _ _).trans (hC ((whiskeringLeft _ _ _).obj γ ⋙ SimplicialModuleHomology R j))
  intro j hj
  refine (key _ _).2 (.of_iso ?_ ((SimplicialModuleHomology R j).mapIso (diagIso C S)))
  refine isZero_homology_diagonal (S ⋙ (Functor.curry.obj C).flip) (c + N) (fun k j hk => ?_) j hj
  rw [show (S ⋙ (Functor.curry.obj C).flip).obj (op ⦋k⦌) = Prod.sectL _ (S _⦋k⦌) ⋙ C from rfl]
  refine (key _ j).1 ?_
  by_cases hN : k < N
  · obtain e | e := h0 k hN <;> simp [e, Kill]
  · exact h _ j (by omega)

@[reducible] def evalAt {J : Type*} [Category* J] (X : J ⥤ GammaSet₂) : (J ⥤ FinPt) ⥤ J ⥤ Type where
  obj S :=
    { obj j := (X.obj j).obj (S.obj j)
      map θ := (X.map θ).app _ ≫ (X.obj _).map (S.map θ)
      map_id := by simp
      map_comp := by simp }
  map f := ⟨fun j => (X.obj j).map (f.app j), by gsimp []⟩
  map_id _ := NatTrans.ext (funext fun j => (X.obj j).map_id _)
  map_comp f g := NatTrans.ext (funext fun j => (X.obj j).map_comp (f.app j) (g.app j))

section
variable {J : Type*} [Category* J] (U W : J ⥤ FinPt)

@[reducible] def wdF : J ⥤ FinPt where
  obj j := wd (U.obj j) (W.obj j)
  map θ := wedgeDesc (U.map θ ≫ winl _ _) (W.map θ ≫ winr _ _)
  map_id _ := wedge_hom_ext_inl_inr (by simp)
  map_comp _ _ := wedge_hom_ext_inl_inr (by simp)

abbrev wedgeLeftProjector : wdF U W ⟶ wdF U W := ⟨fun _ => eL _ _, fun _ _ _ => wedge_hom_ext_inl_inr (by simp)⟩
abbrev nR : wdF U W ⟶ wdF U W := ⟨fun _ => eR _ _, fun _ _ _ => wedge_hom_ext_inl_inr (by simp)⟩
end

variable {R}

lemma AddBelow.wedge {c N : ℕ} {X : GSp} (h : AddBelow R c X) (U W : SimplicialObject FinPt) (hU : ∀ k < N, IsEmpty (U _⦋k⦌))
    (hW : ∀ k < N, IsEmpty (W _⦋k⦌)) : ∀ j < c + N + N, Kill (SimplicialSetHomology R j) ((evalAt X).map (wedgeLeftProjector U W)) ((evalAt X).map (nR U W)) := by
  let p := CategoryTheory.Prod.fst SimplexCategoryᵒᵖ FinPt
  let q := CategoryTheory.Prod.snd SimplexCategoryᵒᵖ FinPt
  have step (U W) := kill_step R ((evalAt (p ⋙ X)).map (wedgeLeftProjector U W)) ((evalAt (p ⋙ X)).map (nR U W))
    (by rw [← Functor.map_comp]; exact congrArg _ (NatTrans.ext (funext fun _ => wedge_hom_ext_inl_inr (by simp))))
    (by rw [← Functor.map_comp]; exact congrArg _ (NatTrans.ext (funext fun _ => wedge_hom_ext_inl_inr (by simp))))
    (by rw [← Functor.map_comp, ← Functor.map_comp]; exact congrArg _ (NatTrans.ext (funext fun _ => wedge_hom_ext_inl_inr (by simp))))
  have id (n) {K L} (u : wd K L ⟶ wd K L) (h) : (X.obj n).map u = 𝟙 _ := (congrArg _ (wedge_hom_ext_inl_inr (f := u) (g := 𝟙 _) h)).trans ((X.obj n).map_id _)
  refine step (p ⋙ U) q W (fun k hk => .inl (NatTrans.ext (funext fun n => id n (eL _ _) ⟨rfl, FinPt.hom_ext (hW k hk).elim⟩))) fun L => ?_
  refine step q ((Functor.const _).obj L) U
    (fun k hk => .inr (NatTrans.ext (funext fun n => id n (eR _ _) ⟨FinPt.hom_ext (hU k hk).elim, rfl⟩))) fun K j hj => ?_
  have e {n m} (θ : n ⟶ m) := (X.map θ).app _ ≫= id m (wedgeDesc (winl K L) (winr K L)) ⟨rfl, rfl⟩
  exact Kill.retract (F := SimplicialSetHomology R j) (a := (Functor.flip X).map (eL K L)) (b := (Functor.flip X).map (eR K L)) (h j hj K L)
    ⟨fun _ => 𝟙 _, fun _ _ θ => e θ⟩ ⟨fun _ => 𝟙 _, fun _ _ θ => (e θ).symm⟩ rfl rfl rfl

@[reducible] def SimplicialEndofunctor.fn (Φ : SimplicialEndofunctor) (K : FinPt) : SimplicialObject FinPt where
  obj n := Φ.obj n K
  map θ := Φ.map θ (𝟙 K)

abbrev SimplicialEndofunctor.fnMap (Φ : SimplicialEndofunctor) {K L : FinPt} (f : K ⟶ L) : Φ.fn K ⟶ Φ.fn L := ⟨fun n => Φ.map (𝟙 n) f, by simp⟩

lemma isEmpty_smash_boundary_of_lt {N k : ℕ} (h : k < N) (K) : IsEmpty ((sm (SSet.boundary N)).obj (op ⦋k⦌) K) :=
  ⟨fun x => x.1.2 fun hs => by have := Fintype.card_le_of_surjective _ hs; simp at this; omega⟩

theorem AddBelow.shift {c : ℕ} {X : GSp} (h : AddBelow R c X) (N : ℕ) : AddBelow R (c + N + N) ((sm (SSet.boundary N)).on X) := by
  intro j hj K L
  have := h.wedge ((sm (SSet.boundary N)).fn K) ((sm (SSet.boundary N)).fn L) (fun _ h => isEmpty_smash_boundary_of_lt h K) (fun _ h => isEmpty_smash_boundary_of_lt h L) j hj
  generalize SSet.boundary N = A at this ⊢
  refine Kill.retract (F := evalAt X ⋙ SimplicialSetHomology R j) (a := wedgeLeftProjector ((sm A).fn K) ((sm A).fn L)) (b := nR _ _) this
    (a' := (sm A).fnMap (eL K L)) (b' := (sm A).fnMap (eR K L))
    ⟨fun n => copowerDesc _ (fun t => wedgeDesc (cin _ _ t ≫ winl _ _) (cin _ _ t ≫ winr _ _)) fun t ht => wedge_hom_ext_inl_inr (by simp [copower_inclusion_eq_null_of_mem ht]),
      fun _ _ _ => cop_ext fun _ => wedge_hom_ext_inl_inr (by simp)⟩
    ⟨fun n => wedgeDesc ((sm A).map (𝟙 n) (winl K L)) ((sm A).map (𝟙 n) (winr K L)),
      fun _ _ _ => wedge_hom_ext_inl_inr ⟨cop_ext (by simp), cop_ext (by simp)⟩⟩ ?_ ?_ ?_
  all_goals exact NatTrans.ext (funext fun n => cop_ext fun t => wedge_hom_ext_inl_inr (by simp))

variable (R)

lemma addBelow_zero (X : GSp) : AddBelow R 0 X := fun _ h => absurd h (Nat.not_lt_zero _)

lemma addBelow_iteratedDeloop (X : GSp) (N : ℕ) : AddBelow R (2 * N) ((iteratedDeloop N).obj X) := by
  induction N with
  | zero => exact addBelow_zero R X
  | succ N ih => exact ih.shift 1

lemma addBelow_of_lin {X : GSp} (h : ∀ n, Lin (X.obj n)) (c : ℕ) : AddBelow R c X := fun j _ K L => by
  refine (kill_comp (Functor.flip X ⋙ each _ (ModuleCat.free R)) (SimplicialModuleHomology R j) _ _).2 ((congrArg _ ?_).trans ((SimplicialModuleHomology R j).map_zero _ _))
  refine NatTrans.ext (funext fun n => (?_ : Kill (ModuleCat.free R) ((X.obj n).map (eL K L)) ((X.obj n).map (eR K L))))
  refine ModuleCat.free_hom_ext fun x => ?_
  obtain ⟨u, y, rfl⟩ := h n _ x
  obtain ⟨v, rfl⟩ | ⟨v, rfl⟩ : (∃ v, u = v ≫ winl K L) ∨ ∃ v, u = v ≫ winr K L := by
    rcases e : u.fn () with _ | k | k
    exacts [.inl ⟨pnt none, FinPt.hom_ext fun _ => e⟩, .inl ⟨pnt k, FinPt.hom_ext fun _ => e⟩, .inr ⟨pnt k, FinPt.hom_ext fun _ => e⟩]
  all_goals gsimp [gammaSet_map_map]

end ArtinAllFields.GammaSpaceModel.StableRange
