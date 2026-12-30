import Gln.ArtinConjecture.AllFields.GammaSpaces.Delooping.SphereDefs
import Gln.ArtinConjecture.AllFields.GammaSpaces.GammaTor.CrossTerms
import Gln.ArtinConjecture.AllFields.GammaSpaces.StableHomology.Properties
open CategoryTheory Limits Simplicial Opposite AlgebraicTopology MonoidalCategory
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.StableRange

open scoped Classical
variable (R : Type) [CommRing R] {B : SSet.{0}} [B.Finite] (A : B.Subcomplex) {n : SimplexCategoryᵒᵖ} (G : GammaSet₂) (i : ℕ)

def DiscreteStableHomology : GammaSet₂ ⥤ ModuleCat.{0} R := disc ⋙ H R i

lemma Hd_map_eq_zero_of_null {X Y : GammaSet₂} (f : X ⟶ Y) (h : ∀ K, f.app K ≫ Y.map (FinPt.null K K) = f.app K) : (DiscreteStableHomology R i).map f = 0 :=
  Cross.H_null R i f fun K => ConcreteCategory.congr_hom (h K)

def inG (t : B.obj n) : G ⟶ (sm A).at n G := ⟨fun K => G.map (cin _ K t), by gsimp []⟩

def prG (t : B.obj n) : (sm A).at n G ⟶ G where
  app K := G.map (copowerDesc _ (fun s => if s = t ∧ s ∉ A.obj n then 𝟙 K else FinPt.null _ _) (by simp +contextual))
  naturality K L f := by gsimp []; exact congrArg _ (cop_ext fun s => by simp [comp_ite, ite_comp])

def smashFinsetRestriction (s : Finset (B.obj n)) : (sm A).at n G ⟶ (sm A).at n G where
  app K := G.map (copowerDesc _ (fun t => if t ∈ s then cin _ K t else FinPt.null _ _) (by simp +contextual [copower_inclusion_eq_null_of_mem]))
  naturality K L f := by gsimp []; exact congrArg _ (cop_ext fun s => by simp [comp_ite, ite_comp])

lemma sum_projection_comp_inclusion_eq_id [Fintype (B.obj n)] : ∑ t : B.obj n, (DiscreteStableHomology R i).map (prG A G t) ≫ (DiscreteStableHomology R i).map (inG A G t) = 𝟙 _ := by
  suffices h : ∀ s : Finset (B.obj n), (DiscreteStableHomology R i).map (smashFinsetRestriction A G s) = ∑ t ∈ s, (DiscreteStableHomology R i).map (prG A G t) ≫ (DiscreteStableHomology R i).map (inG A G t) by
    rw [← h, ← CategoryTheory.Functor.map_id]
    exact congrArg _ (NatTrans.ext (funext fun K => (congrArg G.map (cop_ext (by simp))).trans (G.map_id ((sm A).obj n K))))
  intro s
  induction s using Finset.induction with
  | empty => exact Hd_map_eq_zero_of_null R i _ (by gsimp [smashFinsetRestriction])
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ← ih, ← Functor.map_comp]
    let φ (K : FinPt) : (sm A).obj n K ⟶ (sm A).obj n (K.wedge K) :=
      copowerDesc _ (fun t => (if t = a then Cross.il K else if t ∈ s then Cross.ir K else FinPt.null _ _) ≫ cin _ _ t)
        (by simp +contextual [copower_inclusion_eq_null_of_mem])
    have e {K L} {f g : (sm A).obj n K ⟶ L} (x) (h : ∀ t ∉ A.obj n, cin _ _ t ≫ f = cin _ _ t ≫ g) : G.map f x = G.map g x :=
      congrArg (G.map · x) (cop_ext fun t => by by_cases ht : t ∈ A.obj n; exacts [by simp [copower_inclusion_eq_null_of_mem ht], h t ht])
    refine Cross.H_add R i (fun K x => G.map (φ K) x) (fun K L u x => ((gammaSet_map_map G _ _ x).trans (e x ?_)).trans (gammaSet_map_map G _ _ x).symm)
      (fun K x => (gammaSet_map_map G _ _ x).trans (e x ?_)) (fun K x => ((gammaSet_map_map G _ _ x).trans (e x ?_)).trans (gammaSet_map_map G _ (cin _ K a) x).symm)
      fun K x => (gammaSet_map_map G _ _ x).trans (e x ?_)
    all_goals
      intro t ht
      obtain rfl | h := eq_or_ne t a
      · simp [φ, ht, ha]
      · by_cases h' : t ∈ s <;> simp [φ, h, h']

variable {A G}

instance : PreservesColimitsOfSize.{0, 0} (Cross.freeM R) := ((ModuleCat.adj R).whiskerRight FinPt).leftAdjoint_preservesColimits

lemma Hd_eq_zero_of_pushout {X Y Z D : GammaSet₂} {f : X ⟶ Y} {g : X ⟶ Z} {u : Y ⟶ D} {v : Z ⟶ D} (s : IsPushout f g u v)
    (hf : IsSplitMono ((Cross.freeM R).map f)) {W} (φ : (DiscreteStableHomology R i).obj D ⟶ W) (hu : (DiscreteStableHomology R i).map u ≫ φ = 0)
    (hv : (DiscreteStableHomology R i).map v ≫ φ = 0) : φ = 0 := by
  have s := s.map (Cross.freeM R)
  obtain ⟨r, hr⟩ := hf
  obtain ⟨a, b, h⟩ : ∃ a b, a ≫ (Cross.freeM R).map u + b ≫ (Cross.freeM R).map v = 𝟙 _ :=
    ⟨s.desc (𝟙 _ - r ≫ (Cross.freeM R).map f) 0 (by simp [reassoc_of% hr]),
      s.desc (r ≫ (Cross.freeM R).map g) (𝟙 _) (by simp [reassoc_of% hr]), s.hom_ext (by simp [s.w]) (by simp)⟩
  have e : DiscreteStableHomology R i ≅ _ := Cross.torIso R i
  have k {Y} {u : Y ⟶ D} (h : (DiscreteStableHomology R i).map u ≫ φ = 0) : (Cross.T R i).map ((Cross.freeM R).map u) ≫ e.inv.app D ≫ φ = 0 :=
    (e.inv.naturality_assoc u φ).trans (by rw [h, comp_zero])
  simpa [k hu, k hv] using congrArg ((Cross.T R i).map · ≫ e.inv.app D ≫ φ) h.symm

lemma isEqv_of_copies {D : GammaSet₂} (m : D ⟶ (sm A).at n G) (j : B.obj n → (G ⟶ D)) (hj : ∀ t, j t ≫ m = inG A G t)
    (h0 : ∀ i, ∀ t ∈ A.obj n, (DiscreteStableHomology R i).map (j t) = 0)
    (ext : ∀ i W (φ : (DiscreteStableHomology R i).obj D ⟶ W), (∀ t, (DiscreteStableHomology R i).map (j t) ≫ φ = 0) → φ = 0) : IsEqv R (disc.map m) := by
  have := Fintype.ofFinite (B.obj n)
  refine Cross.isEqv_of_isIso R _ fun i => (?_ : IsIso ((DiscreteStableHomology R i).map m))
  refine ⟨∑ t, (DiscreteStableHomology R i).map (prG A G t) ≫ (DiscreteStableHomology R i).map (j t), sub_eq_zero.1 (ext _ _ _ fun t => ?_), ?_⟩
  · by_cases ht : t ∈ A.obj n
    · rw [h0 i t ht, zero_comp]
    rw [Preadditive.comp_sub, ← Functor.map_comp_assoc, hj, Preadditive.comp_sum, Fintype.sum_eq_single t, ← Functor.map_comp_assoc,
      show inG A G t ≫ prG A G t = 𝟙 _ from NatTrans.ext (funext fun K => by gsimp [inG, prG, ht])]
    · simp
    · intro s hs
      rw [← Functor.map_comp_assoc, Hd_map_eq_zero_of_null R i (_ ≫ _), zero_comp]
      gsimp [inG, prG, hs.symm]
  · simp [← sum_projection_comp_inclusion_eq_id R A G i, ← hj, Preadditive.sum_comp]

lemma Hd_map_eq_zero_of_map_null_eq_id {X Y : GammaSet₂} (f : X ⟶ Y) (h : ∀ K, X.map (FinPt.null K K) = 𝟙 _) : (DiscreteStableHomology R i).map f = 0 :=
  Hd_map_eq_zero_of_null R i f fun K => by rw [← f.naturality, h, Category.id_comp]

theorem isEquivalence_suspension_toCircleSmash (X : GSp) : IsEqv R (toT.app X) := by
  refine isEqv_of_terms R _ fun n => ?_
  have s : IsPushout (inG V (X.obj n) (vx 1 n)) _ _ _ := (sq X).app n
  have z (i) := Hd_map_eq_zero_of_map_null_eq_id R i ((sr.app X).app n) fun _ => rfl
  refine isEqv_of_copies R _ (fun t => inG V _ t ≫ (sl.app X).app n) (fun t => ?_) (fun i t ht => ?_) fun i W φ h => ?_
  · rw [Category.assoc, ← NatTrans.comp_app, suspension_inl_comp_toCircleSmash]
    exact NatTrans.ext (funext fun K => by gsimp [inG, coneToCircleMap])
  · obtain rfl | rfl := of_mem_bd ht
    · rw [Functor.map_comp, Hd_map_eq_zero_of_null R i (inG _ _ _), zero_comp]; gsimp [inG]
    · rw [s.w, Functor.map_comp, z, comp_zero]
  · have : IsSplitMono (inG V (X.obj n) (vx 1 n)) := .mk' ⟨prG V _ (vx 1 n),
      NatTrans.ext (funext fun K => by gsimp [inG, prG, show vx 1 n ∉ V.obj n from interval_vertex_zero_ne_one.symm])⟩
    refine Hd_eq_zero_of_pushout R i s inferInstance φ ?_ (by rw [z, zero_comp])
    have := Fintype.ofFinite ((Δ[1] : SSet.{0}).obj n)
    simp only [Functor.map_comp, Category.assoc] at h
    simpa only [Preadditive.sum_comp, Category.assoc, h, comp_zero, Finset.sum_const_zero, Category.id_comp] using
      (sum_projection_comp_inclusion_eq_id R V (n := n) (X.obj n) i).symm =≫ ((DiscreteStableHomology R i).map ((sl.app X).app n) ≫ φ)

def inC {J : Type} (G : GammaSet₂) (t : J) : G ⟶ (Functor.const _).obj J ⊗ G := ⟨fun _ => ↾fun x => (t, x), fun _ _ _ => rfl⟩

def coproductCofanIsColimit₂ (J : Type) (G : GammaSet₂) : IsColimit (Cofan.mk _ (inC (J := J) G)) :=
  mkCofanColimit _ (fun s => ⟨fun K => ↾fun x => (s.inj x.1).app K x.2, fun _ _ u => ConcreteCategory.hom_ext _ _ fun x =>
    NatTrans.naturality_apply (s.inj x.1) u x.2⟩) (fun _ _ => rfl)
    fun _ _ h => GammaSet₂.hom_ext fun K x => ConcreteCategory.congr_hom (congr_app (h x.1) K) x.2

theorem isEquivalence_of_smashAssembly {X D : GSp} {u : cst.obj B ⊗ X ⟶ D} {v} (s : IsPushout (cst.map A.ι ▷ X) (CartesianMonoidalCategory.toUnit _) u v)
    (m : D ⟶ (sm A).on X) (hm : u ≫ m = smashAssembly A X) : IsEqv R m := by
  refine isEqv_of_terms R _ fun n => ?_
  have z (i) := Hd_map_eq_zero_of_map_null_eq_id R i (v.app n) fun _ => rfl
  let u' : (Functor.const _).obj (B.obj n) ⊗ X.obj n ⟶ D.obj n := u.app n
  refine isEqv_of_copies R _ (fun t => inC _ t ≫ u') (fun t => inC _ t ≫= congr_app hm n) (fun i t ht => ?_) fun i W φ h => ?_
  · rw [show inC _ t ≫ u' = CategoryStruct.comp (Y := (𝟙_ GSp).obj n) (CartesianMonoidalCategory.toUnit _) (v.app n) from
      inC (J := A.obj n) _ ⟨t, ht⟩ ≫= (s.app n).w, Functor.map_comp, z, comp_zero]
  refine Hd_eq_zero_of_pushout R i (u := u') (s.app n) ?_ φ ?_ (by rw [z, zero_comp])
  · let c (J) := isColimitCofanMkObjOfIsColimit (Cross.freeM R) _ _ (coproductCofanIsColimit₂ J (X.obj n))
    let r (t : B.obj n) := if h : t ∈ A.obj n then (Cross.freeM R).map (inC (J := A.obj n) (X.obj n) ⟨t, h⟩) else 0
    refine .mk' ⟨Cofan.IsColimit.desc (c _) r, Cofan.IsColimit.hom_ext (c (A.obj n)) _ _ fun t => ?_⟩
    exact ((Cross.freeM R).map_comp_assoc _ _ _).symm.trans ((Cofan.IsColimit.fac (c _) r t.1).trans (dif_pos t.2))
  · have : PreservesColimitsOfShape (Discrete (B.obj n)) (DiscreteStableHomology R i) := by unfold DiscreteStableHomology; infer_instance
    refine Cofan.IsColimit.hom_ext (isColimitCofanMkObjOfIsColimit (DiscreteStableHomology R i) _ _ (coproductCofanIsColimit₂ (B.obj n) (X.obj n))) _ _ fun t => ?_
    exact (((DiscreteStableHomology R i).map_comp_assoc _ _ _).symm.trans (h t)).trans comp_zero.symm

end ArtinAllFields.GammaSpaceModel.StableRange
