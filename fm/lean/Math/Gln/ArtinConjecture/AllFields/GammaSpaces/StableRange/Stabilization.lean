import Gln.ArtinConjecture.AllFields.GammaSpaces.Delooping.SphereDefs
import Gln.ArtinConjecture.AllFields.GammaSpaces.StableRange.SequentialColimits
import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.HomologyTheories.ModPIsomorphisms
open CategoryTheory Limits Simplicial Opposite AlgebraicTopology MonoidalCategory
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.StableRange

variable {R : Type} [CommRing R]

def retractionToEmptyLevel (X : GSp) : X ⟶ X := ε.app X ≫ β X

lemma nul_naturality {X Y : GSp} (f : X ⟶ Y) : f ≫ retractionToEmptyLevel Y = retractionToEmptyLevel X ≫ f := by
  rw [retractionToEmptyLevel, retractionToEmptyLevel, Category.assoc, β_nat]; exact ε.naturality_assoc f _

structure Suspension (F' F : GSp ⥤ ModuleCat.{0} R) where
  s (X) : F'.obj X ⟶ F.obj (T.obj X)
  nat {X Y} (f : X ⟶ Y) (x) : s Y (F'.map f x) = F.map (T.map f) (s X x)
  null (X x) : s X (F'.map (retractionToEmptyLevel X) x) = 0
  inj {X} : IsIso (toT.app X) → ∀ x, s X x = 0 → x = F'.map (retractionToEmptyLevel X) x
  surj {X} : IsIso (toT.app X) → ∀ z, ∃ x, s X x = z - F.map (retractionToEmptyLevel _) z

lemma Homol.suspension {F : GSp ⥤ ModuleCat.{0} R} (M : Homol F) (h : ∀ X, F.map (IntervalEndofunctor.π.app X ≫ β X ≫ ιP.app X) = 𝟙 _)
    (h' : ∀ X, M.F'.map (IntervalEndofunctor.π.app X ≫ β X ≫ ιP.app X) = 𝟙 _) : Nonempty (Suspension M.F' F) := by
  let r := toT ≫ S1.π
  have k (X y) : F.map (sl.app X) y = F.map (sr.app X) (F.map (IntervalEndofunctor.π.app X) y) := by
    rw [← Category.id_comp (F.map (sl.app X)), ← h, ← F.map_comp, mm]
    simp only [Category.assoc, (sq X).w, β_ε_assoc]
  have rs (X y) : F.map (r.app X) (F.map (sr.app X) y) = y := by rw [mm, show sr.app X ≫ r.app X = 𝟙 _ by simp [r], mid]
  have ds (X y) : M.δ (sq X) (F.map (sr.app X) y) = 0 := (M.exact₃ _ _).2 ⟨0, y, by simp⟩
  have ext {X y y'} (a : M.δ (sq X) y = M.δ (sq X) y') (b : F.map (r.app X) y = F.map (r.app X) y') : y = y' := by
    rw [← sub_eq_zero, ← map_sub] at a b
    obtain ⟨u, v, e⟩ := (M.exact₃ _ _).1 a
    rw [k, ← map_add] at e
    rw [← e, rs] at b
    rw [← sub_eq_zero, ← e, b, map_zero]
  have ex (X) (x : M.F'.obj X) : ∃ y, M.δ (sq X) y = x - M.F'.map (retractionToEmptyLevel X) x ∧ F.map (r.app X) y = 0 := by
    have e : M.F'.map (ε.app X) (x - M.F'.map (retractionToEmptyLevel X) x) = 0 := by
      rw [map_sub, mm, sub_eq_zero]; exact congrArg (M.F'.map · x) (ε.app X ≫= β_ε X).symm
    obtain ⟨y, hy⟩ := (M.exact₁ (sq X) _).1 ⟨by
      rw [← Category.comp_id (M.F'.map (ιP.app X)), ← h', ← Functor.map_comp]; erw [ιP_π_assoc X, ← mm M.F' (ε.app X), e]; exact map_zero _, e⟩
    exact ⟨y - F.map (sr.app X) (F.map (r.app X) y), by rw [map_sub, ds, hy, sub_zero], by rw [map_sub, rs, sub_self]⟩
  choose s s₁ s₂ using ex
  let l (X) : M.F'.obj X →ₗ[R] F.obj (RelativeSuspension.obj X) :=
    { toFun := s X
      map_add' x y := ext (by simp only [map_add, s₁]; abel) (by simp only [map_add, s₂, add_zero])
      map_smul' c x := ext (by simp only [map_smul, s₁, smul_sub, RingHom.id_apply]) (by simp only [map_smul, s₂, smul_zero]) }
  obtain ⟨t, ht⟩ : ∃ t : ∀ X, M.F'.obj X ⟶ F.obj (T.obj X), ∀ X x, t X x = F.map (toT.app X) (s X x) :=
    ⟨fun X => ModuleCat.ofHom (l X) ≫ F.map (toT.app X), fun _ _ => rfl⟩
  refine ⟨t, fun {X Y} f x => ?_, fun X x => ?_, fun {X} _ x hx => ?_, fun {X} _ z => ?_⟩
  · rw [ht, ht, mm, ← toT.naturality, ← mm]
    refine congrArg _ (ext ?_ (by rw [s₂, mm, r.naturality, ← mm, s₂, map_zero]))
    rw [← M.nat (sq X) (sq Y) (ιP.naturality f).symm (ε.naturality f).symm (sl.naturality f).symm (sr.naturality f).symm, s₁, s₁,
      map_sub, mm, mm, nul_naturality]; rfl
  · rw [ht, ext (y := s X _) (y' := 0) ?_ (by rw [s₂, map_zero]), map_zero]
    rw [s₁, mm, retractionToEmptyLevel, Category.assoc, β_ε_assoc, sub_self, map_zero]
  · rw [ht, map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso (F.map (toT.app X))).1] at hx
    rw [← sub_eq_zero, ← s₁, hx, map_zero]
  · obtain ⟨y, rfl⟩ := (ConcreteCategory.bijective_of_isIso (F.map (toT.app X))).2 z
    refine ⟨M.δ (sq X) y, ?_⟩
    rw [ht, ext (y := s X _) (y' := y - F.map (sr.app X) (F.map (r.app X) y)) ?_ (by rw [s₂, map_sub, rs, sub_self])]
    · simp only [map_sub, mm, show retractionToEmptyLevel (T.obj X) = S1.π.app X ≫ S1.b.app X from ε_β_T X, r, NatTrans.comp_app, Category.assoc, suspension_inr_comp_toCircleSmash]
    · rw [s₁, map_sub, ds, retractionToEmptyLevel, ← mm, ((M.exact₁ (sq X) _).2 ⟨y, rfl⟩).2, map_zero]

variable {p : ℕ} [Fact p.Prime] (h : Tr.HomologyTheory p)

def lev (i : ℤ) : GSp ⥤ ModuleCat.{0} ℤ_[p] := level .one ⋙ h.H i

def homolLev (i : ℤ) : Homol (lev h (i + 1)) :=
  Homol.comap (F := h.H (i + 1))
    { F' := h.H i
      finitary := h.finitary _
      δ s := h.δ s i
      nat s s' _ _ _ _ a b c d := ConcreteCategory.congr_hom (h.δ_natural s s' _ _ _ _ a b c d i)
      exact₁ s := h.exact₁ s i
      exact₂ s := h.exact₂ s _
      exact₃ s := h.exact₃ s i } (level .one)

lemma lev_contr (i : ℤ) (X : GSp) : (lev h i).map (IntervalEndofunctor.π.app X ≫ β X ≫ ιP.app X) = 𝟙 _ :=
  (h.map_homotopy (f := (level .one).map (IntervalEndofunctor.π.app X ≫ β X ≫ ιP.app X)) (g := 𝟙 _)
    { h := (β_ _ _).hom ≫ (level .one).map (contr X)
      h₀ := NatTrans.ext (funext fun n => congr_app (contrAt_zero (n := n) X) .one)
      h₁ := NatTrans.ext (funext fun n => congr_app (contrAt_one (n := n) X) .one)
      rel := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun x => x.1.2.elim) } i).trans ((h.H i).map_id _)

@[irreducible] def levelSuspension (i : ℤ) : Suspension (lev h i) (lev h (i + 1)) := ((homolLev h i).suspension (lev_contr h _) (lev_contr h i)).some

abbrev StabilizedHomology := SequentialStabilization (T := T) (g := lev h) fun i => (levelSuspension h i).s

lemma nonempty_extension₂ : Nonempty (StabilizedHomology h) :=
  exists_sequentialStabilization _ (fun i => sub_add_cancel i 1 ▸ homolLev h (i - 1)) fun i _ _ f => ConcreteCategory.hom_ext _ _ ((levelSuspension h i).nat f)

lemma lin_free (B : SSet.{0}) (n) : Lin ((free.obj B).obj n) := fun _ x => ⟨pnt x.2, (x.1, some ()), rfl⟩

lemma copy_pushout (B : SSet.{0}) : IsPushout (initial.to B) (initial.to B) (copy (some ()) B) (copy none B) := by
  refine IsPushout.of_is_coproduct' (BinaryCofan.isColimitMk (inl := copy (some ()) B) (inr := copy none B) (fun s => ⟨fun n => ↾fun x =>
    Option.casesOn x.2 (s.inr.app n x.1) fun _ => s.inl.app n x.1, fun n m θ => ConcreteCategory.hom_ext _ _ ?_⟩) (fun _ => rfl) (fun _ => rfl)
    fun s m a b => NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ ?_)) initialIsInitial <;> rintro ⟨x, _ | _⟩
  exacts [NatTrans.naturality_apply s.inr θ x, NatTrans.naturality_apply s.inl θ x, ConcreteCategory.congr_hom (congr_app b n) x,
    ConcreteCategory.congr_hom (congr_app a n) x]

def homologyFreeUnit (i) (B : SSet.{0}) : (h.H i).obj B ⟶ (lev h i).obj (free.obj B) := (h.H i).map (copy (some ()) B)

lemma homologyFreeUnit_naturality (i) {A B : SSet.{0}} (f : A ⟶ B) (x) : (lev h i).map (free.map f) (homologyFreeUnit h i A x) = homologyFreeUnit h i B ((h.H i).map f x) :=
  (mm (h.H i) _ _ x).trans (mm (h.H i) f (copy (some ()) B) x).symm

def freeAdjunct {B : SSet.{0}} {X : GSp} (f : B ⟶ (level .one).obj X) : free.obj B ⟶ X := free.map f ≫ assembly.app X

lemma freeAdjunct_comp {B : SSet.{0}} {X Y : GSp} (f : B ⟶ (level .one).obj X) (g : X ⟶ Y) : freeAdjunct f ≫ g = freeAdjunct (f ≫ (level .one).map g) :=
  GSp.hom_ext fun n K x => NatTrans.naturality_apply (g.app n) (pnt (K := K) x.2) (f.app n x.1)

lemma homologyFreeUnit_freeAdjunct (i) {B : SSet.{0}} {X : GSp} (f : B ⟶ (level .one).obj X) (x) : (lev h i).map (freeAdjunct f) (homologyFreeUnit h i B x) = (h.H i).map f x :=
  (mm (h.H i) _ _ x).trans (congrArg ((h.H i).map · x) (f ≫= copy_comp_level_map_assembly X))

def Dim (d : ℕ) (Z : GSp) : Prop := (∀ n, Lin (Z.obj n)) ∧ SSet.HasDimensionLT ((level .one).obj Z) d

lemma Dim.succ {d : ℕ} {Z : GSp} (h : Dim d Z) : Dim (d + 1) (T.obj Z) := by
  refine ⟨fun n => (h.1 n).at n, ?_⟩
  have := h.2
  have := SSet.hasDimensionLT_prod Δ[1] ((level .one).obj Z) (1 + 1) d (d + 1)
  let f : Δ[1] ⊗ (level .one).obj Z ⟶ (level .one).obj (T.obj Z) := (level .one).map (smashAssembly (SSet.boundary 1) Z)
  have : Epi f := (NatTrans.epi_iff_epi_app _).2 fun n => (epi_iff_surjective _).2 fun x => by
    obtain ⟨u, y, rfl⟩ := h.1 n _ x
    obtain ⟨v, t, rfl⟩ := one_cop (vx 0 n) u
    exact ⟨(t, (Z.obj n).map v y), gammaSet_map_map _ _ _ y⟩
  exact SSet.hasDimensionLT_of_epi f _

lemma dim_free (B : SSet.{0}) [B.Finite] : ∀ᶠ d in Filter.atTop, Dim d (free.obj B) := by
  have : Epi (coprod.desc (copy (some ()) B) (copy none B)) :=
    ⟨fun _ _ e => (copy_pushout B).hom_ext (by simpa only [coprod.inl_desc_assoc] using coprod.inl ≫= e)
      (by simpa only [coprod.inr_desc_assoc] using coprod.inr ≫= e)⟩
  have := SSet.finite_of_epi (coprod.desc (copy (some ()) B) (copy none B))
  obtain ⟨d, hd⟩ := SSet.hasDimensionLT_of_finite ((level .one).obj (free.obj B))
  exact (Filter.eventually_ge_atTop d).mono fun e he => ⟨lin_free B, SSet.hasDimensionLT_of_le _ d e he⟩

namespace StabilizedHomology
variable {h} (E : StabilizedHomology h)

lemma iota_map_nul_eq_zero (i X x) : (E.ι i).app X ((lev h i).map (retractionToEmptyLevel X) x) = 0 :=
  (E.θ_bij i X).1 (by rw [E.θ_ι, (levelSuspension h i).null, map_zero, map_zero])

lemma map_nul_eq_zero : ∀ i X x, (E.H i).map (retractionToEmptyLevel X) x = 0 :=
  E.ind _ (fun i X x => by rw [← NatTrans.naturality_apply, E.iota_map_nul_eq_zero]) fun i X x e => (E.θ_bij i X).1 (by rwa [E.θ_nat, retractionToEmptyLevel, T_ε_β, map_zero])

lemma torsion : ∀ i X (x : (E.H i).obj X), ∃ a : ℕ, p ^ a • x = 0 :=
  E.ind _ (fun i X x => (h.torsion i _ x).imp fun a (e : p ^ a • x = 0) => by rw [← map_nsmul, e, map_zero])
    fun i X x => .imp fun a e => (E.θ_bij i X).1 (by rw [map_nsmul, e, map_zero])

lemma lin_surj : ∀ i (X : GSp) x, (∀ n, Lin (X.obj n)) → ∃ y, (E.ι i).app X y = x :=
  E.ind _ (fun _ _ x _ => ⟨x, rfl⟩) fun i X x ih hX => by
    obtain ⟨z, hz⟩ := ih fun n => (hX n).at n
    obtain ⟨y, hy⟩ := (levelSuspension h i).surj (isIso_suspension_toCircleSmash_of_linear hX) z
    exact ⟨y, (E.θ_bij i X).1 (by rw [E.θ_ι, hy, map_sub, E.iota_map_nul_eq_zero, hz, sub_zero])⟩

lemma lin_ker : ∀ i (X : GSp) x, (E.ι i).app X x = 0 → (∀ n, Lin (X.obj n)) → x = (lev h i).map (retractionToEmptyLevel X) x :=
  E.ker _ (fun _ _ _ => (map_zero _).symm) fun i X x ih hX => (levelSuspension h i).inj (isIso_suspension_toCircleSmash_of_linear hX) x <| by
    rw [ih fun n => (hX n).at n, ← show T.map (retractionToEmptyLevel X) = retractionToEmptyLevel _ from T_ε_β X, ← (levelSuspension h i).nat]
    exact (levelSuspension h i).null X x

lemma free_iso (i) : Nonempty (h.H i ≅ free ⋙ E.H i) := by
  have (B : SSet.{0}) : IsIso (homologyFreeUnit h i B ≫ (E.ι i).app (free.obj B)) := by
    have k (x) : (lev h i).map (retractionToEmptyLevel _) (homologyFreeUnit h i B x) = (h.H i).map (copy none B) x := mm (h.H i) _ _ x
    refine (ConcreteCategory.isIso_iff_bijective _).2 ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun x => ?_⟩
    · obtain ⟨y, rfl, -⟩ := h.exact₂ (copy_pushout B) i x x ((E.lin_ker i _ (homologyFreeUnit h i B x) hx (lin_free B)).trans (k x))
      rw [(h.empty i).elim y 0, map_zero]
    · obtain ⟨w, rfl⟩ := E.lin_surj i _ x (lin_free B)
      obtain ⟨i, rfl⟩ : ∃ j, j + 1 = i := ⟨i - 1, by omega⟩
      obtain ⟨y, z, e⟩ := (h.exact₃ (copy_pushout B) i w).1 ((h.empty i).elim _ _)
      obtain rfl : homologyFreeUnit h _ B y + (lev h _).map (retractionToEmptyLevel _) (homologyFreeUnit h _ B z) = w := by rw [k]; exact e
      exact ⟨y, by rw [map_add, E.iota_map_nul_eq_zero, add_zero]; rfl⟩
  exact ⟨NatIso.ofComponents (fun B => asIso (homologyFreeUnit h i B ≫ (E.ι i).app (free.obj B))) fun {A B} f => ConcreteCategory.hom_ext _ _ fun x =>
    (congrArg ((E.ι i).app _) (homologyFreeUnit_naturality h i f x).symm).trans (NatTrans.naturality_apply (E.ι i) _ _)⟩

variable (Q : ℕ → MorphismProperty GSp) (hT : ∀ {c X Y} {f : X ⟶ Y}, Q c f → Q (c + 2) (T.map f))
  (hQ : ∀ {c X Y} {f : X ⟶ Y}, Q c f → ∀ j, j + 1 < c → IsIso (SSet.homologyMap ((level .one).map f) (ModuleCat.of (ZMod p) (ZMod p)) j))
  {X Y Z Z' : GSp} {f : X ⟶ Y} {c d : ℕ}
include hT hQ

lemma surj_aux (k : ℕ) (hf : Q c f) (hZ : Dim d Z) (hk : d + 4 ≤ c + k) (v : Z ⟶ Y) (i z) :
    ∃ x, (E.H i).map f x = (E.ι i).app Y ((lev h i).map v z) := by
  induction k generalizing X Y Z c d i with
  | zero =>
    have := hZ.2
    obtain ⟨x, hx⟩ : ∃ x, (lev h i).map f x = (lev h i).map v z :=
      h.surj_range _ d (fun j hj => hQ hf j (by omega)) ((level .one).map v) i z
    exact ⟨(E.ι i).app X x, by rw [← hx, NatTrans.naturality_apply]⟩
  | succ k ih =>
    obtain ⟨x, hx⟩ := ih (hT hf) hZ.succ (by omega) (T.map v) (i + 1) ((levelSuspension h i).s Z z)
    obtain ⟨x, rfl⟩ := (E.θ_bij i X).2 x
    exact ⟨x, (E.θ_bij i Y).1 (by rw [E.θ_nat, hx, E.θ_ι, (levelSuspension h i).nat])⟩

lemma inj_aux (k : ℕ) (hf : Q c f) (hZ : Dim d Z) (hZ' : Dim d Z') (hk : d + 4 ≤ c + k) (u : Z ⟶ X) (v : Z' ⟶ Y) (g) (w : u ≫ f = g ≫ v)
    (i z) (hz : (lev h i).map g z = 0) : (E.ι i).app X ((lev h i).map u z) = 0 := by
  induction k generalizing X Y Z Z' c d i with
  | zero =>
    have := hZ.2
    have := hZ'.2
    rw [show (lev h i).map u z = 0 from h.inj_range _ d (fun j hj => hQ hf j (by omega)) _ _ _ (map_sq (level .one) w) i z hz, map_zero]
  | succ k ih =>
    refine (E.θ_bij i X).1 ?_
    rw [E.θ_ι, (levelSuspension h i).nat, map_zero]
    exact ih (hT hf) hZ.succ hZ'.succ (by omega) _ _ _ (map_sq T w) _ _ (by rw [← (levelSuspension h i).nat, hz, map_zero])

theorem isIso_of_range (hf : Q c f) (i) : IsIso ((E.H i).map f) := by
  refine (ConcreteCategory.isIso_iff_bijective _).2 ⟨(injective_iff_map_eq_zero _).2 fun x => ?_, fun y => ?_⟩
  · refine E.ind (fun i X x => ∀ {c Y} {f : X ⟶ Y}, Q c f → (E.H i).map f x = 0 → x = 0) (fun i X x c Y f hf e => ?_)
      (fun i X x ih c Y f hf e => (E.θ_bij i X).1 (by rw [ih (hT hf) (by rw [← E.θ_nat, e, map_zero]), map_zero])) i X x hf
    rw [← NatTrans.naturality_apply] at e
    refine E.ker (fun i Y y => ∀ {c X} {f : X ⟶ Y}, Q c f → ∀ x, (lev h i).map f x = y → (E.ι i).app X x = 0) ?_
      (fun i Y y ih c X f hf x e => (E.θ_bij i X).1 (by rw [E.θ_ι, ih (hT hf) _ (e ▸ ((levelSuspension h i).nat f x).symm), map_zero])) i Y _ e hf x rfl
    intro i Y c X f hf x e
    obtain ⟨A, _, z, rfl⟩ := h.exists_finite i x
    obtain ⟨A', g, _, w, hz⟩ := h.exists_finite_zero (A.ι ≫ (level .one).map f) i z ((mm _ _ _ z).symm.trans e)
    obtain ⟨d, hA, hA'⟩ := ((dim_free A).and (dim_free A')).exists
    refine (congrArg _ (homologyFreeUnit_freeAdjunct h i A.ι z).symm).trans
      (E.inj_aux Q hT hQ (d + 4) hf hA hA' (by omega) (freeAdjunct A.ι) (freeAdjunct A'.ι) (free.map g) ?_ i _ (by rw [homologyFreeUnit_naturality, hz, map_zero]))
    rw [freeAdjunct_comp, ← w, freeAdjunct, freeAdjunct, Functor.map_comp, Category.assoc]
  · refine E.ind (fun i Y y => ∀ {c X} {f : X ⟶ Y}, Q c f → ∃ x, (E.H i).map f x = y) (fun i Y y c X f hf => ?_)
      (fun i Y y ih c X f hf => ?_) i Y y hf
    · obtain ⟨A, _, z, rfl⟩ := h.exists_finite i y
      obtain ⟨d, hA⟩ := (dim_free A).exists
      exact homologyFreeUnit_freeAdjunct h i A.ι z ▸ E.surj_aux Q hT hQ (d + 4) hf hA (by omega) (freeAdjunct A.ι) i (homologyFreeUnit h i _ z)
    · obtain ⟨x, hx⟩ := ih (hT hf)
      obtain ⟨x, rfl⟩ := (E.θ_bij i X).2 x
      exact ⟨x, (E.θ_bij i Y).1 (by rw [E.θ_nat, hx])⟩

end StabilizedHomology
end ArtinAllFields.GammaSpaceModel.StableRange
