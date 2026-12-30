import Gln.ArtinConjecture.SolubleLayers.Algebra.Cech.HomotopyPullback
noncomputable section
namespace ArtinSoluble.Cech
open Function Cx

structure Cube (R : Type) [CommRing R] (α : Type) [Preorder α] where
  obj : α → Cx R
  res : ∀ {a b}, a ≤ b → Hom (obj a) (obj b)
  res_res : ∀ {a b c} (h : a ≤ b) (h' : b ≤ c) n x, (res h').f n ((res h).f n x) = (res (h.trans h')).f n x

variable {R α : Type} [CommRing R] [SemilatticeSup α]

structure Map (X Y : Cube R α) where
  app : ∀ a, Hom (X.obj a) (Y.obj a)
  nat : ∀ {a b} (h : a ≤ b) n x, (Y.res h).f n ((app a).f n x) = (app b).f n ((X.res h).f n x)

abbrev const (K : Cx R) : Cube R α := ⟨fun _ => K, fun _ => .id K, fun _ _ _ _ => rfl⟩

section General
variable {X Y Z : Cube R α} {K K' : Cx R} {T : Submonoid R}

def Map.id (X : Cube R α) : Map X X := ⟨fun _ => .id _, fun _ _ _ => rfl⟩
def Map.comp (ψ : Map Y Z) (φ : Map X Y) : Map X Z :=
  ⟨fun a => (ψ.app a).comp (φ.app a), fun h n x => by simp [Map.nat]⟩
def Map.const (φ : Hom K K') : Map (const K : Cube R α) (const K') := ⟨fun _ => φ, fun _ _ _ => rfl⟩
@[simp] theorem Map.comp_app (ψ : Map Y Z) (φ : Map X Y) (a) : (ψ.comp φ).app a = (ψ.app a).comp (φ.app a) := rfl
@[ext] theorem Map.ext {φ ψ : Map X Y} (h : ∀ a n x, (φ.app a).f n x = (ψ.app a).f n x) : φ = ψ := by
  cases φ; cases ψ; congr; funext a; exact Hom.ext (h a)

namespace MayerVietoris₃

def step (X : Cube R α) (t : α →o α) : Cube R α where
  obj a := pull (X.res (le_sup_left : a ≤ a ⊔ t a)) (X.res le_sup_right)
  res h := pullMap (X.res h) (X.res (t.mono h)) (X.res (sup_le_sup h (t.mono h)))
    (by simp [X.res_res]) (by simp [X.res_res])
  res_res _ _ _ _ := Prod.ext (X.res_res ..) (Prod.ext (X.res_res ..) (funext fun _ => X.res_res ..))

def stepMap (φ : Map X Y) (t : α →o α) : Map (step X t) (step Y t) where
  app _ := pullMap (φ.app _) (φ.app _) (φ.app _) (φ.nat _) (φ.nat _)
  nat _ _ _ := Prod.ext (φ.nat ..) (Prod.ext (φ.nat ..) (funext fun _ => φ.nat ..))

def stepLift (φ : Map (const K) X) (t : α →o α) : Map (const K) (step X t) where
  app a := pullLift (φ.app a) (φ.app (t a)) fun _ _ => (φ.nat ..).trans (φ.nat le_sup_right ..).symm
  nat _ _ _ := Prod.ext (φ.nat ..) (Prod.ext (φ.nat ..) (map_zero (prevMap _ _)))

def only (r : ℕ) : (ℕ → α) →o (ℕ → α) := ⟨fun a _ => a r, fun _ _ h _ => h r⟩

def iter (X : Cube R α) : ℕ → Cube R (ℕ → α)
  | 0 => ⟨fun a => X.obj (a 0), fun h => X.res (h 0), fun _ _ => X.res_res _ _⟩
  | r + 1 => step (iter X r) (only (r + 1))

def map (φ : Map X Y) : ∀ r, Map (iter X r) (iter Y r)
  | 0 => ⟨fun a => φ.app (a 0), fun _ => φ.nat _⟩
  | r + 1 => stepMap (map φ r) _

def lift (φ : Map (const K) X) : ∀ r, Map (const K) (iter X r)
  | 0 => ⟨fun a => φ.app (a 0), fun _ => φ.nat _⟩
  | r + 1 => stepLift (lift φ r) _

theorem map_lift (φ : Map X Y) (κ : Map (const K) X) (κ' : Map (const K') Y) {n} (x : K.X n) (x' : K'.X n)
    (h : ∀ a, (φ.app a).f n ((κ.app a).f n x) = (κ'.app a).f n x') (r a) :
    ((map φ r).app a).f n (((lift κ r).app a).f n x) = ((lift κ' r).app a).f n x' := by
  induction r generalizing a with
  | zero => exact h _
  | succ r ih => exact Prod.ext (ih _) (Prod.ext (ih _) (map_zero (prevMap _ _)))

def proj (X : Cube R α) (b : α) : ∀ (r : ℕ) (a : ℕ → α) (i : ℕ), i ≤ r → a i ≤ b → Hom ((iter X r).obj a) (X.obj b)
  | 0, a, i, hi, h => X.res (a := a 0) (by obtain rfl := Nat.le_zero.1 hi; exact h)
  | r + 1, a, i, hi, h => if hr : i ≤ r then (proj X b r a i hr h).comp (fst _ _) else
      (proj X b r (only (r + 1) a) 0 r.zero_le (by obtain rfl : i = r + 1 := (by omega); exact h)).comp (snd _ _)

theorem proj_map (φ : Map X Y) (b r a i hi h n x) :
    (proj Y b r a i hi h).f n (((map φ r).app a).f n x) = (φ.app b).f n ((proj X b r a i hi h).f n x) := by
  induction r generalizing a i with
  | zero => exact φ.nat ..
  | succ r ih => unfold proj; split <;> exact ih ..

theorem proj_lift (κ : Map (const K) X) (b r a i hi h n) (x : K.X n) :
    (proj X b r a i hi h).f n (((lift κ r).app a).f n x) = (κ.app b).f n x := by
  induction r generalizing a i with
  | zero => exact κ.nat ..
  | succ r ih => unfold proj; split <;> exact ih ..

theorem proj_res (b r) {a a' : ℕ → α} (ha : a ≤ a') (i hi h n x) :
    (proj X b r a' i hi h).f n (((iter X r).res ha).f n x) = (proj X b r a i hi ((ha i).trans h)).f n x := by
  induction r generalizing a a' i with
  | zero => exact X.res_res ..
  | succ r ih => unfold proj; split <;> exact ih ..

theorem isQuasiIsoAfterInverting_map {φ : Map X Y} (h : ∀ a, IsQuasiIsoAfterInverting T (φ.app a)) (r a) : IsQuasiIsoAfterInverting T ((map φ r).app a) := by
  induction r generalizing a with
  | zero => exact h _
  | succ r ih => exact IsQuasiIsoAfterInverting.pullMap ((map φ r).nat _) ((map φ r).nat _) (ih _) (ih _) (ih _)

variable {e : α} (H : ∀ b c (h : b ≤ c), c ≤ b ⊔ e → IsQuasiIsoAfterInverting T (X.res h))

include H in
theorem isQuasiIsoAfterInverting_res (r) {a a' : ℕ → α} (h : a ≤ a') (h' : ∀ j, a' j ≤ a j ⊔ e) : IsQuasiIsoAfterInverting T ((iter X r).res h) := by
  induction r generalizing a a' with
  | zero => exact H _ _ _ (h' 0)
  | succ r ih =>
    exact IsQuasiIsoAfterInverting.pullMap (by simp [Cube.res_res]) (by simp [Cube.res_res]) (ih _ h') (ih _ fun _ => h' _)
      (ih _ fun j => (sup_le_sup (h' j) (h' (r + 1))).trans (sup_sup_distrib_right _ _ _).ge)

include H in
theorem isQuasiIsoAfterInverting_proj (b r a i hi h) (hb : ∀ j, b ≤ a j ⊔ e) : IsQuasiIsoAfterInverting T (proj X b r a i hi h) := by
  induction r generalizing a i b with
  | zero => exact H _ _ _ (hb 0)
  | succ r ih =>
    unfold proj; split
    · next hr =>
      refine (ih _ _ _ _ _ hb).comp (IsQuasiIsoAfterInverting.fst ?_)
      have k : a i ⊔ a (r + 1) ≤ a (r + 1) ⊔ e := sup_le (h.trans (hb _)) le_sup_left
      refine (ih (a i ⊔ a (r + 1)) (a ⊔ only (r + 1) a) i hr le_rfl
        fun j => k.trans (sup_le_sup_right le_sup_right _)).comp_iff_left.1 ?_
      exact (ih (a i ⊔ a (r + 1)) (only (r + 1) a) i hr le_sup_right fun _ => k).congr fun _ _ => (proj_res ..).symm
    · obtain rfl : i = r + 1 := by omega
      exact (ih _ _ _ _ _ fun _ => hb _).comp
        (IsQuasiIsoAfterInverting.snd (isQuasiIsoAfterInverting_res H _ _ fun j => sup_le le_sup_left (h.trans (hb j))))

def Idx : ℕ → ℕ → Type
  | 0, _ => Unit
  | r + 1, n => Idx r n ⊕ Idx r n ⊕ Σ k : {k // k + 1 = n}, Idx r k

instance (r n) : Finite (Idx r n) := by
  induction r generalizing n with
  | zero => exact inferInstanceAs (Finite Unit)
  | succ r ih =>
    have : Subsingleton {k // k + 1 = n} := ⟨fun a b => Subtype.ext (by have := a.2; have := b.2; omega)⟩
    unfold Idx; infer_instance

def pt : ∀ (r n : ℕ), (ℕ → α) → Idx r n → α × ℕ
  | 0, n, a, _ => (a 0, n)
  | r + 1, n, a, .inl k => pt r n a k
  | r + 1, n, a, .inr (.inl k) => pt r n (only (r + 1) a) k
  | r + 1, _, a, .inr (.inr k) => pt r k.1 (a ⊔ only (r + 1) a) k.2

theorem pt_le : ∀ (r n : ℕ) (a : ℕ → α) (k), (pt r n a k).2 ≤ n
  | 0, _, _, _ => le_rfl
  | r + 1, n, a, .inl k => pt_le r n a k
  | r + 1, n, _, .inr (.inl k) => pt_le r n _ k
  | r + 1, _, a, .inr (.inr k) => (pt_le r k.1 _ k.2).trans (by have := k.1.2; omega)

def part (X : Cube R α) : ∀ r n a (k : Idx r n), ((iter X r).obj a).X n →ₗ[R] (X.obj (pt r n a k).1).X (pt r n a k).2
  | 0, _, _, _ => .id
  | r + 1, n, a, .inl k => part X r n a k ∘ₗ ⟨⟨fun x => x.1, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  | r + 1, n, _, .inr (.inl k) => part X r n _ k ∘ₗ ⟨⟨fun x => x.2.1, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  | r + 1, _, _, .inr (.inr k) => part X r k.1 _ k.2 ∘ₗ ⟨⟨fun x => x.2.2 k.1, fun _ _ => rfl⟩, fun _ _ => rfl⟩

theorem part_map (φ : Map X Y) : ∀ r n a k x,
    part Y r n a k (((map φ r).app a).f n x) = (φ.app _).f _ (part X r n a k x)
  | 0, _, _, _, _ => rfl
  | r + 1, n, a, .inl k, _ => part_map φ r n a k _
  | r + 1, n, _, .inr (.inl k), _ => part_map φ r n _ k _
  | r + 1, _, _, .inr (.inr k), _ => part_map φ r k.1 _ k.2 _

theorem part_inj (r n a) {x y} (h : ∀ k, part X r n a k x = part X r n a k y) : x = y := by
  induction r generalizing n a with
  | zero => exact h ()
  | succ r ih =>
    exact Prod.ext (ih _ _ fun k => h (.inl k)) (Prod.ext (ih _ _ fun k => h (.inr (.inl k)))
      (funext fun j => ih _ _ fun k => h (.inr (.inr ⟨j, k⟩))))

theorem part_surj (r n a) (y : ∀ k, (X.obj (pt r n a k).1).X (pt r n a k).2) : ∃ x, ∀ k, part X r n a k x = y k := by
  induction r generalizing n a with
  | zero => exact ⟨y (), fun _ => rfl⟩
  | succ r ih =>
    obtain ⟨x₁, h₁⟩ := ih n a fun k => y (.inl k)
    obtain ⟨x₂, h₂⟩ := ih n (only (r + 1) a) fun k => y (.inr (.inl k))
    choose x₃ h₃ using fun j : {k // k + 1 = n} => ih j (a ⊔ only (r + 1) a) fun k => y (.inr (.inr ⟨j, k⟩))
    exact ⟨(x₁, x₂, x₃), by rintro (k | k | ⟨j, k⟩); exacts [h₁ k, h₂ k, h₃ j k]⟩

irreducible_def four : ℕ := 4

end MayerVietoris₃
end General

@[ext] structure Face where
  set : Finset (Fin 5)
  nonempty : set.Nonempty

instance : SemilatticeSup Face where
  le I J := I.set ⊆ J.set
  le_refl _ := subset_rfl
  le_trans _ _ _ := Finset.Subset.trans
  le_antisymm _ _ h h' := Face.ext (Finset.Subset.antisymm h h')
  sup I J := ⟨I.set ∪ J.set, I.nonempty.inl⟩
  le_sup_left _ _ := Finset.subset_union_left
  le_sup_right _ _ := Finset.subset_union_right
  sup_le _ _ _ := Finset.union_subset

def Face.of (i : Fin 5) : Face := ⟨{i}, by simp⟩
@[simp] theorem Face.of_set (i) : (Face.of i).set = {i} := rfl
@[simp] theorem Face.sup_set (I J : Face) : (I ⊔ J).set = I.set ∪ J.set := rfl
theorem Face.le_def {I J : Face} : I ≤ J ↔ I.set ⊆ J.set := Iff.rfl

def MayerVietoris₃.cover (j : ℕ) : Face := .of (Fin.ofNat 5 j)

variable {X Y Y' Z : Cube R Face} {K K' : Cx R} {T : Submonoid R} {n : ℕ}

def cech (X : Cube R Face) : Cx R := (MayerVietoris₃.iter X MayerVietoris₃.four).obj MayerVietoris₃.cover
def Map.lift (κ : Map (Cech.const K) X) : Hom K (cech X) := (MayerVietoris₃.lift κ MayerVietoris₃.four).app MayerVietoris₃.cover
protected def Map.cech (φ : Map X Y) : Hom (cech X) (cech Y) := (MayerVietoris₃.map φ _).app _
def cechProj (X : Cube R Face) (i : Fin 5) : Hom (cech X) (X.obj (.of i)) :=
  MayerVietoris₃.proj X _ _ _ i (by rw [MayerVietoris₃.four_def]; omega) (by simp [MayerVietoris₃.cover])

def Idx (n : ℕ) : Type := MayerVietoris₃.Idx MayerVietoris₃.four n
instance : Finite (Idx n) := inferInstanceAs (Finite (MayerVietoris₃.Idx _ _))
def Idx.face (k : Idx n) : Face := (MayerVietoris₃.pt _ n MayerVietoris₃.cover k).1
def Idx.deg (k : Idx n) : ℕ := (MayerVietoris₃.pt _ n MayerVietoris₃.cover k).2
theorem Idx.deg_le (k : Idx n) : k.deg ≤ n := MayerVietoris₃.pt_le ..

def cechEquiv (X : Cube R Face) (n : ℕ) : (cech X).X n ≃ₗ[R] ∀ k : Idx n, (X.obj k.face).X k.deg :=
  .ofBijective (LinearMap.pi (MayerVietoris₃.part X _ n _)) ⟨fun _ _ h => MayerVietoris₃.part_inj _ _ _ (congrFun h),
    fun y => (MayerVietoris₃.part_surj _ _ _ y).imp fun _ => funext⟩

@[simp] theorem cechEquiv_cech (φ : Map X Y) (x) (k : Idx n) :
    cechEquiv Y n (φ.cech.f n x) k = (φ.app k.face).f k.deg (cechEquiv X n x k) := MayerVietoris₃.part_map ..

theorem cech_ext {x y : (cech X).X n} (h : ∀ k, cechEquiv X n x k = cechEquiv X n y k) : x = y :=
  (cechEquiv X n).injective (funext h)

theorem Map.cech_comp (ψ : Map Y Z) (φ : Map X Y) (x) : (ψ.comp φ).cech.f n x = ψ.cech.f n (φ.cech.f n x) :=
  cech_ext (by simp)
theorem cech_id {φ : Map X X} (h : ∀ I n x, (φ.app I).f n x = x) (x) : φ.cech.f n x = x := cech_ext (by simp [h])
theorem cech_tri {φ : Map X Y} {ψ : Map Y Z} {χ : Map X Z}
    (h : ∀ I n x, (ψ.app I).f n ((φ.app I).f n x) = (χ.app I).f n x) (x) :
    ψ.cech.f n (φ.cech.f n x) = χ.cech.f n x := cech_ext (by simp [h])
theorem cech_sq {φ : Map X Y} {ψ : Map Y Z} {φ' : Map X Y'} {ψ' : Map Y' Z}
    (h : ∀ I n x, (ψ.app I).f n ((φ.app I).f n x) = (ψ'.app I).f n ((φ'.app I).f n x)) (x) :
    ψ.cech.f n (φ.cech.f n x) = ψ'.cech.f n (φ'.cech.f n x) := cech_ext (by simp [h])

theorem Map.cech_lift (φ : Map X Y) (κ : Map (Cech.const K) X) (κ' : Map (Cech.const K') Y) (x : K.X n) (x' : K'.X n)
    (h : ∀ I, (φ.app I).f n ((κ.app I).f n x) = (κ'.app I).f n x') :
    φ.cech.f n (κ.lift.f n x) = κ'.lift.f n x' := MayerVietoris₃.map_lift φ κ κ' x x' h _ _

@[simp] theorem cechProj_cech (φ : Map X Y) (i x) :
    (cechProj Y i).f n (φ.cech.f n x) = (φ.app (.of i)).f n ((cechProj X i).f n x) := MayerVietoris₃.proj_map ..
@[simp] theorem cechProj_lift (κ : Map (const K) X) (i) (x : K.X n) :
    (cechProj X i).f n (κ.lift.f n x) = (κ.app (.of i)).f n x := MayerVietoris₃.proj_lift ..

theorem Map.cech_injective {φ : Map X Y} (h : ∀ I n, Injective ((φ.app I).f n)) (n) : Injective (φ.cech.f n) :=
  fun x y e => cech_ext fun k => h _ _ (by rw [← cechEquiv_cech, e, cechEquiv_cech])

theorem Map.cech_range {φ : Map X Y} {y} (h : ∀ k : Idx n, ∃ x, (φ.app k.face).f k.deg x = cechEquiv Y n y k) :
    ∃ x, φ.cech.f n x = y := by
  choose x hx using h
  exact ⟨(cechEquiv X n).symm x, cech_ext (by simp [hx])⟩

theorem cech_shortExact {φ : Map X Y} {ψ : Map Y Z} (h : ∀ I, ShortExactComplexes (φ.app I) (ψ.app I)) : ShortExactComplexes φ.cech ψ.cech where
  inj := Map.cech_injective fun I => (h I).inj
  surj _ _ := Map.cech_range fun _ => (h _).surj _ _
  exact n y := ⟨fun e => Map.cech_range fun k => ((h _).exact _ _).1 (by rw [← cechEquiv_cech, e]; simp), by
    rintro ⟨x, rfl⟩; exact cech_ext fun k => by simpa using ((h _).exact _).apply_apply_eq_zero _⟩

theorem Map.isQuasiIsoAfterInverting_cech {φ : Map X Y} (h : ∀ I, IsQuasiIsoAfterInverting T (φ.app I)) : IsQuasiIsoAfterInverting T φ.cech := MayerVietoris₃.isQuasiIsoAfterInverting_map h _ _

theorem Map.bijective_cech {φ : Map X Y} (h : ∀ I n, Bijective ((φ.app I).H n)) (n) : Bijective (φ.cech.H n) :=
  bijAt_bot.1 (Map.isQuasiIsoAfterInverting_cech (fun I => .of_bijective (h I)) n)

theorem isQuasiIsoAfterInverting_cechProj {i : Fin 5} (H : ∀ (I J : Face) (h : I ≤ J), J ≤ I ⊔ .of i → IsQuasiIsoAfterInverting T (X.res h)) :
    IsQuasiIsoAfterInverting T (cechProj X i) := MayerVietoris₃.isQuasiIsoAfterInverting_proj H _ _ _ _ _ _ fun _ => le_sup_right

end ArtinSoluble.Cech
