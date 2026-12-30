import Gln.AnabelianGeometry.Foundations.MagnusExpansion.WeightFiltration

namespace PadicSections
namespace MagnusFiltration

open SurfaceWeightFiltration

namespace SurfaceWordRingMaps

def SatisfiesSurfaceRelator {R : Type} [Ring R] (g n : ℕ) (y : SL g → R) : Prop :=
  (List.ofFn fun i : Fin g => (1 + y (i, true)) * (1 + y (i, false)) *
    truncatedInvOneAdd n (y (i, true)) * truncatedInvOneAdd n (y (i, false))).prod = 1

theorem hom_truncatedSurfaceRelator {R : Type} [Ring R] {g : ℕ} (n : ℕ) (f : FreeAlgebra ℤ (SL g) →+* R) :
    f (truncatedSurfaceRelator g n) = (List.ofFn fun i : Fin g =>
      (1 + f (FreeAlgebra.ι ℤ (i, true))) * (1 + f (FreeAlgebra.ι ℤ (i, false))) *
      truncatedInvOneAdd n (f (FreeAlgebra.ι ℤ (i, true))) * truncatedInvOneAdd n (f (FreeAlgebra.ι ℤ (i, false)))).prod := by
  unfold truncatedSurfaceRelator
  rw [map_list_prod, List.map_ofFn]
  congr 1; congr 1; funext i
  simp only [Function.comp_apply, map_mul, map_add, map_one, map_truncatedInvOneAdd]

theorem lift_hom {R : Type} [Ring R] {g : ℕ} (f : FreeAlgebra ℤ (SL g) →+* R)
    (P : FreeAlgebra ℤ (SL g)) : FreeAlgebra.lift ℤ (fun i => f (FreeAlgebra.ι ℤ i)) P = f P := by
  have : FreeAlgebra.lift ℤ (fun i => f (FreeAlgebra.ι ℤ i)) = f.toIntAlgHom :=
    FreeAlgebra.hom_ext (funext fun i => by simp only [Function.comp_apply, FreeAlgebra.lift_ι_apply]; rfl)
  rw [this]; rfl

noncomputable def sqLift (p g w n : ℕ) {R : Type} [Ring R] (y : SL g → R)
    (h1 : ∀ (k : ℕ) (e : List (SL g)), n ≤ k + w * e.length → (p : R) ^ k * (e.map y).prod = 0)
    (h2 : SatisfiesSurfaceRelator g n y) : SurfaceWordRing p g w n →+* R :=
  RingQuot.lift ⟨(FreeAlgebra.lift ℤ y).toRingHom, fun a b h => by
    rcases h with ⟨rfl, k, e, he, rfl⟩ | ⟨rfl, rfl⟩
    · change FreeAlgebra.lift ℤ y ((p : FreeAlgebra ℤ (SL g)) ^ k * freeAlgebraWord e) =
        FreeAlgebra.lift ℤ y 0
      rw [map_zero, map_mul, map_pow, map_natCast, freeAlgebraWord, map_list_prod, List.map_map]
      have e' : (FreeAlgebra.lift ℤ y ∘ FreeAlgebra.ι ℤ) = y :=
        funext fun i => FreeAlgebra.lift_ι_apply _ _
      rw [e']; exact h1 k e he
    · change FreeAlgebra.lift ℤ y (truncatedSurfaceRelator g n) = FreeAlgebra.lift ℤ y 1
      rw [map_one, ← AlgHom.coe_toRingHom, hom_truncatedSurfaceRelator]
      simpa [SatisfiesSurfaceRelator] using h2⟩

theorem sqLift_mk (p g w n : ℕ) {R : Type} [Ring R] (y : SL g → R) h1 h2
    (P : FreeAlgebra ℤ (SL g)) : sqLift p g w n y h1 h2 (SurfaceWordRing.mk p g w n P) = FreeAlgebra.lift ℤ y P := by
  unfold sqLift SurfaceWordRing.mk; rw [RingQuot.lift_mkRingHom_apply]; rfl

theorem sqLift_X (p g w n : ℕ) {R : Type} [Ring R] (y : SL g → R) h1 h2 (i : SL g) :
    sqLift p g w n y h1 h2 (SurfaceWordRing.mk p g w n (FreeAlgebra.ι ℤ i)) = y i := by
  rw [sqLift_mk, FreeAlgebra.lift_ι_apply]

theorem surfaceRelations_units_sub_one {R : Type} [Ring R] (g n : ℕ) (u : SL g → Rˣ)
    (hu : FreeGroup.lift u (surfaceWord g) = 1) (hn : ∀ i, ((u i : R) - 1) ^ n = 0) :
    SatisfiesSurfaceRelator g n (fun i => (u i : R) - 1) := by
  have hinv : ∀ i, truncatedInvOneAdd n ((u i : R) - 1) = ((u i)⁻¹ : Rˣ) := fun i =>
    Units.eq_inv_of_mul_eq_one_left (by
      have := truncatedInvOneAdd_mul n ((u i : R) - 1) (hn i)
      rwa [add_sub_cancel] at this)
  have h := congrArg (Units.coeHom R) hu
  rw [map_one] at h
  unfold surfaceWord at h
  rw [map_list_prod, List.map_ofFn, map_list_prod, List.map_ofFn] at h
  unfold SatisfiesSurfaceRelator
  refine Eq.trans ?_ h
  congr 1; congr 1; funext i
  simp [hinv]

theorem mk_truncatedSurfaceRelator (p g w n : ℕ) : SurfaceWordRing.mk p g w n (truncatedSurfaceRelator g n) = 1 := by
  rw [← map_one (SurfaceWordRing.mk p g w n)]
  exact RingQuot.mkRingHom_rel (Or.inr ⟨rfl, rfl⟩)

theorem J1_pow (p : ℕ) [Fact p.Prime] {g w n : ℕ} {x : SurfaceWordRing p g w n} (hx : x ∈ J p g w n 1) :
    x ^ n = 0 :=
  eq_zero (by omega) (pow_mem hx n)

theorem X_pow (p : ℕ) [Fact p.Prime] {g w : ℕ} (hw : 1 ≤ w) (n : ℕ) (i : SL g) :
    SurfaceWordRing.mk p g w n (FreeAlgebra.ι ℤ i) ^ n = 0 :=
  J1_pow p (anti hw (X_mem p g w n i))

noncomputable def proj (p : ℕ) [Fact p.Prime] (g : ℕ) {w : ℕ} (hw : 1 ≤ w) {m n : ℕ}
    (hmn : m ≤ n) : SurfaceWordRing p g w n →+* SurfaceWordRing p g w m :=
  sqLift p g w n (fun i => SurfaceWordRing.mk p g w m (FreeAlgebra.ι ℤ i))
    (fun k e he => by
      have : (p : SurfaceWordRing p g w m) ^ k * (e.map fun i => SurfaceWordRing.mk p g w m (FreeAlgebra.ι ℤ i)).prod =
          SurfaceWordRing.mk p g w m ((p : FreeAlgebra ℤ (SL g)) ^ k * freeAlgebraWord e) := by
        rw [map_mul, map_pow, map_natCast, freeAlgebraWord, map_list_prod, List.map_map]; rfl
      rw [this]
      exact eq_zero (le_trans hmn he) (mono_mem p w m k e))
    (by
      have hs : ∀ i : SL g, truncatedInvOneAdd n (SurfaceWordRing.mk p g w m (FreeAlgebra.ι ℤ i)) =
          truncatedInvOneAdd m (SurfaceWordRing.mk p g w m (FreeAlgebra.ι ℤ i)) := fun i =>
        truncatedInvOneAdd_eq hmn _ (X_pow p hw m i)
      unfold SatisfiesSurfaceRelator
      simp only [hs]
      rw [← hom_truncatedSurfaceRelator, mk_truncatedSurfaceRelator])

theorem proj_mk (p : ℕ) [Fact p.Prime] (g : ℕ) {w : ℕ} (hw : 1 ≤ w) {m n : ℕ} (hmn : m ≤ n)
    (P : FreeAlgebra ℤ (SL g)) : proj p g hw hmn (SurfaceWordRing.mk p g w n P) = SurfaceWordRing.mk p g w m P := by
  unfold proj; rw [sqLift_mk, lift_hom]

theorem prod_cons_sub_prod_cons {R ι : Type} [Ring R] (S : AddSubgroup R) (hl : ∀ a b, b ∈ S → a * b ∈ S)
    (hr : ∀ a b, a ∈ S → a * b ∈ S) (f f' : ι → R) (h : ∀ i, f i - f' i ∈ S) :
    ∀ l : List ι, (l.map f).prod - (l.map f').prod ∈ S
  | [] => by simp only [List.map_nil, List.prod_nil, sub_self]; exact S.zero_mem
  | a :: l => by
    have e : (List.map f (a :: l)).prod - (List.map f' (a :: l)).prod =
        (f a - f' a) * (l.map f).prod + f' a * ((l.map f).prod - (l.map f').prod) := by
      simp only [List.map_cons, List.prod_cons]; noncomm_ring
    rw [e]
    exact S.add_mem (hr _ _ (h a)) (hl _ _ (prod_cons_sub_prod_cons S hl hr f f' h l))

theorem truncatedSurfaceRelator_sub_mem (p : ℕ) [Fact p.Prime] {g w n j : ℕ} (hw : 1 ≤ w) (hj : j ≤ n) :
    SurfaceWordRing.mk p g w n (truncatedSurfaceRelator g j) - 1 ∈ J p g w n j := by
  have hA : ∀ t : SL g, truncatedInvOneAdd j (SurfaceWordRing.mk p g w n (FreeAlgebra.ι ℤ t)) -
      truncatedInvOneAdd n (SurfaceWordRing.mk p g w n (FreeAlgebra.ι ℤ t)) ∈ J p g w n j := by
    intro t
    have hx : -SurfaceWordRing.mk p g w n (FreeAlgebra.ι ℤ t) ∈ J p g w n 1 :=
      neg_mem (anti hw (X_mem p g w n t))
    unfold truncatedInvOneAdd
    rw [← Finset.sum_range_add_sum_Ico _ hj, sub_add_cancel_left]
    refine neg_mem (AddSubgroup.sum_mem _ fun k hk => ?_)
    exact anti (by have := (Finset.mem_Ico.mp hk).1; omega) (pow_mem hx k)
  rw [← mk_truncatedSurfaceRelator p g w n, hom_truncatedSurfaceRelator j (SurfaceWordRing.mk p g w n), hom_truncatedSurfaceRelator n (SurfaceWordRing.mk p g w n),
    List.ofFn_eq_map, List.ofFn_eq_map]
  apply prod_cons_sub_prod_cons (J p g w n j) (fun a b hb => mul_left_mem a hb) (fun a b ha => mul_right_mem ha b)
  intro i
  have e : ∀ a b c d c' d' : SurfaceWordRing p g w n,
      a * b * c * d - a * b * c' * d' = a * b * (c - c') * d + a * b * c' * (d - d') := by
    intros; noncomm_ring
  rw [e]
  exact add_mem (mul_right_mem (mul_left_mem _ (hA _)) _) (mul_left_mem _ (hA _))

theorem rel_mem (p : ℕ) [Fact p.Prime] {g w n j : ℕ} (hw : 1 ≤ w) (hj : j ≤ n)
    (a b : FreeAlgebra ℤ (SL g)) (h : SurfaceTruncRel p g w j a b) :
    SurfaceWordRing.mk p g w n a - SurfaceWordRing.mk p g w n b ∈ J p g w n j := by
  rcases h with ⟨rfl, k, e, he, rfl⟩ | ⟨rfl, rfl⟩
  · rw [map_zero, sub_zero]; exact anti he (mono_mem p w n k e)
  · rw [map_one]; exact truncatedSurfaceRelator_sub_mem p hw hj

theorem mk_sub_mk_mem_of_surfaceTruncRel (p : ℕ) [Fact p.Prime] {g w n j : ℕ} (hw : 1 ≤ w) (hj : j ≤ n)
    (a b : FreeAlgebra ℤ (SL g)) (h : RingQuot.Rel (SurfaceTruncRel p g w j) a b) :
    SurfaceWordRing.mk p g w n a - SurfaceWordRing.mk p g w n b ∈ J p g w n j := by
  induction h with
  | of h => exact rel_mem p hw hj _ _ h
  | add_left _ ih => rwa [map_add, map_add, add_sub_add_right_eq_sub]
  | mul_left _ ih => rw [map_mul, map_mul, ← sub_mul]; exact mul_right_mem ih _
  | mul_right _ ih => rw [map_mul, map_mul, ← mul_sub]; exact mul_left_mem _ ih

theorem eqv_mem (p : ℕ) [Fact p.Prime] {g w n j : ℕ} (hw : 1 ≤ w) (hj : j ≤ n)
    (a b : FreeAlgebra ℤ (SL g)) (h : Relation.EqvGen (RingQuot.Rel (SurfaceTruncRel p g w j)) a b) :
    SurfaceWordRing.mk p g w n a - SurfaceWordRing.mk p g w n b ∈ J p g w n j := by
  induction h with
  | rel x y h => exact mk_sub_mk_mem_of_surfaceTruncRel p hw hj x y h
  | refl x => rw [sub_self]; exact zero_mem _
  | symm x y _ ih => rw [← neg_sub]; exact neg_mem ih
  | trans x y z _ _ ih1 ih2 => rw [← sub_add_sub_cancel]; exact add_mem ih1 ih2

theorem ker_mem (p : ℕ) [Fact p.Prime] {g w n j : ℕ} (hw : 1 ≤ w) (hj : j ≤ n)
    (P Q : FreeAlgebra ℤ (SL g)) (h : SurfaceWordRing.mk p g w j P = SurfaceWordRing.mk p g w j Q) :
    SurfaceWordRing.mk p g w n P - SurfaceWordRing.mk p g w n Q ∈ J p g w n j := by
  unfold SurfaceWordRing.mk at h
  rw [RingQuot.mkRingHom_def] at h
  exact eqv_mem p hw hj P Q (Quot.eqvGen_exact (congrArg RingQuot.toQuot h))

theorem proj_ker (p : ℕ) [Fact p.Prime] (g : ℕ) {w : ℕ} (hw : 1 ≤ w) {m n : ℕ} (hmn : m ≤ n)
    (u v : SurfaceWordRing p g w n) (h : proj p g hw hmn u = proj p g hw hmn v) : u - v ∈ J p g w n m := by
  obtain ⟨P, rfl⟩ := RingQuot.mkRingHom_surjective (SurfaceTruncRel p g w n) u
  obtain ⟨Q, rfl⟩ := RingQuot.mkRingHom_surjective (SurfaceTruncRel p g w n) v
  have h' := h
  change proj p g hw hmn (SurfaceWordRing.mk p g w n P) = proj p g hw hmn (SurfaceWordRing.mk p g w n Q) at h'
  rw [proj_mk, proj_mk] at h'
  exact ker_mem p hw hmn P Q h'

end SurfaceWordRingMaps

end MagnusFiltration
end PadicSections
