import Gln.GaussianModel.FormsAsCovers.Bounds.FieldMixtures.Defs
import Gln.GaussianModel.FormsAsCovers.HallTheorem.RankRings

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Bound.Field

open CategoryTheory Limits Hall RamanujanBound

attribute [local instance] Abelian.hasFiniteBiproducts

variable {C : Type*} [Category C] [Abelian C] [SemiLength C] {X Y Z : C}

theorem rank_desc (f : X ⟶ Z) (g : Y ⟶ Z) : rank (biprod.desc f g) = rank f + rank (g ≫ cokernel.π f) := by
  have e : rank (biprod.desc f g ≫ cokernel.π f) = rank (g ≫ cokernel.π f) := by
    rw [show biprod.desc f g ≫ cokernel.π f = biprod.snd ≫ g ≫ cokernel.π f by ext <;> simp, rank_epi_comp]
  have a := rank_frobenius biprod.inl (biprod.desc f g) (cokernel.π f)
  have b := rank_sylvester (biprod.desc f g) (cokernel.π f)
  rw [e, rank_of_epi (cokernel.π f), len_cokernel] at b
  simp only [e, biprod.inl_desc, biprod.inl_desc_assoc, cokernel.condition, RamanujanBound.rank_zero] at a
  linarith

theorem rank_lift (f : X ⟶ Y) (g : X ⟶ Z) : rank (biprod.lift f g) = rank f + rank (kernel.ι f ≫ g) := by
  have e : rank (kernel.ι f ≫ biprod.lift f g) = rank (kernel.ι f ≫ g) := by
    rw [show kernel.ι f ≫ biprod.lift f g = (kernel.ι f ≫ g) ≫ biprod.inr by ext <;> simp, rank_comp_mono]
  have a := rank_frobenius (kernel.ι f) (biprod.lift f g) biprod.fst
  have b := rank_sylvester (kernel.ι f) (biprod.lift f g)
  rw [e, rank_of_mono (kernel.ι f), len_kernel] at b
  simp only [e, biprod.lift_fst, kernel.condition, RamanujanBound.rank_zero] at a
  linarith

def size (x : End X) : ℝ := rank x.asHom

def row (x y : End X) : ℝ := rank (biprod.desc x.asHom y.asHom)

def column (x y : End X) : ℝ := rank (biprod.lift x.asHom y.asHom)

variable {x y z u w a : End X}

theorem size_nonneg (x : End X) : 0 ≤ size x := rank_nonneg _

theorem size_one : size (1 : End X) = len X := rank_id X

theorem size_frobenius (x y z : End X) : size (y * z) + size (x * y) ≤ size y + size (x * y * z) := rank_frobenius z.asHom y.asHom x.asHom

theorem size_mul_le (x y : End X) : size (x * y) ≤ size x := rank_comp_le_right y.asHom x.asHom

theorem rightExact_iff : RightExact x y ↔ row x y + size (x * y) = size x + size y := .rfl

theorem leftExact_iff : LeftExact x y ↔ column x y + size (x * y) = size x + size y := .rfl

theorem row_comm (x y : End X) : row x y = row y x := rank_congr (biprod.braiding X X) (.refl X) (by ext <;> simp)

theorem RightExact.symm (h : RightExact x y) (c : Commute x y) : RightExact y x := by
  rw [rightExact_iff] at h ⊢; rw [row_comm, ← c.eq, h, add_comm]

theorem rightExact_iff_cokernel {x y : X ⟶ X} : RightExact x y ↔ rank (y ≫ cokernel.π x) = rank y - rank (y ≫ x) := by
  rw [RightExact, rank_desc]; constructor <;> intro <;> linarith

theorem RightExact.rank_piece {x a y w : X ⟶ X} (h : RightExact y w) (e : a ≫ x = y) (p : x ≫ w = w ≫ x) (q : a ≫ w = w ≫ a) :
    rank (w ≫ x ≫ cokernel.π y) = rank (w ≫ x) - rank (w ≫ y) := by
  have u := rank_frobenius a (w ≫ x) (cokernel.π y)
  have v := rank_frobenius x w (cokernel.π y)
  simp only [Category.assoc, reassoc_of% q, e, reassoc_of% e, cokernel.condition, comp_zero, RamanujanBound.rank_zero] at u
  rw [reassoc_of% p, p, rightExact_iff_cokernel.1 h] at v
  linarith

theorem RightExact.row_mul (h : RightExact (x * a : End X) w) (p : Commute w x) (q : Commute w a) :
    row (x * a) (x * w) + size (x * a * w) = size (x * a) + size (x * w) := by
  have e : rank ((w.asHom ≫ x.asHom) ≫ cokernel.π (x * a).asHom) = size (x * w) - size (x * a * w) := by
    rw [Category.assoc]; exact h.rank_piece (x := x.asHom) (a := a.asHom) rfl p.eq q.eq
  have k : row (x * a) (x * w) = size (x * a) + _ := (rank_desc _ _).trans (congrArg _ e)
  linarith

theorem LeftExact.column_mul (h : LeftExact (x * a : End X) w) (p : Commute w x) (q : Commute w a) (c : Commute x a) :
    column (x * a) (x * w) + size (x * a * w) = size (x * a) + size (x * w) := by
  have key {x a y w : X ⟶ X} (h : LeftExact y w) (e : x ≫ a = y) (p : x ≫ w = w ≫ x) (q : a ≫ w = w ≫ a) :
      rank (biprod.lift y (w ≫ x)) + rank (w ≫ y) = rank y + rank (w ≫ x) := by
    have c : w ≫ y = y ≫ w := by rw [← e, ← reassoc_of% p, ← q, Category.assoc]
    have u := rank_frobenius (kernel.ι y) (w ≫ x) a
    have v := rank_frobenius (kernel.ι y) w x
    simp only [Category.assoc, e, c, kernel.condition_assoc, zero_comp, RamanujanBound.rank_zero] at u
    rw [LeftExact, rank_lift, c] at h
    rw [rank_lift, c]; linarith
  exact key (x := x.asHom) (a := a.asHom) h c.symm.eq p.eq q.eq

theorem RightExact.mul (h : RightExact u z) (k : RightExact (u * z : End X) w) (c : Commute u z) (p : Commute w u) (q : Commute w z) :
    RightExact (u * w : End X) z := by
  have key {u z w : X ⟶ X} (h : RightExact z u) (k : RightExact (z ≫ u) w) (c : u ≫ z = z ≫ u) (p : u ≫ w = w ≫ u) (q : z ≫ w = w ≫ z) :
      RightExact z (w ≫ u) := by
    rw [rightExact_iff_cokernel] at h ⊢
    have a := rank_frobenius w (u ≫ cokernel.π (z ≫ u)) (cokernel.desc _ (cokernel.π z) (by simp [← c]))
    have b := rank_frobenius z u (cokernel.π (z ≫ u))
    have d := rank_frobenius z (w ≫ u) (cokernel.π z)
    simp only [Category.assoc, cokernel.π_desc, k.rank_piece rfl p q] at a
    rw [← Category.assoc, cokernel.condition, RamanujanBound.rank_zero] at b
    simp only [Category.assoc, reassoc_of% q, ← reassoc_of% c, cokernel.condition, comp_zero, RamanujanBound.rank_zero] at d
    rw [c] at h; rw [Category.assoc w u z, c, Category.assoc]; linarith
  exact RightExact.symm (x := z) (y := u * w) (key (h.symm c) k c.symm.eq p.eq q.eq) (c.symm.mul_right q.symm)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem rank_desc_units {E : ι → ι → End X} (h : IsUnits E) (f : ι → End X) (c : ∀ k l i, Commute (f i) (E k l)) (o : ι) :
    rank (biproduct.desc fun i => (f i).asHom) = Fintype.card ι * size (∑ i, E o i * f i) := by
  have := rank_mat_eq (RingHom.id (End X)) h.mul h.sum (.refl ι) (⟨fun _ => o, fun _ _ _ => rfl⟩ : Unit ↪ ι) (fun _ i => f i) fun k l _ i => c k l i
  simp only [Finset.univ_unique, Finset.sum_singleton] at this
  refine Eq.trans (rank_congr (.refl _) (biproductUniqueIso fun _ : Unit => X).symm ?_) this
  ext; simp [mat]; rfl

theorem rank_lift_units {E : ι → ι → End X} (h : IsUnits E) (f : ι → End X) (c : ∀ k l i, Commute (f i) (E k l)) (o : ι) :
    rank (biproduct.lift fun i => (f i).asHom) = Fintype.card ι * size (∑ i, E i o * f i) := by
  have := rank_mat_eq (RingHom.id (End X)) h.mul h.sum (⟨fun _ => o, fun _ _ _ => rfl⟩ : Unit ↪ ι) (.refl ι) (fun i _ => f i) fun k l i _ => c k l i
  simp only [Finset.univ_unique, Finset.sum_singleton] at this
  refine Eq.trans (rank_congr (biproductUniqueIso fun _ : Unit => X).symm (.refl _) ?_) this
  ext; simp [mat, biproduct.lift_desc]; rfl

variable {E : Bool → Bool → End X} (h : IsUnits E) (p : ∀ k l, Commute x (E k l)) (q : ∀ k l, Commute y (E k l))
include h p q

theorem row_units : row x y = 2 * size (E true true * x + E true false * y) := by
  have := rank_desc_units h (cond · x y) (by simp [p, q]) true
  simp only [Fintype.sum_bool, Fintype.card_bool, Nat.cast_ofNat] at this
  refine Eq.trans (le_antisymm ?_ ?_) this
  · refine le_of_eq_of_le (congrArg rank ?_) (rank_comp_le_right (biprod.desc (biproduct.ι (fun _ => X) true) (biproduct.ι (fun _ => X) false)) _)
    ext <;> simp
  · refine le_of_eq_of_le (congrArg rank ?_) (rank_comp_le_right (biproduct.desc (f := fun _ => X) (cond · biprod.inl biprod.inr)) _)
    ext (_ | _) <;> simp

theorem column_units : column x y = 2 * size (E true true * x + E false true * y) := by
  have := rank_lift_units h (cond · x y) (by simp [p, q]) true
  simp only [Fintype.sum_bool, Fintype.card_bool, Nat.cast_ofNat] at this
  refine Eq.trans (le_antisymm ?_ ?_) this
  · refine le_of_eq_of_le (congrArg rank ?_) (rank_comp_le_left _ (biprod.lift (biproduct.π (fun _ => X) true) (biproduct.π (fun _ => X) false)))
    ext <;> simp
  · refine le_of_eq_of_le (congrArg rank ?_) (rank_comp_le_left _ (biproduct.lift (f := fun _ => X) (cond · biprod.fst biprod.snd)))
    ext (_ | _) <;> simp

omit q in
theorem size_corner : size x = 2 * size (E true true * x) := by
  have := row_units (y := 0) h p fun _ _ => .zero_left _
  rw [mul_zero, add_zero, row, rank_desc] at this
  rw [← this]; exact (add_eq_left.2 ((congrArg rank zero_comp).trans RamanujanBound.rank_zero)).symm

end FormsAsCovers.Bound.Field
