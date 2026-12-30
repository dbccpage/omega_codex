import Gln.ArtinConjecture.AllFields.GaloisPoints.ConeDefs
import Gln.ArtinConjecture.AllFields.GaloisPoints.GroupIdentities
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Cochains.Continuity
noncomputable section
namespace ArtinAllFields.Gal.ConeArrows
open ArtinSoluble ArtinSoluble.CA Matrix
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {S : F.Lev}
  {A R : Type} [CommRing A] [CommRing R] [Algebra A R] {P : GPt F (n + 1) R}

def ul (P : GPt F (n + 1) R) (y : Mat (n + 1) R) : Mat n R := toMat (Fin.init P.t) (y.submatrix Fin.castSucc Fin.castSucc)
def co (y : Mat (n + 1) R) (m : Fin (n + 1)) : R := y m.castSucc (.last _)
def ch (y : Mat (n + 1) R) : R := y (.last _) (.last _)
variable (h0 : P.t (.last n) = 0)
include h0

theorem blocks (x y) : ul P (triangularAlgebraMul P.t x y) = ul P x * ul P y ∧ ch (triangularAlgebraMul P.t x y) = ch x * ch y ∧
    co (triangularAlgebraMul P.t x y) = ul P x *ᵥ co y + ch y • co x ∧ P.lastRow (triangularAlgebraMul P.t x y) = P.lastRow x ᵥ* ul P y + ch x • P.lastRow y := by
  have a y (i k : Fin (n + 1)) : toMat P.t y i.castSucc k.castSucc = ul P y i k := by
    rw [toMat_apply, wt, Fin.prod_univ_castSucc, if_neg (by simp only [Fin.val_last, Fin.coe_castSucc]; omega), mul_one]; rfl
  have b y (k : Fin (n + 1)) : toMat P.t y (.last _) k.castSucc = 0 := by
    rw [toMat_apply, wt_update P.t (j := .last n) ⟨k.is_le, by simp⟩, h0]; simp
  have c y i : toMat P.t y i (.last _) = y i (.last _) := by rw [toMat_apply, wt_of_le _ i.le_last, one_mul]
  have M i k := ((congrFun₂ (toMat_orderMul P.t x y) i k).trans mul_apply).trans (Fin.sum_univ_castSucc _)
  refine ⟨ext fun i k => by simpa [a, b, mul_apply] using M i.castSucc k.castSucc, by simpa [b, c, ch] using M (.last _) (.last _),
    funext fun i => by simpa [a, c, co, ch, mulVec, dotProduct, mul_comm] using M i.castSucc (.last _), funext fun k => ?_⟩
  rw [GPt.lastRow, orderMul_apply, Fin.sum_univ_castSucc, mul_add, Finset.mul_sum]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun m _ => ?_) (by simp [GPt.lastRow, ch, mul_left_comm])
  have : cst P.t (.last _) m.castSucc k.castSucc = cst (Fin.init P.t) (.last _) m k := by
    rw [cst, Fin.prod_univ_castSucc, if_neg (by simp only [Fin.val_last, Fin.coe_castSucc]; omega), mul_one]
    exact Finset.prod_congr rfl fun j _ => if_congr (by simp only [Fin.val_last, Fin.coe_castSucc]; omega) rfl rfl
  simp only [this, GPt.lastRow, ul, toMat_apply, submatrix_apply]
  rw [mul_mul_mul_comm, wt_mul]; ring

theorem arrows (h : IsFlagged S A P) : ∃ M : MatRep F.G (Fin (n + 1)) R, ⇑M = P.quot ∧ ((p : A) ∈ nonunits A → M.IsRep A S.set) ∧
    P.col ∈ M.cocycles A S.set ∧ IsArrow A S M.dual P.row P.rowSplit true ∧ IsCorner A S P.col P.row P.corner ∧
    ∀ v, Wild v → up v = false → ∀ g ∈ Dec v, P.col g = (M g).mulVec (P.colSplit v) - P.colSplit v := by
  have B := blocks h0
  simp only [forall_and] at B
  obtain ⟨U, X, C, Ro⟩ := B
  let χ : F.G →* R := ⟨⟨fun g => ch (P.x g).y, by simp [h.one, ch]⟩, by simp [h.mul, X]⟩
  have eχ g : ch (P.x g).y = χ g := rfl
  have eq g : P.quot g = χ g⁻¹ • ul P (P.x g).y := rfl
  have ec g : P.col g = χ g⁻¹ • co (P.x g).y := funext fun _ => mul_comm _ _
  have er g : P.row g = χ g • P.lastRow (P.x g⁻¹).y := rfl
  have ee g : P.corner g = (P.x g).e (.last n) * χ g⁻¹ := rfl
  clear_value χ
  have inv g : χ g⁻¹ * χ g = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  have u1 : ul P 1 = 1 := by rw [ul, submatrix_one _ (Fin.castSucc_injective _), toMat_one]
  have ci := (h.cont_y (.last _) (.last _)).comp continuous_inv
  have ui g (i : g ∈ inertiaOff F.G S.set) : P.x g⁻¹ = 1 := h.unr _ (i.imp fun w a => ⟨a.1, w.I.inv_mem a.2⟩)
  obtain ⟨M, e⟩ : ∃ M : MatRep F.G _ R, ⇑M = P.quot := ⟨⟨⟨P.quot, by simp [eq, h.one, u1]⟩, by simp [eq, h.mul, U, smul_smul]⟩, rfl⟩
  have du g x : M.dual g *ᵥ x = χ g • x ᵥ* ul P (P.x g⁻¹).y := by simp [e, eq, smul_mulVec, mulVec_transpose]
  refine ⟨M, e, fun hp => ⟨hp, fun i j => by rw [e]; exact ci.mul ((IsCont.const _).mul (h.cont_y _ _)),
      fun g i => by simp [e, eq, ← eχ, ui g i, h.unr g i, u1, ch]⟩,
    { mul := fun g k => ?a, cont := .pi fun _ => (h.cont_y _ _).mul ci, unr := fun g i => by ext; simp [ec, co, h.unr g i] },
    ⟨{ mul := fun g k => ?b, cont := .pi fun _ => (h.cont_y _ _).mul ((IsCont.const _).mul ((h.cont_y _ _).comp continuous_inv))
       unr := fun g i => by ext m; simp [er, GPt.lastRow, ui g i, m.castSucc_lt_last.ne'] }, fun v _ s g d => ?c⟩,
    ⟨fun g k => ?d, (h.cont_e _).mul ci, fun g i => by simp [ee, h.unr g i]⟩, fun v w s g d => ?e⟩
  case a =>
    change _ = _ + M g *ᵥ _
    simp only [e, eq, ec, h.mul, groupMul_y_eq_algebraMul, C, eχ, _root_.mul_inv_rev, map_mul, smul_mulVec, mulVec_smul]
    linear_combination (norm := module) inv k • χ g⁻¹ • co (P.x g).y
  case b =>
    change _ = _ + M.dual g *ᵥ _
    simp only [du, er, h.mul, groupMul_y_eq_algebraMul, Ro, eχ, _root_.mul_inv_rev, map_mul, smul_vecMul]
    linear_combination (norm := module) inv k • χ g • P.lastRow (P.x g⁻¹).y
  case d =>
    have a y : minor P.t (.last n) y = ch y := minor_last ..
    have b x y : defect P.t (.last n) x y = P.lastRow x ⬝ᵥ co y := defect_last ..
    simp only [ee, ec, er, h.mul, groupLaw₂, a, b, h0, eχ, inv_inv, _root_.mul_inv_rev, map_mul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    linear_combination inv k * χ g⁻¹ * (P.x g).e (.last n) + inv g * χ k⁻¹ * (P.x k).e (.last n)
  all_goals
    obtain ⟨u, -, k⟩ := (h.uni v).uinv P.t
    have k : triangularAlgebraMul P.t (P.k v) (uinv P.t (P.k v)) = 1 := congrArg El.y k
    have k₁ : ch (P.k v) = 1 := (h.uni v).2 _
    have k₂ : ch (uinv P.t (P.k v)) = 1 := u.2 _
    have lχ g : ch (P.loc v g).y = χ g := by simp [GPt.loc, unipotentConj, X, k₁, k₂, eχ]
  case c =>
    have z : P.lastRow (P.loc v g⁻¹).y = 0 := funext fun m =>
      mul_eq_zero_of_right _ (h.tri v (E.P_subset (by simpa [up] using s)) _ (inv_mem d) _ _ (by simp [s, Out]))
    have : triangularAlgebraMul P.t (uinv P.t (P.k v)) (P.x g⁻¹).y = triangularAlgebraMul P.t (P.loc v g⁻¹).y (uinv P.t (P.k v)) := by simp [GPt.loc, unipotentConj, orderMul_assoc, k]
    have := congrArg P.lastRow this
    simp only [Ro, z, k₂, lχ, zero_vecMul] at this
    rw [du, er, GPt.rowSplit, neg_vecMul]
    linear_combination (norm := module) χ g • this + inv g • P.lastRow (uinv P.t (P.k v))
  case e =>
    have z : co (P.loc v g).y = 0 := funext fun m => h.tri v w _ d _ _ (by simp [s, Out])
    have : triangularAlgebraMul P.t (P.x g).y (P.k v) = triangularAlgebraMul P.t (P.k v) (P.loc v g).y := by simp [GPt.loc, unipotentConj, ← orderMul_assoc, k]
    have := congrArg co this
    simp only [C, z, k₁, lχ, mulVec_zero] at this
    rw [e, eq, ec, show P.colSplit v = -co (P.k v) from if_pos w, smul_mulVec, mulVec_neg]
    linear_combination (norm := module) χ g⁻¹ • this + inv g • co (P.k v)

end ArtinAllFields.Gal.ConeArrows
