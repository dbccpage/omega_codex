import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Duality.Eigenvalue
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Interpolation.Main
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Removal
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.MC.OperatorDuality
open ArtinSoluble hiding eps
open ArtinSoluble.CA IsLocalRing Filter RankInduction₂
open Gal (frob wildLev Wild GPt)
open Pat (OO ultraLimitHom StageIndex₂ StageUltrafilter₃)
open ArtinSoluble.L.Op (Witt)
variable {p n : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {𝔫 : Sh.Num F} {𝔷 : OperatorMeasure 𝔫} {A R : Type} [CommRing R] [CommRing A] [IsCNL A] [Algebra ℤ_[p] A] {P : Rep p n A}

open Polynomial in
theorem charpoly_of_inv [IsDomain R] {N} {x y : Matrix (Fin N) (Fin N) R} (e : x * y = 1) {u : Fin N → Rˣ} (h : x.charpoly = ∏ i, (.X - .C (u i).1)) :
    y.charpoly = ∏ i, (.X - .C (u i)⁻¹.1) := by
  have a : x.charpolyRev = .C (-x).det * y.charpoly := by
    rw [RingHom.map_det, Matrix.charpoly, ← Matrix.det_mul, Matrix.charmatrix, mul_sub, ← map_mul, neg_mul, e, Matrix.charpolyRev]
    simp only [map_neg, map_one, neg_mul, neg_sub_neg, Matrix.smul_eq_mul_diagonal]; rfl
  have b : x.charpolyRev = .C (∏ i, -u i).1 * ∏ i, (.X - .C (u i)⁻¹.1) := by
    let r : R[X] →* R[X] := ⟨⟨reverse, reverse_C 1⟩, reverse_mul_of_domain⟩
    rw [← Matrix.reverse_charpoly, h, Units.coe_prod, map_prod, ← Finset.prod_mul_distrib]
    refine (map_prod r _ _).trans (Finset.prod_congr rfl fun i _ => ?_)
    show reverse _ = _
    rw [mul_sub, ← C_mul]; simp [reverse] <;> ring
  have c := congrArg leadingCoeff (a.symm.trans b)
  simp only [leadingCoeff_mul, leadingCoeff_C, y.charpoly_monic.leadingCoeff, leadingCoeff_prod, leadingCoeff_X_sub_C, Finset.prod_const_one, mul_one] at c
  rw [a, c] at b
  exact mul_left_cancel₀ (C_ne_zero.2 (Units.ne_zero _)) b

variable [IsCNL R]

theorem rep_eq {N} (h : IsRep E F.G N P) (φ : A →+* R) (g) : (P.map φ).rep F g = (Gal.toMat P.t (P.x g)).map φ := by
  have : (fun g : F.G => Gal.toMat (P.map φ).t ((P.map φ).x g)) = (P.rep F).map φ := funext fun g =>
    ((congrArg (Matrix.map · φ) (h.rep_apply g)).trans (Gal.map_toMat ..)).symm
  rw [Rep.rep, this, asHom_eq, ← h.rep_apply]; rfl

theorem rep_dual {N} (h : IsRep E F.G N P) (φ : A →+* R) (g) : (P.dual.map φ).rep F g = rf ((P.map φ).rep F g⁻¹) := by
  rw [rep_eq h, rep_eq h.dual]; exact congrArg (Matrix.map · φ) (toMat_rev_rf_eq_rf_toMat _ _)

theorem pushes (h : Interpolation₂.Pushes n 𝔷) : Interpolation₂.Pushes n 𝔷.dual := fun A A' _ _ _ _ _ _ φ a a' w L c md lev le => by
  have := (h A A' φ a a' w L c md lev le).flip
  rwa [map_sub, ← Sh.Oper.push_flip _ lev a.nil φ lev le_rfl] at this

theorem numbers [IsDomain R] {N} (h : IsRep E F.G N P) {Q : F.Lev} {δ : _ → Q.H →* Rˣ} {f : A →+* R} (nb : Numbers δ (P.map f)) : Numbers (fun i => (δ i.rev)⁻¹) (P.dual.map f) := by
  refine ⟨fun w a g m i => .trans ?_ (nb.wild w a g⁻¹ (inv_mem m) i.rev), fun w a g m => ?_⟩
  · have : Q.loc w g⁻¹ = (Q.loc w g)⁻¹ := (MonoidHom.mk' (fun g : ↥(w.D ⊓ F.G) => Q.loc w g) fun a b => Q.loc_mul a.2 b.2).map_inv ⟨g, m⟩
    rw [this, map_inv]; rfl
  refine (congrArg _ (toMat_rev_rf_eq_rf_toMat (P.map f).t ((P.map f).x g⁻¹))).trans ((charpoly_antidiagReflect _).trans ((charpoly_of_inv ?_ (nb.roots w a g m)).trans (Equiv.prod_comp Fin.revPerm _).symm))
  have := map_mul_eq_one ((P.map f).rep F) (mul_inv_cancel ⟨g, m.2⟩)
  rwa [rep_eq h, rep_eq h, Gal.map_toMat, Gal.map_toMat] at this

theorem hasEigs {B : L.Base p} [B.Over F.G] {𝔤 : Ground B F} (h : Interpolation₂.HasEigs n 𝔷 𝔤) : Interpolation₂.HasEigs n 𝔷.dual 𝔤 true := by
  intro A O _ _ _ _ _ _ _ _ _ _ _ _ f Q P δ t nb sm irr
  have := Ints.isDomain p O
  obtain ⟨θ, e, k⟩ := h A O f Q P.dual _ t.dual (numbers t.1 nb) (fun i a => by rw [MonoidHom.inv_apply, ← map_inv]; exact sm _ _) fun w m i k ne =>
    (irr w m k.rev i.rev (Fin.rev_injective.ne ne.symm)).imp fun g => .imp_right (mt fun e => by
      rwa [MonoidHom.inv_apply, MonoidHom.inv_apply, Units.eq_mul_inv_iff_mul_eq, Units.inv_mul_eq_iff_eq_mul, mul_comm] at e)
  exact ⟨θ, e.dual (Ints.p_mem p O) fun g => by rw [rep_dual t.1, charpoly_antidiagReflect], k⟩

end ArtinAllFields.EF.MC.OperatorDuality
