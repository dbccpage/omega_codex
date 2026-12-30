import Gln.AnabelianGeometry.PadicSection.Index.Statements
import Gln.AnabelianGeometry.PadicSection.Index.Action
import Gln.AnabelianGeometry.PadicSection.Index.Devissage
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PicardTorsionPairing.TorsionPoints.CharZeroCountTheorem
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PicardTorsionPairing.FunctionFieldMaps.Top
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PicardTorsionPairing.Norm.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PicardTorsionPairing.Reciprocity.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PicardTorsionPairing.DivisorClasses.Top

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Index
open AbsoluteGrothendieck.CurvePicardCorrespondences AbsoluteGrothendieck.PicTorsionPairing
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (gen)

variable {p : ℕ} [Fact p.Prime] {Y : Cv (PadicAlgCl p)}

variable (Y) in
theorem exists_isWeilPairing : ∃ e, IsWeilPairing (Y := Y) e :=
  (divisorClasses_lemma1 (reciprocity_of_norm norm_divisor_and_values) (PadicAlgCl p) Y).imp fun _ h => ⟨h.1, h.2.1, h.2.2⟩

namespace Devissage
variable {e : ℕ → J Y → J Y → PadicAlgCl p} (he : IsWeilPairing e)
include he

theorem weilPairing_add_right {N : ℕ} (hN : 1 ≤ N) {x y y' : J Y} (hx : N • x = 0) (hy : N • y = 0)
    (hy' : N • y' = 0) : e N x (y + y') = e N x y * e N x y' := by
  have h (w : J Y) (hw : N • w = 0) : e N x w = (e N w x)⁻¹ :=
    eq_inv_of_mul_eq_one_left (he.pair.skew N x w hN hx hw)
  rw [h y hy, h y' hy', h (y + y') (by rw [smul_add, hy, hy', add_zero]),
    he.pair.add N y y' x hN hy hy' hx, mul_inv]

theorem weilPairing_nondegenerate {n : ℕ} (hn : n.Prime) (r : ℕ) {y : J Y} (hy : n ^ r • y = 0)
    (h : ∀ x, n ^ r • x = 0 → e (n ^ r) y x = 1) : y = 0 := by
  induction r with
  | zero => simpa using hy
  | succ r ih =>
    have hr : 1 ≤ n ^ r := Nat.one_le_pow _ _ hn.pos
    have hy' : n ^ r • y = 0 := by
      by_contra hne
      obtain ⟨x, ζ, hx, hζ, hζ1⟩ := functionFieldMaps_lemma1 norm_divisor_and_values (reciprocity_of_norm norm_divisor_and_values) (PadicAlgCl p) n hn
        (Nat.cast_ne_zero.2 hn.ne_zero) (fun Z => picZeroDivisibleCharZero_holds _ Z n hn.pos) Y _ hne
        (by rwa [smul_smul, ← pow_succ'])
      refine hζ1 ?_
      rw [← he.eq _ _ _ _ hn.pos hζ, ← he.pair.lev (n ^ r) n y x hr hn.pos hy hx]
      exact h x (by rw [pow_succ, mul_smul, hx, smul_zero])
    refine ih hy' fun x hx => ?_
    obtain ⟨w, rfl⟩ := picZeroDivisibleCharZero_holds _ Y n hn.pos x
    have hw : n ^ (r + 1) • w = 0 := by rwa [pow_succ, mul_smul]
    have h1 := he.pair.skew _ y w (Nat.one_le_pow _ _ hn.pos) hy hw
    rw [h w hw, one_mul, pow_succ', he.pair.lev n _ w y hn.pos hr (by rwa [← pow_succ']) hy'] at h1
    simpa [h1] using he.pair.skew _ y _ hr hy' hx

end Devissage

open Devissage in
theorem GaloisModel.tateBound (M : GaloisModel Y) {n : ℕ} (hn : n.Prime)
    (h : HilbertSymbolBound p n) : M.TateBound n := by
  rintro r e Z he ⟨⟨ζ, hζ, hfix⟩, hU⟩ hZ hO
  have := Fact.mk hn
  have hr : 1 ≤ n ^ r := Nat.one_le_pow _ _ hn.pos
  obtain ⟨A, hA⟩ : ∃ A : AddSubgroup (J Y), ∀ x, x ∈ A ↔ n ^ r • x = 0 :=
    ⟨(nsmulAddMonoidHom (n ^ r)).ker, fun _ => Iff.rfl⟩
  have ht (x : A) : n ^ r • x.1 = 0 := (hA _).1 x.2
  have hcard : Nat.card A = (n ^ r) ^ (2 * gen (PadicAlgCl p) Y.F) :=
    (Nat.card_congr (Equiv.subtypeEquivRight hA)).trans
      (picZeroTorsionCountCharZero_holds _ Y _ (n ^ r) AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.isRiemannGenus_genus (Nat.cast_ne_zero.2 (by omega)))
  have : Finite A := Nat.finite_of_card_ne_zero (hcard ▸ pow_ne_zero _ (by omega))
  let _ : DistribMulAction M.Γ A :=
    { smul := fun γ x => ⟨aJ (M.ρ γ) x, by rw [hA, ← map_nsmul, ht, map_zero]⟩
      one_smul := fun x => Subtype.ext (M.galoisAction_divisorClass_one x)
      mul_smul := fun γ δ x => Subtype.ext (M.galoisAction_divisorClass_mul γ δ x)
      smul_zero := fun γ => Subtype.ext (map_zero (aJ (M.ρ γ)))
      smul_add := fun γ x y => Subtype.ext (map_add (aJ (M.ρ γ)) x.1 y.1) }
  have hskew (x y : A) := he.pair.skew _ _ _ hr (ht x) (ht y)
  let I : Isotropic M.Γ A Z :=
    { e := fun x y => e (n ^ r) x y
      ne_zero := fun x y => left_ne_zero_of_mul_eq_one (hskew x y)
      add_left := fun x x' y => he.pair.add _ _ _ _ hr (ht x) (ht x') (ht y)
      add_right := fun x y y' => weilPairing_add_right he hr (ht x) (ht y) (ht y')
      equivariant := fun γ x y => he.equivariant _ _ (M.semi γ) _ _ _ hr (ht x) (ht y)
      z := .mk' (fun u σ => ⟨u.1 σ, (hA _).2 ((hZ _ u.2).torsion σ)⟩) fun _ _ => rfl
      locallyConstant := fun u => .desc _ Subtype.val (hZ _ u.2).locallyConstant Subtype.val_injective
      cocycle := fun u σ τ => Subtype.ext ((hZ _ u.2).map_mul σ τ)
      orthogonal := fun u v => hO _ u.2 _ v.2 }
  obtain ⟨hfin, hle⟩ := I.card_sq_le h M.isOpen hζ hfix (r := r) (fun x => Subtype.ext (ht x))
    (fun γ => (hU γ).imp fun m hm x => Subtype.ext (hm x (ht x)))
    (fun u v huv => Subtype.ext (funext fun σ => congrArg Subtype.val (congrFun huv σ)))
    fun y hy => Subtype.ext <| weilPairing_nondegenerate he hn r (ht y) fun x hx => by
      have h1 : e (n ^ r) x y = 1 := hy ⟨x, (hA x).2 hx⟩
      simpa [h1] using hskew y ⟨x, (hA x).2 hx⟩
  refine ⟨hfin, (Nat.pow_le_pow_iff_left two_ne_zero).1 (hle.trans_eq ?_)⟩
  rw [hcard]
  ring

end MainClauses.AnabelianReciprocity.PadicSection.Index
