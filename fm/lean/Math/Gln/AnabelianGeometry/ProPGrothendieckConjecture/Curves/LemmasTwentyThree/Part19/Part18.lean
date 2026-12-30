import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part19.Part17

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open Multiplicative ProPGrothendieck.CuspidalExtension ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.OrbifoldSurfaceGroup ProPGrothendieck.CurveTowers.T.B
open ProPGrothendieck.CurveTowers.A.P (Su)
open scoped Classical
variable {p : ℕ} [hp : Fact p.Prime] {Y : Su p} {γ r : ℕ} {S : CuspidalExtension.ProPSurfaceGroup p (γ + 2) (r + 1) Y.Q} {t : Y.Q →* Y.Q}
include S in
theorem exists_pairing_ne_zero_through_retraction (ct : Continuous t) (tt : ∀ y, t (t y) = t y) (cd : Nat.card {l : Y.Q →* Multiplicative (ZMod p) // Continuous l ∧ t.ker ≤ l.ker} = p ^ (γ + 2)) (U : OpenSubgroup Y.Q) (kU : t.ker ≤ U) {g k : ℕ}
    (T : CuspidalExtension.ProPSurfaceGroup p (g + 2) (k + 1) U.toSubgroup) (num : 2 * g + k + 3 = U.toSubgroup.index * (2 * γ + r + 3)) (kk : U.toSubgroup.index * (r + 1) ≤ k + 1) (tT : ∀ b, t (T.c b (ofAdd 1)).1 = 1)
    (t' : U.toSubgroup →* U.toSubgroup) (ht : ∀ x, (t' x).1 = t x) (τ : U.toSubgroup →* Multiplicative ℤ_[p]) (cτ : Continuous τ) (τc : ∀ b, τ (T.c b (ofAdd 1)) = 1) (d : U.toSubgroup) (td : t d = 1) (ud : IsUnit (τ d).toAdd) :
    ∃ χ : U.toSubgroup →* Multiplicative (ZMod p), Continuous χ ∧ (∀ d : U.toSubgroup, t d = 1 → χ d = 1) ∧
      ∑ k, (PadicInt.toZMod (τ (T.a k)).toAdd * (χ (T.b k)).toAdd - PadicInt.toZMod (τ (T.b k)).toAdd * (χ (T.a k)).toAdd) ≠ 0 := by
  obtain ⟨χ, h1, h2⟩ := exists_independent_classes_through_retraction (S := S) ct tt cd U kU T num kk
  by_contra! n
  let m : Multiplicative ℤ_[p] →* Multiplicative (ZMod p) := PadicInt.toZMod.toAddMonoidHom.toMultiplicative
  have hm : ∀ x, (m x).toAdd = PadicInt.toZMod x.toAdd := fun _ => rfl
  have lc : IsLocallyConstant (m.comp τ) := let ⟨_, a, b⟩ := exists_locallyConstant_character_toZMod τ cτ; (MonoidHom.ext b : _ = m.comp τ) ▸ a
  have χt : ∀ j x, χ j (t' x) = χ j x := fun j x => by
    have := (h1 j).2 ((t' x)⁻¹ * x) (by simp [ht, tt])
    rwa [map_mul, map_inv, inv_mul_eq_one] at this
  have χc : ∀ j b, χ j (T.c b (ofAdd 1)) = 1 := fun j b => (h1 j).2 _ (tT b)
  let σ : Fin (k + 2 * g + 2 + 2) ≃ Fin k ⊕ Fin (g + 2) ⊕ Fin (g + 2) := Fintype.equivOfCardEq (by simp; omega)
  have uq : ∀ l l' : U.toSubgroup →* Multiplicative (ZMod p), IsLocallyConstant l → IsLocallyConstant l' → (∀ i, l (T.a i) = l' (T.a i)) → (∀ i, l (T.b i) = l' (T.b i)) → (∀ i, l (T.c i (ofAdd 1)) = 1) → (∀ i, l' (T.c i (ofAdd 1)) = 1) → l = l' :=
    fun l l' a b c d e f => (T.univ _ (.of_card (n := 1) (by simp)) _ _ 1 (by simp [CuspidalExtension.rel])).unique ⟨a, c, d, e⟩ ⟨b, fun _ => rfl, fun _ => rfl, f⟩
  let L : Option (Fin (g + 2)) → U.toSubgroup →* Multiplicative (ZMod p) := fun i => i.elim (m.comp τ) χ
  refine not_linearIndependent_of_isotropic (fun i k => (L i (T.a k)).toAdd) (fun i k => (L i (T.b k)).toAdd) ?_ (Fintype.linearIndependent_iff.2 fun c o => ?_)
  · rintro (_ | i) (_ | j)
    · simp [mul_comm]
    · exact n (χ j) (h1 j).1 (h1 j).2
    · exact neg_eq_zero.1 ((Finset.sum_neg_distrib _).symm.trans ((Finset.sum_congr rfl fun k _ => by simp [L, hm]; ring).trans (n (χ i) (h1 i).1 (h1 i).2)))
    · exact symplecticSum_eq_zero_of_kills_cusps T σ Y.odd t' (fun b => Subtype.ext ((ht _).trans (tT b))) (χ i) (χ j) (h1 i).1 (h1 j).1 (χt i) (χt j)
  have : ∀ x, ∑ i, c i * (L i x).toAdd = 0 := fun x => by
    have k : ∀ x, ((∏ i, L i ^ (c i).val) x).toAdd = ∑ i, c i * (L i x).toAdd := fun x => by simp [toAdd_prod]
    rw [← k, uq (∏ i, L i ^ (c i).val) 1 (Finset.prod_induction _ (fun f : U.toSubgroup →* Multiplicative (ZMod p) => IsLocallyConstant f) (fun _ _ a b => a.mul b) (.const 1) fun i _ => IsLocallyConstant.comp (f := L i)
      (by cases i; exacts [lc, (IsLocallyConstant.iff_continuous _).2 (h1 _).1]) (· ^ (c i).val)) (.const 1) (fun j => toAdd.injective ((k _).trans (by simpa using congrFun o (.inl j))))
      (fun j => toAdd.injective ((k _).trans (by simpa using congrFun o (.inr j)))) (fun j => toAdd.injective ((k _).trans (by simp [L, τc, χc]))) fun _ => rfl]; rfl
  have c0 : c none = 0 := by
    have := this d
    simp only [Fintype.sum_option, L, Option.elim, (h1 _).2 d td, toAdd_one, mul_zero, Finset.sum_const_zero, add_zero] at this
    exact (mul_eq_zero.1 this).resolve_right (ud.map PadicInt.toZMod).ne_zero
  have c1 := h2 (fun j => c (some j)) fun x => by simpa [Fintype.sum_option, c0, L] using this x
  exact Option.forall.2 ⟨c0, congrFun c1⟩
end ProPGrothendieck.CurveTowers.W
