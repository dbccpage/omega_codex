import Gln.AnabelianGeometry.Foundations.Curves.Nets.BihomogeneousZeros
import Gln.AnabelianGeometry.Foundations.Curves.PlaneNets.AffinePrimeFactor
import Gln.AnabelianGeometry.Foundations.Curves.PlaneNets.IndependentVectors

namespace PadicSections
namespace G

open MvPolynomial

theorem componentOnLineProdLine_holds (k : Type) [Field k] [IsAlgClosed k] : ComponentOnLineProdLine k := by
  intro l H T Bad p hl hH hT hBad _ hp hpp hTH
  by_contra hcon
  simp only [not_or, not_forall] at hcon
  obtain ⟨⟨h, hTm, hh⟩, ⟨s2, hs2, hH2⟩, ⟨s1, hs1, hH1⟩⟩ := hcon
  unfold ProductFormVanishesAt at hpp hh hH1 hH2
  unfold PlanePointOnLine at hp hs1 hs2
  set u := p.rep with hu_def
  have hu : u ≠ 0 := p.rep_nonzero
  have hm1 : ∀ t : k, s1.rep ≠ t • u := by
    intro t ht
    have ht0 : t ≠ 0 := by
      rintro rfl
      exact s1.rep_nonzero (by rw [ht, zero_smul])
    apply hH1
    rw [ht]
    have := (eval_sumElim_smul_eq_zero_iff H hH t 1 ht0 one_ne_zero u u).2 hpp
    rwa [one_smul] at this
  have hm2 : ∀ t : k, s2.rep ≠ t • u := by
    intro t ht
    have ht0 : t ≠ 0 := by
      rintro rfl
      exact s2.rep_nonzero (by rw [ht, zero_smul])
    apply hH2
    rw [ht]
    have := (eval_sumElim_smul_eq_zero_iff H hH 1 t one_ne_zero ht0 u u).2 hpp
    rwa [one_smul] at this
  let e1 : k → Fin 3 → k := fun a => u + a • (s1.rep - u)
  let e2 : k → Fin 3 → k := fun a => u + a • (s2.rep - u)
  have ne1 : ∀ a, e1 a ≠ 0 := by
    intro a ha
    have := eq_zero_of_smul_add_smul_of_not_multiple u s1.rep hu hm1 (1 - a) a (by
      funext i
      have := congrFun ha i
      simp only [e1, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
        Pi.zero_apply] at this ⊢
      linear_combination this)
    exact one_ne_zero (by linear_combination this.1 + this.2)
  have ne2 : ∀ a, e2 a ≠ 0 := by
    intro a ha
    have := eq_zero_of_smul_add_smul_of_not_multiple u s2.rep hu hm2 (1 - a) a (by
      funext i
      have := congrFun ha i
      simp only [e2, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
        Pi.zero_apply] at this ⊢
      linear_combination this)
    exact one_ne_zero (by linear_combination this.1 + this.2)
  have inj1 : Function.Injective (fun a => Projectivization.mk k (e1 a) (ne1 a)) := by
    intro a a' haa
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff k _ _ _ _).1 haa
    have := eq_zero_of_smul_add_smul_of_not_multiple u s1.rep hu hm1 ((c : k) - c * a' - 1 + a) (c * a' - a) (by
      funext i
      have := congrFun hc i
      simp only [e1, Units.smul_def, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
        Pi.zero_apply] at this ⊢
      linear_combination this)
    have hc1 : (c : k) = 1 := by linear_combination this.1 + this.2
    linear_combination -this.2 + a' * hc1
  have inj2 : Function.Injective (fun a => Projectivization.mk k (e2 a) (ne2 a)) := by
    intro a a' haa
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff k _ _ _ _).1 haa
    have := eq_zero_of_smul_add_smul_of_not_multiple u s2.rep hu hm2 ((c : k) - c * a' - 1 + a) (c * a' - a) (by
      funext i
      have := congrFun hc i
      simp only [e2, Units.smul_def, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
        Pi.zero_apply] at this ⊢
      linear_combination this)
    have hc1 : (c : k) = 1 := by linear_combination this.1 + this.2
    linear_combination -this.2 + a' * hc1
  have on1 : ∀ a, PlanePointOnLine l (Projectivization.mk k (e1 a) (ne1 a)) := by
    intro a
    obtain ⟨c, -, hc⟩ := exists_projectivization_rep_mk_eq_smul (e1 a) (ne1 a)
    unfold PlanePointOnLine
    rw [hc]
    simp [e1, hp, hs1]
  have on2 : ∀ a, PlanePointOnLine l (Projectivization.mk k (e2 a) (ne2 a)) := by
    intro a
    obtain ⟨c, -, hc⟩ := exists_projectivization_rep_mk_eq_smul (e2 a) (ne2 a)
    unfold PlanePointOnLine
    rw [hc]
    simp [e2, hp, hs2]
  have hA : {a : k | Projectivization.mk k (e1 a) (ne1 a) ∈ Bad}.Finite :=
    hBad.preimage (fun _ _ _ _ h => inj1 h)
  have hB : {a : k | Projectivization.mk k (e2 a) (ne2 a) ∈ Bad}.Finite :=
    hBad.preimage (fun _ _ _ _ h => inj2 h)
  let φ : Fin 3 ⊕ Fin 3 → MvPolynomial (Fin 2) k :=
    Sum.elim (fun j => C (u j) + X 0 * C (s1.rep j - u j))
      (fun j => C (u j) + X 1 * C (s2.rep j - u j))
  have evb : ∀ (F : MvPolynomial (Fin 3 ⊕ Fin 3) k) (x : Fin 2 → k),
      eval x (bind₁ φ F) = eval (Sum.elim (e1 (x 0)) (e2 (x 1))) F := by
    intro F x
    have : eval x (bind₁ φ F) = eval (fun i => eval x (φ i)) F := aeval_bind₁ x φ F
    have hf : (fun i => eval x (φ i)) = Sum.elim (e1 (x 0)) (e2 (x 1)) := by
      funext i
      cases i <;> simp [φ, e1, e2]
    rw [this, hf]
  have e10 : e1 0 = u := by simp [e1]
  have e20 : e2 0 = u := by simp [e2]
  have e11 : e1 1 = s1.rep := by simp [e1]
  have e21 : e2 1 = s2.rep := by simp [e2]
  have key := eval_zero_eq_zero_of_affine_zeros_subset (bind₁ φ H) (bind₁ φ h) hA.toFinset hB.toFinset
    (by rw [evb]; simpa [e10, e20] using hpp)
    (by
      rw [evb]
      have h1 : (![1, 0] : Fin 2 → k) 0 = 1 := rfl
      have h2 : (![1, 0] : Fin 2 → k) 1 = 0 := rfl
      rw [h1, h2, e11, e20]
      exact hH1)
    (by
      rw [evb]
      have h1 : (![0, 1] : Fin 2 → k) 0 = 0 := rfl
      have h2 : (![0, 1] : Fin 2 → k) 1 = 1 := rfl
      rw [h1, h2, e10, e21]
      exact hH2)
    (by
      intro v hv hA' hB'
      rw [evb] at hv ⊢
      have hz : ProductFormVanishesAt H (Projectivization.mk k (e1 (v 0)) (ne1 _))
          (Projectivization.mk k (e2 (v 1)) (ne2 _)) := (productFormVanishesAt_mk_iff H hH _ _ _ _).2 hv
      have hsb : Projectivization.mk k (e1 (v 0)) (ne1 _) ∉ Bad :=
        fun hb => hA' (hA.mem_toFinset.2 hb)
      have hsb' : Projectivization.mk k (e2 (v 1)) (ne2 _) ∉ Bad :=
        fun hb => hB' (hB.mem_toFinset.2 hb)
      exact (productFormVanishesAt_mk_iff h (hT h hTm) _ _ _ _).1 (hTH _ _ (on1 _) (on2 _) hsb hsb' hz h hTm))
  apply hh
  rw [evb] at key
  simpa [e10, e20] using key

end G
end PadicSections
