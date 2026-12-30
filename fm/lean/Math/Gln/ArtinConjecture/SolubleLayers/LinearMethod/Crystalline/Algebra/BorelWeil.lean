import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Algebra.BorelWeilInduction
namespace ArtinSoluble.L.Crys
open IsLocalRing
variable {A β : Type} [CommRing A] [Algebra ℚ A] [IsLocalRing A] [IsArtinianRing A] [Fintype β] [DecidableEq β] {a : β → ℕ}

def segre (m : Matrix (Σ b, Fin (2 * a b)) (Σ b, Fin (2 * a b)) A) (w : ∀ k : Σ b, Fin (a b), Fin (2 * a k.1) → A)
    (x : (Σ b, Fin (a b)) → Σ b, Fin (2 * a b)) : A := (Matrix.of fun l k : Σ b, Fin (a b) => ∑ j, m (x l) ⟨k.1, j⟩ * w k j).det

theorem borelWeil (ha : ∀ b, 2 ≤ a b)
    (y : MultilinearMap A (fun k : Σ b, Fin (a b) => Fin (2 * a k.1) → A) (((Σ b, Fin (a b)) → Σ b, Fin (2 * a b)) → A))
    (alt : ∀ (w : ∀ k : Σ b, Fin (a b), Fin (2 * a k.1) → A) b k l, k ≠ l → w ⟨b, k⟩ = w ⟨b, l⟩ → y w = 0)
    (res : ∀ w x, y w x - segre 1 w x ∈ maximalIdeal A)
    (dec : ∀ w, (∃ x, IsUnit (y w x)) → ∃ N : Matrix (Σ b, Fin (2 * a b)) (Σ b, Fin (a b)) A, ∀ x, y w x = (N.submatrix x id).det) :
    ∃ (u : Aˣ) (m : Matrix _ _ A), m.map (residue A) = 1 ∧ ∀ w x, y w x = u * segre m w x := by
  let rs : ((Σ b, Fin (a b)) → (Σ b, Fin (2 * a b)) → ℤ) → ∀ k : Σ b, Fin (a b), Fin (2 * a k.1) → A := fun w k j => w k ⟨k.1, j⟩
  have upd : ∀ w k v, rs (Function.update w k v) = Function.update (rs w) k fun j => (v ⟨k.1, j⟩ : A) := fun w k v => by
    ext1 t; by_cases h : t = k
    · subst h; simp [rs]
    · simp [rs, h]
  have lin : ∀ w k v v' (α : ℤ) x, y (rs (Function.update w k (v + α • v'))) x =
      y (rs (Function.update w k v)) x + α * y (rs (Function.update w k v')) x := fun w k v v' α x => by
    rw [upd, upd, upd, show (fun j => ((v + α • v') ⟨k.1, j⟩ : A)) = (fun j => (v ⟨k.1, j⟩ : A)) + (α : A) • fun j => (v' ⟨k.1, j⟩ : A)
      by ext; simp, y.map_update_add, y.map_update_smul]; rfl
  have alt' : ∀ w k l, k ≠ l → k.1 = l.1 → w k = w l → y (rs w) = 0 := by
    rintro w ⟨b, k⟩ ⟨b', l⟩ kl (rfl : b = b') e
    exact alt _ b k l (by simpa using kl) (by simp [rs, e])
  have seg : ∀ m (w : (Σ b, Fin (a b)) → (Σ b, Fin (2 * a b)) → ℤ), (∀ k h, h.1 ≠ k.1 → w k h = 0) → ∀ x, segre m (rs w) x = BorelWeil₂.lin 1 m w x := fun m w hw x => by
    rw [BorelWeil₂.lin, one_mul, segre]; congr 2; ext l k
    rw [Fintype.sum_sigma, Fintype.sum_eq_single k.1]
    exact fun b hb => Finset.sum_eq_zero fun j _ => by simp [hw k ⟨b, j⟩ hb]
  have res' : ∀ w : (Σ b, Fin (a b)) → (Σ b, Fin (2 * a b)) → ℤ, (∀ k h, h.1 ≠ k.1 → w k h = 0) → ∀ x, y (rs w) x - BorelWeil₂.pl w x ∈ maximalIdeal A := fun w hw x => by
    have := add_mem (res (rs w) x) ((BorelWeil₂.good_lin (bK := Sigma.fst) (bH := Sigma.fst) (𝔪 := maximalIdeal A) (u := 1) (m := 1)
      (by simp) (by simp)).res w hw x)
    rwa [seg _ _ hw, sub_add_sub_cancel] at this
  have un : ∀ u : A, u - 1 ∈ maximalIdeal A → IsUnit u := fun u h =>
    isUnit_of_mem_nonunits_one_sub_self u (by rw [← neg_sub]; exact neg_mem h)
  have G : BorelWeil₂.Good Sigma.fst Sigma.fst (maximalIdeal A) fun w => y (rs w) := by
    refine ⟨lin, fun w k l kl e x => ?_, res', fun w hw x e => ?_⟩
    · have z := fun v => congrFun (alt' (Function.update (Function.update w l v) k v) k l kl e (by simp [kl.symm])) x
      have h := z (w k + (1 : ℤ) • w l)
      rw [lin, Function.update_comm kl.symm, Function.update_comm kl.symm, lin, lin] at h
      simp only [Function.update_comm kl, z] at h
      simp only [Function.update_eq_self, Pi.zero_apply, Int.cast_one] at h
      rw [Equiv.comp_swap_eq_update]; linear_combination h
    · obtain ⟨N, h⟩ := dec (rs w) ⟨x, un _ (by simpa only [e, Int.cast_one] using res' w hw x)⟩
      exact ⟨1, N, fun x => by rw [one_mul, h]⟩
  obtain ⟨n, hn⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := A)
  rw [jacobson_eq_maximalIdeal _ bot_ne_top] at hn
  obtain ⟨u, m, hu, hm, h⟩ := BorelWeil₂.solve n (by simpa only [map_ofNat] using (two_ne_zero (α := ℚ)).isUnit.map (algebraMap ℚ A))
    (by rw [pow_succ, hn]; simp) G
  refine ⟨(un u hu).unit, m, ?_, fun w x => ?_⟩
  · rw [← Matrix.map_one (residue A) (map_zero _) (map_one _)]; ext i j; exact Ideal.Quotient.eq.2 (hm i j)
  let g : MultilinearMap A (fun k : Σ b, Fin (a b) => Fin (2 * a k.1) → A) A :=
    (Matrix.detRowAlternating (n := Σ b, Fin (a b)) (R := A)).toMultilinearMap.compLinearMap
      fun k => Matrix.mulVecLin (Matrix.of fun l j => m (x l) ⟨k.1, j⟩)
  have hg : ∀ w, g w = segre m w x := fun w => by rw [segre, ← Matrix.det_transpose]; rfl
  suffices e : (LinearMap.proj x).compMultilinearMap y = u • g by simpa [hg] using DFunLike.congr_fun e w
  refine Module.Basis.ext_multilinear (fun k => Pi.basisFun A _) fun v => ?_
  let s : (Σ b, Fin (a b)) → Σ b, Fin (2 * a b) := fun k => ⟨k.1, v k⟩
  rw [show (fun k => Pi.basisFun A _ (v k)) = rs (BorelWeil₂.fr s) by ext k j; simp [rs, BorelWeil₂.fr, s, Pi.single_apply]]
  change y _ x = u * g _
  rw [hg, seg _ _ (fun k h e => Pi.single_eq_of_ne (by rintro rfl; exact e rfl) _), BorelWeil₂.lin_fr, one_mul]
  by_cases inj : Function.Injective s
  · simpa [sub_eq_zero, BorelWeil₂.lin_fr] using h s ⟨inj, fun _ => rfl⟩ x
  obtain ⟨k, l, e, kl⟩ := Function.not_injective_iff.1 inj
  rw [alt' _ k l kl (congrArg Sigma.fst e :) (by simp only [BorelWeil₂.fr]; rw [e]), Matrix.det_zero_of_column_eq kl (by simp [e])]; simp

end ArtinSoluble.L.Crys
