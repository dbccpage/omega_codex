import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.WeightOneCharacters.ThreeCuspCrossedHomomorphism

namespace AbsoluteGrothendieck.PuncturedLineGroup.WeightOneCharacters
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.LocalLinesDensityOne.MarkedKummerTheory
noncomputable section

variable {p : ℕ} [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F] {M : ℕ+} {l : F → ZMod M}

omit [TopologicalSpace F] in
theorem tw_lam {η : Qb p} (hη : IsPrimitiveRoot η (M : ℕ)) (ha : ∀ u v : F, l (u * v) = l u + l v) :
    ∃ lam : F →* (Qb p)ˣ, (∀ f : F, (lam f : Qb p) = η ^ (l f).val) ∧
      ∀ f : F, (lam⁻¹ f : Qb p) = η ^ (- l f).val := by
  have h1 : ∀ a : ZMod M, η ^ a.val * η ^ (-a).val = 1 := fun a => by
    rw [← primitiveRoot_pow_val_add₆ hη, add_neg_cancel, ZMod.val_zero, pow_zero]
  refine ⟨MonoidHom.mk' (fun f => ⟨η ^ (l f).val, η ^ (- l f).val, h1 _, by rw [mul_comm, h1]⟩)
    fun u v => Units.ext ?_, fun _ => rfl, fun _ => rfl⟩
  show η ^ (l (u * v)).val = η ^ (l u).val * η ^ (l v).val
  rw [ha, primitiveRoot_pow_val_add₆ hη]

theorem isCuspidalEigenHom_of_crossedHom {n : ℕ} (x : Fin n → F) (U : Subgroup F) (ha : ∀ u v : F, l (u * v) = l u + l v)
    (hU : ∀ u ∈ U, l u = 0) {ζ : ℂ_[p]} {lam : F →* (Qb p)ˣ}
    (hl : ∀ f : F, algebraMap (Qb p) ℂ_[p] (lam f : Qb p) = ζ ^ (l f).val) {w : F → ℂ_[p]} (wc : Continuous w)
    (wm : ∀ u v : F, w (u * v) = w u + ζ ^ (l u).val * w v) (wx : ∀ c : Fin n, w (x c ^ (M : ℕ)) = 0)
    (w0 : ∃ u ∈ U, w u ≠ 0) : IsCuspidalEigenHom p x U lam w := by
  let L : F →* Multiplicative (ZMod M) := MonoidHom.mk' (fun u => Multiplicative.ofAdd (l u)) fun u v => by
    rw [ha]; rfl
  have lc : ∀ f u : F, l (f * u * f⁻¹) = l u := fun f u => by
    show (L _).toAdd = (L _).toAdd
    rw [map_mul L, map_mul L, map_inv L, mul_inv_cancel_comm]
  have lp : ∀ (u : F) (a : ℕ), l (u ^ a) = a • l u := fun u a => by
    show (L _).toAdd = a • (L _).toAdd
    rw [map_pow, toAdd_pow]
  have wa : ∀ u v : F, l u = 0 → w (u * v) = w u + w v := fun u v h => by
    rw [wm, h, ZMod.val_zero, pow_zero, one_mul]
  have wj : ∀ f u : F, l u = 0 → w (f * u * f⁻¹) = ζ ^ (l f).val * w u := fun f u h => by
    have e := wa (f * u * f⁻¹) f ((lc f u).trans h)
    rw [inv_mul_cancel_right, wm] at e
    linear_combination -e
  have wp : ∀ (u : F) (a : ℕ), l u = 0 → w (u ^ a) = a * w u := fun u a h => by
    induction a with
    | zero =>
      have e := wa 1 1 (by simpa using lp 1 0)
      rw [one_mul] at e
      simpa using left_eq_add.1 e
    | succ a ih => rw [pow_succ', wa _ _ h, ih]; push_cast; ring
  refine ⟨w0, wc.continuousOn, fun u hu v _ => wa u v (hU u hu), fun c f a h => ?_,
    fun f u hu => by rw [hl, wj f u (hU u hu)]⟩
  have h1 : l (x c ^ a) = 0 := (lc f _).symm.trans (hU _ h)
  have h2 := wp _ (M : ℕ) h1
  rw [← pow_mul, mul_comm a, pow_mul, wp _ a (by rw [lp]; simp), wx, mul_zero] at h2
  rw [wj f _ h1, (mul_eq_zero.1 h2.symm).resolve_left (Nat.cast_ne_zero.2 M.ne_zero), mul_zero]

theorem tw_sum {m : ℕ} (G : Fin (m + 3) → ℕ) (h : ∀ c : Fin (m + 3), 3 ≤ c.val → G c = 0) :
    ∑ c : Fin (m + 3), G c = G 0 + G 1 + G 2 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Finset.sum_eq_zero fun i _ => h _ (by simp only [Fin.val_succ]; omega), add_zero]
  exact (add_assoc _ _ _).symm

theorem tw_tri {m : ℕ} (a : Fin (m + 3) → ZMod M) (h : ∀ c : Fin (m + 3), 3 ≤ c.val → a c = 0)
    (hs : ∑ c : Fin (m + 3), (a c).val = 2 * (M : ℕ)) :
    (∀ c : Fin (m + 3), a c = 0 ↔ 3 ≤ c.val) ∧ ∑ c : Fin (m + 2), (- a c.castSucc).val ≤ (M : ℕ) := by
  rw [tw_sum _ fun c hc => by rw [h c hc, ZMod.val_zero]] at hs
  have b0 := ZMod.val_lt (a 0)
  have b1 := ZMod.val_lt (a 1)
  have b2 := ZMod.val_lt (a 2)
  have n0 : a 0 ≠ 0 := fun e => by rw [e, ZMod.val_zero] at hs; omega
  have n1 : a 1 ≠ 0 := fun e => by rw [e, ZMod.val_zero] at hs; omega
  have n2 : a 2 ≠ 0 := fun e => by rw [e, ZMod.val_zero] at hs; omega
  refine ⟨fun c => ⟨fun e => ?_, h c⟩, ?_⟩
  · by_contra hc
    have : c = 0 ∨ c = 1 ∨ c = 2 := by
      simp only [Fin.ext_iff]
      show c.val = 0 ∨ c.val = 1 ∨ c.val = 2
      omega
    rcases this with rfl | rfl | rfl <;> contradiction
  · have e := tw_sum (fun c : Fin (m + 3) => (- a c).val) fun c hc => by rw [h c hc, neg_zero, ZMod.val_zero]
    rw [Fin.sum_univ_castSucc] at e
    simp only [ZMod.neg_val (a 0), ZMod.neg_val (a 1), ZMod.neg_val (a 2), if_neg n0, if_neg n1, if_neg n2] at e
    omega

end
end AbsoluteGrothendieck.PuncturedLineGroup.WeightOneCharacters
