import Gln.ArtinConjecture.GaloisFields.PadicGroups.DeepLevelTestFunctions.ColumnSupport
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Matrix Filter
open scoped Classical Topology
noncomputable section
namespace ArtinGaloisProofs.a5_avg
open ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.WhittakerUnipotentIntegral₂
variable {x : LocalCorrespondence.LF} {n : ℕ}

def IsUpperUnitriangularElement₂ (u : x.G n) : Prop := u.val.BlockTriangular id ∧ ∀ i, u.val i i = 1

theorem IsUpperUnitriangularElement₂.mul {u v : x.G n} (hu : IsUpperUnitriangularElement₂ u) (hv : IsUpperUnitriangularElement₂ v) : IsUpperUnitriangularElement₂ (u * v) := by
  refine ⟨by rw [Units.val_mul]; exact hu.1.mul hv.1, fun i => ?_⟩
  rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single i, hu.2, hv.2, one_mul]
  · intro t _ ht
    rcases lt_or_gt_of_ne ht with h | h
    · rw [hu.1 h, zero_mul]
    · rw [hv.1 h, mul_zero]
  · simp

theorem isUpperUnitriangularElement_one : IsUpperUnitriangularElement₂ (1 : x.G n) := ⟨by simpa using Matrix.blockTriangular_one, by simp⟩

theorem Near.one {r : ℝ} (hr : 0 ≤ r) : Near (1 : x.G n) r := fun i k => by simpa using hr

theorem step (D : LocalCorrespondence.Ms x) {σ : LocalCorrespondence.Irr x n} {V : x.G n → ℂ} (hV : V ∈ σ.Wh D.ψ⁻¹) {t0 : x.K} (ht : D.ψ t0 ≠ 1)
    (hq : 0 < (x.q : ℝ)) (j i : Fin n) (hij : i.val + 1 = j.val) (M : ℕ) {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1)
    (hI : Inv V δ) (hd : ‖t0‖ / (x.q : ℝ) ^ M ≤ δ) (g : x.G n) (hg : Q j.val g) (h : colAvg D j M V g ≠ 0) :
    ∃ u g₂ k : x.G n, g = u * g₂ * k ∧ IsUpperUnitriangularElement₂ u ∧ Near k δ ∧ Q i.val g₂ ∧ V g₂ ≠ 0 := by
  obtain ⟨hVg, hrow⟩ := col_supp D hV ht hq j i hij M g hg h
  let w : Fin n → x.K := fun c => if i < c then g.val i c else 0
  let U : Matrix (Fin n) (Fin n) x.K := Matrix.of fun a c =>
    (1 : Matrix (Fin n) (Fin n) x.K) a c + if a = i then w c else 0
  let K : Matrix (Fin n) (Fin n) x.K := Matrix.of fun a c =>
    if a = i then (if i < c then 0 else g.val i c) else (1 : Matrix (Fin n) (Fin n) x.K) a c
  have near : ∀ a c, ‖(K - 1) a c‖ ≤ δ := fun a c => by
    rw [Matrix.sub_apply]
    simp only [K, Matrix.of_apply]
    split_ifs with ha hc
    · subst ha; rw [Matrix.one_apply_ne hc.ne, sub_zero, norm_zero]; exact h0
    · subst ha
      rw [norm_sub_rev]
      refine (hrow c ?_).trans hd
      have : c.val ≤ a.val := not_lt.1 hc
      omega
    · rw [sub_self, norm_zero]; exact h0
  have Kd : ∀ a, K a a ≠ 0 := fun a e => by
    have := near a a
    rw [Matrix.sub_apply, e, Matrix.one_apply_eq, zero_sub, norm_neg, norm_one] at this
    linarith
  have Kt : K.BlockTriangular OrderDual.toDual := fun a c (hac : a < c) => by
    simp only [K, Matrix.of_apply]
    split_ifs with ha hc
    · rfl
    · exact absurd (ha ▸ hac) hc
    · exact Matrix.one_apply_ne hac.ne
  have Kdet : K.det ≠ 0 := by
    rw [Matrix.det_of_lowerTriangular K Kt]; exact Finset.prod_ne_zero_iff.2 fun a _ => Kd a
  have Ut : U.BlockTriangular id := fun a c (hac : c < a) => by
    simp only [U, w, Matrix.of_apply, Matrix.one_apply_ne hac.ne']
    split_ifs with ha hc
    · exact absurd (ha ▸ hac) (lt_asymm hc)
    all_goals simp
  have Ud : ∀ a, U a a = 1 := fun a => by
    simp only [U, w, Matrix.of_apply, Matrix.one_apply_eq]
    split_ifs with ha hc
    · exact absurd hc (by rw [ha]; exact lt_irrefl i)
    all_goals simp
  have Udet : U.det ≠ 0 := by rw [Matrix.det_of_upperTriangular Ut]; simp [Ud]
  let u : x.G n := GeneralLinearGroup.mkOfDetNeZero U Udet
  let k : x.G n := GeneralLinearGroup.mkOfDetNeZero K Kdet
  have uv : u.val = U := rfl
  have kv : k.val = K := rfl
  have hu : IsUpperUnitriangularElement₂ u := ⟨Ut, Ud⟩
  have hk : Near k δ := near
  refine ⟨u, u⁻¹ * g * k⁻¹, k, by group, hu, hk, ?_, ?_⟩
  · set X : x.G n := u⁻¹ * g with hX
    have gX : g.val = U * X.val := by rw [← uv, ← Units.val_mul, hX, mul_inv_cancel_left]
    have big : ∀ a : Fin n, i < a → ∀ c, X.val a c = (1 : Matrix (Fin n) (Fin n) x.K) a c := fun a ha c => by
      rw [← hg a (by have : i.val < a.val := ha; omega) c, gX, Matrix.mul_apply, Finset.sum_eq_single a]
      · simp [U, ha.ne']
      · intro t _ ht
        simp [U, ha.ne', Matrix.one_apply_ne ht.symm]
      · simp
    have eq : ∀ a : Fin n, i ≤ a → ∀ c, X.val a c = K a c := fun a ha c => by
      rcases ha.lt_or_eq with ha | ha
      · rw [big a ha c]; simp [K, ha.ne']
      subst ha
      have e : g.val i c = X.val i c + w c := by
        conv_lhs => rw [gX, Matrix.mul_apply]
        simp only [U, Matrix.of_apply, add_mul, Finset.sum_add_distrib, if_true]
        congr 1
        · simp [Matrix.one_apply]
        · rw [Finset.sum_eq_single c]
          · by_cases hc : i < c
            · rw [big c hc c, Matrix.one_apply_eq, mul_one]
            · simp [w, hc]
          · intro t _ htc
            by_cases hc : i < t
            · rw [big t hc c, Matrix.one_apply_ne htc, mul_zero]
            · simp [w, hc]
          · simp
      simp only [K, Matrix.of_apply, if_true]
      by_cases hc : i < c
      · rw [if_pos hc]; simpa [w, hc] using e
      · rw [if_neg hc, e]; simp [w, hc]
    intro a ha c
    rw [show u⁻¹ * g * k⁻¹ = X * k⁻¹ from rfl, Units.val_mul, Matrix.mul_apply]
    simp only [eq a ha]
    rw [← Matrix.mul_apply, ← kv, Units.mul_inv]
  · have e1 : V g = (D.ψ⁻¹ (∑ a, ∑ c, if a.val + 1 = c.val then u.val a c else 0) : ℂ) * V (u⁻¹ * g * k⁻¹) := by
      rw [← hI (u⁻¹ * g * k⁻¹) k hk, ← (good_of_mem hV).1 u Ut Ud]
      congr 1
      group
    exact fun e => hVg (by rw [e1, e, mul_zero])

end ArtinGaloisProofs.a5_avg
