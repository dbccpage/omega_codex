import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.StepStatements

namespace AbsoluteGrothendieck.ConstantClassPlane.Lft

open Matrix

theorem exists_mul_mul_eq_idempotent {K : Type} [Field K] {R h N : ℕ} {Γ : Type} (s : Γ → K →+* K) (χ : Γ → K)
    (A : Γ → Matrix (Fin R) (Fin R) K) (v : Fin N → Fin R → K) (w : Fin N → ℕ) (hw : ∀ l, w l ≤ 1)
    (hspan : ∀ u, u ∈ Submodule.span K (Set.range v))
    (hv : ∀ σ l, A σ *ᵥ (fun r => s σ (v l r)) = χ σ ^ w l • v l)
    (T : Matrix (Fin R) (Fin R) K) (hT : ∀ l, T *ᵥ v l = (w l : K) • v l)
    (Y : Matrix (Fin h) (Fin R) K)
    (hY : ∀ f : (Fin R → K) →ₗ[K] K, (∀ σ u, f (A σ *ᵥ fun r => s σ (u r)) = χ σ * s σ (f u)) →
      ∃ lam : Fin h → K, ∀ u, f u = lam ⬝ᵥ (Y *ᵥ u)) :
    ∃ L : Matrix (Fin R) (Fin h) K, L * Y * T = T := by
  classical
  obtain ⟨κ, a, ha, hsp, hli⟩ := exists_linearIndependent' K v
  letI : Fintype κ := Fintype.ofInjective a ha
  let b : Module.Basis κ K (Fin R → K) := Module.Basis.mk hli (fun u _ => by rw [hsp]; exact hspan u)
  have hb : ∀ m, b m = v (a m) := fun m => by simp [b]
  have hco : ∀ m n, b.coord m (v (a n)) = if n = m then 1 else 0 := fun m n => by
    rw [← hb, Module.Basis.coord_apply, b.repr_self, Finsupp.single_apply]
  have hex : ∀ m, ∃ lam : Fin h → K, w (a m) = 1 → ∀ u, b.coord m u = lam ⬝ᵥ (Y *ᵥ u) := by
    intro m
    by_cases hm : w (a m) = 1
    · obtain ⟨lam, hl⟩ := hY (b.coord m) fun σ u => by
        have e : (fun r => s σ (u r)) = ∑ n, s σ (b.repr u n) • fun r => s σ (v (a n) r) := by
          funext r
          conv_lhs => rw [← b.sum_repr u]
          simp [hb]
        rw [e, mulVec_sum, map_sum, Finset.sum_eq_single m]
        · rw [mulVec_smul, hv, map_smul, map_smul, hco, if_pos rfl, hm, Module.Basis.coord_apply]
          simp [mul_comm]
        · intro n _ hn
          rw [mulVec_smul, hv, map_smul, map_smul, hco, if_neg hn]; simp
        · intro hh; exact absurd (Finset.mem_univ m) hh
      exact ⟨lam, fun _ => hl⟩
    · exact ⟨0, fun hh => absurd hh hm⟩
  choose lam hlam using hex
  let L : Matrix (Fin R) (Fin h) K :=
    ∑ m ∈ Finset.univ.filter (fun m => w (a m) = 1), vecMulVec (v (a m)) (lam m)
  have hL : ∀ n, w (a n) = 1 → L *ᵥ (Y *ᵥ v (a n)) = v (a n) := by
    intro n hn
    rw [sum_mulVec, Finset.sum_eq_single n]
    · rw [vecMulVec_mulVec, ← hlam n hn, hco, if_pos rfl]; simp
    · intro m hm hmn
      rw [vecMulVec_mulVec, ← hlam m (Finset.mem_filter.mp hm).2, hco, if_neg (Ne.symm hmn)]; simp
    · intro hh; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ n, hn⟩) hh
  refine ⟨L, Matrix.toLin'.injective (b.ext fun n => ?_)⟩
  rw [toLin'_apply, toLin'_apply, hb, ← mulVec_mulVec, ← mulVec_mulVec, hT]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hw (a n)) with h0 | h1
  · rw [h0]; simp
  · rw [h1, Nat.cast_one, one_smul, hL n h1]

end AbsoluteGrothendieck.ConstantClassPlane.Lft
