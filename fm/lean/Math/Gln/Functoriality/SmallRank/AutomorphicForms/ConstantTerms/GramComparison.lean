import Gln.Functoriality.SmallRank.AutomorphicForms.ConstantTerms.PolesStatement
import Gln.Functoriality.SmallRank.Lattices.HeckeHeights.GramDegree
import Gln.Functoriality.SmallRank.Lattices.HeckeHeights.ConcaveHull

namespace CellEstimates.MirabolicSeriesAndConstantTerms
open CellEstimates.ExpPolynomialsAndLatticeHeights Matrix Set Module
open scoped InnerProductSpace

variable {𝔼 : Type} [NormedAddCommGroup 𝔼] [InnerProductSpace ℝ 𝔼]

lemma gram_le (S : 𝔼 →ₗ[ℝ] 𝔼) {c : ℝ} (hS : ∀ x, ‖S x‖ ≤ c * ‖x‖) (r : ℕ) (u : Fin r → 𝔼) :
    (gram ℝ (fun i => S (u i))).det ≤ (c ^ 2) ^ r * (gram ℝ u).det := by
  induction r with
  | zero => simp
  | succ r ih =>
    obtain ⟨x, v, rfl⟩ : ∃ x v, u = Fin.cons x v := ⟨u 0, Fin.tail u, (Fin.cons_self_tail u).symm⟩
    obtain ⟨z, h1, h2⟩ := exists_perp v x
    obtain ⟨z', h1', h2'⟩ := exists_perp (fun i => S (v i)) (S x)
    have e : (fun i => S ((Fin.cons x v : Fin (r + 1) → 𝔼) i)) =
        Fin.cons (S x) (fun i => S (v i)) := by
      ext i; refine Fin.cases ?_ (fun i => ?_) i <;> simp
    rw [e, gram_cons _ _ z' h1' fun i => h2' _ (Submodule.subset_span ⟨i, rfl⟩),
      gram_cons _ _ z h1 fun i => h2 _ (Submodule.subset_span ⟨i, rfl⟩)]
    have m : S z - z' ∈ Submodule.span ℝ (range fun i => S (v i)) := by
      have : S (x - z) ∈ Submodule.span ℝ (range fun i => S (v i)) := by
        have := Submodule.mem_map_of_mem (f := S) h1
        rwa [Submodule.map_span, ← range_comp] at this
      convert sub_mem h1' this using 1; rw [map_sub]; abel
    have n1 : ‖z'‖ ^ 2 ≤ ‖S z‖ ^ 2 := by
      have := norm_add_sq_real z' (S z - z')
      rw [h2' _ m, add_sub_cancel] at this
      nlinarith [sq_nonneg ‖S z - z'‖]
    have n2 : ‖S z‖ ^ 2 ≤ c ^ 2 * ‖z‖ ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hS z) 2
    calc _ ≤ (c ^ 2 * ‖z‖ ^ 2) * ((c ^ 2) ^ r * (gram ℝ v).det) :=
          mul_le_mul (n1.trans n2) (ih v) (posSemidef_gram ℝ _).det_nonneg (by positivity)
      _ = _ := by ring

lemma deg_cmp {V : Type} [AddCommGroup V] [Module.IsTorsionFree ℤ V] {ι ι' : V →+ 𝔼}
    (hι : IsMetric ι) (hι' : IsMetric ι') (φ : V →ₗ[ℤ] V) (hφ : Function.Injective φ)
    (S : 𝔼 →ₗ[ℝ] 𝔼) {c : ℝ} (hc : 1 ≤ c) (hS : ∀ x, ‖S x‖ ≤ c * ‖x‖)
    (h : ∀ x, ι' (φ x) = S (ι x)) {A : Submodule ℤ V} (hA : A.FG) {R : ℕ} (hR : finrank ℤ A ≤ R) :
    deg ι A ≤ deg ι' (A.map φ) + R * Real.log c := by
  obtain ⟨b, hb, eb⟩ := exists_int_basis_of_fg hA
  have hb' := hb.map' φ (LinearMap.ker_eq_bot.mpr hφ)
  have e' : A.map φ = Submodule.span ℤ (range (φ ∘ b)) := by
    rw [range_comp, ← Submodule.map_span, eb]
  have e1 := deg_span hι hb
  rw [eb] at e1
  rw [e', deg_span hι' hb', e1, gd, gd]
  have p := gram_pos (hι' _ _ hb')
  have l := gram_le S hS _ fun i => ι (b i)
  simp only [Function.comp, h] at p ⊢
  have := Real.log_le_log p l
  rw [Real.log_mul (by positivity) (gram_pos (hι _ _ hb)).ne', Real.log_pow, Real.log_pow] at this
  have h2 : (finrank ℤ A : ℝ) * Real.log c ≤ R * Real.log c :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hR) (Real.log_nonneg hc)
  push_cast at this
  linarith

theorem lemma52last : LatticeHeightLogNormBound := by
  intro O _ _ _ _ K _ _ _ V _ _ _ _ 𝔼 _ _ ι₀ h₀ n Λ₀ fg₀ rk₀ hd
  have := int_torsionFree O K V
  choose! d hd using hd
  set R := finrank ℤ (Λ₀.restrictScalars ℤ)
  set D := ∑ j ∈ Finset.range (n + 1), |d j| + |deg ι₀ Λ₀|
  have hD : ∀ j ≤ n, d j ≤ D := fun j hj => (le_abs_self _).trans ((Finset.single_le_sum
    (f := fun j => |d j|) (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr (by omega))).trans
      (le_add_of_nonneg_right (abs_nonneg _)))
  have s0 : 0 ≤ ∑ j ∈ Finset.range (n + 1), |d j| := by positivity
  have D0 : 0 ≤ D := by positivity
  refine ⟨(2 * n + 1) * (D + R), fun ι T t M Λ hT ht h1 h2 hM fg rk l1 l2 => ?_⟩
  have hι : IsMetric ι := fun r b hb => by
    simp only [hT]; exact (h₀ r b hb).map' T.toLinearMap T.ker
  have M1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have c1 : 1 ≤ t * M := by nlinarith
  set l := Real.log (t * M)
  have l0 : 0 ≤ l := Real.log_nonneg c1
  let φ : V →ₗ[O] V := M • LinearMap.id
  have hφ : Function.Injective φ := fun x y h =>
    smul_right_injective V (show (M : ℤ) ≠ 0 by omega) (by simpa [φ] using h)
  have rφ : ∀ E : Submodule O V, finrank O (E.map φ) = finrank O E := fun E =>
    (Submodule.equivMapOfInjective φ hφ E).finrank_eq.symm
  have fz : Module.Finite ℤ (Λ₀.restrictScalars ℤ) := Module.Finite.iff_fg.mpr (fg_restrict fg₀)
  have nb : ∀ S : 𝔼 →ₗ[ℝ] 𝔼, (∀ x, ‖S x‖ ≤ t * ‖x‖) → ∀ x, ‖((M : ℝ) • S) x‖ ≤ t * M * ‖x‖ :=
    fun S hS x => by
      rw [LinearMap.smul_apply, norm_smul, Real.norm_natCast]; nlinarith [hS x]
  have up : ∀ j ≤ n, ∀ x ∈ degs ι Λ j, x ≤ D + R * l := by
    rintro j hj _ ⟨E, hE, rE, rfl⟩
    have le : E.map φ ≤ Λ₀ := by rintro _ ⟨x, hx, rfl⟩; exact l2 x (hE hx)
    have := deg_cmp hι h₀ (φ.restrictScalars ℤ) hφ ((M : ℝ) • T.symm.toLinearMap) c1
      (nb _ h2) (fun x => by simp [φ, hT, Nat.cast_smul_eq_nsmul]) (fg_restrict (fg.of_le hE))
      (R := R) (by
        rw [(Submodule.equivMapOfInjective (φ.restrictScalars ℤ) hφ _).finrank_eq]
        exact Submodule.finrank_mono (show _ ≤ Λ₀.restrictScalars ℤ from le))
    have h3 : deg ι₀ (E.map φ) ≤ d j := (hd j hj).2 ⟨_, le, (rφ E).trans rE, rfl⟩
    exact this.trans (add_le_add (h3.trans (hD j hj)) le_rfl)
  have lo : -(D + R * l) ≤ deg ι Λ := by
    have le : Λ₀.map φ ≤ Λ := by rintro _ ⟨x, hx, rfl⟩; exact l1 x hx
    have := deg_cmp h₀ hι (φ.restrictScalars ℤ) hφ ((M : ℝ) • T.toLinearMap) c1
      (nb _ h1) (fun x => by simp [φ, hT, Nat.cast_smul_eq_nsmul]) (fg_restrict fg₀) le_rfl
    have h3 := (deg_idx K hι _ _ fg le (by rw [rφ, rk₀, rk])).2
    have h4 := Real.log_natCast_nonneg (ri (Λ₀.map φ) Λ)
    have h5 : deg ι₀ Λ₀ ≤ deg ι (Λ₀.map φ) + R * l := this
    linarith [neg_abs_le (deg ι₀ Λ₀)]
  have mem : deg ι Λ ∈ degs ι Λ n := ⟨Λ, le_rfl, rk, rfl⟩
  have U0 : 0 ≤ D + R * l := by positivity
  have pu : ∀ j ≤ n, Pol ι n Λ j ≤ D + R * l := fun j hj =>
    hull_le (c := fun _ => D + R * l) (fun k hk => Real.sSup_le (up k hk) U0)
      (fun _ _ => by simp only; linarith) hj
  have pl : -(D + R * l) ≤ Pol ι n Λ n :=
    lo.trans ((le_csSup ⟨_, up n le_rfl⟩ mem).trans
      (le_hull (d := fun j => sSup (degs ι Λ j)) le_rfl))
  have R0 : (0 : ℝ) ≤ R := R.cast_nonneg
  have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have U1 : D + R * l ≤ (D + R) * (1 + l) := by nlinarith
  have U2 : D + R * l ≤ (2 * n + 1) * (D + R) * (1 + l) := by nlinarith
  refine ⟨?_, (abs_le.mpr ⟨pl, pu n le_rfl⟩).trans U2, (abs_le.mpr ⟨lo, up n le_rfl _ mem⟩).trans U2⟩
  have := Finset.sum_le_card_nsmul (Finset.Ioo 0 n) (fun j => Pol ι n Λ j - j * Pol ι n Λ n / n)
    (2 * (D + R * l)) fun j hj => by
      obtain ⟨-, hj⟩ := Finset.mem_Ioo.mp hj
      have a1 : (j : ℝ) / n ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hj.le) n0
      have a2 : (0 : ℝ) ≤ j / n := by positivity
      rw [mul_div_right_comm]
      nlinarith [pu j hj.le]
  rw [Nat.card_Ioo, nsmul_eq_mul] at this
  have h6 : ((n - 0 - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega)
  unfold height
  nlinarith

end CellEstimates.MirabolicSeriesAndConstantTerms
