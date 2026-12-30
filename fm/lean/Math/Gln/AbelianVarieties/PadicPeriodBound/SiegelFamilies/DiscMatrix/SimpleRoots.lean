import Gln.AbelianVarieties.MumfordTate.TateForms.Families.AnalyticFunctions.ResidueDisc
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.DiscMatrix.BoundedSeries

open MvPowerSeries Filter Topology
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.S

def ub (B : Type) [NormedCommRing B] [NormOneClass B] [IsUltrametricDist B] : Subring B where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' a b := (norm_mul_le _ _).trans (mul_le_one₀ a (norm_nonneg _) b)
  one_mem' := norm_one.le
  add_mem' a b := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le a b)
  zero_mem' := by simp
  neg_mem' a := by simpa using a
section
variable {B : Type} [NormedCommRing B] [IsUltrametricDist B]
theorem tri_le {a b c : B} {r : ℝ} (h : ‖a - b‖ ≤ r) (k : ‖b - c‖ ≤ r) : ‖a - c‖ ≤ r := by
  have := (IsUltrametricDist.norm_add_le_max (a - b) (b - c)).trans (max_le h k)
  rwa [sub_add_sub_cancel] at this
theorem tri {a b c : B} {r : ℝ} (h : ‖a - b‖ < r) (k : ‖b - c‖ < r) : ‖a - c‖ < r :=
  (tri_le (le_max_left _ _) (le_max_right _ _)).trans_lt (max_lt h k)
theorem pow_near [NormOneClass B] {a b : B} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (k : ℕ) : ‖a ^ k - b ^ k‖ ≤ ‖a - b‖ := by
  obtain ⟨c, e⟩ := sub_dvd_pow_sub_pow (⟨a, ha⟩ : ub B) ⟨b, hb⟩ k
  have : a ^ k - b ^ k = (a - b) * c.1 := by simpa using congrArg Subtype.val e
  rw [this]
  exact (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) c.2)
end

variable {L : Type} [CommRing L] [TopologicalSpace L] {n : ℕ} {y : Fin n → L}
def IsBuiltBySimpleRoots (y : Fin n → L) : Prop := ∀ S : Subring L, IsClosed (S : Set L) → (∀ ν, y ν ∈ S) → RootCl S → ∀ x, x ∈ S

theorem IsBuiltBySimpleRoots.hom (h : IsBuiltBySimpleRoots y) {B : Type} [NormedCommRing B] [NormOneClass B] [IsUltrametricDist B] {f g : L →+* B} (cf : Continuous f) (cg : Continuous g)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ∀ x, ‖g x‖ ≤ 1) (near : ∀ x, ‖f x - g x‖ < 1) (hy : ∀ ν, f (y ν) = g (y ν)) (x) : f x = g x := by
  refine h (f.eqLocus g) (isClosed_eq cf cg) hy (fun θ Q hQ e u => ?_) x
  let f' := f.codRestrict (ub B) hf
  let g' := g.codRestrict (ub B) hg
  have q : Q.map f' = Q.map g' := Polynomial.ext fun i => by
    rw [Polynomial.coeff_map, Polynomial.coeff_map]; exact Subtype.ext (hQ i)
  obtain ⟨k, hk⟩ := (Q.map g').binomExpansion (g' θ) (f' θ - g' θ)
  obtain ⟨v, hv⟩ := u.exists_left_inv
  rw [add_sub_cancel, Polynomial.derivative_map, Polynomial.eval_map_apply, Polynomial.eval_map_apply, ← q, Polynomial.eval_map_apply, e,
    map_zero, map_zero] at hk
  have hv' := congrArg g' hv
  rw [map_mul, map_one] at hv'
  have : f' θ - g' θ = -(g' v * k) * ((f' θ - g' θ) * (f' θ - g' θ)) := by linear_combination (-(f' θ - g' θ)) * hv' - g' v * hk
  have e2 : f θ - g θ = (-(g' v * k)).1 * ((f θ - g θ) * (f θ - g θ)) := congrArg Subtype.val this
  have := (congrArg norm e2).le.trans ((norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (-(g' v * k)).2).trans (norm_mul_le _ _)))
  have h1 := near θ
  have h2 := norm_nonneg (f θ - g θ)
  exact sub_eq_zero.1 (norm_le_zero_iff.1 (by nlinarith))

theorem IsBuiltBySimpleRoots.der (h : IsBuiltBySimpleRoots y) {B : Type} [CommRing B] [TopologicalSpace B] [T2Space B] (f : L →+* B) (δ : L →+ B) (c : Continuous δ)
    (l : ∀ a b, δ (a * b) = f a * δ b + f b * δ a) (hy : ∀ ν, δ (y ν) = 0) (x) : δ x = 0 := by
  have h1 : δ 1 = 0 := by simpa using l 1 1
  let S : Subring L := { δ.ker with
    mul_mem' := fun {a b} (ha : δ a = 0) (hb : δ b = 0) => show δ _ = 0 by rw [l, ha, hb]; simp
    one_mem' := h1 }
  refine h S (isClosed_eq c continuous_const) hy (fun θ Q hQ e u => ?_) x
  have p : ∀ k : ℕ, δ (θ ^ k) = f (k * θ ^ (k - 1)) * δ θ := fun k => by
    induction k with
    | zero => simp [h1]
    | succ k ih => rw [pow_succ, l, ih]; cases k <;> simp [pow_succ]; ring
  have : δ (Q.eval θ) = f (Q.derivative.eval θ) * δ θ := by
    rw [Polynomial.derivative_eval, Polynomial.eval_eq_sum, Polynomial.sum, Polynomial.sum, map_sum, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [l, p, show δ (Q.coeff i) = 0 from hQ i, mul_zero, add_zero, mul_assoc, map_mul f (Q.coeff i), mul_assoc]
  rw [e, map_zero] at this
  exact (u.map f).mul_right_eq_zero.1 this.symm

theorem map_der_mul {R A m : Type} [CommRing R] [CommRing A] [Algebra R A] [Fintype m] (δ : Derivation R A A) (M N : Matrix m m A) :
    (M * N).map δ = M.map δ * N + M * N.map δ := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, map_sum, δ.leibniz, smul_eq_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

variable {F : Type} [NormedField F] [IsUltrametricDist F]
theorem tau_der (h : IsBuiltBySimpleRoots y) (D : Derivation ℤ L L) (cD : Continuous D) {ν} (hD : ∀ μ, D (y μ) = if ν = μ then 1 else 0) (τ : L →+* BoundedPowerSeries F n) (cτ : Continuous τ)
    {y₀ : Fin n → F} (hy : ∀ ν, τ (y ν) = algebraMap F _ (y₀ ν) + BoundedSeriesVariable ν) (x) : τ (D x) = boundedSeriesPartialDeriv ν (τ x) := by
  classical
  refine sub_eq_zero.1 (h.der τ (AddMonoidHom.mk' (fun x => τ (D x) - boundedSeriesPartialDeriv ν (τ x)) fun a b => by simp only [map_add]; ring)
    ((cτ.comp cD).sub ((continuous_boundedSeriesPartialDeriv ν).comp cτ)) (fun a b => ?_) (fun μ => ?_) x)
  · simp only [AddMonoidHom.mk'_apply, map_mul, Derivation.leibniz, map_add, smul_eq_mul]; ring
  · simp only [AddMonoidHom.mk'_apply, hD, hy, map_add, Derivation.map_algebraMap, zero_add, sub_eq_zero]
    refine Subtype.ext ?_
    rw [coe_boundedSeriesPartialDeriv]
    show _ = pderiv (R := F) ν (X μ)
    split_ifs with e
    · subst e; simp
    · simp [pderiv_X, Pi.single_apply, e, Ne.symm e]
omit [IsUltrametricDist F] in
theorem ev_zero (f : MvPowerSeries (Fin n) F) : ev (0 : Fin n → F) f = coeff 0 f := by
  unfold ev
  rw [tsum_eq_single 0 fun d hd => ?_]
  · simp [mo]
  obtain ⟨k, hk⟩ : ∃ k, d k ≠ 0 := by by_contra! h; exact hd (Finsupp.ext h)
  rw [mo, Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk]), smul_zero]

end MumfordTateTateForms.LG.LevelRing.S
