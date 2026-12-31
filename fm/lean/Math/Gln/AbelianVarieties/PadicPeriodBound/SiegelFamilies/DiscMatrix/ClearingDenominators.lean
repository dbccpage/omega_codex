import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.DiscMatrix.IteratedDerivations

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.S
open MvPolynomial
variable {n : ℕ} {F : Type} [NormedField F] [IsUltrametricDist F]
def ga (x : Fin n → F) (a u : F) : Fin n ⊕ Bool → F := Sum.elim x fun b => cond b a u

omit [IsUltrametricDist F] in
theorem clr (P : MP (Fin n ⊕ Bool) ℤ) (d : MP (Fin n) ℤ) {D e : ℕ} (hP : P.totalDegree ≤ D) (hd : d.totalDegree ≤ e) : ∃ φ : MP (Option (Fin n)) ℤ,
    φ.totalDegree ≤ (e + 1) * D ∧ ∀ (x : Fin n → F) (a : F), aeval x d ≠ 0 →
      aeval (fun s : Option (Fin n) => s.elim a x) φ = aeval x d ^ D * aeval (ga x a (aeval x d)⁻¹) P := by
  have k : ∀ μ ∈ P.support, ∑ i, μ (.inl i) + (μ (.inr true) + μ (.inr false)) ≤ D := fun μ h => by
    have := (le_totalDegree h).trans hP
    rwa [Finsupp.sum_fintype _ _ (by simp), Fintype.sum_sum_type, Fintype.sum_bool] at this
  refine ⟨∑ μ ∈ P.support, C (P.coeff μ) * ((∏ i, X (some i) ^ μ (.inl i)) * (X none ^ μ (.inr true) * rename some d ^ (D - μ (.inr false)))),
    totalDegree_finsetSum_le fun μ h => ?_, fun x a u => ?_⟩
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    refine (totalDegree_mul _ _).trans ((add_le_add ((totalDegree_finset_prod _ _).trans (Finset.sum_le_sum fun i _ => (totalDegree_X_pow _ _).le))
      ((totalDegree_mul _ _).trans (add_le_add (totalDegree_X_pow _ _).le ((totalDegree_pow _ _).trans
        (Nat.mul_le_mul (Nat.sub_le _ _) ((totalDegree_rename_le _ _).trans hd)))))).trans ?_)
    have := k μ h
    rw [add_mul, one_mul, mul_comm e]; omega
  · rw [aeval_def (ga _ _ _), eval₂_eq', Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun μ h => ?_
    have e1 : aeval (fun s : Option (Fin n) => s.elim a x) (rename some d) = aeval x d := aeval_rename ..
    simp only [map_mul, map_pow, map_prod, aeval_X, aeval_C, e1, Fintype.prod_sum_type, Fintype.prod_bool, ga, Sum.elim_inl, Sum.elim_inr, cond_true, cond_false,
      Option.elim_some, Option.elim_none]
    rw [pow_sub₀ _ u (by have := k μ h; omega), inv_pow]; ring

theorem norm_aeval_sub_aeval_le₂ {σ : Type} {v v' : σ → F} (h : ∀ s, ‖v s‖ ≤ 1) (h' : ∀ s, ‖v' s‖ ≤ 1) {ε : ℝ} (e0 : 0 ≤ ε) (k : ∀ s, ‖v s - v' s‖ ≤ ε) (P : MP σ ℤ) :
    ‖aeval v P‖ ≤ 1 ∧ ‖aeval v P - aeval v' P‖ ≤ ε := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa using ⟨IsUltrametricDist.norm_intCast_le_one F c, e0⟩
  | add p q hp hq =>
    rw [map_add, map_add, add_sub_add_comm]
    exact ⟨(ub F).add_mem hp.1 hq.1, (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hp.2 hq.2)⟩
  | mul_X p i hp =>
    rw [map_mul, map_mul, aeval_X, aeval_X]
    refine ⟨(ub F).mul_mem hp.1 (h i), tri_le (b := aeval v p * v' i) ?_ ?_⟩
    · rw [← mul_sub, norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) hp.1).trans (k i)
    · rw [← sub_mul, norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) (h' i)).trans hp.2

theorem deg {O ι : Type} [CommRing O] (f : O →+* F) {ε : ℝ} (e0 : 0 ≤ ε) (e1 : ε < 1) (hf : ∀ c, ∃ k : ℕ, ‖f c - k‖ ≤ ε) (d : MP (Fin n) O)
    (P : ι → MP (Fin n ⊕ Bool) ℤ) {D : ℕ} (hP : ∀ s, (P s).totalDegree ≤ D) : ∃ (φ : ι → MP (Option (Fin n)) ℤ) (δ : MP (Option (Fin n)) ℤ),
      δ.totalDegree ≤ (d.totalDegree + 1) * D ∧ (∀ s, (φ s).totalDegree ≤ (d.totalDegree + 1) * D) ∧ ∀ (x : Fin n → F) (a : F), (∀ i, ‖x i‖ ≤ 1) → ‖a‖ ≤ 1 →
        ‖eval₂ f x d‖ = 1 → ‖aeval (fun s : Option (Fin n) => s.elim a x) δ‖ = 1 ∧ ∀ s, ‖(aeval (fun s : Option (Fin n) => s.elim a x) δ)⁻¹ *
          aeval (fun s : Option (Fin n) => s.elim a x) (φ s) - aeval (ga x a (eval₂ f x d)⁻¹) (P s)‖ ≤ ε := by
  choose k hk using hf
  obtain ⟨d', d1, d2⟩ : ∃ d' : MP (Fin n) ℤ, d'.totalDegree ≤ d.totalDegree ∧ ∀ x : Fin n → F, (∀ i, ‖x i‖ ≤ 1) → ‖eval₂ f x d - aeval x d'‖ ≤ ε := by
    refine ⟨∑ μ ∈ d.support, monomial μ (k (d.coeff μ) : ℤ), totalDegree_finsetSum_le fun μ h => (totalDegree_monomial_le _ _).trans (le_totalDegree h),
      fun x hx => ?_⟩
    rw [eval₂_eq', map_sum, ← Finset.sum_sub_distrib]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg e0 fun μ _ => ?_
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp), ← sub_mul, norm_mul, map_natCast]
    exact (mul_le_of_le_one_right (norm_nonneg _) ((ub F).prod_mem fun i _ => pow_mem (hx i) _)).trans (hk _)
  choose φ p1 p2 using fun s => clr (F := F) (P s) d' (hP s) d1
  obtain ⟨δ, q1, q2⟩ := clr (F := F) 1 d' (D := D) (by simp) d1
  refine ⟨φ, δ, q1, p1, fun x a hx ha hd => ?_⟩
  have n1 : ‖aeval x d'‖ = 1 := by
    have := IsUltrametricDist.norm_eq_of_add_norm_lt_max (x := eval₂ f x d) (y := -aeval x d')
      (by rw [← sub_eq_add_neg]; exact ((d2 x hx).trans_lt e1).trans_le (hd.ge.trans (le_max_left _ _)))
    rw [← norm_neg, ← this, hd]
  have u : aeval x d' ≠ 0 := norm_ne_zero_iff.1 (by rw [n1]; exact one_ne_zero)
  have u' : eval₂ f x d ≠ 0 := norm_ne_zero_iff.1 (by rw [hd]; exact one_ne_zero)
  rw [q2 x a u, map_one, mul_one]
  refine ⟨by rw [norm_pow, n1, one_pow], fun s => ?_⟩
  rw [p2 s x a u, inv_mul_cancel_left₀ (pow_ne_zero _ u)]
  refine (norm_aeval_sub_aeval_le₂ ?_ ?_ e0 ?_ _).2 <;> rintro (i | _ | _) <;> simp [ga, hx, ha, n1, hd, e0]
  rw [inv_sub_inv u u', norm_div, norm_mul, n1, hd]
  simpa using d2 x hx

variable {K₀ : IntermediateField ℚ ℂ} {g : ℕ} (Φ : Raw K₀ n g) (z : Fin n → ℂ)
theorem gens : ∃ s : Set (Mx g ℤ), s.Finite ∧ (∀ ψ ∈ s, Hom Φ z z ψ ∧ ψ.det ≠ 0) ∧ ∀ {R : Type} [CommRing R] (j : ℂ →+* R) (T : Mx g R),
    (∀ ψ ∈ s, Commute ((dRm Φ z ψ).map j) T) → ∀ ψ, Hom Φ z z ψ → Commute ((dRm Φ z ψ).map j) T := by
  let ι : Mx g ℤ →+* Mx g ℂ := (Int.castRingHom ℂ).mapMatrix
  let H : AddSubgroup (Mx g ℤ) :=
    { carrier := {ψ | ∃ A : Mat ℂ g, Φ.P z * ι ψ = A * Φ.P z}
      add_mem' := fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b, by rw [map_add, Matrix.mul_add, Matrix.add_mul, ha, hb]⟩
      zero_mem' := ⟨0, by simp⟩
      neg_mem' := fun ⟨a, ha⟩ => ⟨-a, by rw [map_neg, Matrix.mul_neg, Matrix.neg_mul, ha]⟩ }
  have h1 : 1 ∈ H := ⟨1, by simp⟩
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian (AddSubgroup.toIntSubmodule H)
  have : ∀ ψ : Mx g ℤ, ∃ N : ℤ, (N • (1 : Mx g ℤ) - ψ).det ≠ 0 := fun ψ => by
    obtain ⟨N, hN⟩ := (Polynomial.finite_setOf_isRoot ψ.charpoly_monic.ne_zero).infinite_compl.nonempty
    refine ⟨N, fun e => hN ?_⟩
    show ψ.charpoly.eval N = 0
    rw [Matrix.eval_charpoly, ← e, Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]
  choose N hN using this
  refine ⟨insert 1 ((fun ψ => N ψ • (1 : Mx g ℤ) - ψ) '' s), (s.finite_toSet.image _).insert _, ?_, fun {R} _ j T h ψ k => ?_⟩
  · rintro _ (rfl | ⟨ψ, k, rfl⟩)
    · exact ⟨h1, by simp⟩
    · have : ψ ∈ AddSubgroup.toIntSubmodule H := hs ▸ Submodule.subset_span k
      exact ⟨H.sub_mem (H.zsmul_mem h1 _) this, hN ψ⟩
  let f : Mx g ℤ →+ Mx g R := AddMonoidHom.mk' (fun ψ => j.mapMatrix (Φ.per z * ι ψ * (Φ.per z)⁻¹)) fun a b => by
    rw [map_add, mul_add, add_mul, map_add]
  have k' : ψ ∈ Submodule.span ℤ (s : Set (Mx g ℤ)) := hs ▸ k
  refine Submodule.span_induction (p := fun ψ _ => Commute (f ψ) T) (fun ψ k => ?_) (by simp) (fun a b _ _ ha hb => by rw [map_add]; exact ha.add_left hb)
    (fun a b _ hb => by rw [map_zsmul]; exact hb.smul_left a) k'
  have a : Commute (f 1) T := h 1 (.inl rfl)
  have b : Commute (f (N ψ • 1 - ψ)) T := h _ (.inr ⟨ψ, k, rfl⟩)
  have := (a.smul_left (N ψ)).sub_left b
  rwa [← map_zsmul, ← map_sub, sub_sub_cancel] at this

end MumfordTateTateForms.LG.LevelRing.S
