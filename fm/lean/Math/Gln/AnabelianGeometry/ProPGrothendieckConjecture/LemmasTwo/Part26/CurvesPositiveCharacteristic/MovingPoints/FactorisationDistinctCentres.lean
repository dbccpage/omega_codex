import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part06

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ClassGroupPTorsion.C PowerSeries Finsupp Matrix
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg Dv LL dm IsRiemannGenus)
open scoped Classical
variable {k : Type} [Field k] [IsAlgClosed k] {Y T : Fn k}
theorem wd_mul {τ : Place k T.F} {x y : T.F} (h : y ≠ 0) (N : ℤ) : OrderAtPlaceBound τ N (x * y) ↔ OrderAtPlaceBound τ (N - ord τ y) x := by
  obtain rfl | o := eq_or_ne x 0
  · simp [OrderAtPlaceBound]
  · simp [OrderAtPlaceBound, o, h, ord_mul τ o h]
theorem local_factorisation_distinct_centres (lf : LF) {p : ℕ} [Fact p.Prime] [CharP k p] {d : Derivation k Y.F Y.F} {x : Y.F} (dx : d x = 1) {g : ℕ} {t : Y.F →ₐ[k] Y.F⟦X⟧} {K : Dv k Y.F} (hg : IsRiemannGenus k Y.F g) (ht : IsDiagonalExpansion x t) (hK : IsDivisorOfDualForm d K)
    {I J : Type} [Fintype I] [Fintype J] (m : J → CurveMapWithPlaces k Y.F T.F) (n : J → ℕ) (l : I → T.F) {v : I → Y.F} (τ) {u : Place k Y.F → Y.F} {D : Dv k Y.F} {s : T.F} (s0 : s ≠ 0)
    (ij : Function.Injective fun j => (m j).ψ) (hu : ∀ V, IsUnif V (u V)) (hv : ∀ a, v a ∈ LL D) (hs : ∀ a, OrderAtPlaceBound τ (ord τ s) (l a)) (co : ∀ j, ∀ r < n j, CoefficientAlongGraph t (m j).ψ l v r = 0) :
    ∃ l' : I → k, (∀ a, HasValueAtPlace₉ τ (l a * s⁻¹) (l' a)) ∧ ∀ Q, OrderAtPlaceBound Q (PushforwardPlaceDivisor m n τ Q - D Q) (∑ a, l' a • v a) ∧
      (∀ c : I → k, (∀ a, HasValueAtPlace₉ Q (v a * u Q ^ D Q) (c a)) → OrderAtPlaceBound τ (∑ j with (m j).π τ = Q, n j * ord τ ((m j).ψ (u Q)) + ord τ s) (∑ a, c a • l a)) ∧
      ∀ j N, (m j).π τ = Q → N = ∑ i with (m i).π τ = Q, n i * ord τ ((m i).ψ (u Q) - (m j).ψ (u Q)) - D Q * ord τ ((m j).ψ (u Q)) + n j * ord τ ((m j).ψ (d (u Q))) + ord τ s →
        OrderAtPlaceBound τ N (CoefficientAlongGraph t (m j).ψ l v (n j)) ∧ (OrderAtPlaceBound τ (N + 1) (CoefficientAlongGraph t (m j).ψ l v (n j)) ↔ OrderAtPlaceBound Q (PushforwardPlaceDivisor m n τ Q - D Q + 1) (∑ a, l' a • v a)) := by
  have s1 := inv_ne_zero s0
  choose l' hl using fun a => exists_value_thm τ (g := l a * s⁻¹) (((wd_mul s1 0).2 (by simpa [ord_inv] using hs a)).elim (fun e => e ▸ zero_mem _) (mem_iff_ord _ _).2)
  refine ⟨l', hl, fun Q => ?_⟩
  have cs : ∀ ψ r, CoefficientAlongGraph t ψ (fun a => l a * s⁻¹) v r = CoefficientAlongGraph t ψ l v r * s⁻¹ := fun ψ r => by simp only [CoefficientAlongGraph, Finset.sum_mul, mul_right_comm]
  have sm : ∀ f : J → ℤ, ∑ j : {j // (m j).π τ = Q}, f j = ∑ j with (m j).π τ = Q, f j := fun f => (Finset.sum_subtype _ (by simp) f).symm
  have sp : ((∑ j : {j // (m j).π τ = Q}, n j : ℕ) : ℤ) = PushforwardPlaceDivisor m n τ Q := by
    rw [Nat.cast_sum, sm fun j => (n j : ℤ), PushforwardPlaceDivisor, Finsupp.finsetSum_apply, Finset.sum_filter]; simp only [Finsupp.single_apply]
  obtain ⟨-, a1, a2, a3⟩ := lf p k Y d x dx g t K hg ht hK T I {j // (m j).π τ = Q} (fun j => m j) (fun j => n j) _ l' v τ Q (u Q) (D Q) (ij.comp Subtype.val_injective) (fun j => j.2) (hu Q)
    (fun a => ⟨hl a, (hv a).imp_right fun h => h Q⟩) fun j r h => by rw [cs, co _ r h, zero_mul]
  rw [sp] at a1 a3
  refine ⟨a1, fun c h => ?_, fun j N e hN => ?_⟩
  · have := a2 c h
    simp only [← smul_mul_assoc, ← Finset.sum_mul] at this
    rwa [wd_mul s1, ord_inv, sub_neg_eq_add, sm fun j => n j * ord τ ((m j).ψ (u Q))] at this
  · have := a3 ⟨j, e⟩ _ _ rfl rfl
    have b1 := (map_ne_zero (m j).ψ).2 (hu Q).1
    have b2 := (map_ne_zero (m j).ψ).2 (hK Q _ (hu Q)).1
    have b3 := zpow_ne_zero (D Q) b1
    have b4 := pow_ne_zero (n j) b2
    dsimp only at this
    rw [cs, map_div₀, map_zpow₀, map_pow, wd_mul (div_ne_zero b3 b4), wd_mul (div_ne_zero b3 b4), wd_mul s1, wd_mul s1, ord_inv, ord_div _ b3 b4, ord_zpow, ord_pow,
      sm fun i => n i * ord τ ((m i).ψ (u Q) - (m j).ψ (u Q))] at this
    convert this using 2
    · rw [hN]; ring
    · congr! 1; rw [hN]; ring
theorem wd_of (hs : HS) (_ : CurvePullbackStatement) (lf : LF) : DeterminantVanishesWhereGraphsMeet := by
  intro p _ k _ _ _ Y d x dx T g m u E w τ hu hw
  obtain ⟨⟨t, ht⟩, ⟨K, hK⟩, -⟩ := hs p k Y d x dx
  obtain ⟨γ, hg⟩ := riemann (k := k) (F := Y.F)
  lift γ to ℕ using isGenus_nonneg hg
  induction g with
  | zero => exact .inr (by simp [ord_one])
  | succ g ih =>
    set A : Matrix _ _ T.F := of fun i j => (m i).ψ (w j) with hA
    by_cases ij : Function.Injective fun j => (m j).ψ
    swap
    · obtain ⟨i, j, e, o⟩ := Function.not_injective_iff.1 ij
      exact .inl (det_zero_of_row_eq o (funext fun a => congrArg (fun f => f (w a)) e))
    obtain ⟨s, s0, es⟩ := exists_ord_eq τ (∑ i : Fin g, ((∑ j with j < i ∧ (m j.castSucc).π τ = (m i.castSucc).π τ, ord τ ((m j.castSucc).ψ (u ((m i.castSucc).π τ)) - (m i.castSucc).ψ (u ((m i.castSucc).π τ)))) -
      E ((m i.castSucc).π τ) * ord τ ((m i.castSucc).ψ (u ((m i.castSucc).π τ)))))
    have co : ∀ j, CoefficientAlongGraph t (m j).ψ (fun a => A.adjugate a (.last g)) w 0 = if j = .last g then A.det else 0 := fun j => by
      have := congrFun₂ (mul_adjugate A) j (.last g)
      rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] at this
      simp only [CoefficientAlongGraph, coeff_zero_eq_constantCoeff, ht.1, ← this, mul_comm]; rfl
    obtain ⟨_, -, h⟩ := local_factorisation_distinct_centres lf dx hg ht hK m (fun j => if j = .last g then 0 else 1) (fun a => A.adjugate a (.last g)) τ s0 ij hu hw (fun a => by
      rw [adjugate_fin_succ_eq_det_submatrix, mul_comm, wd_mul (by simp), ord_pow, ord_neg, ord_one, mul_zero, sub_zero, es, Fin.succAbove_last]
      exact ih (fun i => m i.castSucc) (fun j => w (a.succAbove j)) fun j => hw _) fun j r h => by
        split_ifs at h with o
        · omega
        · rw [show r = 0 by omega, co, if_neg o]
    have := ((h _).2.2 (.last g) _ rfl rfl).1
    rw [if_pos rfl, co, if_pos rfl, es] at this
    convert this using 1
    simp only [Finset.sum_filter, Fin.sum_univ_castSucc]
    simp [Fin.castSucc_lt_last, Fin.castSucc_ne_last, Fin.le_last, not_lt.2]
    ring
end ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
