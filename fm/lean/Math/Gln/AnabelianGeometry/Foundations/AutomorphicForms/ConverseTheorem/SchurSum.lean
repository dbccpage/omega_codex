import Gln.AnabelianGeometry.Foundations.AutomorphicForms.ConverseTheorem.CauchyIdentityLemmas
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.Cv
open SymmetricFunctionAlgebra PowerSeries
variable {k : ℕ} {Om V : Type} [Field Om] [AddCommGroup V] [Module Om V]

private theorem power_sum_operator_eq_coeff_prod (ζ : ℕ → Module.End Om V) (W : V) (w : List Om) : ∀ n, OperatorProductCoeff (fun i => ζ i) w n W =
    coeff n (w.map fun x => mk fun i => x ^ i • ζ i).prod W := by
  induction w with
  | nil => intro n; rw [OperatorProductCoeff, List.map_nil, List.prod_nil, coeff_one]; split_ifs <;> rfl
  | cons y l ih =>
    intro n
    rw [OperatorProductCoeff, List.map_cons, List.prod_cons, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp [ih, LinearMap.sum_apply]
theorem finsum_schur_snoc_mul_eq (τ ζ : ℕ → Module.End Om V) (tc : ∀ i j, τ i * τ j = τ j * τ i) (t0 : τ 0 = 1) (t1 : ∀ j, k < j → τ j = 0)
    (hz : ∀ n, ∑ j ∈ Finset.range (n + 1), (-1 : Om) ^ j • (τ j * ζ (n - j)) = if n = 0 then 1 else 0)
    (f : (Fin k → ℤ) → V →ₗ[Om] Om) (f1 : ∀ a, ¬ Dom a → f a = 0)
    (f2 : ∀ a, Dom a → ∀ j, ∑ I ∈ Finset.powersetCard j Finset.univ, f (a + fun i => if i ∈ I then 1 else 0) = f a ∘ₗ τ j)
    (w : List Om) (s : (Fin (k + 1) → ℤ) → Om) (wl : w.length = k + 1) (w0 : 0 ∉ w) (hs : IsSch (w : Multiset Om) s) (W : V) (n : ℕ) :
    ∑ᶠ (a : Fin k → ℤ) (_ : 0 ≤ a ∧ ∑ i, a i = n), s (Fin.snoc a 0) * f a W = f 0 (OperatorProductCoeff (fun i => ζ i) w n W) := by
  obtain ⟨φ, hφ⟩ := exists_mvPolynomial_algHom_of_commute (Om := Om) (fun i : Fin k => τ (i + 1)) fun _ _ => tc _ _
  obtain ⟨R, _, _, ι, β, ii, β0, hι⟩ := exists_generic_roots_esymm_eq Om k
  have : ∀ j, ∃ e, φ e = τ j ∧ ι e = (Finset.univ.val.map β).esymm j := fun j => by
    rcases j with _ | j
    · exact ⟨1, by simp [t0], by simp [Multiset.esymm]⟩
    by_cases q : j < k
    · exact ⟨_, hφ ⟨j, q⟩, hι _⟩
    · refine ⟨0, by rw [t1 _ (by omega), map_zero], ?_⟩
      rw [Finset.esymm_map_val, Finset.powersetCard_eq_empty.2 (by simp; omega)]; simp
  choose e e1 e2 using this
  have z' : (0 : R) ∉ Finset.univ.val.map β := by simp [β0]
  obtain ⟨s', hs'⟩ := (schurFunctionExistsUnique_holds R k _ (by simp) z').exists
  let g := ι.toLinearMap.prod (LinearMap.llcomp Om V V Om (f 0) ∘ₗ φ.toLinearMap)
  have gv : ∀ p, g p = (ι p, f 0 ∘ₗ φ p) := fun _ => rfl
  have : ∀ a : Fin k → ℤ, 0 ≤ a → ∃ p, g p = (s' a, f a) := fun a q => by
    have := mem_of_sum_powersetCard_mem_lex_induction (LinearMap.range g).toAddSubgroup (fun a => (s' a, f a)) ⟨1, by rw [gv, map_one, map_one, hs'.1]; rfl⟩
      (fun a d => by rw [hs'.2.1 a d, f1 a d]; rfl) (fun a d ⟨p, hp⟩ j => ⟨p * e j, by
        rw [gv, Prod.mk.injEq] at hp
        rw [← prod_mk_sum, hs'.2.2 a d, f2 a d, gv, map_mul, map_mul, e1, e2, hp.1, ← hp.2, mul_comm]; rfl⟩)
      (toLex fun i => (a i).toNat)
    simp only [ofLex_toLex, Int.toNat_of_nonneg (q _)] at this
    exact this
  choose! S hS using this
  simp only [gv, Prod.mk.injEq] at hS
  have c := cauchy_holds R k 1 ((w : Multiset Om).map (algebraMap Om R)) _ (fun a => algebraMap Om R (s a)) s' (by simp [wl]) (by simp)
    (by simpa using w0) z' ⟨by simp [hs.1], fun a d => by simp [hs.2.1 a d], fun a d j => by
      rw [← map_sum, hs.2.2 a d, map_mul]
      simp only [Multiset.esymm, map_multiset_sum, Multiset.powersetCard_map, Multiset.map_map, Function.comp, map_multiset_prod]⟩ hs'
  let E := fun x : Om => mk fun j => (-x) ^ j • e j
  let D := mk fun n : ℕ => ∑ a ∈ (finite_nonneg_sum_eq (k := k) n).toFinset, s (Fin.snoc a 0) • S a
  have c2 : D * (w.map E).prod = 1 := by
    apply map_injective ι.toRingHom ii
    rw [map_one, ← c, map_mul, Multiset.prod_bind, Multiset.map_map, map_list_prod, List.map_map, Multiset.map_coe, Multiset.prod_coe]
    congr 1
    · ext n
      rw [coeff_map, coeff_mk, coeff_mk, map_sum]
      refine Eq.trans (Finset.sum_congr rfl fun a q => ?_) (finsum_mem_eq_finite_toFinset_sum _ (finite_nonneg_sum_eq n)).symm
      rw [Fin.append_right_eq_snoc, ← (hS a ((finite_nonneg_sum_eq _).mem_toFinset.1 q).1).1, ← Algebra.smul_def]
      exact map_smul ι _ _
    · congr 2
      funext x
      simp only [Function.comp, prod_one_sub_C_mul_X_eq_mk_esymm]
      ext j
      rw [coeff_map, coeff_mk, coeff_mk, ← e2, ← map_neg, ← map_pow, ← Algebra.smul_def]
      exact map_smul ι _ _
  have c3 : ∀ w : List Om, map φ.toRingHom (w.map E).prod * (w.map fun x => mk fun i => x ^ i • ζ i).prod = 1 := fun w => by
    induction w with
    | nil => simp
    | cons y l ih =>
      have : map φ.toRingHom (E y) * (mk fun i => y ^ i • ζ i) = 1 := PowerSeries.ext fun n => by
        rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, coeff_one]
        refine Eq.trans ?_ ((congrArg (y ^ n • ·) (hz n)).trans (by split_ifs with q <;> simp [q]))
        simp only [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j q => ?_
        rw [coeff_map, coeff_mk, coeff_mk, show φ.toRingHom _ = _ from map_smul φ _ _, e1, smul_mul_smul_comm, smul_smul, neg_pow, mul_assoc,
          ← pow_add, Nat.add_sub_cancel' (Nat.le_of_lt_succ (Finset.mem_range.1 q)), mul_comm]
      rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, mul_comm (E y), map_mul, mul_assoc, ← mul_assoc (map _ (E y)),
        this, one_mul, ih]
  have c4 := congrArg (map φ.toRingHom D * ·) (c3 w)
  simp only [← mul_assoc, ← map_mul, c2, map_one, one_mul, mul_one] at c4
  rw [power_sum_operator_eq_coeff_prod, c4, coeff_map, coeff_mk, map_sum, LinearMap.sum_apply, map_sum]
  refine (finsum_mem_eq_finite_toFinset_sum _ (finite_nonneg_sum_eq n)).trans (Finset.sum_congr rfl fun a q => ?_)
  rw [← (hS a ((finite_nonneg_sum_eq _).mem_toFinset.1 q).1).2, show φ.toRingHom _ = _ from map_smul φ _ _]
  simp
end PadicSections.G.FunctionFieldLanglands.Cv
