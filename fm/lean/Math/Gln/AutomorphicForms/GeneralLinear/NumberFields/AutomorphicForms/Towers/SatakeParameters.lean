import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Towers.Defs

open Filter Complex AutomorphicGLn.Statement FormsAsCovers.Close.Spectrum SteinbergForms.Analysis.Standard Finset

noncomputable section
namespace GeneralLinearForms.Link.R
namespace SatP

theorem unique {n : ℕ} {c t d : ℕ → ℂ} (hc : ∀ j, c j ≠ 0) (ht : t 0 = 1)
    (h : ∀ m, ∑ j ∈ range (n + 1), c j * d j * (if j ≤ m then t (m - j) else 0) = 0) (m : ℕ) (hm : m ≤ n) : d m = 0 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    have := h m
    rw [sum_eq_single m] at this
    · simpa [ht, hc] using this
    · intro j _ hj
      rcases lt_or_gt_of_ne hj with l | l
      · simp [ih j l (by omega)]
      · simp [l.not_ge]
    · intro hh
      exact absurd (mem_range.2 (by omega)) hh

theorem heckeValue_mul {n : ℕ} (q : ℕ) (α : Fin n → ℂ) (x : ℂ) (j : ℕ) :
    RamanujanBound.heckeValue q (fun i => x * α i) j = RamanujanBound.heckeValue q α j * x ^ j := by
  simp only [RamanujanBound.heckeValue, RamanujanBound.esym, mul_assoc, sum_mul]
  congr 1
  refine sum_congr rfl fun s hs => ?_
  rw [prod_mul_distrib, prod_const, (mem_powersetCard.1 hs).2, mul_comm]

theorem scalars {n : ℕ} (q : ℕ) (α : Fin (n + 1) → ℂ) (m : ℕ) :
    ∑ j ∈ range (n + 2), moebius q j * RamanujanBound.heckeValue q α j * (if j ≤ m then
      ((√q : ℝ) : ℂ) ^ ((m - j) * n) * ((univ.val.map α).map fun a => PowerSeries.mk (a ^ ·)).prod.coeff (m - j) else 0) =
      if m = 0 then 1 else 0 := by
  have e : ((univ.val.map α).map fun a => 1 - Polynomial.C (((√q : ℝ) : ℂ) ^ n * a) * Polynomial.X).prod =
      ∑ j ∈ range (n + 2), Polynomial.monomial j (moebius q j * RamanujanBound.heckeValue q α j) := by
    refine Polynomial.funext fun x => ?_
    have := sum_heckeValue q fun i => x * α i
    simp only [heckeValue_mul, ← mul_assoc] at this
    rw [Multiset.map_map, ← Finset.prod_eq_multiset_prod, Polynomial.eval_prod, Polynomial.eval_finsetSum]
    simp only [Polynomial.eval_monomial, this]
    refine prod_congr rfl fun i _ => ?_
    simp only [Function.comp, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    ring
  have h := congrArg (PowerSeries.coeff m) (prod_mul_geometric (univ.val.map α) (((√q : ℝ) : ℂ) ^ n))
  rw [e, ← Polynomial.coeToPowerSeries.ringHom_apply, map_sum, sum_mul, map_sum, PowerSeries.coeff_one] at h
  rw [← h]
  refine sum_congr rfl fun j _ => ?_
  rw [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_monomial, PowerSeries.monomial_eq_C_mul_X_pow, mul_assoc (PowerSeries.C _),
    PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_rescale, ← pow_mul, mul_comm n]

variable {E : Type} [Field E] [NumberField E] {n : ℕ} {v : GaussianFoundations.Ideles.Place E}

theorem lattices {u : RamanujanBound.Cusp.LatAt n v → ℂ} {t : ℕ → ℂ} (ht : ∀ j A, ∑ C ∈ subs j A, u C = t j * u A) (B : RamanujanBound.Cusp.LatAt n v) (m : ℕ) :
    ∑ j ∈ range (n + 1), moebius (GaussianFoundations.Ideles.pnorm v) j * (∑ C ∈ RamanujanBound.Lat.down j B, u C) * (if j ≤ m then t (m - j) else 0) =
      (if m = 0 then 1 else 0) * u B := by
  classical
  have h : ∑ A ∈ subs m B, (if A = B then 1 else 0) * u A = (if m = 0 then 1 else 0) * u B := by
    have : B ∈ subs m B ↔ m = 0 := by rw [mem_sublattices, and_iff_right le_rfl]; omega
    simp [this]
  rw [← h, ← sum_congr rfl fun A _ => congrArg (· * u A) (by convert sum_down A B)]
  simp only [sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun C hC => ?_
  obtain ⟨-, hle, hl⟩ := RamanujanBound.Primitive.mem_down_iff.1 hC
  simp only [mul_assoc, ← mul_sum, ite_mul, one_mul, zero_mul, ← sum_filter]
  congr 1
  split_ifs with hj
  · rw [mul_comm, ← ht]
    refine sum_congr ?_ fun _ _ => rfl
    ext A
    rw [mem_filter, mem_sublattices, mem_sublattices, hl, Nat.cast_sub hj]
    constructor
    · rintro ⟨a, b⟩
      exact ⟨⟨a.trans hle, by omega⟩, a⟩
    · rintro ⟨⟨-, b⟩, a⟩
      exact ⟨a, by omega⟩
  · rw [mul_zero]
    refine (sum_eq_zero fun A hA => ?_).symm
    rw [mem_filter, mem_sublattices] at hA
    have := RamanujanBound.Lat.level_mono hA.2
    omega

theorem sum_smul (u : RamanujanBound.Cusp.LatAt n v → ℂ) (j : ℕ) (g : GL (Fin n) (v.adicCompletion E)) (B : RamanujanBound.Cusp.LatAt n v) :
    ∑ C ∈ subs j (g • B), u C = ∑ C ∈ subs j B, u (g • C) :=
  (sum_equiv (MulAction.toPerm g) (fun _ => (smul_mem_sublattices_iff g).symm) fun _ _ => rfl).symm

end SatP

theorem s_sat : St_sat := by
  intro k _ _ _ n hn v φ α hφ hT
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hu : RamanujanBound.Statement.IsUnramified v fun g => φ (toG g) := fun a ha g => by
    simp only [map_mul]
    exact hφ _ (mem_congruence.2 ⟨mem_At a, by rwa [locPart_toG, RamanujanBound.Cusp.comp_matrixAt]⟩) _
  refine ⟨hu, fun ϖ hϖ j _ hj g => ?_⟩
  rw [RamanujanBound.Cusp.finsum_eq_heckeOp hu hϖ hj]
  have ht (i : ℕ) (A : RamanujanBound.Cusp.LatAt (n + 1) v) : ∑ C ∈ subs i A, RamanujanBound.Cusp.latFun v (fun g => φ (toG g)) C g =
      Adelic.heckeValue (n + 1) v i (univ.val.map α) * RamanujanBound.Cusp.latFun v (fun g => φ (toG g)) A g := by
    have := congrFun (hT i) (toG (g * RamanujanBound.Statement.matrixAt v (RamanujanBound.Lat.rep A)))
    rw [hecke_eq hφ] at this
    conv_lhs => rw [← RamanujanBound.Lat.rep_smul (A := A)]
    refine (SatP.sum_smul _ i _ _).trans (.trans (sum_congr rfl fun C _ => ?_) this)
    rw [RamanujanBound.Cusp.latFun_smul hu, RamanujanBound.Cusp.latFun, map_mul]
  have hq : (GaussianFoundations.Ideles.pnorm v : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Ideal.absNorm_eq_zero_iff.not.2 v.ne_bot)
  refine sub_eq_zero.1 (SatP.unique (n := n + 1) (c := moebius (GaussianFoundations.Ideles.pnorm v))
    (t := fun i => Adelic.heckeValue (n + 1) v i (univ.val.map α))
    (d := fun i => RamanujanBound.Cusp.heckeOp v i (fun g => φ (toG g)) g - RamanujanBound.heckeValue (GaussianFoundations.Ideles.pnorm v) α i * φ (toG g))
    (fun i => prod_ne_zero_iff.2 fun l _ => neg_ne_zero.2 (pow_ne_zero _ hq)) ?_ (fun m => ?_) j hj)
  · simp [Adelic.heckeValue, List.prod_ofFn, map_prod]
  · have h₁ := SatP.lattices ht (RamanujanBound.Lat.std _ _ _) m
    rw [RamanujanBound.Cusp.latFun_std hu, ← SatP.scalars (GaussianFoundations.Ideles.pnorm v) α m, sum_mul, ← sub_eq_zero, ← sum_sub_distrib] at h₁
    refine .trans (sum_congr rfl fun i _ => ?_) h₁
    rw [mul_sub, sub_mul, mul_right_comm _ _ (φ _), ← mul_assoc]
    rfl

end GeneralLinearForms.Link.R
