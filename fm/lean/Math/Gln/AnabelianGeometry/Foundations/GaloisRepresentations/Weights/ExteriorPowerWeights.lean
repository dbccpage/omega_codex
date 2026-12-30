import Gln.AnabelianGeometry.Foundations.EtaleCohomology.WeightGap.DirectSum
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.GenericPurity.RealSheafWeights
open LocalSystemEquidistribution GenericPurity PushforwardCyclotomicCharacter
section
variable {E : Type} [Field E] {d : ℕ} (k : ℕ)
def wd (X : Matrix (Fin d) (Fin d) E) : Matrix (Set.powersetCard (Fin d) k) (Set.powersetCard (Fin d) k) E :=
  LinearMap.toMatrix ((Pi.basisFun E (Fin d)).exteriorPower k) ((Pi.basisFun E (Fin d)).exteriorPower k) (exteriorPower.map k (toLin' X))
theorem wd_one : wd k (1 : Matrix (Fin d) (Fin d) E) = 1 := by rw [wd, toLin'_one, exteriorPower.map_id, LinearMap.toMatrix_id]
theorem wd_mul (X Y : Matrix (Fin d) (Fin d) E) : wd k (X * Y) = wd k X * wd k Y := by
  rw [wd, toLin'_mul, exteriorPower.map_comp, LinearMap.toMatrix_comp _ ((Pi.basisFun E (Fin d)).exteriorPower k)]; rfl
theorem wd_apply (X : Matrix (Fin d) (Fin d) E) (s t) : wd k X s t = (X.submatrix (Set.powersetCard.ofFinEmbEquiv.symm s) (Set.powersetCard.ofFinEmbEquiv.symm t)).det := by
  rw [wd, LinearMap.toMatrix_apply, exteriorPower.basis_repr_apply, exteriorPower.basis_apply, exteriorPower.ιMulti_family, exteriorPower.map_apply_ιMulti,
    exteriorPower.ιMultiDual_apply_ιMulti, ← det_transpose]
  congr 1; ext i j; simp
theorem wd_tr [IsAlgClosed E] (X : Matrix (Fin d) (Fin d) E) (hk : k ≤ d) : (wd k X).trace = X.charpoly.roots.esymm k := by
  have h1 := charpoly_coeff_eq_sum_minors X k (by simpa using hk)
  have hn : X.charpoly.natDegree = d := by simp
  have h2 := Polynomial.coeff_eq_esymm_roots_of_splits (IsAlgClosed.splits X.charpoly) (k := d - k) (by omega)
  rw [hn, X.charpoly_monic.leadingCoeff, show d - (d - k) = k by omega, one_mul] at h2
  rw [Fintype.card_fin, h2] at h1
  rw [mul_left_cancel₀ (by simp) h1, trace, Finset.sum_subtype (p := (· ∈ Set.powersetCard (Fin d) k)) (F := inferInstance) _ (by simp)]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [diag, wd_apply, ← det_submatrix_equiv_self (s.1.orderIsoOfFin s.2).toEquiv]; rfl
end
variable {l : ℕ} [Fact l.Prime] {A : Type} [CommRing A] [IsDomain A]
theorem ext (X : LadicGaloisSystem l A) {k : ℕ} (hk : k ≤ X.d) : ∃ Y : LadicGaloisSystem l A, Ker X Y ∧ ∀ g, rt Y g = ((rt X g).powersetCard k).map Multiset.prod := by
  let e := (Fintype.equivFin (Set.powersetCard (Fin X.d) k)).symm
  refine ⟨mk ⟨⟨fun g => (wd k (M X g)).submatrix e e, by simp [wd_one]⟩, fun a b => by simp [wd_mul, submatrix_mul_equiv]⟩ fun i j => ?_, fun g h => ?_, fun g => ?_⟩
  · have := (Gd l (FractionFieldGaloisGroup A)).sum_mem (t := Finset.univ) fun (σ : Equiv.Perm (Fin k)) _ => (Gd l (FractionFieldGaloisGroup A)).smul_mem
      ((Gd l (FractionFieldGaloisGroup A)).prod_mem (t := Finset.univ) fun a _ => gm X (Set.powersetCard.ofFinEmbEquiv.symm (e i) (σ a)) (Set.powersetCard.ofFinEmbEquiv.symm (e j) a)) (Equiv.Perm.sign σ : ℤ)
    convert this using 1; ext g; simp [wd_apply, det_apply']
  · change (wd k (M X g)).submatrix e e = 1; simp [h, wd_one]
  · refine ps_inj (zero_notMem_system_eigenvalues _ _) (fun h => ?_) 0 fun n _ => ?_
    · obtain ⟨s, hs, h⟩ := Multiset.mem_map.1 h
      exact zero_notMem_system_eigenvalues X g (Multiset.mem_of_le (Multiset.mem_powersetCard.1 hs).1 (Multiset.prod_eq_zero_iff.1 h))
    · rw [powerSum_eigenvalues_eq_trace_pow]
      refine (e.sum_comp fun i => wd k (M X (g ^ n)) i i).trans ((wd_tr k _ hk).trans ?_)
      change (rt X (g ^ n)).esymm k = _
      rw [system_eigenvalues_pow, Multiset.esymm, Multiset.powersetCard_map, ps]
      simp [Multiset.prod_map_pow]
theorem pw (X : LadicGaloisSystem l A) (j : ℕ) : ∃ Y : LadicGaloisSystem l A, Ker X Y ∧ (∀ g, (M Y g).trace = (M X g).trace ^ j) ∧ (∀ g, ∀ x ∈ rt X g, x ^ j ∈ rt Y g) ∧
    ∀ g (io : PadicAlgCl l →+* ℂ) (t : ℝ), (∀ x ∈ rt X g, ‖io x‖ ≤ t) → ∀ y ∈ rt Y g, ‖io y‖ ≤ t ^ j := by
  induction j with
  | zero => exact ⟨one l A, fun _ _ => rfl, by simp [tr_unit], by simp [rt_one_eq_singleton], by simp [rt_one_eq_singleton]⟩
  | succ j ih =>
    obtain ⟨Y, a, b, c, d⟩ := ih
    refine ⟨tensorSystem Y X, a.ker_tensor₂ fun _ h => h, fun g => by rw [trace_tensorSystem₂, b, pow_succ], fun g x hx => ?_, fun g io t h y hy => ?_⟩
    · rw [eigenvalues_tensorSystem, mem_pairwiseMul]; exact ⟨_, c g x hx, x, hx, (pow_succ _ _).symm⟩
    · rw [eigenvalues_tensorSystem, mem_pairwiseMul] at hy
      obtain ⟨x, hx, y, hy, rfl⟩ := hy
      rw [map_mul, norm_mul, pow_succ]
      exact mul_le_mul (d g io t h x hx) (h y hy) (norm_nonneg _) ((norm_nonneg _).trans (d g io t h x hx))
open Filter Topology in
theorem pringsheim_bound_powerSum_sub {B C : Multiset ℂ} {ρ : ℝ} {s : ℕ → ℝ} (hs : ∀ n, 0 ≤ s n) (h : ∀ n, 1 ≤ n → (s n : ℂ) = ps B n - ps C n) (hB : ∀ x ∈ B, ‖x‖ ≤ ρ) (h0 : 0 ≤ ρ) :
    ∃ c : ℝ, ∀ n, 1 ≤ n → s n ≤ c * ρ ^ n := by
  have key : ∀ β, B.count β ≠ C.count β → ‖β‖ ≤ ρ := fun β hne => by
    by_cases h0 : β = 0
    · simpa [h0]
    obtain ⟨b, h1, h2, h3⟩ := av3 B C h0 hne
    have := le_of_tendsto_of_tendsto' (h3 b rfl).norm ((Complex.continuous_re.tendsto _).comp (h3 (‖b‖ : ℝ) (by simp))) fun N => by
      simp only [Function.comp, av, norm_smul, Complex.smul_re, Complex.re_sum, smul_eq_mul]
      rw [Real.norm_of_nonneg (by positivity)]
      gcongr
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => le_of_eq ?_)
      rw [← h _ (by omega), norm_div, norm_pow, ← Complex.ofReal_pow, ← Complex.ofReal_div, Complex.ofReal_re, Complex.norm_real, Real.norm_of_nonneg (hs _)]
    have h4 : (B.count b : ℂ) - C.count b ≠ 0 := fun e => h2 (by exact_mod_cast sub_eq_zero.1 e)
    have h5 := (norm_pos_iff.2 h4).trans_le this
    simp only [Complex.sub_re, Complex.natCast_re, sub_pos, Nat.cast_lt] at h5
    have := hB _ (Multiset.count_pos.1 (Nat.zero_lt_of_lt h5))
    rw [Complex.norm_real, norm_norm] at this
    exact h1.trans this
  refine ⟨(B - C).card + (C - B).card, fun n hn => ?_⟩
  rw [← Real.norm_of_nonneg (hs n), ← Complex.norm_real, h n hn, ← ps_sub, add_mul]
  refine (norm_sub_le _ _).trans (add_le_add (ps_le (fun x hx => key x ?_) n) (ps_le (fun x hx => key x ?_) n)) <;>
  · have := Multiset.count_pos.2 hx
    rw [Multiset.count_sub] at this; omega
theorem pp (s : Multiset ℝ) (t : ℝ) : s.sum - s.card * t ≤ (s.map fun a => max (a - t) 0).sum ∧ 0 ≤ (s.map fun a => max (a - t) 0).sum ∧
    (s.map fun a => max (a - t) 0).sum = (s.filter (t < ·)).sum - (s.filter (t < ·)).card * t := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have := le_max_left (a - t) 0
    have := le_max_right (a - t) 0
    simp only [Multiset.sum_cons, Multiset.map_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one]
    refine ⟨by linarith, by linarith, ?_⟩
    by_cases h : t < a
    · rw [Multiset.filter_cons_of_pos _ h, max_eq_left (by linarith), h3]; simp; ring
    · rw [Multiset.filter_cons_of_neg _ h, max_eq_right (by linarith), h3]; simp
theorem multiset_map_finset_sum₃₀ {ι α β : Type} (s : Finset ι) (D : ι → Multiset α) (f : α → β) : (∑ i ∈ s, D i).map f = ∑ i ∈ s, (D i).map f := map_sum (Multiset.mapAddMonoidHom f) D s
theorem weights_eq_of_exteriorPower_bounds {ι : Type} [Fintype ι] (D : ι → Multiset ℝ) (w : ι → ℝ) (h1 : ∀ i, (D i).sum = (D i).card * w i)
    (h2 : ∀ s ≤ ∑ i, D i, ∃ t ≤ ∑ i, Multiset.replicate (D i).card (w i), t.card = s.card ∧ s.sum ≤ t.sum) (i) : ∀ a ∈ D i, a = w i := by
  obtain ⟨t, t1, t2, t3⟩ := h2 _ (Multiset.filter_le (w i < ·) _)
  obtain ⟨u, hu⟩ := Multiset.le_iff_exists_add.1 t1
  have e1 := congrArg (fun s => (s.map fun a => max (a - w i) 0).sum) hu
  have e2 := (pp (∑ i, D i) (w i)).2.2
  have e3 := (pp t (w i)).1
  have e4 := (pp u (w i)).2.1
  rw [← t2] at e2
  simp only [Multiset.map_add, Multiset.sum_add, multiset_map_finset_sum₃₀, Multiset.sum_sum, Multiset.map_replicate, Multiset.sum_replicate, nsmul_eq_mul] at e1 e2
  have e5 : ∀ j ∈ Finset.univ, (D j).card * max (w j - w i) 0 ≤ ((D j).map fun a => max (a - w i) 0).sum := fun j _ => by
    rw [mul_max_of_nonneg _ _ (by positivity), mul_zero, mul_sub, ← h1]; exact max_le (pp _ _).1 (pp _ _).2.1
  have e6 := (Finset.sum_eq_sum_iff_of_le e5).1 (le_antisymm (Finset.sum_le_sum e5) (by linarith)) i (Finset.mem_univ _)
  have e7 : ∀ a ∈ D i, a ≤ w i := fun a ha => by
    have := Multiset.all_zero_of_le_zero_le_of_sum_eq_zero (s := (D i).map fun a => max (a - w i) 0) (by simp) (by simpa using e6.symm) _ (Multiset.mem_map_of_mem _ ha)
    simpa using this
  intro a ha
  have := Multiset.all_zero_of_le_zero_le_of_sum_eq_zero (s := (D i).map fun a => w i - a) (by simpa using e7) (by rw [Multiset.sum_map_sub]; simp [h1]) _ (Multiset.mem_map_of_mem _ ha)
  linarith
end PadicSections.G.FunctionFieldLanglands.GenericPurity.RealSheafWeights
