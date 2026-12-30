import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.CohomologyStatements

noncomputable section
namespace ProPGrothendieck.IR
open Matrix MvPowerSeries Finsupp
open scoped MvPowerSeries.WithPiTopology Classical
section
variable {V J A B : Type} [CommRing A] [CommRing B] (w : J → ℕ) {n m : ℕ} {f g f' g' : MvPowerSeries J B}
def nbF (n : ℕ) : AddSubgroup (MvPowerSeries J B) := ⨅ (d) (_ : weight w d < n), (LinearMap.ker (coeff d)).toAddSubgroup
def nbE (n : ℕ) (f g : MvPowerSeries J B) : Prop := f ∈ nbF w n ∧ g - f ∈ nbF w (n + 1)
variable {w}
theorem mem_weightFiltration_iff₃ : f ∈ nbF w n ↔ ∀ d, weight w d < n → coeff d f = 0 := by simp [nbF]
theorem mem_weightFiltration_zero₂ : f ∈ nbF w 0 := by simp [nbF]
theorem mem_weightFiltration_of_le (h : f ∈ nbF w n) (l : m ≤ n) : f ∈ nbF w m := mem_weightFiltration_iff₃.2 fun d o => mem_weightFiltration_iff₃.1 h d (o.trans_le l)
theorem mul_mem_weightFiltration (h : f ∈ nbF w n) (h' : g ∈ nbF w m) : f * g ∈ nbF w (n + m) := mem_weightFiltration_iff₃.2 fun d o => by
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x e => ?_
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 e, map_add] at o
  by_cases a : weight w x.1 < n
  · rw [mem_weightFiltration_iff₃.1 h _ a, zero_mul]
  · rw [mem_weightFiltration_iff₃.1 h' _ (by omega), mul_zero]
theorem mul_mem_weightFiltration_left (f) (h : g ∈ nbF w m) : f * g ∈ nbF w m := mem_weightFiltration_of_le (mul_mem_weightFiltration mem_weightFiltration_zero₂ h) (by omega)
theorem X_mem_weightFiltration (j : J) : (X j : MvPowerSeries J B) ∈ nbF w (w j) := mem_weightFiltration_iff₃.2 fun d o => by
  rw [coeff_X, if_neg]
  rintro rfl
  simp [weight_single] at o
theorem constantCoeff_eq_zero_of_mem_weightFiltration (h : f ∈ nbF w (n + 1)) : constantCoeff f = 0 := mem_weightFiltration_iff₃.1 h 0 (by simp)
theorem nbE.r (h : nbE w n f g) : g ∈ nbF w n := by simpa using add_mem (mem_weightFiltration_of_le h.2 n.le_succ) h.1
theorem nbE.mul (h : nbE w n f g) (h' : nbE w m f' g') : nbE w (n + m) (f * f') (g * g') := ⟨mul_mem_weightFiltration h.1 h'.1, by
  rw [show g * g' - f * f' = (g - f) * g' + f * (g' - f') by ring]
  exact add_mem (mem_weightFiltration_of_le (mul_mem_weightFiltration h.2 h'.r) (by omega)) (mem_weightFiltration_of_le (mul_mem_weightFiltration h.1 h'.2) (by omega))⟩
theorem weight_congr_prod {I : Type} (s : Finset I) {n : I → ℕ} {f g : I → MvPowerSeries J B} (h : ∀ i, nbE w (n i) (f i) (g i)) : nbE w (∑ i ∈ s, n i) (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨mem_weightFiltration_zero₂, by simp⟩
  | insert a s o ih => simpa only [Finset.sum_insert o, Finset.prod_insert o] using (h a).mul ih
variable [TopologicalSpace A] [TopologicalSpace B] [T2Space B] [IsTopologicalRing B]
theorem mem_weightFiltration_of_hasSum {I : Type} {t : I → MvPowerSeries J B} (s : HasSum t f) (h : ∀ i, t i ∈ nbF w n) : f ∈ nbF w n := mem_weightFiltration_iff₃.2 fun d o =>
  (s.map (coeff d) (WithPiTopology.continuous_coeff B d)).unique (by simpa only [Function.comp_def, fun i => mem_weightFiltration_iff₃.1 (h i) d o] using hasSum_zero)
theorem weight_congr_map_of_variables {θ θ' : MvPowerSeries V A →+* MvPowerSeries J B} (c : Continuous θ) (c' : Continuous θ') (e : ∀ a, θ' (C a) = θ (C a)) {u : V → ℕ} (h : ∀ v, nbE w (u v) (θ (X v)) (θ' (X v)))
    {f} (l : f ∈ nbF u n) : nbE w n (θ f) (θ' f) := by
  have s := WithPiTopology.hasSum_of_monomials_self f
  have : ∀ d, nbE w n (θ (monomial d (coeff d f))) (θ' (monomial d (coeff d f))) := fun d => by
    by_cases o : weight u d < n
    · simp [mem_weightFiltration_iff₃.1 l d o, nbE]
    have := nbE.mul (f := θ (C (coeff d f))) ⟨mem_weightFiltration_zero₂, by rw [sub_self]; exact zero_mem _⟩ (weight_congr_prod d.support fun v => weight_congr_prod (Finset.range (d v)) fun _ => h v)
    simp only [Finset.sum_const, Finset.prod_const, Finset.card_range, zero_add] at this
    simp only [monomial_eq', map_mul, Finsupp.prod, map_prod, map_pow, e]
    exact ⟨mem_weightFiltration_of_le this.1 (not_lt.1 o), mem_weightFiltration_of_le this.2 (Nat.succ_le_succ (not_lt.1 o))⟩
  exact ⟨mem_weightFiltration_of_hasSum (s.map θ c) fun d => (this d).1, mem_weightFiltration_of_hasSum ((s.map θ' c').sub (s.map θ c)) fun d => (this d).2⟩
theorem mvPowerSeries_continuous_ringHom_ext {θ θ' : MvPowerSeries V A →+* MvPowerSeries J B} (c : Continuous θ) (c' : Continuous θ') (e : ∀ a, θ' (C a) = θ (C a)) (h : ∀ v, θ' (X v) = θ (X v)) (f) : θ' f = θ f :=
  sub_eq_zero.1 (MvPowerSeries.ext fun d => mem_weightFiltration_iff₃.1 (weight_congr_map_of_variables (w := 0) (u := 0) c c' e (fun v => ⟨mem_weightFiltration_zero₂, by rw [h, sub_self]; exact zero_mem _⟩) mem_weightFiltration_zero₂).2 d (by simp [weight_apply]))
end
theorem exists_continuous_mvPowerSeries_substitution {V J A k : Type} [Finite V] [CommRing A] [UniformSpace A] [IsTopologicalRing A] [IsUniformAddGroup A] [Field k] [UniformSpace k] [DiscreteUniformity k] (π : A →+* k) (c : Continuous π)
    (a : V → MvPowerSeries J k) (h : ∀ v, constantCoeff (a v) = 0) : ∃ θ : MvPowerSeries V A →+* MvPowerSeries J k, Continuous θ ∧ (∀ r, θ (C r) = C (π r)) ∧ ∀ v, θ (X v) = a v := by
  have e : HasEval a := ⟨fun v => WithPiTopology.isTopologicallyNilpotent_of_constantCoeff_zero (h v), by simp⟩
  have c' : Continuous ((C (σ := J)).comp π) := WithPiTopology.continuous_C.comp c
  refine ⟨eval₂Hom c' e, ?_, fun r => ?_, fun v => ?_⟩ <;> rw [coe_eval₂Hom]
  exacts [continuous_eval₂ c' e, eval₂_C _ _ r, eval₂_X _ _ v]
theorem eq_zero_of_prod_iterate_eq_charP {p : ℕ} [Fact p.Prime] {J k : Type} [Field k] [CharP k p] {w : J → ℕ} {τ : MvPowerSeries J k → MvPowerSeries J k} (t : ∀ n f, f ∈ nbF w n → nbE w n f (τ f)) {o : J} (wo : w o = 0) {a b : ℕ} (l : a < b)
    {F G} (e : ∏ i ∈ Finset.range (p ^ b), τ^[i] F = (1 + X o) ^ p ^ a * ∏ i ∈ Finset.range (p ^ b), τ^[i] G) : F = 0 ∧ G = 0 := by
  have pp : p.Prime := Fact.out
  have : CharP (MvPowerSeries J k) p := charP_of_injective_ringHom (C_injective (σ := J) (R := k)) p
  have c1 : ∀ (f : MvPowerSeries J k) d, coeff (p ^ b • d) (f ^ p ^ b) = coeff d f ^ p ^ b := fun f d => by
    rw [← map_iterateFrobenius_expand p pp.ne_zero, coeff_map, coeff_expand_smul, iterateFrobenius_def]
  have c2 : ∀ (f : MvPowerSeries J k) (d : J →₀ ℕ), ¬ p ^ b ∣ d o → coeff d (f ^ p ^ b) = 0 := fun f d n => by
    rw [← map_iterateFrobenius_expand p pp.ne_zero, coeff_map, coeff_expand_of_not_dvd _ _ _ n, map_zero]
  have nd : ¬ p ^ b ∣ p ^ a := fun h => by have := (Nat.pow_dvd_pow_iff_le_right pp.one_lt).1 h; omega
  have it : ∀ n f, f ∈ nbF w n → (∏ i ∈ Finset.range (p ^ b), τ^[i] f) - f ^ p ^ b ∈ nbF w (p ^ b * n + 1) := fun n f h => by
    simpa using (weight_congr_prod (Finset.range (p ^ b)) (f := fun _ => f) (n := fun _ => n) (g := fun i => τ^[i] f) fun i => by
      induction i with
      | zero => exact ⟨h, by simp⟩
      | succ i ih => exact ⟨h, by simpa [Function.iterate_succ_apply'] using add_mem (t n _ ih.r).2 ih.2⟩).2
  have : ∀ n, F ∈ nbF w n ∧ G ∈ nbF w n := fun n => by
    induction n with
    | zero => exact ⟨mem_weightFiltration_zero₂, mem_weightFiltration_zero₂⟩
    | succ n ih =>
      have H := mem_weightFiltration_iff₃.1 (sub_mem (it n F ih.1) (mul_mem_weightFiltration_left ((1 + X o) ^ p ^ a) (it n G ih.2)))
      rw [e, mul_sub, sub_sub_sub_cancel_left, add_pow_char_pow, one_pow, add_mul, one_mul, X_pow_eq] at H
      have g : ∀ d, weight w d < n + 1 → coeff d G = 0 := fun d u => by
        have := H (single o (p ^ a) + p ^ b • d) (by simp [weight_single, wo, Nat.mul_le_mul_left _ (Nat.lt_succ_iff.1 u)])
        rw [map_sub, map_add, coeff_add_monomial_mul, c1, c2 F, c2 G] at this
        · simpa [pp.ne_zero] using this
        all_goals simpa [Nat.dvd_add_left] using nd
      refine ⟨mem_weightFiltration_iff₃.2 fun d u => ?_, mem_weightFiltration_iff₃.2 g⟩
      have := H (p ^ b • d) (by simp [Nat.mul_le_mul_left _ (Nat.lt_succ_iff.1 u)])
      rw [map_sub, map_add, coeff_monomial_mul, c1, c1, g d u, ite_eq_right_iff.2 fun z => by
        rw [c2 G _ fun y => nd ((Nat.dvd_sub_iff_right (single_le_iff.1 z) (by simp)).1 (by simpa using y)), mul_zero]] at this
      simpa [pp.ne_zero] using this
  exact ⟨MvPowerSeries.ext fun d => mem_weightFiltration_iff₃.1 (this _).1 d (Nat.lt_succ_self _), MvPowerSeries.ext fun d => mem_weightFiltration_iff₃.1 (this _).2 d (Nat.lt_succ_self _)⟩
section
variable {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] {σ : MvPowerSeries (Option I) ℤ_[p] →+* MvPowerSeries (Option I) ℤ_[p]}
theorem padicInt_ringHom_ext_of_continuous {R : Type} [Ring R] [TopologicalSpace R] [T2Space R] {f g : ℤ_[p] →+* R} (c : Continuous f) (c' : Continuous g) (a) : f a = g a :=
  congrFun (PadicInt.denseRange_natCast.equalizer c c' (funext fun n => by simp)) a
theorem exists_linear_part_pow_eq_one (c : Continuous σ) (h : ∀ i d, d none ≠ 0 ∨ d = 0 → coeff d (σ (X (some i))) = 0) {q : ℕ} (hq : ∀ f, σ^[q] f = f) : ∃ M : Matrix I I ℤ_[p], M ^ q = 1 ∧
    ∀ s i, σ (X (some i)) - (M.map C *ᵥ (X ∘ some)) i ∈ nbF (·.elim 0 fun _ => s) (s * 2) := by
  have cf : ∀ (M : Matrix I I ℤ_[p]) i j, coeff (single (some j) 1) ((M.map C *ᵥ (X ∘ some)) i) = M i j := fun M i j => by
    simp [mulVec, dotProduct, coeff_X, single_left_inj]
  obtain ⟨M, hM⟩ : ∃ M : Matrix I I ℤ_[p], ∀ s i, σ (X (some i)) - (M.map C *ᵥ (X ∘ some)) i ∈ nbF (·.elim 0 fun _ => s) (s * 2) := ⟨.of fun i j => coeff (single (some j) 1) (σ (X (some i))), fun s i => mem_weightFiltration_iff₃.2 fun d o => by
    by_cases e : ∃ j, d = single (some j) 1
    · obtain ⟨j, rfl⟩ := e
      rw [map_sub, cf, of_apply, sub_self]
    rw [map_sub, h i d, zero_sub, neg_eq_zero]
    · simp [mulVec, dotProduct, coeff_X, not_exists.1 e]
    by_contra! n
    obtain ⟨_ | j, u⟩ := DFunLike.ne_iff.1 n.2
    · exact u n.1
    obtain ⟨d, rfl⟩ := exists_add_of_le (single_le_iff.2 (Nat.one_le_iff_ne_zero.2 u))
    obtain ⟨_ | l, u⟩ := DFunLike.ne_iff.1 fun z : d = 0 => e ⟨j, by simp [z]⟩
    · exact u (by simpa using n.1)
    obtain ⟨d, rfl⟩ := exists_add_of_le (single_le_iff.2 (Nat.one_le_iff_ne_zero.2 u))
    simp [weight_single] at o
    omega⟩
  have sm : ∀ (M : Matrix I I ℤ_[p]) (v : I → MvPowerSeries (Option I) ℤ_[p]) n i, (∀ j, v j ∈ nbF (·.elim 0 fun _ => 1) n) → (M.map C *ᵥ v) i ∈ nbF (·.elim 0 fun _ => 1) n :=
    fun M v n i a => sum_mem fun j _ => mul_mem_weightFiltration_left _ (a j)
  have it : ∀ n i, σ^[n] (X (some i)) - ((M ^ n).map C *ᵥ (X ∘ some)) i ∈ nbF (·.elim 0 fun _ => 1) 2 := fun n i => by
    induction n with
    | zero => simp [Matrix.map_one]
    | succ n ih =>
      convert add_mem (weight_congr_map_of_variables c c (fun _ => rfl) (by
        rintro (_ | j)
        exacts [⟨mem_weightFiltration_zero₂, by simp⟩, ⟨by simpa using add_mem (mem_weightFiltration_of_le (hM 1 j) one_le_two) (sm M (X ∘ some) 1 j fun l => X_mem_weightFiltration (some l)), by simp⟩]) ih).1 (sm (M ^ n) _ _ i (hM 1)) using 1
      have : ∀ a, σ (C a) = C a := padicInt_ringHom_ext_of_continuous (f := σ.comp C) (c.comp WithPiTopology.continuous_C) WithPiTopology.continuous_C
      rw [Function.iterate_succ_apply', pow_succ, Matrix.map_mul, ← mulVec_mulVec]
      simp [mulVec, dotProduct, this, mul_sub]
  refine ⟨M, Matrix.ext fun i j => ?_, hM⟩
  have := mem_weightFiltration_iff₃.1 (it q i) (single (some j) 1) (by simp [weight_single])
  rw [hq, map_sub, cf, sub_eq_zero] at this
  simp [← this, coeff_X, single_left_inj, one_apply, eq_comm]
theorem exists_embedding_mod_p_raising_weights {k : Type} [Field k] [CharP k p] [UniformSpace k] [DiscreteUniformity k] (π : ℤ_[p] →+* k) (cπ : Continuous π) (c : Continuous σ) (h0 : σ (X none) = X none)
    (h : ∀ i d, d none ≠ 0 ∨ d = 0 → coeff d (σ (X (some i))) = 0) {b : ℕ} (hq : ∀ f, σ^[p ^ b] f = f) : ∃ (J : Type) (w : Option J → ℕ) (ψ : _ →+* MvPowerSeries (Option J) k) (τ : _ → _),
    w none = 0 ∧ ψ (X none) = X none ∧ (∀ n f, f ∈ nbF w n → nbE w n f (τ f)) ∧ Function.Semiconj ψ σ τ ∧ ∀ f, ψ f = 0 → map π f = 0 := by
  obtain ⟨M, m1, m2⟩ := exists_linear_part_pow_eq_one c h hq
  obtain ⟨N, n1, n2⟩ : ∃ N : Matrix I I k, M.map π = N + 1 ∧ N ^ p ^ b = 0 := ⟨M.map π - 1, by simp, by
    cases isEmpty_or_nonempty I
    · exact Subsingleton.elim _ _
    rw [sub_pow_char_pow_of_commute _ _ (Commute.one_right _), one_pow, sub_eq_zero]
    rw [← RingHom.mapMatrix_apply, ← map_pow, m1, map_one]⟩
  obtain ⟨q, e⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne (p ^ b))
  rw [e] at n2
  let w : Option (I × Fin (q + 1)) → ℕ := (·.elim 0 fun u => 2 * q + 1 - u.2)
  let y : ℕ → I → MvPowerSeries (Option (I × Fin (q + 1))) k := fun n i => if h : n < q + 1 then X (some (i, ⟨n, h⟩)) else 0
  have y1 : ∀ n i, y n i ∈ nbF w (2 * q + 1 - n) := fun n i => by
    unfold y
    split_ifs with u
    exacts [X_mem_weightFiltration (w := w) (some (i, ⟨n, u⟩)), zero_mem _]
  obtain ⟨z, ez⟩ : ∃ z, z = ∑ n ∈ Finset.range (q + 1), (N ^ n).map C *ᵥ y n := ⟨_, rfl⟩
  have z1 : ∀ i, z i ∈ nbF w (q + 1) := fun i => by
    rw [ez, Finset.sum_apply]
    simp only [mulVec, dotProduct]
    exact sum_mem fun n a => sum_mem fun j _ => mul_mem_weightFiltration_left _ (mem_weightFiltration_of_le (y1 n j) (by have := Finset.mem_range.1 a; omega))
  have hz : ∀ {L : Type} (θ : _ →+* MvPowerSeries L k), (∀ r, θ (C r) = C r) → ∀ i, θ (z i) = (∑ n ∈ Finset.range (q + 1), (N ^ n).map C *ᵥ (θ ∘ y n)) i := fun θ a i => by
    simp [ez, mulVec, dotProduct, a]
  obtain ⟨ψ, p1, p2, p3⟩ := exists_continuous_mvPowerSeries_substitution π cπ (fun v : Option I => v.elim (X none) z) (by rintro (_ | i); exacts [constantCoeff_X _, constantCoeff_eq_zero_of_mem_weightFiltration (z1 i)])
  let r : ℕ → I → MvPowerSeries (Option (I × Fin (q + 1))) k := fun n => n.casesOn (fun i => ψ (σ (X (some i)) - (M.map C *ᵥ (X ∘ some)) i)) y
  have r1 : ∀ n < q + 1, ∀ i, r n i ∈ nbF w (2 * q + 1 - n + 1) := by
    rintro (_ | n) a i
    · exact mem_weightFiltration_of_le (weight_congr_map_of_variables p1 p1 (fun _ => rfl) (by rintro (_ | j); exacts [⟨mem_weightFiltration_zero₂, by simp⟩, ⟨by rw [p3]; exact z1 j, by simp⟩]) (m2 (q + 1) i)).1 (by omega)
    · exact mem_weightFiltration_of_le (y1 n i) (by omega)
  obtain ⟨τ, t1, t2, t3⟩ := exists_continuous_mvPowerSeries_substitution (.id k) continuous_id (fun v : Option (I × Fin (q + 1)) => X v + v.elim 0 fun u => r u.2 u.1) (by
    rintro (_ | u)
    · simp
    · simpa using constantCoeff_eq_zero_of_mem_weightFiltration (r1 _ u.2.2 u.1))
  obtain ⟨ρ, s1, s2, s3⟩ := exists_continuous_mvPowerSeries_substitution (.id k) continuous_id (fun v : Option (I × Fin (q + 1)) => v.elim (X none) fun u => if u.2 = 0 then X (some u.1) else 0) (by
    rintro (_ | u) <;> simp [apply_ite constantCoeff])
  refine ⟨_, w, ψ, τ, rfl, p3 _, fun n f => weight_congr_map_of_variables (θ := .id _) continuous_id t1 t2 fun v => ⟨X_mem_weightFiltration v, ?_⟩, mvPowerSeries_continuous_ringHom_ext (θ := τ.comp ψ) (θ' := ψ.comp σ) (t1.comp p1) (p1.comp c)
    (padicInt_ringHom_ext_of_continuous (f := (ψ.comp σ).comp C) (g := (τ.comp ψ).comp C) ((p1.comp c).comp WithPiTopology.continuous_C) ((t1.comp p1).comp WithPiTopology.continuous_C)) ?_,
    fun f a => (mvPowerSeries_continuous_ringHom_ext (θ := ρ.comp ψ) (θ' := map π) (s1.comp p1) (continuous_pi fun d => cπ.comp (WithPiTopology.continuous_coeff _ d)) (by simp [p2, s2]) ?_ f).trans (by simp [a])⟩
  · rw [t3]
    rcases v with _ | u
    · simp
    · simpa [w] using r1 _ u.2.2 u.1
  · rintro (_ | i)
    · simp [h0, p3, t3]
    have a : ∑ n ∈ Finset.range (q + 1), (N ^ n).map C *ᵥ r n = N.map C *ᵥ z + r 0 := by
      have := Finset.sum_range_succ' (fun n => (N ^ n).map C *ᵥ r n) (q + 1)
      rw [Finset.sum_range_succ, n2, Matrix.map_zero _ (map_zero _), zero_mulVec, add_zero] at this
      simp only [this, ez, mulVec_sum, mulVec_mulVec, pow_succ', Matrix.map_mul, pow_zero, Matrix.map_one _ (map_zero _) (map_one _), one_mulVec]
      rfl
    have n3 : ∀ i j, π (M i j) = (N + 1) i j := fun i j => congrFun₂ n1 i j
    rw [RingHom.comp_apply, RingHom.comp_apply, p3, Option.elim_some, hz τ t2, Finset.sum_congr rfl (g := fun n => (N ^ n).map C *ᵥ y n + (N ^ n).map C *ᵥ r n) fun n o => by
      rw [← mulVec_add]
      exact congrArg _ (funext fun j => by simp [y, Finset.mem_range_succ_iff.1 o, t3]), Finset.sum_add_distrib, a, ← ez]
    simp [r, mulVec, dotProduct, p2, p3, n3, add_mul, Finset.sum_add_distrib, one_apply, apply_ite C]
    ring
  · rintro (_ | i)
    · simp [p3, s3]
    rw [RingHom.comp_apply, p3, Option.elim_some, hz ρ s2, Finset.sum_eq_single 0 (fun n a o => by
      rw [show ρ ∘ y n = 0 from funext fun j => by simp [y, Finset.mem_range_succ_iff.1 a, s3, o], mulVec_zero]) (by simp)]
    simp [y, s3, Matrix.map_one]
end
theorem powerSeriesNotNorm_holds : PowerSeriesNotNorm := by
  intro p _ I _ σ a b P Q c h0 h hq l n e
  have := Fintype.ofFinite I
  let _ : UniformSpace (ZMod p) := ⊥
  have kp : ∀ x : ℤ_[p], PadicInt.toZMod x = 0 ↔ (p : ℤ_[p]) ∣ x := fun x => by rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
  obtain ⟨J, w, ψ, τ, w0, p0, t, s, k⟩ := exists_embedding_mod_p_raising_weights (σ := σ.toRingHom) PadicInt.toZMod (continuous_of_continuousAt_zero _ (continuousAt_const.congr (f := fun _ => 0) (by
    filter_upwards [Metric.ball_mem_nhds 0 one_pos] with x o using ((kp x).2 ((PadicInt.norm_lt_one_iff_dvd x).1 (mem_ball_zero_iff.1 o))).symm))) c h0 h hq
  replace k : ∀ f, ψ f = 0 → C (p : ℤ_[p]) ∣ f := fun f o => by
    choose g hg using fun d => (kp _).1 (congrArg (coeff d) (k f o))
    exact ⟨g, MvPowerSeries.ext fun d => (hg d).trans (coeff_C_mul d _ _).symm⟩
  have u : ∀ f, ∏ i ∈ Finset.range (p ^ b), σ^[i] (C (p : ℤ_[p]) * f) = C (p : ℤ_[p]) ^ p ^ b * ∏ i ∈ Finset.range (p ^ b), σ^[i] f := fun f => by
    simp [iterate_map_mul, Finset.prod_mul_distrib, Function.iterate_fixed (map_natCast σ p)]
  have : ∀ m : ℕ, C (p : ℤ_[p]) ^ m ∣ Q := fun m => by
    clear n
    induction m generalizing P Q with
    | zero => simp
    | succ m ih =>
      have s' : ∀ i f, ψ (σ^[i] f) = τ^[i] (ψ f) := fun i => s.iterate_right i
      obtain ⟨⟨P, rfl⟩, Q, rfl⟩ := (eq_zero_of_prod_iterate_eq_charP t w0 l (by simpa only [map_prod, map_mul, map_pow, map_add, map_one, p0, s'] using congrArg ψ e)).imp (k P) (k Q)
      rw [u, u, mul_left_comm] at e
      exact pow_succ' (C (p : ℤ_[p])) m ▸ mul_dvd_mul_left _ (ih P Q (mul_left_cancel₀ (pow_ne_zero _ ((map_ne_zero_iff _ C_injective).2 (NeZero.ne _))) e))
  refine n (MvPowerSeries.ext fun d => PadicInt.ext_of_toZModPow.1 fun m => ?_)
  obtain ⟨g, rfl⟩ := this m
  rw [← map_pow, coeff_C_mul, map_mul, map_pow, map_natCast, ← Nat.cast_pow, ZMod.natCast_self, zero_mul, map_zero, map_zero]
end ProPGrothendieck.IR
