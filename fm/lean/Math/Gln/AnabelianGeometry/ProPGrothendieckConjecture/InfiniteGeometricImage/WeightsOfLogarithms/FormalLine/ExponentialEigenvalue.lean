import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.InvariantForms.FiniteIndex
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.FormalLine.EulerOperator

noncomputable section
namespace ProPGrothendieck.SO.F
open PowerSeries Matrix Filter Topology
open scoped PowerSeries.WithPiTopology
section
variable {K A : Type} [Field K] [Ring A] [Algebra K A] (D : Module.End K A) (S : Submodule K A) (G : K → Prop)
def existsRootProductApplyMem (a : A) : Prop := ∃ M : Multiset K, (∀ κ ∈ M, G κ) ∧ Polynomial.aeval D (M.map fun κ => Polynomial.X - Polynomial.C κ).prod a ∈ S
variable {D S G}
theorem aeval_prod_X_sub_C_cons_apply (κ : K) (M : Multiset K) (a : A) : Polynomial.aeval D ((κ ::ₘ M).map fun κ => Polynomial.X - Polynomial.C κ).prod a = Polynomial.aeval D (M.map fun κ => Polynomial.X - Polynomial.C κ).prod (D a - κ • a) := by
  rw [Multiset.map_cons, Multiset.prod_cons, mul_comm, map_mul]; simp
theorem existsRootProductApplyMem_mul (l : ∀ a b, D (a * b) = D a * b + a * D b) (s : ∀ a ∈ S, D a ∈ S ∧ ∀ b, a * b ∈ S ∧ b * a ∈ S) (g : ∀ a b, G a → G b → G (a + b)) {a b} (u : existsRootProductApplyMem D S G a) (v : existsRootProductApplyMem D S G b) : existsRootProductApplyMem D S G (a * b) := by
  have st (q : Polynomial K) (a) (m : a ∈ S) : Polynomial.aeval D q a ∈ S := Polynomial.aeval_apply_smul_mem_of_le_comap m q D fun a m => (s a m).1
  obtain ⟨M, u1, u⟩ := u
  induction M using Multiset.induction_on generalizing a b with
  | empty => exact ⟨0, nofun, by simpa using ((s a (by simpa using u)).2 b).1⟩
  | cons κ M I =>
    obtain ⟨N, v1, v⟩ := v
    induction N using Multiset.induction_on generalizing b with
    | empty => exact ⟨0, nofun, by simpa using ((s b (by simpa using v)).2 a).2⟩
    | cons ι N J =>
      obtain ⟨P, p1, p⟩ := I ⟨_, v1, v⟩ (fun _ o => u1 _ (Multiset.mem_cons_of_mem o)) (aeval_prod_X_sub_C_cons_apply κ M a ▸ u)
      obtain ⟨R, r1, r⟩ := J (fun _ o => v1 _ (Multiset.mem_cons_of_mem o)) (aeval_prod_X_sub_C_cons_apply ι N b ▸ v)
      refine ⟨(κ + ι) ::ₘ (P + R), Multiset.forall_mem_cons.2 ⟨g _ _ (u1 _ (by simp)) (v1 _ (by simp)), fun _ o => (Multiset.mem_add.1 o).elim (p1 _) (r1 _)⟩, ?_⟩
      rw [aeval_prod_X_sub_C_cons_apply, show D (a * b) - (κ + ι) • (a * b) = (D a - κ • a) * b + a * (D b - ι • b) by simp only [l, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm]; module, map_add, Multiset.map_add, Multiset.prod_add]
      exact add_mem (by rw [mul_comm, map_mul (Polynomial.aeval D)]; exact st _ _ p) (by rw [map_mul (Polynomial.aeval D)]; exact st _ _ r)
theorem map_aeval_prod_X_sub_C_eq_prod_mul (f : A →ₗ[K] K) {γ : K} (h : ∀ a, f (D a) = γ * f a) (M : Multiset K) (a) : f (Polynomial.aeval D (M.map fun κ => Polynomial.X - Polynomial.C κ).prod a) = (M.map (γ - ·)).prod * f a := by
  induction M using Multiset.induction_on generalizing a with
  | empty => simp
  | cons κ M I => rw [aeval_prod_X_sub_C_cons_apply, I]; simp [h]; ring
end
theorem exists_coeff_trace_pow_sub_smul_eq_zero {K ι : Type} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι] [Nonempty ι] (e : K) (φ : K →+ K) (he : φ e = 1) (t n : Matrix ι ι K⟦X⟧)
    (h1 : ∀ r : ℕ, ∃ (L : List K) (γ : K), (∀ κ ∈ L, ∃ m : ℕ, φ κ = m) ∧ ∀ i j, (X : K⟦X⟧) ^ r ∣ (L.foldr (fun κ a => a * t - t * a - a.map (ulD e) - κ • a) n - (C γ * X : K⟦X⟧) • (1 : Matrix ι ι K⟦X⟧)) i j) :
    ∃ c : K, ∀ k j, coeff (j + 1) (((n - c • (X : K⟦X⟧) • (1 : Matrix ι ι K⟦X⟧)) ^ (k + 1)).trace) = 0 := by
  let d : K⟦X⟧ →ₗ[K] K⟦X⟧ := ⟨⟨ulD e, fun _ _ => by ext; simp [ulD, mul_add]⟩, fun _ _ => by ext; simp [ulD, mul_left_comm]⟩
  have dm (f g) : d (f * g) = d f * g + f * d g := by
    ext j
    simp only [d, ulD, LinearMap.coe_mk, AddHom.coe_mk, coeff_mk, coeff_mul, map_add, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x m => by rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 m]; push_cast; ring
  let D : Module.End K (Matrix ι ι K⟦X⟧) := LinearMap.mulRight K t - LinearMap.mulLeft K t - d.mapMatrix
  have De (a) : D a = a * t - t * a - a.map d := rfl
  have ne (j : ℕ) (M : Multiset K) (g : ∀ κ ∈ M, ∃ m : ℕ, φ κ = m) : (M.map (-((j + 1 : ℕ) * e) - ·)).prod ≠ 0 := Multiset.prod_ne_zero fun o => by
    obtain ⟨κ, m, o⟩ := Multiset.mem_map.1 o
    obtain ⟨m, q⟩ := g κ m
    rw [← sub_eq_zero.1 o, map_neg, ← nsmul_eq_mul, map_nsmul, he, neg_eq_iff_add_eq_zero, nsmul_one, ← Nat.cast_add, Nat.cast_eq_zero] at q
    omega
  have main (r : ℕ) : ∃ c : K, ∀ k j, j + 1 < r → coeff (j + 1) (((n - c • (X : K⟦X⟧) • (1 : Matrix ι ι K⟦X⟧)) ^ (k + 1)).trace) = 0 := by
    obtain ⟨L, γ, g, h⟩ := h1 r
    let S : Submodule K (Matrix ι ι K⟦X⟧) := ⟨⟨⟨{a | ∀ i j, (X : K⟦X⟧) ^ r ∣ a i j}, fun a b i j => dvd_add (a i j) (b i j)⟩, fun _ _ => dvd_zero _⟩, fun c a o i j => by simpa [Algebra.smul_def] using (o i j).mul_left _⟩
    have m (a) (o : a ∈ S) (b) : a * b ∈ S ∧ b * a ∈ S := ⟨fun i j => Finset.dvd_sum fun k _ => (o i k).mul_right _, fun i j => Finset.dvd_sum fun k _ => (o k j).mul_left _⟩
    have x (M : Multiset K) : Polynomial.aeval D (M.map fun κ => Polynomial.X - Polynomial.C κ).prod ((X : K⟦X⟧) • 1) = (M.map (-((0 + 1 : ℕ) * e) - ·)).prod • (X : K⟦X⟧) • 1 := by
      rw [Module.End.aeval_apply_of_mem_apply_eq_smul (μ := -((0 + 1 : ℕ) * e)) (by
        ext i j k; by_cases o : i = j <;> simp [De, d, ulD, one_apply, o, coeff_X]; split_ifs with q <;> simp [q]), Polynomial.eval_multiset_prod]; simp
    have f (L : List K) (a) : L.foldr (fun κ a => a * t - t * a - a.map (ulD e) - κ • a) a = Polynomial.aeval D ((L : Multiset K).map fun κ => Polynomial.X - Polynomial.C κ).prod a := by
      induction L with
      | nil => simp
      | cons κ L I => rw [List.foldr_cons, I, ← Multiset.cons_coe, Multiset.map_cons, Multiset.prod_cons, map_mul]; simp [De]; rfl
    refine ⟨γ / (((L : Multiset K).map (-((0 + 1 : ℕ) * e) - ·)).prod), fun k j l => ?_⟩
    have w : existsRootProductApplyMem D S (fun κ => ∃ m : ℕ, φ κ = m) (n - (γ / (((L : Multiset K).map (-((0 + 1 : ℕ) * e) - ·)).prod)) • (X : K⟦X⟧) • (1 : Matrix ι ι K⟦X⟧)) :=
      ⟨L, g, by rw [map_sub, map_smul, x, smul_smul, div_mul_cancel₀ _ (ne 0 _ g), ← f, ← smul_assoc, smul_eq_C_mul]; exact h⟩
    generalize n - _ = a at w
    obtain ⟨M, g, o⟩ : existsRootProductApplyMem D S (fun κ => ∃ m : ℕ, φ κ = m) (a ^ (k + 1)) := by
      induction k with
      | zero => rwa [zero_add, pow_one]
      | succ k I =>
        rw [pow_succ]
        exact existsRootProductApplyMem_mul (fun a b => by
          have : (a * b).map d = a.map d * b + a * b.map d := ext fun _ _ => by simp [mul_apply, dm, Finset.sum_add_distrib]
          simp only [De, this]; noncomm_ring) (fun a o => ⟨sub_mem (sub_mem (m a o t).1 (m a o t).2) fun i j => X_pow_dvd_iff.2 fun k l => by simp [d, ulD, X_pow_dvd_iff.1 (o i j) k l], m a o⟩)
          (fun a b ⟨i, u⟩ ⟨j, v⟩ => ⟨i + j, by simp [u, v]⟩) I w
    exact (mul_eq_zero.1 ((map_aeval_prod_X_sub_C_eq_prod_mul (D := D) (coeff (j + 1) ∘ₗ traceLinearMap ι K K⟦X⟧) (fun a => by
      simp only [LinearMap.comp_apply, traceLinearMap_apply, De, trace_sub, trace_mul_comm a, sub_self, zero_sub, map_neg]; simp [trace, d, ulD, Finset.mul_sum]) M _).symm.trans
        (X_pow_dvd_iff.1 (Finset.dvd_sum fun i _ => o i i) _ l))).resolve_left (ne j M g)
  choose c h using main
  refine ⟨c 2, fun k j => (show c (j + 2) = c 2 from ?_) ▸ h _ k j (by omega)⟩
  simpa [trace, Fintype.card_ne_zero] using (h (j + 2) 0 0 (by omega)).trans (h 2 0 0 one_lt_two).symm
theorem exists_polynomial_mapMatrix_mod_X_pow_eq_zero {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {n y : Matrix ι ι ℂ_[p]⟦X⟧} (h : Tendsto (fun k : ℕ => ((p : ℂ_[p]) ^ k)⁻¹ • ((y + 1) ^ p ^ k - 1)) atTop (𝓝 n)) (r : ℕ) :
    ∃ q : Polynomial ℂ_[p], (Ideal.Quotient.mk (Ideal.span {(X : ℂ_[p]⟦X⟧) ^ r})).mapMatrix (n - y * (1 + y * Polynomial.aeval y q)) = 0 := by
  let τ : Matrix ι ι ℂ_[p]⟦X⟧ →ₗ[ℂ_[p]] ι × ι × Fin r → ℂ_[p] := .pi fun x => coeff x.2.2 ∘ₗ entryLinearMap _ _ x.1 x.2.1
  have b (N : ℕ) : ∃ q : Polynomial ℂ_[p], (y + 1) ^ N = 1 + N • y + y ^ 2 * Polynomial.aeval y q := by
    obtain ⟨q, e⟩ : ∃ q : Polynomial ℂ_[p], (Polynomial.X + 1) ^ N = 1 + N • Polynomial.X + Polynomial.X ^ 2 * q := by
      induction N with
      | zero => exact ⟨0, by simp⟩
      | succ N I => obtain ⟨q, e⟩ := I; exact ⟨q * (Polynomial.X + 1) + N • 1, by rw [pow_succ, e]; simp only [nsmul_eq_mul]; push_cast; ring⟩
    exact ⟨q, by simpa only [map_pow, map_add, map_mul, map_one, map_nsmul, Polynomial.aeval_X] using congrArg (Polynomial.aeval y) e⟩
  obtain ⟨q, e⟩ := (LinearMap.range (τ ∘ₗ LinearMap.mulLeft _ (y ^ 2) ∘ₗ (Polynomial.aeval y).toLinearMap)).closed_of_finiteDimensional.mem_of_tendsto
    (((show Continuous τ from continuous_pi fun x => (WithPiTopology.continuous_coeff ..).comp (continuous_id.matrix_elem ..)).tendsto _).comp (h.sub_const y)) (.of_forall fun k => (b (p ^ k)).elim fun q e => ⟨((p : ℂ_[p]) ^ k)⁻¹ • q, congrArg τ (show y ^ 2 * Polynomial.aeval y (((p : ℂ_[p]) ^ k)⁻¹ • q) = ((p : ℂ_[p]) ^ k)⁻¹ • ((y + 1) ^ p ^ k - 1) - y by
      rw [e, add_assoc, add_sub_cancel_left, smul_add, ← Nat.cast_smul_eq_nsmul ℂ_[p], Nat.cast_pow, inv_smul_smul₀ (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))]; simp)⟩)
  refine ⟨q, ext fun i j => Ideal.Quotient.eq_zero_iff_dvd _ _ |>.2 (X_pow_dvd_iff.2 fun k l => ?_)⟩
  rw [mul_add, mul_one, ← sub_sub, ← mul_assoc, ← sq, Matrix.sub_apply, map_sub, sub_eq_zero]
  exact (congrFun e (i, j, ⟨k, l⟩)).symm
theorem exists_sub_rescale_exp_smul_one_pow_eq_zero {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (e : ℂ_[p]) (φ : ℂ_[p] →+ ℂ_[p]) (he : φ e = 1) (t n u : Matrix ι ι ℂ_[p]⟦X⟧) {m : ℕ}
    (h1 : ∀ r : ℕ, ∃ (L : List ℂ_[p]) (γ : ℂ_[p]), (∀ κ ∈ L, ∃ m : ℕ, φ κ = m) ∧ ∀ i j, (X : ℂ_[p]⟦X⟧) ^ r ∣ (L.foldr (fun κ a => a * t - t * a - a.map (ulD e) - κ • a) n - (C γ * X : ℂ_[p]⟦X⟧) • (1 : Matrix ι ι ℂ_[p]⟦X⟧)) i j)
    (h2 : (u.map constantCoeff - 1) ^ m = 0)
    (h3 : ∀ i j d, Tendsto (fun k : ℕ => ((p : ℂ_[p]) ^ k)⁻¹ * coeff d ((u ^ p ^ k - 1) i j)) atTop (𝓝 (coeff d (n i j)))) :
    ∃ (c : ℂ_[p]) (M : ℕ), (u - rescale c (exp ℂ_[p]) • (1 : Matrix ι ι ℂ_[p]⟦X⟧)) ^ M = 0 := by
  cases isEmpty_or_nonempty ι
  · exact ⟨0, 0, Subsingleton.elim ..⟩
  obtain ⟨c, hc⟩ := exists_coeff_trace_pow_sub_smul_eq_zero e φ he t n h1
  have p0 (k : ℕ) : (p : ℂ_[p]) ^ k ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have T : Tendsto (fun k : ℕ => (p : ℂ_[p]) ^ k) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']; exact Padic.norm_p_lt_one)
  have E (N : ℕ) : rescale (-c) (exp ℂ_[p]) ^ N = rescale (N * -c) (exp ℂ_[p]) := by rw [← map_pow, exp_pow_eq_rescale_exp, rescale_rescale]
  have a1 : Tendsto (fun k : ℕ => ((p : ℂ_[p]) ^ k)⁻¹ • (rescale (-c) (exp ℂ_[p]) ^ p ^ k - 1)) atTop (𝓝 (-(c • X))) := (WithPiTopology.tendsto_iff_coeff_tendsto ..).2 fun d => by
    rcases d with _ | d
    · simp only [E, map_smul, map_sub, coeff_rescale]; simp
    convert (T.pow d).mul_const ((-c) ^ (d + 1) * coeff (d + 1) (exp ℂ_[p])) using 2 with k
    · simp only [E, map_smul, map_sub, coeff_rescale, coeff_one, d.succ_ne_zero, if_false, smul_eq_mul, Nat.cast_pow]; have := p0 k; field_simp; ring
    · cases d <;> simp [coeff_X]
  have a2 : Tendsto (fun k : ℕ => rescale (-c) (exp ℂ_[p]) ^ p ^ k) atTop (𝓝 1) := (WithPiTopology.tendsto_iff_coeff_tendsto ..).2 fun d => by
    simpa [p0] using (T.mul ((WithPiTopology.tendsto_iff_coeff_tendsto ..).1 a1 d)).add_const (coeff d (1 : ℂ_[p]⟦X⟧))
  obtain ⟨y, hy⟩ : ∃ y, y + 1 = rescale (-c) (exp ℂ_[p]) • u := ⟨_, sub_add_cancel ..⟩
  have L := exists_polynomial_mapMatrix_mod_X_pow_eq_zero (y := y) (n := n - c • (X : ℂ_[p]⟦X⟧) • 1) (tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => by
    convert (a2.mul ((WithPiTopology.tendsto_iff_coeff_tendsto (f := fun k : ℕ => ((p : ℂ_[p]) ^ k)⁻¹ • (u ^ p ^ k - 1) i j) ..).2 (h3 i j))).add (a1.mul_const ((1 : Matrix ι ι ℂ_[p]⟦X⟧) i j)) using 2 with k
    · simp only [hy, smul_pow, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, smul_eq_C_mul]; ring
    · simp [sub_eq_add_neg])
  generalize n - _ = n at hc L
  have y0 : constantCoeff.mapMatrix (y ^ m) = 0 := by
    rw [map_pow, eq_sub_of_add_eq hy, map_sub, map_one, ← h2]; congr 2; ext; simp [← coeff_zero_eq_constantCoeff_apply (rescale _ _)]
  obtain ⟨z, hz⟩ : ∃ z, y ^ m = (X : ℂ_[p]⟦X⟧) • z := by
    choose z hz using fun i j => X_dvd_iff.2 (congrFun₂ y0 i j)
    exact ⟨z, ext hz⟩
  have cm (q : Polynomial ℂ_[p]) : Commute y (Polynomial.aeval y q) := by simpa using (Commute.all Polynomial.X q).map (Polynomial.aeval y)
  have n0 : IsNilpotent (constantCoeff.mapMatrix n) := by
    obtain ⟨q, o⟩ := L 1
    have : constantCoeff.mapMatrix (n - y * (1 + y * Polynomial.aeval y q)) = 0 := ext fun i j => X_dvd_iff.1 (pow_one (X : ℂ_[p]⟦X⟧) ▸ (Ideal.Quotient.eq_zero_iff_dvd ..).1 (congrFun₂ o i j))
    exact ⟨m, by rw [sub_eq_zero.1 ((map_sub ..).symm.trans this), ← map_pow, ((Commute.one_right y).add_right ((Commute.refl y).mul_right (cm q))).mul_pow, map_mul, y0, zero_mul]⟩
  have tr (k) : (n ^ (k + 1)).trace = 0 := PowerSeries.ext fun j => by
    rcases j with _ | j
    · have := (isNilpotent_trace_of_isNilpotent (n0.pow_succ k)).eq_zero
      rw [← map_pow] at this
      simpa [trace, -map_pow] using this
    · exact hc k j
  obtain ⟨M, hM⟩ : IsNilpotent n := by
    let f := (toLinAlgEquiv' (R := FractionRing ℂ_[p]⟦X⟧) (n := ι)).toRingEquiv.toRingHom.comp (algebraMap ℂ_[p]⟦X⟧ _).mapMatrix
    have : CharZero (FractionRing ℂ_[p]⟦X⟧) := charZero_of_injective_algebraMap (algebraMap ℂ_[p] _).injective
    refine (IsNilpotent.map_iff (f := f) (toLinAlgEquiv'.injective.comp (map_injective (IsFractionRing.injective ..)))).1 (VirtuallySolubleAction.isNilpotent_of_trace_pow_succ_eq_zero fun k => ?_)
    rw [← map_pow]
    exact (trace_toLin'_eq _).trans ((AddMonoidHom.map_trace (algebraMap ℂ_[p]⟦X⟧ (FractionRing ℂ_[p]⟦X⟧)) _).symm.trans (by rw [tr, map_zero]))
  refine ⟨c, M, ?_⟩
  rw [show u - _ = rescale c (exp ℂ_[p]) • y by rw [eq_sub_of_add_eq hy, smul_sub, smul_smul, exp_mul_exp_eq_exp_add]; simp, smul_pow]
  refine smul_eq_zero_of_right _ (ext fun i j => PowerSeries.ext fun r => X_pow_dvd_iff.1 ((Ideal.Quotient.eq_zero_iff_dvd ..).1 (congrFun₂ (show (Ideal.Quotient.mk _).mapMatrix (y ^ M) = 0 from ?_) i j)) r r.lt_succ_self)
  obtain ⟨q, o⟩ := L (r + 1)
  generalize hπ : (Ideal.Quotient.mk (Ideal.span {(X : ℂ_[p]⟦X⟧) ^ (r + 1)})).mapMatrix (m := ι) = π at o
  have : IsNilpotent (π (y * Polynomial.aeval y q)) := ⟨m * (r + 1), by
    rw [← map_pow, (cm q).mul_pow, pow_mul, hz, smul_pow, smul_mul_assoc, ← hπ]; exact ext fun i j => (Ideal.Quotient.eq_zero_iff_dvd ..).2 (dvd_mul_right ..)⟩
  rw [← (this.isUnit_one_add.pow M).mul_left_eq_zero, ← map_one π, ← map_add, ← map_pow, ← map_mul, ← ((Commute.one_right y).add_right ((Commute.refl y).mul_right (cm q))).mul_pow, map_pow, ← sub_eq_zero.1 ((map_sub ..).symm.trans o), ← map_pow, hM, map_zero]
end ProPGrothendieck.SO.F
