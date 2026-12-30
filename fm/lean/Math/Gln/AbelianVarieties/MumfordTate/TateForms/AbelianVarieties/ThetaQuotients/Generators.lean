import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaQuotients.SignCharacters
import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaQuotients.InvariantMonomials
import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaQuotients.AdditionFormula

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG
open Raw
variable {K₀ : IntermediateField ℚ ℂ} {n g l : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ}

open MvPolynomial
instance {σ Λ : Type} [Fintype σ] (χ : σ → Λ → ℂ) : Finite (Inv χ) := Subtype.finite
theorem form_eq (A : MvPolynomial (Φ.ι ⊕ Fin g) ℤ) (x τ) : form Φ A x τ = aeval (fun s => nu Φ s x τ) A := rfl
theorem mon_per {σ Λ : Type} [Fintype σ] {χ : σ → Λ → ℂ} (c : Inv χ → ℤ) (v : σ → ℂ) (a μ) : mon c (fun s => χ s a * v s) μ = mon c v μ := by
  simp only [mon, mul_pow, Finset.prod_mul_distrib, μ.2 a, one_mul]
theorem hom_mul {σ : Type} {A : MvPolynomial σ ℤ} {e : ℕ} (h : A.IsHomogeneous e) (c : ℂ) (v : σ → ℂ) :
    aeval (fun s => c * v s) A = c ^ e * aeval v A := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have : ∑ i ∈ d.support, d i = e := by
    have := h (mem_support_iff.1 hd); simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, this]; ring

theorem gens_add (h : Φ.Fam l) (hK : K₀ ≤ K) {χ : Φ.ι ⊕ Fin g → (Fin (g + g) → ℤ) → ℂ} (hχ : Chr χ) (H : ∀ τ ∈ Φ.T, ∀ x a,
    (Φ.Ψ Φ.o (x + zc a) τ 0 = 0 ↔ Φ.Ψ Φ.o x τ 0 = 0) ∧ (∀ s, thetaQuotientCoordinate Φ s (x + zc a) τ = χ s a * thetaQuotientCoordinate Φ s x τ) ∧
    ∀ ε x' a', ad Φ ε (.inl Φ.o) (x + zc a) (x' + zc a') τ ^ 8 = ad Φ ε (.inl Φ.o) x x' τ ^ 8) (c : Inv χ → ℤ) {e₀ e : ℕ} (he : e = 8 * e₀)
    {A : MvPolynomial (Φ.ι ⊕ Fin g) ℤ} (hA : A.IsHomogeneous e) {fn : Fl g → (Fin n → ℂ) → ℂ}
    (hf : ∀ x τ, fn x τ = form Φ A x τ / Φ.Ψ Φ.o x τ 0 ^ e) (per : ∀ x a, ∀ τ ∈ Φ.T, fn (x + zc a) τ = fn x τ) (ε : ℤˣ) :
    ∃ P Q : MvPolynomial (Inv χ ⊕ Inv χ) (RegK Φ K), ∀ (τ : Φ.T) x x', Φ.Ψ Φ.o x τ 0 ≠ 0 → Φ.Ψ Φ.o x' τ 0 ≠ 0 →
      Φ.Ψ Φ.o (x + x') τ 0 ≠ 0 → Φ.Ψ Φ.o (x - x') τ 0 ≠ 0 → ∀ w, w = Sum.elim (mon c fun s => thetaQuotientCoordinate Φ s x τ) (mon c fun s => thetaQuotientCoordinate Φ s x' τ) →
      Q.eval₂ (at' Φ K τ) w ≠ 0 ∧ Q.eval₂ (at' Φ K τ) w * fn (x + ε • x') τ = P.eval₂ (at' Φ K τ) w := by
    choose N hN using exists_addition_polynomial_thetaQuotient h hK ε
    obtain ⟨P, hP⟩ := inv_two hχ c (aeval N A)
    obtain ⟨Q, hQ⟩ := inv_two hχ c (N (.inl Φ.o) ^ e)
    refine ⟨P, Q, fun τ x x' z z' p m w hw => ?_⟩
    let v := fun x x' => Sum.elim (fun s => thetaQuotientCoordinate Φ s x τ) fun s => thetaQuotientCoordinate Φ s x' τ
    have nz : ∀ x a, Φ.Ψ Φ.o x τ 0 ≠ 0 → Φ.Ψ Φ.o (x + zc a) τ 0 ≠ 0 := fun x a => mt (H τ τ.2 x a).1.1
    have pm : Φ.Ψ Φ.o (x + ε • x') τ 0 ≠ 0 ∧ Φ.Ψ Φ.o (x - ε • x') τ 0 ≠ 0 := by
      rcases Int.units_eq_one_or ε with rfl | rfl
      · simpa using ⟨p, m⟩
      · simpa [← sub_eq_add_neg] using ⟨m, p⟩
    have q1 : ∀ x x', Φ.Ψ Φ.o x τ 0 ≠ 0 → Φ.Ψ Φ.o x' τ 0 ≠ 0 →
        (N (.inl Φ.o) ^ e).eval₂ (at' Φ K τ) (v x x') = ad Φ ε (.inl Φ.o) x x' τ ^ e := fun x x' z z' => by
      rw [hN _ τ x x' z z']; exact map_pow (eval₂Hom _ _) _ _
    have p1 : ∀ x x', Φ.Ψ Φ.o x τ 0 ≠ 0 → Φ.Ψ Φ.o x' τ 0 ≠ 0 → Φ.Ψ Φ.o (x + ε • x') τ 0 ≠ 0 → (aeval N A).eval₂ (at' Φ K τ) (v x x') =
        ad Φ ε (.inl Φ.o) x x' τ ^ e * fn (x + ε • x') τ := fun x x' z z' p => by
      have a1 : (aeval N A).eval₂ (at' Φ K τ) (v x x') = aeval (fun s => ad Φ ε s x x' τ) A := by
        rw [funext fun s => hN s τ x x' z z']
        exact (comp_aeval_apply N (eval₂Hom (at' Φ K τ) (v x x')).toIntAlgHom _)
      have a2 : (fun s => ad Φ ε s x x' τ) = fun s => (ad Φ ε (.inl Φ.o) x x' τ / Φ.Ψ Φ.o (x + ε • x') τ 0) * nu Φ s (x + ε • x') τ :=
        funext fun s => by simp only [ad, nu, Sum.elim_inl]; field_simp
      rw [a1, a2, hom_mul hA, ← form_eq, hf, div_pow]; ring
    have sh : ∀ a a', (Sum.elim (fun s => χ s a * thetaQuotientCoordinate Φ s x τ) fun s => χ s a' * thetaQuotientCoordinate Φ s x' τ) = v (x + zc a) (x' + zc a') := fun a a' => by
      simp only [v, (H τ τ.2 _ _).2.1]
    have pe : ∀ a a', ad Φ ε (.inl Φ.o) (x + zc a) (x' + zc a') τ ^ e = ad Φ ε (.inl Φ.o) x x' τ ^ e := fun a a' => by
      rw [he, pow_mul, pow_mul, (H τ τ.2 _ _).2.2]
    have s2 : ∀ a a' : Fin (g + g) → ℤ, x + zc a + ε • (x' + zc a') = x + ε • x' + zc (a + ε • a') := fun a a' => by
      funext i; simp [zc, Units.smul_def]; ring
    rw [hw, ← hQ _ _ _ fun a a' => by rw [sh, q1 _ _ (nz _ _ z) (nz _ _ z'), pe, q1 _ _ z z'],
      ← hP _ _ _ fun a a' => by rw [sh, p1 _ _ (nz _ _ z) (nz _ _ z') (s2 a a' ▸ nz _ _ pm.1), pe, s2, per _ _ _ τ.2, p1 _ _ z z' pm.1],
      q1 _ _ z z', p1 _ _ z z' pm.1]
    exact ⟨pow_ne_zero _ (div_ne_zero (mul_ne_zero pm.1 pm.2) (mul_ne_zero (pow_ne_zero _ z) (pow_ne_zero _ z'))), rfl⟩

theorem gens_forms {χ : Φ.ι ⊕ Fin g → (Fin (g + g) → ℤ) → ℂ} (c : Inv χ → ℤ) {e : ℕ} (he : e = 8 * Fintype.card (Φ.ι ⊕ Fin g)) (μ : Inv χ) :
    ∃ A : MvPolynomial (Φ.ι ⊕ Fin g) ℤ, A.IsHomogeneous e ∧ ∀ x τ, Φ.Ψ Φ.o x τ 0 ≠ 0 →
      form Φ A x τ = Φ.Ψ Φ.o x τ 0 ^ e * mon c (fun s => thetaQuotientCoordinate Φ s x τ) μ := by
  have le : ∑ s, (μ.1 s : ℕ) ≤ e :=
    (Finset.sum_le_card_nsmul _ _ 8 fun s _ => Nat.lt_succ_iff.1 (μ.1 s).2).trans (by rw [he, smul_eq_mul, mul_comm]; rfl)
  have hA : ((∏ s, X s ^ (μ.1 s : ℕ)) * X (.inl Φ.o) ^ (e - ∑ s, (μ.1 s : ℕ)) + C (c μ) * X (.inl Φ.o) ^ e :
      MvPolynomial (Φ.ι ⊕ Fin g) ℤ).IsHomogeneous e := by
    refine .add ?_ ((isHomogeneous_X_pow _ _).C_mul _)
    have := (IsHomogeneous.prod (R := ℤ) Finset.univ _ _ fun s _ => isHomogeneous_X_pow s (μ.1 s : ℕ)).mul
      (isHomogeneous_X_pow (.inl Φ.o) (e - ∑ s, (μ.1 s : ℕ)))
    rwa [Nat.add_sub_cancel' le] at this
  refine ⟨_, hA, fun x τ z => ?_⟩
  have : (fun s => nu Φ s x τ) = fun s => Φ.Ψ Φ.o x τ 0 * thetaQuotientCoordinate Φ s x τ := funext fun s => (mul_div_cancel₀ _ z).symm
  have o : thetaQuotientCoordinate Φ (.inl Φ.o) x τ = 1 := div_self z
  rw [form_eq, this, hom_mul hA]; simp [mon, o]
theorem gens_c {J : Type} {Z : Set J} (hZ : Z.Finite) (f : J → ℂ) : ∃ c : ℤ, ∀ τ ∈ Z, f τ + c ≠ 0 := by
  obtain ⟨c, hc⟩ := ((hZ.image fun τ => -f τ).preimage (Int.cast_injective (α := ℂ)).injOn).exists_notMem
  exact ⟨c, fun τ t e => hc ⟨τ, t, (eq_neg_of_add_eq_zero_right e).symm⟩⟩

theorem gens_clear {b d} (clear : ∀ f : BaseFunction Φ, f ∈ RegK (Φ.over b d) K → ∃ N : ℕ, N ≠ 0 ∧ (N : BaseFunction Φ) * f ∈ RegK Φ K) {V : Type}
    (P : MvPolynomial V (RegK (Φ.over b d) K)) : ∃ (N : ℕ) (P' : MvPolynomial V (RegK Φ K)), N ≠ 0 ∧
      ∀ (τ : Φ.T) w, P'.eval₂ (at' Φ K τ) w = N * P.eval₂ (at' (Φ.over b d) K τ) w := by
  induction P using MvPolynomial.induction_on with
  | C f =>
    obtain ⟨N, z, m⟩ := clear f.1 f.2
    exact ⟨N, C ⟨_, m⟩, z, fun τ w => by rw [eval₂_C, eval₂_C]; rfl⟩
  | add P Q a b =>
    obtain ⟨⟨N, P', z, e⟩, M, Q', z', e'⟩ := And.intro a b
    exact ⟨M * N, M * P' + N * Q', mul_ne_zero z' z, fun τ w => by simp only [eval₂_add, eval₂_mul, eval₂_natCast, e, e', Nat.cast_mul]; ring⟩
  | mul_X P i a =>
    obtain ⟨N, P', z, e⟩ := a
    exact ⟨N, P' * X i, z, fun τ w => by simp only [eval₂_mul, eval₂_X, e, mul_assoc]⟩
theorem thetaQuotientGenerators_holds : @ThetaQuotientGenerators .wide := by
  intro K₀ n g l _ Φ K h hK fin _ Z hZ
  obtain ⟨χ, hχ, H⟩ := h.signs
  choose x₀ hx₀ using fun τ : Φ.T => (H τ τ.2).1
  choose c hc using fun μ : Inv χ => gens_c hZ fun τ => ∏ s, thetaQuotientCoordinate Φ s (x₀ τ) τ ^ (μ.1 s : ℕ)
  obtain ⟨κ, ⟨E⟩⟩ := Finite.exists_equiv_fin (Inv χ)
  obtain ⟨e, he⟩ : ∃ e, e = 8 * Fintype.card (Φ.ι ⊕ Fin g) := ⟨_, rfl⟩
  have e0 : e ≠ 0 := he ▸ mul_ne_zero (by norm_num) (Fintype.card_pos_iff.2 ⟨.inl Φ.o⟩).ne'
  choose A hA fA using gens_forms c he
  obtain ⟨B, hB⟩ : ∃ B : MvPolynomial (Φ.ι ⊕ Fin g) ℤ, B = X (Sum.inl Φ.o) ^ e := ⟨_, rfl⟩
  have hB' : B.IsHomogeneous e := hB ▸ isHomogeneous_X_pow _ _
  have f0 : ∀ x τ, form Φ B x τ = Φ.Ψ Φ.o x τ 0 ^ e := fun x τ => by rw [hB, form, map_pow, aeval_X, Sum.elim_inl]
  obtain ⟨fn, hf⟩ : ∃ fn : Inv χ → Fl g → (Fin n → ℂ) → ℂ, ∀ μ x τ, fn μ x τ = form Φ (A μ) x τ / form Φ B x τ :=
    ⟨_, fun _ _ _ => rfl⟩
  have fq : ∀ x τ, Φ.Ψ Φ.o x τ 0 ≠ 0 → (fun μ => fn μ x τ) = mon c fun s => thetaQuotientCoordinate Φ s x τ := fun x τ z => funext fun μ => by
    rw [hf, fA _ _ _ z, f0, mul_div_cancel_left₀ _ (pow_ne_zero _ z)]
  have per : ∀ μ x a, ∀ τ ∈ Φ.T, fn μ (x + zc a) τ = fn μ x τ := fun μ x a τ t => by
    obtain ⟨u, v, -⟩ := (H τ t).2 x a
    by_cases z : Φ.Ψ Φ.o x τ 0 = 0
    · simp only [hf, f0, z, u.2 z, zero_pow e0, div_zero]
    · rw [congrFun (fq _ _ z) μ, congrFun (fq _ _ (mt u.1 z)) μ, funext v, mon_per]
  refine ⟨⟨κ, e, fun k => k.elim B (A ∘ E.symm), ⟨fun k => ?_, hB⟩, fun k => fn (E.symm k), fun _ => hf _,
    fun k => per _, fun k τ t => ⟨x₀ τ, ?_⟩, ⟨1, fun α => ?_⟩, fun k ε => ?_⟩⟩
  · cases k; exacts [hB', hA _]
  · cases k with
    | none => exact (f0 _ _).trans_ne (pow_ne_zero _ (hx₀ τ))
    | some k => exact (fA _ _ _ (hx₀ τ)).trans_ne (mul_ne_zero (pow_ne_zero _ (hx₀ τ)) (hc _ τ t))
  · obtain ⟨P, d, hP⟩ := exists_periodic_polynomial_in_theta_quotients h hK α
    obtain ⟨P', d', hP'⟩ := inv_one hχ c P
    refine ⟨rename E P', ((totalDegree_rename_le _ _).trans d').trans (by simpa using d), fun τ x z => ?_⟩
    rw [(hP τ x z).1, hP' (at' Φ K τ) (fun s => thetaQuotientCoordinate Φ s x τ) fun a =>
      (congrArg (P.eval₂ _) (funext ((H τ τ.2).2 x a).2.1).symm).trans ((hP τ x z).2 a), eval₂_rename, ← fq _ _ z]
    simp [Function.comp_def]
  · obtain ⟨b, d, h', clear⟩ := h.theta
    obtain ⟨P, Q, hP⟩ := gens_add (Φ := Φ.over b d) (l := l) h' hK hχ (fun τ t => (H τ t).2) c he (hA (E.symm k)) (fn := fn (E.symm k))
      (fun x τ => by rw [hf, f0]; rfl) (per _) ε
    obtain ⟨N, P', N0, eP⟩ := gens_clear (clear K hK fin) P
    obtain ⟨M, Q', M0, eQ⟩ := gens_clear (clear K hK fin) Q
    refine ⟨rename (Sum.map E E) (M * P'), rename (Sum.map E E) (N * Q'), fun τ x x' z z' p m => ?_⟩
    intro w
    rw [eval₂_rename, eval₂_rename, eval₂_mul, eval₂_mul, eval₂_natCast, eval₂_natCast, eP, eQ]
    refine (hP τ x x' z z' p m (w ∘ Sum.map E E) ?_).imp
      (fun q => mul_ne_zero (Nat.cast_ne_zero.2 N0) (mul_ne_zero (Nat.cast_ne_zero.2 M0) q)) fun q => by rw [← q]; ring
    change _ = Sum.elim (mon c fun s => thetaQuotientCoordinate Φ s x τ) (mon c fun s => thetaQuotientCoordinate Φ s x' τ)
    rw [← fq _ _ z, ← fq _ _ z']; funext s; cases s <;> simp [w]

end MumfordTateTateForms.LG
