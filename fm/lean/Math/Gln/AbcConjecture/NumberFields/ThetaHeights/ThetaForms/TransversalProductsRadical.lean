module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaForms.ParityClasses
public import Gln.AbcConjecture.NumberFields.ThetaHeights.Level.GoodLevel

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex

variable {g : ℕ}

open AbcNumberFields.Preliminaries₃

def IsParityTransversal {M : ℕ} (σ : Characteristic g 2 → Characteristic g M) : Prop :=
  ∀ s j, ((σ s).1 j : ℕ) % 2 = s.1 j ∧ ((σ s).2 j : ℕ) % 2 = s.2 j

def transversalElement (M : ℕ) (σ : Characteristic g 2 → Characteristic g M) : modularRing g M :=
  ∏ s, ⟨thetaNull M (σ s), thetaNull_mem_modularRing M (σ s)⟩

private theorem isParityTransversal_iff {M : ℕ} (σ : Characteristic g 2 → Characteristic g M) :
    IsParityTransversal σ ↔ ∀ s, numeratorParity (σ s) = s := by
  simp [IsParityTransversal, numeratorParity, Prod.ext_iff, funext_iff, Fin.ext_iff, forall_and]

theorem ThetaSymmetry.exists_isParityTransversal {M : ℕ} (h2 : 2 ∣ M) (Γ : ThetaSymmetry g M) :
    ∃ e : Equiv.Perm (Characteristic g 2), ∀ σ : Characteristic g 2 → Characteristic g M,
      (IsParityTransversal σ ↔ IsParityTransversal (Γ.perm ∘ σ ∘ e)) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · exact ⟨1, fun σ => ⟨fun _ s j => ((σ s).1 j).elim0, fun _ s j => ((σ s).1 j).elim0⟩⟩
  have h2M : 2 ≤ M := Nat.le_of_dvd hM h2
  set p : Characteristic g 2 → Characteristic g 2 := fun t => numeratorParity (Γ.perm (numeratorLift h2M t)) with hp
  have hcomm : ∀ a, numeratorParity (Γ.perm a) = p (numeratorParity a) := fun a => by
    have h : SameParity a (numeratorLift h2M (numeratorParity a)) :=
      (sameParity_iff_numeratorParity_eq _ _).2 (numeratorParity_numeratorLift h2M _).symm
    exact (sameParity_iff_numeratorParity_eq _ _).1 (Γ.sameParity _ _ h)
  have hsurj : Function.Surjective p := fun t => ⟨numeratorParity (Γ.perm.symm (numeratorLift h2M t)), by
    rw [← hcomm, Equiv.apply_symm_apply, numeratorParity_numeratorLift]⟩
  have hinj : Function.Injective p := Finite.injective_iff_surjective.2 hsurj
  refine ⟨(Equiv.ofBijective p ⟨hinj, hsurj⟩).symm, fun σ => ?_⟩
  have hpe : ∀ s, p ((Equiv.ofBijective p ⟨hinj, hsurj⟩).symm s) = s :=
    (Equiv.ofBijective p ⟨hinj, hsurj⟩).apply_symm_apply
  simp only [isParityTransversal_iff, Function.comp_apply, hcomm]
  constructor
  · intro h s
    rw [h, hpe]
  · intro h s
    obtain ⟨t, rfl⟩ := (Equiv.ofBijective p ⟨hinj, hsurj⟩).symm.surjective s
    exact hinj ((h t).trans (hpe t).symm)
theorem exists_norm_transversalProduct_le_of_parity (g : ℕ) {M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) {c : ℝ}
    (hc : 0 < c) : ∃ C c' : ℝ, 0 < c' ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelSet c τ →
      ∀ σ : Characteristic g 2 → Characteristic g M, IsParityTransversal σ →
        ‖transversalProduct M τ σ‖ ≤ C * Real.exp (-c' * imTrace τ) := by
  obtain ⟨C₀, hC₀⟩ := exists_norm_thetaConstant_le g hc
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  set K := max C₀ 1
  set B : Characteristic g M → ℝ := fun x => ∑' n : Fin g → ℤ,
    Real.exp (-(Real.pi * c ^ 2 / 2) * ∑ j, ((n j : ℝ) + ((x.1 j : ℕ) : ℝ) / M) ^ 2) with hB
  have hB0 : ∀ x, 0 ≤ B x := fun x => tsum_nonneg fun n => (Real.exp_pos _).le
  refine ⟨(∑ x, B x) * K ^ Fintype.card (Characteristic g 2), Real.pi * c * (1 / M) ^ 2 / 2, by positivity,
    fun τ hτ σ hσ => ?_⟩
  set s₀ : Characteristic g 2 := (fun _ => 1, fun _ => 0)
  have h₀ : ‖thetaConstant M τ (σ s₀)‖ ≤ Real.exp (-(Real.pi * c * (1 / M) ^ 2 / 2) * imTrace τ) * ∑ x, B x := by
    have hθ : thetaConstant M τ (σ s₀) = thetaMoment 0 τ (fun j => (((σ s₀).1 j : ℕ) : ℝ) / M)
        fun j => ((((((σ s₀).2 j : ℕ) : ℝ) / M : ℝ)) : ℂ) := by
      rw [thetaConstant, thetaFunction_eq_levelMoment, levelMoment]
      congr 1
      funext j
      simp
    rw [hθ]
    refine (norm_thetaMoment_le_of_le_abs hc (by positivity) hτ _ _ fun j n =>
      one_div_le_abs_add_div_of_odd hM h2 (hσ s₀ j).1 n).trans ?_
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun x _ => hB0 x) (Finset.mem_univ (σ s₀)))
      (Real.exp_pos _).le
  have h₁ : ∀ s, ‖thetaConstant M τ (σ s)‖ ≤ K := fun s =>
    ((norm_le_pi_norm (thetaConstant M τ) (σ s)).trans (hC₀ _ τ hτ)).trans (le_max_left _ _)
  have hrest : ∏ s ∈ Finset.univ.erase s₀, ‖thetaConstant M τ (σ s)‖ ≤
      K ^ Fintype.card (Characteristic g 2) :=
    calc _ ≤ ∏ _s ∈ Finset.univ.erase s₀, K :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun s _ => h₁ s
      _ = K ^ (Finset.univ.erase s₀).card := Finset.prod_const K
      _ ≤ K ^ Fintype.card (Characteristic g 2) :=
          pow_le_pow_right₀ (le_max_right _ _) (Finset.card_erase_le.trans_eq Finset.card_univ)
  rw [transversalProduct, norm_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s₀)]
  calc _ ≤ Real.exp (-(Real.pi * c * (1 / M) ^ 2 / 2) * imTrace τ) * (∑ x, B x) *
        K ^ Fintype.card (Characteristic g 2) :=
        mul_le_mul h₀ hrest (Finset.prod_nonneg fun _ _ => norm_nonneg _) ((norm_nonneg _).trans h₀)
    _ = _ := by ring

def TransversalRadical (g M : ℕ) : Prop :=
  (∀ σ : Characteristic g 2 → Characteristic g M, IsParityTransversal σ →
    transversalElement M σ ∈ (Ideal.span (Set.range fun f : Frame g M =>
      (⟨frameForm M f, frameForm_mem_modularRing M f⟩ : modularRing g M))).radical ∧
    transversalElement M σ ∈ (Ideal.span (Set.range fun E : Fin g → Characteristic g M =>
      (⟨gradientForm M E, gradientForm_mem_modularRing M E⟩ : modularRing g M))).radical) ∧
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    ∃ σ : Characteristic g 2 → Characteristic g M, IsParityTransversal σ ∧ transversalProduct M τ σ ≠ 0

private theorem transversalElement_apply (M : ℕ) (σ : Characteristic g 2 → Characteristic g M)
    (x : baseOpen g) :
    (transversalElement M σ).1.1 x = x.1 none ^ 4 ^ g * transversalProduct M (baseMatrix x.1) σ := by
  have h : (transversalElement M σ).1 = ∏ s, thetaNull M (σ s) := by
    simp [transversalElement]
  change smoothRing.value x (transversalElement M σ).1 = _
  rw [h, map_prod]
  change ∏ s, (thetaNull M (σ s)).1 x = _
  simp only [thetaNull_apply, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    card_characteristic_two, transversalProduct]

private theorem transversalElement_mem_radical {M : ℕ} (hB : ModularBoundedIntegral g M) {ι : Type}
    [Fintype ι] {N : ℕ} (hN : 0 < N) (G : ι → BaseRing g) (hG : ∀ i, G i ∈ modularRing g M)
    (f : Matrix (Fin g) (Fin g) ℂ → ι → ℂ)
    (hGf : ∀ i (x : baseOpen g), (G i).1 x = x.1 none ^ (N * 4 ^ g) * f (baseMatrix x.1) i)
    (σ : Characteristic g 2 → Characteristic g M) {C : ℝ}
    (hC : ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → ‖transversalProduct M τ σ‖ ^ N ≤ C * ‖f τ‖) :
    transversalElement M σ ∈ (Ideal.span (Set.range fun i => (⟨G i, hG i⟩ : modularRing g M))).radical := by
  have hχ : ∀ x : baseOpen g, ((transversalElement M σ).1 ^ N).1 x =
      x.1 none ^ (N * 4 ^ g * 1) * transversalProduct M (baseMatrix x.1) σ ^ N := fun x => by
    change smoothRing.value x ((transversalElement M σ).1 ^ N) = _
    rw [map_pow]
    change ((transversalElement M σ).1.1 x) ^ N = _
    rw [transversalElement_apply, mul_pow, ← pow_mul, mul_one, mul_comm (4 ^ g) N]
  have hbound : ∀ x : baseOpen g, ‖((transversalElement M σ).1 ^ N).1 x‖ ≤
      C * ‖fun i => (G i).1 x‖ ^ 1 := fun x => by
    have hv : (fun i => (G i).1 x) = x.1 none ^ (N * 4 ^ g) • f (baseMatrix x.1) :=
      funext fun i => by rw [hGf, Pi.smul_apply, smul_eq_mul]
    rw [hχ, hv, pow_one]
    simp only [norm_smul, norm_mul, norm_pow, mul_one]
    calc ‖x.1 none‖ ^ (N * 4 ^ g) * ‖transversalProduct M (baseMatrix x.1) σ‖ ^ N
        ≤ ‖x.1 none‖ ^ (N * 4 ^ g) * (C * ‖f (baseMatrix x.1)‖) :=
          mul_le_mul_of_nonneg_left (hC _ x.2) (by positivity)
      _ = C * (‖x.1 none‖ ^ (N * 4 ^ g) * ‖f (baseMatrix x.1)‖) := by ring
  obtain ⟨m, Q, hQ, heq⟩ := hB ι (N * 4 ^ g) 1 G ((transversalElement M σ).1 ^ N)
    (fun i => ⟨hG i, fun τ => f τ i, hGf i⟩) (by positivity)
    ((modularRing g M).pow_mem (transversalElement M σ).2 N)
    ⟨fun τ => transversalProduct M τ σ ^ N, hχ⟩ ⟨C, hbound⟩
  set G' : ι → modularRing g M := fun i => ⟨G i, hG i⟩ with hG'
  have hval : ∀ R : MvPolynomial ι ℚ, (modularRing g M).val (MvPolynomial.aeval G' R) =
      MvPolynomial.aeval G R := fun R =>
    AlgHom.congr_fun (MvPolynomial.comp_aeval (R := ℚ) (f := G') (modularRing g M).val) R
  have heq' : (transversalElement M σ ^ N) ^ m + ∑ j ∈ Finset.range m,
      MvPolynomial.aeval G' (Q (m - j)) * (transversalElement M σ ^ N) ^ j = 0 := by
    have hc : ∀ R : MvPolynomial ι ℚ, ((MvPolynomial.aeval G' R : modularRing g M) : BaseRing g) =
        MvPolynomial.aeval G R := hval
    have key : (((transversalElement M σ ^ N) ^ m + ∑ j ∈ Finset.range m,
        MvPolynomial.aeval G' (Q (m - j)) * (transversalElement M σ ^ N) ^ j : modularRing g M) : BaseRing g) =
          ((0 : modularRing g M) : BaseRing g) := by
      simp only [Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_pow, Subalgebra.coe_zero,
        AddSubmonoidClass.coe_finsetSum, hc]
      exact heq
    exact Subtype.val_injective key
  have hmem : ∀ j ∈ Finset.range m, MvPolynomial.aeval G' (Q (m - j)) * (transversalElement M σ ^ N) ^ j ∈
      Ideal.span (Set.range G') := fun j hj =>
    Ideal.mul_mem_right _ _ (aeval_mem_span_range_of_isHomogeneous G' (hQ (m - j))
      (by have := Finset.mem_range.1 hj; rw [mul_one]; omega))
  refine ⟨N * m, ?_⟩
  rw [pow_mul, eq_neg_of_add_eq_zero_left heq']
  exact neg_mem (Ideal.sum_mem _ hmem)

private theorem mem_radical_of_family {M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) (hB : ModularBoundedIntegral g M)
    {c : ℝ} (hc : 0 < c) (hred : ReducesTo g M c) {ι : Type} [Fintype ι] [Nonempty ι] {k : ℕ} (hk : 0 < k)
    (F : ι → BaseRing g) (hF : ∀ i, F i ∈ modularRing g M) (f : Matrix (Fin g) (Fin g) ℂ → ι → ℂ)
    (hFf : ∀ i (x : baseOpen g), (F i).1 x = x.1 none ^ k * f (baseMatrix x.1) i)
    (hf : ∀ (Γ : ThetaSymmetry g M) (τ : Matrix (Fin g) (Fin g) ℂ), Siegel τ → ∀ i', ∃ i,
      ‖f τ i‖ = ‖Γ.factor τ‖ ^ k * ‖f (Γ.act τ) i'‖)
    {C₃ K : ℝ} (hC₃ : 0 < C₃)
    (hlow : ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelSet c τ → C₃ * Real.exp (-K * imTrace τ / M ^ 2) ≤ ‖f τ‖)
    (hθ : ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelSet c τ → 1 / 2 ≤ ‖thetaConstant M τ‖)
    {σ : Characteristic g 2 → Characteristic g M} (hσ : IsParityTransversal σ) :
    transversalElement M σ ∈ (Ideal.span (Set.range fun i => (⟨F i, hF i⟩ : modularRing g M))).radical := by
  have : Nonempty (Characteristic g M) := ⟨(fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)⟩
  obtain ⟨C₁, c', hc', hχ₁⟩ := exists_norm_transversalProduct_le_of_parity g hM h2 hc
  obtain ⟨D, hD0, hχ⟩ : ∃ D : ℝ, 0 ≤ D ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelSet c τ → ∀ σ : Characteristic g 2 → Characteristic g M,
      IsParityTransversal σ → ‖transversalProduct M τ σ‖ ≤ D * Real.exp (-c' * imTrace τ) :=
    ⟨max C₁ 0, le_max_right _ _, fun τ hτ σ hσ =>
      (hχ₁ τ hτ σ hσ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)⟩
  obtain ⟨N, hkN, hNc⟩ : ∃ N : ℕ, k ≤ N * 4 ^ g ∧ K / M ^ 2 ≤ N * c' := by
    refine ⟨k + ⌈K / M ^ 2 / c'⌉₊, (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_right _ (by positivity)), ?_⟩
    have h1 := Nat.le_ceil (K / M ^ 2 / c')
    rw [div_le_iff₀ hc'] at h1
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k) hc'.le]
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with rfl | h
    · simp at hkN
      omega
    · exact h
  obtain ⟨r, hr⟩ : ∃ r, k + r = N * 4 ^ g := ⟨N * 4 ^ g - k, by omega⟩
  let G : ι × Characteristic g M → BaseRing g := fun p => F p.1 * thetaNull M p.2 ^ r
  have hG : ∀ p, G p ∈ modularRing g M := fun p =>
    (modularRing g M).mul_mem (hF p.1) ((modularRing g M).pow_mem (thetaNull_mem_modularRing M p.2) r)
  let gf : Matrix (Fin g) (Fin g) ℂ → ι × Characteristic g M → ℂ := fun τ p =>
    f τ p.1 * thetaConstant M τ p.2 ^ r
  have hGf : ∀ p (x : baseOpen g), (G p).1 x = x.1 none ^ (N * 4 ^ g) * gf (baseMatrix x.1) p := by
    intro p x
    change smoothRing.value x (F p.1 * thetaNull M p.2 ^ r) = _
    rw [map_mul, map_pow]
    change (F p.1).1 x * ((thetaNull M p.2).1 x) ^ r = _
    rw [hFf, thetaNull_apply, ← hr]
    ring
  have hbound : ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → ‖transversalProduct M τ σ‖ ^ N ≤ D ^ N / C₃ * 2 ^ r * ‖gf τ‖ := by
    intro τ hτ
    obtain ⟨Γ, hΓ⟩ := hred τ hτ
    obtain ⟨e, he⟩ := Γ.exists_isParityTransversal h2
    have hμ : 0 < ‖Γ.factor τ‖ := norm_pos_iff.2 (Γ.factor_ne_zero τ hτ)
    have hθeq : ∀ a, ‖thetaConstant M τ a‖ = ‖Γ.factor τ‖ * ‖thetaConstant M (Γ.act τ) (Γ.perm a)‖ := fun a => by
      rw [Γ.thetaConstant_eq τ hτ a, norm_mul, norm_mul, norm_pow, norm_levelRoot_eq_one, one_pow, one_mul]
    have hχeq := norm_transversalProduct_eq_of_norm_thetaConstant_eq Γ.perm e.symm hθeq σ
    rw [Equiv.symm_symm] at hχeq
    have hσ' : IsParityTransversal fun s => Γ.perm (σ (e s)) := (he σ).1 hσ
    have ht : 0 ≤ imTrace (Γ.act τ) := Finset.sum_nonneg fun j _ => hc.le.trans (hΓ.2.2.1 j)
    have h1 : ‖transversalProduct M (Γ.act τ) fun s => Γ.perm (σ (e s))‖ ^ N ≤
        D ^ N * Real.exp (-K * imTrace (Γ.act τ) / M ^ 2) := by
      calc _ ≤ (D * Real.exp (-c' * imTrace (Γ.act τ))) ^ N :=
            pow_le_pow_left₀ (norm_nonneg _) (hχ _ hΓ _ hσ') N
        _ = D ^ N * Real.exp (-c' * imTrace (Γ.act τ)) ^ N := mul_pow _ _ _
        _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hD0 _)
          rw [← Real.exp_nat_mul, Real.exp_le_exp]
          have : -K * imTrace (Γ.act τ) / M ^ 2 = -(K / M ^ 2) * imTrace (Γ.act τ) := by ring
          rw [this]
          linarith [mul_le_mul_of_nonneg_right hNc ht]
    have h2' : C₃ * Real.exp (-K * imTrace (Γ.act τ) / M ^ 2) ≤ ‖f (Γ.act τ)‖ := hlow _ hΓ
    have h3 : 1 ≤ (2 * ‖thetaConstant M (Γ.act τ)‖) ^ r := one_le_pow₀ (by linarith [hθ _ hΓ])
    obtain ⟨i', hi'⟩ := exists_norm_le_norm_apply (f (Γ.act τ))
    obtain ⟨a', ha'⟩ := exists_norm_le_norm_apply (thetaConstant M (Γ.act τ))
    obtain ⟨i, hi⟩ := hf Γ τ hτ i'
    have hg : ‖gf τ (i, Γ.perm.symm a')‖ ≤ ‖gf τ‖ := norm_le_pi_norm _ _
    have hgeq : ‖gf τ (i, Γ.perm.symm a')‖ = ‖Γ.factor τ‖ ^ (N * 4 ^ g) *
        (‖f (Γ.act τ) i'‖ * ‖thetaConstant M (Γ.act τ) a'‖ ^ r) := by
      change ‖f τ i * thetaConstant M τ (Γ.perm.symm a') ^ r‖ = _
      rw [norm_mul, norm_pow, hi, hθeq, Equiv.apply_symm_apply, ← hr]
      ring
    have hE : Real.exp (-K * imTrace (Γ.act τ) / M ^ 2) ≤ ‖f (Γ.act τ)‖ / C₃ := by
      rw [le_div_iff₀ hC₃]
      linarith
    rw [hχeq, mul_pow, ← pow_mul]
    calc ‖Γ.factor τ‖ ^ (4 ^ g * N) * ‖transversalProduct M (Γ.act τ) fun s => Γ.perm (σ (e s))‖ ^ N
        ≤ ‖Γ.factor τ‖ ^ (4 ^ g * N) * (D ^ N * Real.exp (-K * imTrace (Γ.act τ) / M ^ 2)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ ‖Γ.factor τ‖ ^ (4 ^ g * N) * (D ^ N * (‖f (Γ.act τ)‖ / C₃)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE (pow_nonneg hD0 _)) (by positivity)
      _ ≤ ‖Γ.factor τ‖ ^ (4 ^ g * N) * (D ^ N * (‖f (Γ.act τ)‖ / C₃)) *
            (2 * ‖thetaConstant M (Γ.act τ)‖) ^ r :=
          le_mul_of_one_le_right (mul_nonneg (by positivity)
            (mul_nonneg (pow_nonneg hD0 _) (div_nonneg (norm_nonneg _) hC₃.le))) h3
      _ ≤ ‖Γ.factor τ‖ ^ (4 ^ g * N) * (D ^ N * (‖f (Γ.act τ) i'‖ / C₃)) *
            (2 * ‖thetaConstant M (Γ.act τ) a'‖) ^ r := by
          gcongr
      _ = D ^ N / C₃ * 2 ^ r * (‖Γ.factor τ‖ ^ (N * 4 ^ g) *
            (‖f (Γ.act τ) i'‖ * ‖thetaConstant M (Γ.act τ) a'‖ ^ r)) := by
          rw [mul_comm (4 ^ g) N]
          ring
      _ ≤ D ^ N / C₃ * 2 ^ r * ‖gf τ‖ := by
          rw [← hgeq]
          exact mul_le_mul_of_nonneg_left hg
            (mul_nonneg (div_nonneg (pow_nonneg hD0 _) hC₃.le) (by positivity))
  refine Ideal.radical_mono ?_ (transversalElement_mem_radical hB hN G hG gf hGf σ hbound)
  rw [Ideal.span_le]
  rintro _ ⟨p, rfl⟩
  have hp : (⟨G p, hG p⟩ : modularRing g M) =
      ⟨F p.1, hF p.1⟩ * ⟨thetaNull M p.2, thetaNull_mem_modularRing M p.2⟩ ^ r :=
    Subtype.ext (by rw [Subalgebra.coe_mul, Subalgebra.coe_pow])
  exact Set.mem_of_eq_of_mem hp (Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨p.1, rfl⟩))

theorem transversalRadical_of_levelGood {g M : ℕ} {c : ℝ} (hL : LevelGood g c M)
    (hF : ∀ g' ≤ g, ModularFactsAt g' M) : TransversalRadical g M := by
  have hc := hL.pos_c
  have hM := hL.pos
  have h4 := hL.four_dvd
  have hA := hL.analyticGood
  have hredg : ReducesTo g M c := hL.reducesTo le_rfl
  obtain ⟨K₁, -, hW⟩ := exists_exp_le_norm_frameJacobian_of_analyticGood g hc
  obtain ⟨K₂, -, hD⟩ := exists_exp_le_norm_gradientDeterminant_of_analyticGood g hc
  obtain ⟨K₃, -, hP⟩ := exists_exp_le_norm_thetaConstant_of_sameParity_of_analyticGood g hc
  have hCM : ClassMomentGood g c (1 / 2) M :=
    (hA g le_rfl).1.mono (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast two_le_detDenom g))
  have h2 : 2 ∣ M := (by norm_num : 2 ∣ 4).trans h4
  have h2M : 2 ≤ M := Nat.le_of_dvd hM h2
  have hB := (hF g le_rfl).2.2.2.1
  have : Nonempty (Characteristic g M) := ⟨(fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)⟩
  have hθ : ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelSet c τ → 1 / 2 ≤ ‖thetaConstant M τ‖ := fun τ hτ => by
    obtain ⟨l, hl1, hl⟩ := exists_classMoment_eq_sum_levelMoment (g := g) hM 0
    have h := hCM τ hτ 0 (fun j => by simp) 0 (by simp)
    rw [hl 0 τ hτ.1 0] at h
    have ht : thetaTerm τ 0 (fun j => ((0 : Fin g → ℤ) j : ℝ) / M) = 1 := by simp [thetaTerm]
    have hw : monomialWeight (0 : Multiset (Fin g)) (fun j => ((0 : Fin g → ℤ) j : ℝ) / M) = 1 := by
      simp [monomialWeight]
    rw [ht, hw, norm_one] at h
    simp only [mul_one] at h
    have hlev : ∀ a, levelMoment 0 M τ 0 a = thetaConstant M τ a := fun a => by
      rw [thetaConstant, thetaFunction_eq_levelMoment]
    simp only [hlev] at h
    have hS : ‖∑ a, l a * thetaConstant M τ a‖ ≤ ‖thetaConstant M τ‖ :=
      calc ‖∑ a, l a * thetaConstant M τ a‖ ≤ ∑ a, ‖l a * thetaConstant M τ a‖ := norm_sum_le _ _
        _ ≤ ∑ a, ‖l a‖ * ‖thetaConstant M τ‖ := Finset.sum_le_sum fun a _ => by
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (norm_le_pi_norm _ _) (norm_nonneg _)
        _ = (∑ a, ‖l a‖) * ‖thetaConstant M τ‖ := (Finset.sum_mul _ _ _).symm
        _ ≤ 1 * ‖thetaConstant M τ‖ := mul_le_mul_of_nonneg_right hl1 (norm_nonneg _)
        _ = ‖thetaConstant M τ‖ := one_mul _
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
    have hsq : 1 / 2 / (M : ℝ) ^ 2 ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have h1 := norm_sub_norm_le (1 : ℂ) (∑ a, l a * thetaConstant M τ a)
    rw [norm_sub_rev, norm_one] at h1
    linarith
  obtain ⟨C₃, hC₃, hW3⟩ := hW M hM hA
  obtain ⟨C₄, hC₄, hD4⟩ := hD M hM hA
  refine ⟨fun σ hσ => ⟨?_, ?_⟩, fun τ hτ => ?_⟩
  · exact mem_radical_of_family hM h2 hB hc (hredg) (k := frameDegree g)
      (by unfold frameDegree; positivity) (frameForm M) (frameForm_mem_modularRing M) (frameJacobian M)
      (frameForm_apply M) (fun Γ τ hτ f' => ⟨Γ.perm.symm ∘ f', by
        rw [Γ.frameJacobian_eq hτ, norm_mul, norm_mul, norm_pow, norm_pow, norm_levelRoot_eq_one, one_pow, one_mul,
          show Γ.perm ∘ (Γ.perm.symm ∘ f') = f' from funext fun x => Γ.perm.apply_symm_apply (f' x)]⟩)
      hC₃ hW3 hθ hσ
  · exact mem_radical_of_family hM h2 hB hc (hredg) (k := g + 2) (by omega) (gradientForm M)
      (gradientForm_mem_modularRing M) (gradientDeterminant M) (gradientForm_apply M) (fun Γ τ hτ E => ⟨Γ.perm.symm ∘ E, by
        rw [Γ.gradientDeterminant_eq τ hτ, norm_mul, norm_mul, norm_pow, norm_pow, norm_levelRoot_eq_one, one_pow,
          one_mul, show Γ.perm ∘ (Γ.perm.symm ∘ E) = E from funext fun x => Γ.perm.apply_symm_apply (E x)]⟩)
      hC₄ hD4 hθ hσ
  · obtain ⟨Γ, hΓ⟩ := hredg τ hτ
    obtain ⟨e, he⟩ := Γ.exists_isParityTransversal h2
    obtain ⟨C₅, hC₅, hP5⟩ := hP M hM hL.analyticGood_half h2
    choose σ' hσ'1 hσ'2 using fun t : Characteristic g 2 => hP5 (Γ.act τ) hΓ (numeratorLift h2M t)
    have hσ' : IsParityTransversal σ' := (isParityTransversal_iff σ').2 fun t =>
      ((sameParity_iff_numeratorParity_eq _ _).1 (hσ'1 t)).trans (numeratorParity_numeratorLift h2M t)
    refine ⟨fun s => Γ.perm.symm (σ' (e.symm s)), (he _).2 ?_, ?_⟩
    · have hcomp : (Γ.perm ∘ (fun s => Γ.perm.symm (σ' (e.symm s))) ∘ e) = σ' := funext fun s => by simp
      rw [hcomp]
      exact hσ'
    · rw [transversalProduct, Finset.prod_ne_zero_iff]
      intro s _
      rw [Γ.thetaConstant_eq τ hτ, Equiv.apply_symm_apply]
      refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ fun h0 => ?_) (Γ.factor_ne_zero τ hτ)) fun h0 => ?_
      · have h1 := norm_levelRoot_eq_one M
        rw [h0, norm_zero] at h1
        exact zero_ne_one h1
      · have h1 := hσ'2 (e.symm s)
        rw [h0, norm_zero] at h1
        exact absurd h1 (not_le.2 (mul_pos hC₅ (Real.exp_pos _)))

theorem exists_transversalRadical (hr : ExactReduction) (hf : ModularFacts) (g : ℕ) :
    ∃ M₀ : ℕ, ∀ M : ℕ, 0 < M → M₀ ≤ M → 4 ∣ M → TransversalRadical g M := by
  obtain ⟨c, M₀, hL⟩ := exists_levelGood hr g
  choose M₁ hM₁ using hf
  refine ⟨M₀ + ∑ g' ∈ Finset.range (g + 1), M₁ g', fun M hM hMM h4 => ?_⟩
  refine transversalRadical_of_levelGood (hL M (by omega) hM h4) fun g' hg' => ?_
  have hle : M₁ g' ≤ ∑ g' ∈ Finset.range (g + 1), M₁ g' :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (Nat.lt_succ_of_le hg'))
  exact hM₁ g' M hM (by omega) h4

end AbcNumberFields.ThetaHeights
