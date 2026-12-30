import Gln.AutomorphicForms.GeneralLinear.BridgeLanglandsGroup.Basic

open NumberField Filter Topology
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.CompletedLFunctionComparison
open GeneralLinearForms.RamanujanBridge GeneralLinearForms.AdelicTransferComparison GeneralLinearForms.QuarticTwistFamilies
open ReciprocityAllWeights.RankinSelbergTransfers (Integral Whole integral_whole)
open LocalLanglandsTheory (Qb)

variable {C Ω : Type} [CommRing C] [CommRing Ω]

theorem isQbar : IsQbar Qb := by
  have h := ReciprocityAllWeights.RankinSelbergTransfers.isClosure ℚ
  refine ⟨{ h with toIsHom := ⟨rfl, fun _ _ => rfl, fun _ _ => rfl⟩, algebraic := fun x => (h.algebraic x).mono fun c _ => ⟨c, rfl⟩ }, fun x => ?_⟩
  have a : IsAlgebraic ℤ x := (IsFractionRing.isAlgebraic_iff ℤ ℚ Qb).2 ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x)
  obtain ⟨m, m0, hm⟩ := a.exists_integral_multiple
  refine ⟨m.natAbs - 1, (integral_whole _).2 ?_⟩
  rw [nat_eq, Nat.sub_add_cancel (Int.natAbs_pos.2 m0), Nat.cast_natAbs, ← zsmul_eq_mul]
  rcases abs_choice m with e | e <;> rw [e]
  · exact hm
  · rw [neg_smul]; exact hm.neg

theorem equiv_of_field {K : Type} [Field K] (h : IsQbar K) : Nonempty (K ≃+* Qb) := by
  have : CharZero K := charZero_of_inj_zero fun n e => by
    obtain _ | n := n
    · rfl
    obtain ⟨y, hy⟩ := h.1.unit n
    rw [nat_eq, e, zero_mul] at hy
    exact (zero_ne_one hy).elim
  have c : ReciprocityAllWeights.RankinSelbergTransfers.IsClosure (algebraMap ℚ K) := { h.1 with
    toIsHom := ⟨map_one _, map_add _, map_mul _⟩
    algebraic := fun x => by
      obtain ⟨M, hM⟩ := h.2 x
      have a : IsIntegral ℚ (((M + 1 : ℕ) : K) * x) := by
        have := ((integral_whole _).1 hM).tower_top (A := ℚ)
        rwa [nat_eq] at this
      have := a.smul ((M + 1 : ℕ) : ℚ)⁻¹
      rw [Algebra.smul_def, map_inv₀, map_natCast, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 M.succ_ne_zero)] at this
      exact (ReciprocityAllWeights.RankinSelbergTransfers.integral_iff _ x).2 this }
  exact c.exists_equiv.elim fun Θ _ => ⟨Θ⟩

theorem IsQbar.equiv (h : IsQbar Ω) : Nonempty (Ω ≃+* Qb) :=
  @equiv_of_field Ω (IsField.toField ⟨⟨1, 0, h.1.ne⟩, mul_comm, fun k => h.1.inv _ k⟩) h

variable [TopologicalSpace C] [Fn C] {Ψ : C ≃+* ℂ}

theorem gamma_iff (k : Dic Ψ) (s x : C) : Tendsto (fun m : ℕ => pw (nat m) s * (prod fun j : Fin m => nat (j.val + 1)) *
    Fn.inv (prod fun j : Fin (m + 1) => s + nat j.val)) atTop (𝓝 x) ↔ Ψ x = Complex.Gamma (Ψ s) := by
  refine (Homeomorph.mk Ψ.toEquiv k.iso.1 k.iso.2).isInducing.tendsto_nhds_iff.trans
    ((tendsto_congr' (f₂ := Complex.GammaSeq (Ψ s)) ((eventually_gt_atTop 0).mono fun m h => ?_)).trans
      ⟨fun h => tendsto_nhds_unique h (Complex.GammaSeq_tendsto_Gamma _), fun h => (Complex.GammaSeq_tendsto_Gamma _).trans (congrArg 𝓝 h.symm).le⟩)
  show Ψ (_ * _ * _) = _
  rw [map_mul, map_mul, k.inv, k.pw _ s m (Nat.cast_pos.2 h) (EulerProductEquations.map_nat m), Complex.GammaSeq, div_eq_mul_inv, ← Finset.prod_range_add_one_eq_factorial,
    Finset.prod_range, Finset.prod_range]
  simp [AdelicTransferComparison.prod_eq]

theorem pi_iff (k : Dic Ψ) (he : ∀ x, Ψ (Fn.exp x) = Complex.exp (Ψ x)) (p : C) : (Pos p ∧ lt p (nat 4) ∧ Fn.exp (p * Fn.i) = -1) ↔ Ψ p = Real.pi := by
  rw [← Ψ.injective.eq_iff, he, map_mul, k.i, map_neg, map_one, k.pos]
  constructor
  · rintro ⟨⟨r, r0, e⟩, r4, h⟩
    rw [k.lt _ _ _ _ e (EulerProductEquations.map_nat 4)] at r4
    rw [e] at h ⊢
    obtain ⟨n, rfl⟩ := Real.cos_eq_neg_one_iff.1 ((Complex.exp_ofReal_mul_I_re r).symm.trans (congrArg Complex.re h))
    have := Real.pi_gt_three
    have a : (-1 : ℝ) < n := by nlinarith
    have b : (n : ℝ) < 1 := by push_cast at r4; nlinarith
    obtain rfl : n = 0 := by
      have a : -1 < n := by exact_mod_cast a
      have b : n < 1 := by exact_mod_cast b
      omega
    simp
  · intro e
    exact ⟨⟨_, Real.pi_pos, e⟩, (k.lt _ _ _ _ e (EulerProductEquations.map_nat 4)).2 (by exact_mod_cast Real.pi_lt_four), by rw [e, Complex.exp_pi_mul_I]⟩

theorem dictionary_refl : Dic' (RingEquiv.refl ℂ) :=
  ⟨ComplexFunctionTransfer.dic ComplexFunctionTransfer.isFn ⟨continuous_id, continuous_id⟩ rfl, fun _ => rfl, rfl, fun _ => rfl⟩

theorem isSp_one_I : IsComplexWithPiAndGamma ![1, Complex.I] :=
  ⟨ComplexFunctionTransfer.isFn, (pi_iff dictionary_refl.toDic dictionary_refl.exp _).2 rfl, fun s => (gamma_iff dictionary_refl.toDic s _).2 rfl⟩

variable [Sp C]

theorem IsComplexWithPiAndGamma.dic {c : Fin 2 → C} (h : IsComplexWithPiAndGamma c) : ∃ Ψ : C ≃+* ℂ, Dic' Ψ := by
  obtain ⟨Ψ, k⟩ := s_fn.2 C c h.toIsFn
  have he (x : C) : Ψ (Fn.exp x) = Complex.exp (Ψ x) := by
    have := ComplexFunctionTransfer.eq_exp (g := fun z => Ψ (Fn.exp (Ψ.symm z))) (by rw [map_zero, show Fn.exp (0 : C) = 1 from h.exp.1, map_one]) (fun s => by
      have := (ComplexFunctionTransfer.der_iff k.iso k.inv (g := fun z => Ψ (Fn.exp (Ψ.symm z))) (fun x => by rw [Ψ.symm_apply_apply]) _ _).1 (h.exp.2 (Ψ.symm s))
      rwa [Ψ.apply_symm_apply] at this) (Ψ x)
    rwa [Ψ.symm_apply_apply] at this
  exact ⟨Ψ, k, he, (pi_iff k he _).1 h.pi, fun s => (gamma_iff k s _).1 (h.Γ s)⟩

theorem map_gammaR (k : Dic' Ψ) (s : C) : Ψ (GammaR s) = Complex.Gammaℝ (Ψ s) := by
  rw [GammaR, map_mul, k.pw _ _ _ Real.pi_pos k.pi, k.Γ, map_half k.toDic, map_half k.toDic, map_neg, Complex.Gammaℝ_def]

variable (k : Dic' Ψ) {E P : Type} [Field E] [NumberField E] (π : P ≃ RamanujanSelberg.Pl E) {q : P → ℕ} (hq : ∀ v, q v = (π v).asIdeal.absNorm) (b : P → FiniteList (C × ℕ))
  (b' : RamanujanSelberg.Pl E → Multiset (ℂ × ℕ)) (hb : ∀ v, b' (π v) = lm (Prod.map Ψ id) (b v)) (μ : FiniteList C)
include k hq hb

theorem eul_iff (s x : C) : Eul q (fun _ => False) (fun v X => prod fun j => 1 + -(((b v).z j).1 * (X * pw (nat (q v)) (-half (nat ((b v).z j).2))))) s x ↔
    HasProd (fun v => (LocalLanglandsTheory.euler (RamanujanSelberg.q v) (b' v) (Ψ s))⁻¹) (Ψ x) := by
  refine (EulerProductEquations.hasProd_iff (π := π) (V := fun _ => False) (W := ∅) k.iso (fun _ => by simp)
    (G := fun v => Fn.inv (prod fun j => 1 + -(((b v).z j).1 * (pw (nat (q v)) (-s) * pw (nat (q v)) (-half (nat ((b v).z j).2))))))
    (G' := fun v => (LocalLanglandsTheory.euler (RamanujanSelberg.q v) (b' v) (Ψ s))⁻¹) (fun v => ?_) x).trans
    ((Equiv.subtypeUnivEquiv fun v => Finset.notMem_empty v).hasProd_iff (f := fun v => (LocalLanglandsTheory.euler (RamanujanSelberg.q v) (b' v) (Ψ s))⁻¹))
  have p : 0 < RamanujanSelberg.q (π v) := Nat.cast_pos.2 (one_pos.trans (one_lt_norm (π v)))
  have e (t : C) := k.pw (nat (q v)) t _ p (hq v ▸ EulerProductEquations.map_nat _)
  rw [k.inv, AdelicTransferComparison.prod_eq, map_prod, LocalLanglandsTheory.euler, hb, lm_prod]
  refine congrArg _ (Finset.prod_congr rfl fun j _ => ?_)
  rw [map_add, map_one, map_neg, map_mul, map_mul, e, e, map_neg, map_neg, map_half k.toDic, nat_eq, map_natCast,
    ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.2 p.ne'), ← neg_add, ← sub_eq_add_neg]
  rfl

theorem completes {R : FiniteList C} (hR : ∀ j, Fn.im (R.z j) = 0) {N : C} {N' : ℝ} (p : 0 < N') (hN : Ψ N = N') (η : C) {Λ : C → C} {Λ' : ℂ → ℂ}
    (hΛ : ∀ s, Ψ (Λ s) = Λ' (Ψ s)) : (Completes q b μ R N η Λ ∧ ∀ s, Λ s = 0 → Fn.re s = half 1) ↔
    LocalLanglandsTheory.Completes (fun v => LocalLanglandsTheory.euler (RamanujanSelberg.q v) (b' v)) (lm Ψ μ) (lm (fun x => (Ψ x).re) R) N' (Ψ η) Λ' ∧ ∀ s, Λ' s = 0 → s.re = 1 / 2 := by
  have r (j) : (((Ψ (R.z j)).re : ℝ) : ℂ) = Ψ (R.z j) :=
    Complex.ext rfl (Complex.ofReal_eq_zero.1 ((k.im _).symm.trans ((congrArg Ψ (hR j)).trans (map_zero Ψ)))).symm
  refine and_congr ((and_iff_right hR).trans (and_congr ((forall_congr' fun j => ?_).trans lm_all.symm) (and_congr (iff_of_true ((k.pos N).2 ⟨_, p, hN⟩) p)
    (and_congr ?_ (and_congr (k.ent _ _ hΛ) (and_congr (EulerProductEquations.all (Ψ := Ψ) fun s => ?_) (EulerProductEquations.all (Ψ := Ψ) fun s => imp_congr
      (k.lt _ _ _ _ (map_one Ψ) (k.re s)) ((eul_iff k π hq b b' hb s _).trans (Iff.of_eq (congrArg (HasProd _ ·) ?_)))))))))) (EulerProductEquations.all (Ψ := Ψ) fun s => ?_)
  · rw [ComplexFunctionTransfer.nonneg k.iso, k.re]
    exact ⟨fun ⟨_, u, v⟩ => u.trans_eq (Complex.ofReal_injective v).symm, fun u => ⟨_, u, rfl⟩⟩
  · rw [← Ψ.injective.eq_iff, k.nrm, map_one, Complex.ofReal_eq_one]
  · rw [← Ψ.injective.eq_iff, map_mul, k.cj, hΛ, hΛ, EulerProductEquations.map_one_sub, k.cj]
  · rw [map_mul, map_mul, k.inv, map_mul, k.pw _ _ _ p hN, map_half k.toDic, hΛ, lm_prod, lm_prod, AdelicTransferComparison.prod_eq, AdelicTransferComparison.prod_eq, map_prod, map_prod,
      ← div_eq_mul_inv]
    simp only [k.inv, map_gammaR k, map_add, map_mul, map_neg, map_one, k.i, r, sub_eq_add_neg]
  · rw [← hΛ, Ψ.map_eq_zero_iff, ← Ψ.injective.eq_iff (a := Fn.re s), k.re, map_half k.toDic, map_one, ← Complex.ofReal_inj]
    simp

theorem completes_iff : (∃ (R : FiniteList C) (N η : C) (Λ : C → C), Completes q b μ R N η Λ ∧ ∀ s, Λ s = 0 → Fn.re s = half 1) ↔
    ∃ (T : Multiset ℝ) (N : ℝ) (η : ℂ) (Λ : ℂ → ℂ), LocalLanglandsTheory.Completes (fun v => LocalLanglandsTheory.euler (RamanujanSelberg.q v) (b' v)) (lm Ψ μ) T N η Λ ∧ ∀ s, Λ s = 0 → s.re = 1 / 2 := by
  constructor
  · rintro ⟨R, N, η, Λ, h⟩
    obtain ⟨N', p, hN⟩ := (k.pos N).1 h.1.2.2.1
    exact ⟨_, _, _, fun z => Ψ (Λ (Ψ.symm z)), (completes k π hq b b' hb μ h.1.1 p hN η fun s => by rw [Ψ.symm_apply_apply]).1 h⟩
  · rintro ⟨T, N, η, Λ, h⟩
    obtain ⟨η, rfl⟩ := Ψ.surjective η
    obtain ⟨R, hR, rfl⟩ := lm_ex (f := fun x => (Ψ x).re) (p := fun x => Fn.im x = 0)
      (fun y => ⟨Ψ.symm y, Ψ.injective (by rw [k.im]; simp), by simp⟩) T
    exact ⟨R, Ψ.symm N, η, fun x => Ψ.symm (Λ (Ψ x)), (completes k π hq b b' hb μ hR h.1.2.1 (Ψ.apply_symm_apply _) η fun s => Ψ.apply_symm_apply _).2 h⟩

end GeneralLinearForms.CompletedLFunctionComparison
