import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.EllipticCurves.LegendreFamily.KleinForms

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG
variable {t : ℂ} {s : Fin 4 → ℂ → ℂ} {P η : Fin 2 → ℂ}

open Raw

def thetaClassIndexEquiv (k : ℕ) : Fin k × Fin (2 * 1) ≃ Fin (2 * k) := finProdFinEquiv.trans (finCongr (by ring))
theorem eq_thetaClassIndexEquiv {k : ℕ} (t : Fin k) (u : Fin (2 * 1)) (p) : (⟨2 * t + u, p⟩ : Fin (2 * k)) = thetaClassIndexEquiv k (t, u) := by
  ext; simp [thetaClassIndexEquiv, finProdFinEquiv, add_comm]
theorem tensorPower_pow_eq_prod {g k : ℕ} {S : Type} [CommRing S] (M : Mx g S) (e : TensorCoordinates₂ g 1 ℤ) (x) :
    slotwiseTensorAction (fun _ => M) (fun b => (pow e k b : S)) x = ∏ t : Fin k, slotwiseTensorAction (fun _ => M) (fun b => (e b : S)) fun u => x (thetaClassIndexEquiv k (t, u)) := by
  simp only [slotwiseTensorAction, pow, eq_thetaClassIndexEquiv]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Fintype.sum_equiv (((thetaClassIndexEquiv k).arrowCongr (.refl _)).symm.trans (Equiv.curry _ _ _)) _ _ fun b => ?_
  rw [← (thetaClassIndexEquiv k).prod_comp, Fintype.prod_prod_type, Finset.prod_mul_distrib, Int.cast_prod]
  rfl
theorem tensorPower_identityTensor_apply {S : Type} [CommRing S] (M : Mx 1 S) (x) :
    slotwiseTensorAction (fun _ => M) (fun b => (e₀ b : S)) x = M (x 0) 0 * M (x 1) 0 + M (x 0) 1 * M (x 1) 1 := by
  change ∑ b : Fin 2 → Fin 2, (∏ u : Fin 2, M (x u) (b u)) * (((if b 0 = b 1 then 1 else 0 : ℤ)) : S) = _
  rw [← (piFinTwoEquiv fun _ => Fin 2).symm.sum_comp, Fintype.sum_prod_type]
  simp [Fin.sum_univ_two, Fin.prod_univ_two]

theorem eq_of_sq_eq_of_differentiable {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) (e : ∀ z, f z ^ 2 = g z ^ 2) (a : f 0 = 1) (b : g 0 = 1) (z) :
    f z = g z := by
  rcases AnalyticOnNhd.eq_zero_or_eq_zero_of_mul_eq_zero (U := Set.univ) (fun z _ => (hf.sub hg).analyticAt z)
    (fun z _ => (hf.add hg).analyticAt z) (fun z _ => by simp only [Pi.sub_apply, Pi.add_apply]; linear_combination e z)
    isPreconnected_univ with k | k
  · exact sub_eq_zero.1 (k z trivial)
  · have := k 0 trivial
    simp [a, b] at this

theorem IsSig.sigma_I_mul (h : IsSig (-1) s P η) (hP : P 1 = I * P 0) (hη : η 0 ^ 2 + η 1 ^ 2 = 0) (i z) :
    s i (I * z) = ![I, 1, 1, 1] i * s (![0, 1, 3, 2] i) z := by
  have an := h.an
  have e : η 1 = -I * η 0 := by
    have l := h.leg
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (show η 1 ^ 2 = (I * η 0) ^ 2 by rw [mul_pow, I_sq]; linear_combination hη) with k | k
    · exact absurd (by rw [← l, k, hP]; ring) two_pi_I_ne_zero
    · rw [k]; ring
  obtain ⟨c, hc⟩ := h.liouville_quasiPeriodic_eq_mul_sigma (f := fun z => s 0 (I * z)) ⟨by fun_prop, Fin.forall_fin_two.2 ⟨⟨_, h.ε_sq 0 1, fun z => by
      beta_reduce; rw [mul_add I, ← hP, h.isQuasiPeriod_coordinate 0 1]; congr 3; rw [e, hP]; linear_combination (-η 0 * (z + P 0 / 2)) * I_sq⟩,
    ⟨_, (by rw [inv_pow, h.ε_sq, inv_one] : (h.ε 0 0)⁻¹ ^ 2 = 1), fun z => by
      beta_reduce; rw [show I * (z + P 1) = I * z + -P 0 by rw [hP]; linear_combination P 0 * I_sq, (h.isQuasiPeriod_coordinate 0 0).neg (h.ε_ne _ _)]
      congr 3; rw [e, hP]; linear_combination (η 0 * P 0 / 2) * I_sq⟩⟩⟩ (by simpa using h.sigma_zero_apply_zero)
  have d : ∀ {f : ℂ → ℂ} {c}, (∀ z, f (I * z) = c * f z) → ∀ z, I * deriv f (I * z) = c * deriv f z := fun {f c} k z => by
    rw [← deriv_const_mul_field c, ← funext k, deriv_comp_mul_left, smul_eq_mul]
  obtain rfl : I = c := by simpa [h.one.1] using d hc 0
  have d1 : ∀ z, deriv (s 0) (I * z) = 1 * deriv (s 0) z := fun z => by rw [one_mul]; exact mul_left_cancel₀ I_ne_zero (d hc z)
  have q : ∀ z, s 1 (I * z) ^ 2 = s 1 z ^ 2 := fun z => by
    have a := h.sq 0 z; have b := h.sq 0 (I * z)
    rw [d1, hc] at b; simp at a b
    linear_combination b - a - s 0 z * d d1 z
  have q0 : ∀ z, s 0 (I * z) ^ 2 = -s 0 z ^ 2 := fun z => by rw [hc, mul_pow, I_sq]; ring
  fin_cases i
  · exact hc z
  · simpa using eq_of_sq_eq_of_differentiable (f := fun z => s 1 (I * z)) (by fun_prop) (an 1) q (by simpa using h.sigma_one_apply_zero) h.sigma_one_apply_zero z
  · simpa using eq_of_sq_eq_of_differentiable (f := fun z => s 2 (I * z)) (by fun_prop) (an 3)
      (fun z => by linear_combination q z - q0 z - h.sigma_one_sq_sub_sigma_two_sq (I * z) + h.sigma_one_sq_sub_sigma_three_sq z) (by simpa using h.sigma_two_apply_zero) h.sigma_three_apply_zero z
  · simpa using eq_of_sq_eq_of_differentiable (f := fun z => s 3 (I * z)) (by fun_prop) (an 2)
      (fun z => by linear_combination q z + q0 z - h.sigma_one_sq_sub_sigma_three_sq (I * z) + h.sigma_one_sq_sub_sigma_two_sq z) (by simpa using h.sigma_three_apply_zero) h.sigma_two_apply_zero z

theorem exists_raw_Y_eq_mul_sigma (F : SigFam) (l N m z) : ∃ c : ℂ, c ≠ 0 ∧ ∀ i : Fin 4,
    (F.raw l).Y N m i z = c * F.s z i (8 * m 0 / N * F.P z 0 + 8 * m 1 / N * F.P z 1) :=
  ⟨_, exp_ne_zero _, fun i => by
    unfold Raw.Y Raw.Ψ; congr 1
    change F.s z i (_ + 0) = _
    rw [add_zero]; congr 1
    refine (rowMatrix_mulVec_apply _ _ _).trans ?_
    simp [rq]⟩

theorem IsSig.lcomm (h : IsSig (-1) s P η) (hP : P 1 = I * P 0) (hη : η 0 ^ 2 + η 1 ^ 2 = 0) (ad : AddL (.id _) s)
    (σ : ℂ →+* ℂ) (hσ : σ I = I) {N : ℕ} (o : Odd N) {a b a' b' : ℤ} {c c' : ℂ}
    (e : ∀ i, σ (s i (8 / N * P 0)) = c * s i (8 * a / N * P 0 + 8 * b / N * P 1))
    (e' : ∀ i, σ (s i (8 / N * P 1)) = c' * s i (8 * a' / N * P 0 + 8 * b' / N * P 1)) :
    (a' : ZMod N) = -b ∧ (b' : ZMod N) = a := by
  have c0 : c' ≠ 0 := FlatFormRelation.ne h.exists_sigma_ne_zero e'
  have N0 : (N : ℝ) ≠ 0 := by exact_mod_cast o.pos.ne'
  have k : ∀ i, s i (8 * a' / N * P 0 + 8 * b' / N * P 1) = c / c' * s i (I * (8 * a / N * P 0 + 8 * b / N * P 1)) := fun i => by
    have := e' i
    rw [show 8 / N * P 1 = I * (8 / N * P 0) by rw [hP]; ring, h.sigma_I_mul hP hη, map_mul, e,
      show σ (![I, 1, 1, 1] i) = ![I, 1, 1, 1] i by fin_cases i <;> simp [hσ]] at this
    rw [h.sigma_I_mul hP hη]
    refine mul_left_cancel₀ c0 ?_
    rw [← this, ← mul_assoc c', mul_div_cancel₀ _ c0]; ring
  obtain ⟨m, n, e1, e2⟩ := h.zeroR (a := 8 * (a' + b) / N) (b := 8 * (b' - a) / N) (by
    convert h.sub_apply_eq_zero_of_proportional ad k using 2; push_cast; rw [hP]; linear_combination (8 * b / N * P 0) * I_sq)
  have u : IsUnit ((2 ^ 3 : ℕ) : ZMod N) := (ZMod.isUnit_iff_coprime _ _).2 (Nat.Coprime.pow_left _ ((Nat.coprime_two_left).2 o))
  have f : ∀ x m : ℤ, (8 * x / N : ℝ) = m → (x : ZMod N) = 0 := fun x m k => by
    have : 8 * x = m * N := by rw [div_eq_iff N0] at k; exact_mod_cast k
    have := congrArg (Int.cast : ℤ → ZMod N) this
    exact u.mul_right_eq_zero.1 (by simpa using this)
  have f1 := f (a' + b) m (by exact_mod_cast e1)
  have f2 := f (b' - a) n (by exact_mod_cast e2)
  push_cast at f1 f2
  exact ⟨by linear_combination f1, by linear_combination f2⟩

theorem theta_class_of_theta_of_fibre (hT : LegendreThetaStatement) (hF : SigmaFibreStatement) : ClassStatement₃ := fun l _ o => by
  obtain ⟨F, z, hP, H⟩ := hT
  have pl : l.Prime := Fact.out
  have L := (H l pl.ne_zero).2 (hF F l pl o (H l pl.ne_zero).1)
  have hI : I ∈ BaseSubfield₂ := IntermediateField.subset_adjoin _ _ rfl
  have y : F.y z 0 = -1 := L.y_eq
  have h := F.sig z L.mem
  rw [y] at h
  obtain ⟨u, u2, hu⟩ := L.dR_eq
  refine ⟨_, z, L, fun k => ⟨L.mem, sup_le le_rfl (IntermediateField.adjoin_le_iff.2 ?_), fun x => ?_, fun σ γ c S E => ?_⟩⟩
  · rintro _ (rfl | ⟨i, rfl⟩)
    · exact BaseSubfield₂.zero_mem
    · rw [Subsingleton.elim i 0, L.y_eq]; exact BaseSubfield₂.neg_mem BaseSubfield₂.one_mem
  · have : (F.raw l).deRhamFormOfTensor (pow e₀ k) x z = ∏ t : Fin k, (F.raw l).deRhamFormOfTensor e₀ (fun u => x (thetaClassIndexEquiv k (t, u))) z := by
      simp only [Raw.deRhamFormOfTensor, tensorPower_pow_eq_prod, pow_one]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [this]
    refine prod_mem fun t _ => ?_
    rw [hu]; split_ifs
    · exact BaseSubfield₂.zero_mem
    · rcases sq_eq_sq_iff_eq_or_eq_neg.1 (u2.trans I_sq.symm) with r | r <;> rw [r]
      exacts [hI, BaseSubfield₂.neg_mem hI]
  have hη : F.η z 0 ^ 2 + F.η z 1 ^ 2 = 0 := by
    have := hu fun _ => 1
    rw [if_pos rfl, Raw.deRhamFormOfTensor, tensorPower_identityTensor_apply] at this
    change _ * (_ * F.η z 0 * (_ * F.η z 0) + _ * F.η z 1 * (_ * F.η z 1)) = _ at this
    have n := two_pi_I_ne_zero
    generalize (2 * Real.pi * I : ℂ) = w at this n
    field_simp at this; linear_combination this
  have ad : AddL (.id _) (F.s z) := fun i j =>
    let ⟨c, e⟩ := L.fam.add i j; ⟨fun p => (c p).1 z, fun _ => rfl, fun a b => e z L.mem (fun _ => a) fun _ => b⟩
  have key : ∀ a, PadicInt.toZModPow a (γ 0 1) = PadicInt.toZModPow a (-γ 1 0) ∧
      PadicInt.toZModPow a (γ 1 1) = PadicInt.toZModPow a (γ 0 0) := fun a => by
    have col : ∀ j : Fin 2, ∃ c, ∀ i, σ (F.s z i (8 / (l ^ a : ℕ) * F.P z j)) = c * F.s z i
        (8 * ((PadicInt.toZModPow a (γ 0 j)).cast : ℤ) / (l ^ a : ℕ) * F.P z 0 +
          8 * ((PadicInt.toZModPow a (γ 1 j)).cast : ℤ) / (l ^ a : ℕ) * F.P z 1) := fun j => by
      obtain ⟨c, e⟩ := S a (Pi.single j 1) (fun i => (PadicInt.toZModPow a (γ i j)).cast) (by
        ext i
        change _ = ∑ r : Fin 2, PadicInt.toZModPow a (γ i r) * (((Pi.single j 1 : Fin 2 → ℤ) r : ℤ) : ZMod (l ^ a))
        rw [ZMod.intCast_zmod_cast, Finset.sum_eq_single j (fun r _ n => by rw [Pi.single_eq_of_ne n, Int.cast_zero, mul_zero])
          (fun n => (n (Finset.mem_univ _)).elim), Pi.single_eq_same, Int.cast_one, mul_one])
      obtain ⟨c1, n1, e1⟩ := exists_raw_Y_eq_mul_sigma F l (l ^ a) (Pi.single j 1) z
      obtain ⟨c2, -, e2⟩ := exists_raw_Y_eq_mul_sigma F l (l ^ a) (fun i => (PadicInt.toZModPow a (γ i j)).cast) z
      refine ⟨c * c2 / σ c1, fun i => ?_⟩
      have := e i
      simp only [e1, e2, map_mul] at this
      have n : σ c1 ≠ 0 := by simpa using n1
      refine mul_left_cancel₀ n ?_
      rw [← mul_assoc (σ c1), mul_div_cancel₀ _ n, mul_assoc, ← this]
      fin_cases j <;> simp
    obtain ⟨c0, e0⟩ := col 0
    obtain ⟨c1, e1⟩ := col 1
    simpa using h.lcomm hP hη ad (σ : ℂ →+* ℂ) (σ.commutes ⟨I, hI⟩) o.pow e0 e1
  have k1 : γ 0 1 = -γ 1 0 := PadicInt.ext_of_toZModPow.1 fun a => (key a).1
  have k2 : γ 1 1 = γ 0 0 := PadicInt.ext_of_toZModPow.1 fun a => (key a).2
  have k3 : γ 0 0 ^ 2 + γ 1 0 ^ 2 = c := by
    have := congrFun (congrFun E 1) 0
    simp [SigFam.raw, Matrix.mul_apply, Fin.sum_univ_succ, k1, k2] at this
    linear_combination this
  have k4 : ∀ i j : Fin 2, γ i 0 * γ j 0 + γ i 1 * γ j 1 = c * ((1 : Mx 1 ℤ_[l]) i 0 * (1 : Mx 1 ℤ_[l]) j 0 + (1 : Mx 1 ℤ_[l]) i 1 * (1 : Mx 1 ℤ_[l]) j 1) := by
    simp only [Fin.forall_fin_two, k1, k2, ← k3]
    simp; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> ring
  funext x
  simp only [act, Pi.smul_apply, tensorPower_pow_eq_prod, tensorPower_identityTensor_apply, smul_eq_mul]
  rw [Finset.prod_congr rfl fun t _ => k4 _ _, Finset.prod_mul_distrib]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end MumfordTateTateForms.LG
