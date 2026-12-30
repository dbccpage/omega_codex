import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Nulls
import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Theta.Analytic

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Family
open Matrix MvPolynomial

variable {g n k : ℕ} {R S : Type} [CommRing R] [CommRing S]

@[simp] theorem toLevel_zero : toLevel n (0 : Fin g → ℤ) = 0 := funext fun _ => Int.cast_zero

theorem toLevel_add (a b : Fin g → ℤ) : toLevel n (a + b) = toLevel n a + toLevel n b :=
  funext fun _ => Int.cast_add _ _

theorem toLevel_sub (a b : Fin g → ℤ) : toLevel n (a - b) = toLevel n a - toLevel n b :=
  funext fun _ => Int.cast_sub _ _

theorem toLevel_neg (a : Fin g → ℤ) : toLevel n (-a) = -toLevel n a := funext fun _ => Int.cast_neg _

theorem toLevel_surjective (n : ℕ) : Function.Surjective (toLevel (g := g) n) :=
  ZMod.intCast_surjective.comp_left

theorem toLevel_eq_iff {a b : Fin g → ℤ} : toLevel n a = toLevel n b ↔ ∃ m, a = b + n • m := by
  refine ⟨fun h => ?_, fun ⟨m, h⟩ => by ext; simp [h, toLevel]⟩
  choose m hm using fun i => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun h i).symm
  exact ⟨m, funext fun i => by simp [← hm]⟩

@[simp] theorem shift_zero : shift n k (0 : Fin g → ZMod 2) = 0 := by ext; simp [shift]

theorem shift_toLevel (h : n = 2 * k) (m : Fin g → ℤ) : shift n k (toLevel 2 m) = toLevel n (k • m) := by
  ext i
  simp only [shift, toLevel]
  rw [← Int.cast_natCast, ZMod.intCast_eq_intCast_iff_dvd_sub, Nat.cast_mul, ZMod.val_intCast, Int.emod_def]
  exact ⟨m i / 2, by simp [h]; ring⟩

theorem shift_add (h : n = 2 * k) (η ε : Fin g → ZMod 2) : shift n k (η + ε) = shift n k η + shift n k ε := by
  obtain ⟨a, rfl⟩ := toLevel_surjective 2 η
  obtain ⟨b, rfl⟩ := toLevel_surjective 2 ε
  simp only [← toLevel_add, shift_toLevel h, smul_add]

theorem shift_add_self (h : n = 2 * k) (η : Fin g → ZMod 2) : shift n k η + shift n k η = 0 := by
  rw [← shift_add h, ZModModule.add_self, shift_zero]

theorem neg_shift (h : n = 2 * k) (η : Fin g → ZMod 2) : -shift n k η = shift n k η :=
  neg_eq_of_add_eq_zero_left (shift_add_self h η)

theorem Series.apply_add_shift {T : Level g n → Level g n → R} {u v : Level g (2 * n) → R} (hn : n = 2 * k)
    (h : ∀ a b, T (toLevel n a) (toLevel n b) = productSum n u v a b) (a b η) :
    T (toLevel n a + shift n k η) (toLevel n b + shift n k η) =
      ∑ ε, u (toLevel _ (a + b) + shift _ n (η + ε)) * v (toLevel _ (a - b) + shift _ n ε) := by
  obtain ⟨m, rfl⟩ := toLevel_surjective 2 η
  rw [shift_toLevel hn, ← toLevel_add, ← toLevel_add, h, productSum, add_sub_add_right_eq_sub,
    show a + k • m + (b + k • m) = a + b + n • m by rw [hn]; module]
  simp only [shift_add rfl, shift_toLevel rfl, toLevel_add, add_assoc]

theorem Series.isHadamardPair_iff {R : Type} {S S' : (Fin 4 → Level g 16) → R} : IsHadamardPair S S' ↔
    ∀ a b c d m : Fin g → ℤ, a + b + (c + d) = m + m →
      S ![toLevel 16 a, toLevel 16 b, toLevel 16 c, toLevel 16 d] =
        S' ![toLevel 16 (m - a), toLevel 16 (m - b), toLevel 16 (m - c), toLevel 16 (m - d)] := by
  refine ⟨fun H a b c d m h => ?_, fun H a m h => ?_⟩
  · refine (H _ (toLevel 16 m) (by simp [Fin.sum_univ_four, ← toLevel_add, ← h, add_assoc])).trans
      (congrArg _ (funext fun j => ?_))
    fin_cases j <;> simp [toLevel_sub]
  obtain ⟨m, rfl⟩ := toLevel_surjective 16 m
  choose b hb using fun j => toLevel_surjective 16 (a j)
  have := H (b 0) (b 1) (b 2) (m + m - (b 0 + b 1 + b 2)) m (by abel)
  simp only [toLevel_sub, toLevel_add, hb, ← h, Fin.sum_univ_four, add_sub_cancel_left] at this
  convert this using 2 <;> funext j <;> fin_cases j <;> rfl

variable {Ω : Matrix (Fin g) (Fin g) ℂ}

def thetaTerm (n : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (m : Fin g → ℤ) : ℂ :=
  letI k : Fin g → ℂ := fun i => m i
  Complex.exp (Real.pi * Complex.I * (k ⬝ᵥ Ω *ᵥ k / n + 2 * (k ⬝ᵥ z)))

theorem thetaSeries_eq_tsum (z : Fin g → ℂ) (a : Level g n) :
    thetaSeries n Ω z a = ∑' m, if toLevel n m = a then thetaTerm n Ω z m else 0 := rfl

theorem Series.norm_thetaTerm (z : Fin g → ℂ) (m : Fin g → ℤ) : letI x : Fin g → ℝ := Int.cast ∘ m
    ‖thetaTerm n Ω z m‖ =
      Real.exp (-(Real.pi * (x ⬝ᵥ Ω.map Complex.im *ᵥ x / n + 2 * x ⬝ᵥ (Complex.im ∘ z)))) := by
  simp [thetaTerm, Complex.norm_exp, dotProduct, mulVec]

theorem Series.exists_summable_mul_exp (hn : n ≠ 0) (hΩ : IsPeriodMatrix Ω) (z : Fin g → ℂ) :
    ∃ c > 0, Summable fun m => ‖thetaTerm n Ω z m‖ * Real.exp (c * (Int.cast ∘ m) ⬝ᵥ (Int.cast ∘ m)) := by
  obtain ⟨c, hc, H⟩ := (Forms.Siegel.Theta.isPositive_of_posDef hΩ.2).eventually_le
  obtain ⟨d, hd, H⟩ : ∃ d > 0, ∀ x, 3 * d * x ⬝ᵥ x ≤ x ⬝ᵥ Ω.map Complex.im *ᵥ x / n :=
    ⟨c / n / 3, by positivity, fun x => by grw [← H.self_of_nhds x]; exact le_of_eq (by ring)⟩
  simp only [Series.norm_thetaTerm]
  obtain ⟨y, hy⟩ : ∃ y, Complex.im ∘ z = d • y := ⟨_, (smul_inv_smul₀ hd.ne' _).symm⟩
  refine ⟨Real.pi * d, by positivity, ((Forms.Siegel.Theta.summable_exp_neg_dotProduct (c := Real.pi * d)
    (by positivity)).mul_left (Real.exp (Real.pi * d * y ⬝ᵥ y))).of_nonneg_of_le (fun _ => by positivity)
    fun m => ?_⟩
  generalize (Int.cast ∘ m : Fin g → ℝ) = x
  have := dotProduct_star_self_nonneg (x + y)
  simp only [star_trivial, add_dotProduct, dotProduct_add, dotProduct_comm y x] at this
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, hy, dotProduct_smul, smul_eq_mul]
  linear_combination Real.pi * H x + Real.pi * d * this

theorem summable_thetaTerm (hn : n ≠ 0) (hΩ : IsPeriodMatrix Ω) (z : Fin g → ℂ) : Summable (thetaTerm n Ω z) :=
  let ⟨_, hc, H⟩ := Series.exists_summable_mul_exp hn hΩ z
  H.of_norm_bounded fun _ => le_mul_of_one_le_right (norm_nonneg _)
    (Real.one_le_exp (mul_nonneg hc.le (dotProduct_star_self_nonneg _)))

theorem hasSum_thetaSeries (hn : n ≠ 0) (hΩ : IsPeriodMatrix Ω) (z : Fin g → ℂ) (a : Level g n) :
    HasSum (fun m => if toLevel n m = a then thetaTerm n Ω z m else 0) (thetaSeries n Ω z a) := by
  rw [thetaSeries_eq_tsum]
  exact ((summable_thetaTerm hn hΩ z).norm.of_norm_bounded fun m => by split_ifs <;> simp).hasSum

theorem Series.hasSum_add_nsmul (hn : n ≠ 0) (hΩ : IsPeriodMatrix Ω) (z : Fin g → ℂ) (a : Fin g → ℤ) :
    HasSum (fun m => thetaTerm n Ω z (a + n • m)) (thetaSeries n Ω z (toLevel n a)) := by
  have hi : Function.Injective fun m : Fin g → ℤ => a + n • m :=
    (add_right_injective a).comp (nsmul_right_injective hn)
  refine ((hi.hasSum_iff fun m hm => ?_).2 (hasSum_thetaSeries hn hΩ z (toLevel n a))).congr_fun fun m => ?_
  · exact ite_eq_right fun h => hm ((toLevel_eq_iff.1 h).imp fun _ => Eq.symm)
  · exact (ite_eq_left (toLevel_eq_iff.2 ⟨m, rfl⟩)).symm

theorem thetaSeries_neg (z : Fin g → ℂ) (a : Level g n) : thetaSeries n Ω z (-a) = thetaSeries n Ω (-z) a := by
  rw [thetaSeries, ← (Equiv.neg _).tsum_eq]
  simp [thetaSeries, toLevel_neg, dotProduct, mulVec]

theorem analyticAt_thetaSeries {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω : E → Matrix (Fin g) (Fin g) ℂ} {z : E → Fin g → ℂ} {x : E} (hn : n ≠ 0) (h : IsPeriodMatrix (Ω x))
    (hΩ : ∀ i j, AnalyticAt ℂ (Ω · i j) x) (hz : AnalyticAt ℂ z x) (a : Level g n) :
    AnalyticAt ℂ (fun x => thetaSeries n (Ω x) (z x) a) x := by
  let w (m : Fin g → ℤ) : Fin g × Fin g ⊕ Fin g → ℤ := Sum.elim (fun q => m q.1 * m q.2) m
  let L (m) : (Fin g × Fin g ⊕ Fin g → ℂ) →L[ℂ] ℂ := ∑ q, (w m q : ℂ) • .proj q
  let F (x : E) : Fin g × Fin g ⊕ Fin g → ℂ :=
    Sum.elim (fun q => Real.pi * Complex.I / n * Ω x q.1 q.2) fun i => 2 * Real.pi * Complex.I * z x i
  have hF : AnalyticAt ℂ F x := .pi (f := fun q x => F x q) fun
    | .inl q => analyticAt_const.fun_mul (hΩ q.1 q.2)
    | .inr i => analyticAt_const.fun_mul (analyticAt_pi_iff.1 hz i)
  have hT (x m) : thetaTerm n (Ω x) (z x) m = Complex.exp (L m (F x)) := by
    simp only [thetaTerm, L, _root_.sum_apply]
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, dotProduct, mulVec, Finset.mul_sum,
      Finset.sum_div, mul_add]
    refine congrArg _ (congrArg₂ _ (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
      (Finset.sum_congr rfl fun i _ => ?_)) <;> simp [w, F] <;> ring
  have hw (m q) : |w m q| ≤ m ⬝ᵥ m := by
    have H (i) : |m i| ^ 2 ≤ m ⬝ᵥ m := by
      simpa [sq] using! Finset.single_le_sum (fun i _ => mul_self_nonneg (m i)) (Finset.mem_univ i)
    obtain ⟨i, j⟩ | i := q
    · exact (abs_mul (m i) (m j)).trans_le (by nlinarith [H i, H j, sq_nonneg (|m i| - |m j|)])
    · exact (Int.le_self_sq _).trans (H i)
  have hL (m) : ‖L m‖ ≤ (g * g + g) * (Int.cast ∘ m) ⬝ᵥ (Int.cast ∘ m) := by
    refine (norm_sum_le_of_le (n := fun _ => (m ⬝ᵥ m : ℤ)) _ fun q _ => ?_).trans_eq (by simp [dotProduct])
    grw [norm_smul, ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
      simpa using norm_le_pi_norm x q, mul_one, Complex.norm_intCast]
    exact_mod_cast hw m q
  obtain ⟨c, hc, H⟩ := Series.exists_summable_mul_exp hn h (z x)
  obtain ⟨r, hr, hrc⟩ := exists_pos_mul_lt hc (g * g + g)
  have := Forms.Siegel.Theta.analyticAt_tsum_exp (L := L)
    (a := fun m => if toLevel n m = a then thetaTerm n (Ω x) (z x) m else 0) hr
    (H.of_nonneg_of_le (fun _ => by positivity) fun m => by
      have : (0 : ℝ) ≤ (Int.cast ∘ m) ⬝ᵥ (Int.cast ∘ m) := dotProduct_star_self_nonneg _
      gcongr ?_ * Real.exp ?_
      · split_ifs <;> simp
      · grw [hL, mul_right_comm, hrc])
  refine (this.comp_of_eq (hF.fun_sub analyticAt_const) (sub_self _)).congr (.of_forall fun y => ?_)
  simp [thetaSeries_eq_tsum, hT, ← Complex.exp_add]

theorem Series.thetaTerm_mul (z w : Fin g → ℂ) (a b : Fin g → ℤ) :
    thetaTerm n Ω (z + w) a * thetaTerm n Ω (z - w) b =
      thetaTerm (2 * n) Ω z (a + b) * thetaTerm (2 * n) Ω w (a - b) := by
  have h : (fun i => ((a + b) i : ℂ)) = (fun i => (a i : ℂ)) + fun i => (b i : ℂ) := by ext; simp
  have h' : (fun i => ((a - b) i : ℂ)) = (fun i => (a i : ℂ)) - fun i => (b i : ℂ) := by ext; simp
  simp only [thetaTerm, ← Complex.exp_add]
  rw [h, h']
  simp only [mulVec_add, mulVec_sub, dotProduct_add, add_dotProduct, dotProduct_sub, sub_dotProduct]
  exact congrArg _ (by push_cast; ring)

theorem multiplicationFormula : MultiplicationFormula := by
  intro g n Ω hn hΩ z w a b
  have mul {f f' : (Fin g → ℤ) → ℂ} {s s'} (h : HasSum f s) (h' : HasSum f' s') :
      HasSum (fun x : _ × _ => f x.1 * f' x.2) (s * s') :=
    h.mul h' (summable_mul_of_summable_norm h.summable.norm h'.summable.norm)
  choose l hl using toLevel_surjective (g := g) 2
  have he : Function.Bijective fun x : _ × _ × _ => (l x.1 + x.2.1 + x.2.2, x.2.1 - x.2.2) := by
    refine ⟨fun ⟨η, p, q⟩ ⟨η', p', q'⟩ h => ?_, fun ⟨x, y⟩ => ?_⟩
    · obtain ⟨h, h'⟩ := Prod.ext_iff.1 h
      dsimp at h h'
      obtain rfl : η = η' := by
        rw [← hl η, ← hl η']
        exact toLevel_eq_iff.2 ⟨p' - p, by linear_combination (norm := module) h + h'⟩
      obtain rfl : p = p' := nsmul_right_injective two_ne_zero (by linear_combination (norm := module) h + h')
      rw [sub_right_inj.1 h']
    · obtain ⟨p, hp⟩ := toLevel_eq_iff.1 (hl (toLevel 2 (x + y))).symm
      exact ⟨(toLevel 2 (x + y), p, p - y), Prod.ext (by dsimp; linear_combination (norm := module) -hp) (by simp)⟩
  refine (((Equiv.ofBijective _ he).hasSum_iff.2 (mul (Series.hasSum_add_nsmul hn hΩ (z + w) a)
    (Series.hasSum_add_nsmul hn hΩ (z - w) b))).prod_fiberwise fun η => ?_).unique (hasSum_fintype _)
  rw [show shift (2 * n) n η = toLevel _ (n • l η) by rw [← shift_toLevel rfl, hl], ← toLevel_add, ← toLevel_add]
  refine (mul (Series.hasSum_add_nsmul (by omega) hΩ z _) (Series.hasSum_add_nsmul (by omega) hΩ w _)).congr_fun
    fun x => (Series.thetaTerm_mul _ _ _ _).trans ?_
  simp only [Equiv.ofBijective_apply]
  congr 2 <;> module

theorem riemannRelation : RiemannRelation := by
  intro g Ω hΩ z s hs
  have H (x y : Fin g → ℂ) := Series.apply_add_shift (k := 8)
    (T := fun a b => thetaSeries 16 Ω x a * thetaSeries 16 Ω y b) rfl fun a b =>
      Eq.trans (by congr 2 <;> module)
        (multiplicationFormula g 16 Ω (by simp) hΩ ((2⁻¹ : ℂ) • (x + y)) ((2⁻¹ : ℂ) • (x - y)) a b)
  refine Series.isHadamardPair_iff.2 fun a b c d m hm => ?_
  rw [Fin.sum_univ_four] at hs
  simp only [riemannSum, Fin.prod_univ_four, cons_val]
  conv_lhs => enter [2, η]; rw [mul_assoc, H, H]
  conv_rhs => enter [2, η]; rw [show ∀ a b c d : ℂ, a * b * c * d = b * a * (d * c) by intros; ring, H, H]
  rw [show s - z 1 + (s - z 0) = z 2 + z 3 by linear_combination -hs,
    show s - z 3 + (s - z 2) = z 0 + z 1 by linear_combination -hs,
    show m - b + (m - a) = c + d by linear_combination -hm, show m - d + (m - c) = a + b by linear_combination -hm]
  simp only [sub_sub_sub_cancel_left, Finset.sum_mul_sum]
  refine Finset.sum_comm_cycle.symm.trans (.trans ?_ Finset.sum_comm_cycle)
  refine Finset.sum_congr rfl fun ε _ => Finset.sum_congr rfl fun δ _ =>
    Fintype.sum_equiv (Equiv.addRight (ε + δ)) _ _ fun η => ?_
  rw [Equiv.coe_addRight, show η + (ε + δ) + ε = η + δ by linear_combination ZModModule.add_self ε,
    show η + (ε + δ) + δ = η + ε by linear_combination ZModModule.add_self δ]
  ring

variable (g n) in
def nullIdeal : Ideal (MvPolynomial (Level g n) ℤ) :=
  ⨅ (Ω) (c : ℂ) (_ : IsPeriodMatrix Ω), RingHom.ker (aeval (c • thetaSeries n Ω 0))

theorem mem_nullIdeal {P : MvPolynomial (Level g n) ℤ} :
    P ∈ nullIdeal g n ↔ ∀ Ω (c : ℂ), IsPeriodMatrix Ω → aeval (c • thetaSeries n Ω 0) P = 0 := by
  simp only [nullIdeal, Submodule.mem_iInf, RingHom.mem_ker]

theorem Series.aeval_smul_eq_sum {σ : Type} (c : R) (x : σ → R) (P : MvPolynomial σ ℤ) :
    aeval (c • x) P = ∑ d ∈ .range (P.totalDegree + 1), aeval x (homogeneousComponent d P) * c ^ d := by
  conv_lhs => rw [← sum_homogeneousComponent P, map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [homogeneousComponent_apply, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [← (Finset.mem_filter.1 hm).2, aeval_monomial, Finsupp.prod, Pi.smul_apply, smul_eq_mul, mul_pow,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply]
  ring

theorem homogeneousComponent_mem_nullIdeal {P : MvPolynomial (Level g n) ℤ} (h : P ∈ nullIdeal g n) (d : ℕ) :
    homogeneousComponent d P ∈ nullIdeal g n := by
  obtain hd | hd := lt_or_ge P.totalDegree d
  · simp [homogeneousComponent_eq_zero _ _ hd]
  refine mem_nullIdeal.2 fun Ω c hΩ => ?_
  have : ∑ d ∈ .range (P.totalDegree + 1),
      Polynomial.monomial d (aeval (c • thetaSeries n Ω 0) (homogeneousComponent d P)) = 0 :=
    Polynomial.funext fun t => by
      simp only [Polynomial.eval_finsetSum, Polynomial.eval_monomial, ← Series.aeval_smul_eq_sum, smul_smul,
        mem_nullIdeal.1 h _ _ hΩ, Polynomial.eval_zero]
  simpa [Polynomial.coeff_monomial, hd] using congrArg (Polynomial.coeff · d) this

variable {θ : Level g n → R}

theorem isNull_iff : IsNull θ ↔ ∀ P ∈ nullIdeal g n, aeval θ P = 0 := by simp only [IsNull, mem_nullIdeal]

theorem isNull_thetaSeries (hΩ : IsPeriodMatrix Ω) : IsNull (thetaSeries n Ω 0) :=
  fun _ h => by simpa using h Ω 1 hΩ

theorem Series.aeval_comp {σ : Type} (f : R →+* S) (x : σ → R) (P : MvPolynomial σ ℤ) :
    aeval (f ∘ x) P = f (aeval x P) := (comp_aeval_apply x f.toIntAlgHom P).symm

theorem IsNull.map (h : IsNull θ) (f : R →+* S) : IsNull (f ∘ θ) :=
  fun P hP => by rw [Series.aeval_comp, h P hP, map_zero]

theorem IsNull.of_map {f : R →+* S} (h : IsNull (f ∘ θ)) (hf : Function.Injective f) : IsNull θ :=
  fun P hP => hf (by rw [← Series.aeval_comp, h P hP, map_zero])

theorem IsNull.smul (h : IsNull θ) (c : R) : IsNull (c • θ) := isNull_iff.2 fun P hP => by
  simp [Series.aeval_smul_eq_sum, isNull_iff.1 h _ (homogeneousComponent_mem_nullIdeal hP _)]

theorem IsNull.even (h : IsNull θ) (a : Level g n) : θ (-a) = θ a := by
  have := h (X (-a) - X a) fun _ _ _ => by simp [thetaSeries_neg]
  rwa [map_sub, aeval_X, aeval_X, sub_eq_zero] at this

theorem IsNull.riemann {θ : Level g 16 → R} (h : IsNull θ) :
    IsHadamardPair (riemannSum ![θ, θ, θ, θ]) (riemannSum ![θ, θ, θ, θ]) := by
  intro a m hm
  have := h (riemannSum (fun _ => X) a - riemannSum (fun _ => X) fun j => m - a j) fun Ω c hΩ => by
    have := riemannRelation g Ω hΩ (fun _ => 0) 0 (by simp) a m hm
    simp only [riemannSum, sub_zero] at this
    simp [riemannSum, Finset.prod_mul_distrib, ← Finset.mul_sum, this]
  simpa [riemannSum, Fin.prod_univ_four, sub_eq_zero] using this

end MainClauses.AnabelianReciprocity.ProP.Family
