import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.WeilPairing.Periods
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.IntegralModel

noncomputable section
open Matrix NumberField Filter Topology Set
open scoped Real ComplexOrder
namespace ArtinSoluble.Z.K.WeilPairingLegendre
variable {k k' : Type} [Field k] [NumberField k] [Field k'] [NumberField k'] {p : ℕ} [Fact p.Prime] (X : CMTypeData k p)

theorem iterated_pow_ne {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (f0 : f 0 = 0) (f1 : deriv f 0 ≠ 0) (m : ℕ) {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0)
    (g0 : g 0 ≠ 0) : iteratedDeriv m (f ^ m * g) 0 ≠ 0 := by
  induction m generalizing g with
  | zero => simpa
  | succ m ih =>
    rw [iteratedDeriv_succ']
    refine ne_of_eq_of_ne (EventuallyEq.iteratedDeriv_eq m ?_)
      (ih ((((analyticAt_const (v := (m + 1 : ℂ))).mul hf.deriv).mul hg).add (hf.mul hg.deriv)) (by simp [f0, f1, g0, Nat.cast_add_one_ne_zero]))
    filter_upwards [hf.eventually_analyticAt, hg.eventually_analyticAt] with z a b
    rw [((a.differentiableAt.hasDerivAt.pow _).mul b.differentiableAt.hasDerivAt).deriv]
    simp; ring

include X in
theorem exists_fourier : ∃ h : ℕ, ∀ r : ℕ, ∃ (A : Type) (_ : Fintype A) (a : A → 𝓞 k), Fintype.card A = (p ^ r) ^ h ∧
    ∀ y, IsIntegral ℤ ((p : k) ^ r * y) → ¬ IsIntegral ℤ y → ∑ i, etr (-(a i * y)) = 0 := by
  classical
  let b := RingOfIntegers.basis k
  refine ⟨Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 k)), fun r => ⟨Module.Free.ChooseBasisIndex ℤ (𝓞 k) → Fin (p ^ r), inferInstance,
    fun c => -∑ i, (c i).1 • b i, by simp, fun y hy ny => ?_⟩⟩
  obtain ⟨i, hi⟩ : ∃ i, etr (b i * y) ≠ 1 := by
    by_contra! h
    choose m hm using fun i => ex_eq_one.1 (h i)
    obtain ⟨z, hz⟩ : ∃ z : 𝓞 k, (z : k) = (p : ℤ) ^ r • y := ⟨⟨_, hy⟩, by simp; rfl⟩
    have e : Algebra.traceMatrix ℤ b *ᵥ b.equivFun z = (p : ℤ) ^ r • m := (Algebra.traceMatrix_of_basis_mulVec b z).trans (funext fun i => by
      refine Int.cast_injective (α := ℚ) ((Algebra.coe_trace_int _).trans ?_)
      rw [show ((z * b i : 𝓞 k) : k) = z * b i from rfl, hz, smul_mul_assoc, map_zsmul, mul_comm,
        show Algebra.trace ℚ k (b i * y) = m i by exact_mod_cast hm i]; simp)
    replace e := congrArg (fun v => (b.equivFun.symm ((Algebra.traceMatrix ℤ b).adjugate *ᵥ v) : k)) e
    simp only [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, mulVec_smul, map_zsmul, LinearEquiv.symm_apply_apply, hz] at e
    rw [smul_comm, ← Algebra.discr_def, discr_eq_discr] at e
    obtain ⟨u, v, uv⟩ := ((Nat.prime_iff_prime_int.1 Fact.out).coprime_iff_not_dvd.2 X.unr).pow_left (m := r)
    rw [← one_smul ℤ y, ← uv, add_smul, mul_smul, mul_smul, ← hz, smul_right_injective k (NeZero.ne ((p : ℤ) ^ r)) e] at ny
    exact ny ((z.isIntegral_coe.zsmul u).add ((RingOfIntegers.isIntegral_coe _).zsmul v))
  refine Eq.trans ?_ (Finset.prod_eq_zero (f := fun i => ∑ j : Fin (p ^ r), etr (b i * y) ^ j.1) (Finset.mem_univ i) ?_)
  · rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [map_neg, neg_mul, neg_neg, map_sum, map_nsmul, Finset.sum_mul, smul_mul_assoc, ← AddChar.map_nsmul_eq_pow]
    simp only [etr, AddChar.coe_mk, ex, map_sum, Rat.cast_sum, Finset.mul_sum, Complex.exp_sum]
  · rw [← Finset.sum_range (etr (b i * y) ^ ·), geom_sum_eq hi, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, Nat.cast_pow, mul_left_comm,
      etr_eq_one_of_isIntegral ((b i).isIntegral_coe.mul hy), sub_self, zero_div]

structure Eig (r : ℕ) (a : 𝓞 k) (G : (Unit × X.Φ → ℂ) → ℂ) : Prop where
  fn : Fn X.ι (stdLat X.Φ Unit) {0} G
  eig : ∀ y ∈ tor X r, (fun z => G (z + pt X y)) = etr (a * y) • G

variable {G : (Unit × X.Φ → ℂ) → ℂ}

theorem loc_translate (h : Fn X.ι (stdLat X.Φ Unit) {0} G) {y} (hy : y ∈ disc X) : Fn X.ι (stdLat X.Φ Unit) {0} fun z => G (z + pt X y) :=
  let ⟨_, s, h⟩ := h.isFn
  (Fn.of_isFn h subset_rfl).translate (pt_tors X y) (by simpa using And.intro (disc_tube (s rfl) hy) (disc_tube (s rfl) (neg_mem hy)))

theorem exists_eig : ∃ h : ℕ, ∀ r, ∀ G ∈ loc X, ∃ (A : Type) (_ : Fintype A) (a : A → 𝓞 k) (F : A → _), (∀ i, Eig X r (a i) (F i)) ∧
    ∀ᶠ z in 𝓝 0, ((p : ℂ) ^ r) ^ h * G z = ∑ i, F i z := (exists_fourier X).imp fun h H r G ⟨c, θ, s, int, e⟩ => by
  obtain ⟨A, _, a, card, orth⟩ := H r
  have fn : Fn X.ι _ {0} (θ / c.θ) := ⟨c, θ, s, int, fun _ _ => rfl⟩
  let f i (y : k) := etr (-(a i * y)) • fun z => (θ / c.θ) (z + pt X y)
  have per : ∀ i (x : tor X r) (t : Tor X r), Submodule.Quotient.mk x = t → f i t.out.1 = f i x := fun i x t e => by
    obtain ⟨d, hd, e⟩ : ∃ d, IsIntegral ℤ d ∧ x.1 = t.out.1 + d := ⟨_, (mk_eq_iff x t).1 e, by simp⟩
    simp only [f, e, mul_add, neg_add, AddChar.map_add_eq_mul, etr_eq_one_of_isIntegral ((a i).isIntegral_coe.mul hd).neg, mul_one, map_add, ← add_assoc, Pi.div_apply,
      theta_add_period int.mem ((pt_mem X).2 hd), theta_add_period c.int.mem ((pt_mem X).2 hd), mul_div_mul_left _ _ (Complex.exp_ne_zero _)]
  have nm : ∀ y : k, ‖X.ι (etr y)‖ = 1 := fun y => (X.ι.toMonoidHom.isOfFinOrder (isOfFinOrder_iff_pow_eq_one.2
    ((exists_den X y).imp fun N h => ⟨Nat.pos_of_ne_zero h.1, by rw [← AddChar.map_nsmul_eq_pow, etr_eq_one_of_isIntegral h.2]⟩))).norm_eq_one
  refine ⟨A, ‹_›, a, fun i => ∑ t : Tor X r, f i t.out.1,
    fun i => ⟨(loc X).sum_mem fun t _ => (loc_translate X fn t.out.2.1).smul (nm _).le, fun y hy => funext fun z => ?_⟩, ?_⟩
  · simp only [Finset.smul_sum, Finset.sum_apply]
    refine Fintype.sum_equiv (.addLeft (Submodule.Quotient.mk ⟨y, hy⟩)) _ _ fun t => ?_
    rw [per i (⟨y, hy⟩ + t.out) (Equiv.addLeft _ t) (congrArg (fun t : Tor X r => Submodule.Quotient.mk ⟨y, hy⟩ + t) t.out_eq)]
    simp [f, add_assoc, ← mul_assoc, ← AddChar.map_add_eq_mul, mul_add]
  · filter_upwards [c.isAff.isOpen.mem_nhds (c.tube_subset_gen (s rfl))] with z hz
    simp only [Finset.sum_apply]
    rw [Finset.sum_comm, Fintype.sum_eq_single 0 fun t ht => ?_]
    · simp only [per _ 0 0 rfl]; simp [f, card, e z hz]
    · simp [f, ← Finset.sum_mul, orth _ t.out.2.2 fun h => ht ((mk_eq_iff 0 t).2 (by simpa using h)).symm]

theorem Ω_ne_zero (σ : X.Φ) : X.Ω σ ≠ 0 := fun h0 => by
  have p0 := NeZero.pos p
  obtain ⟨C, hC⟩ := der_near X σ
  obtain ⟨e, he⟩ := ((geom p C).eventually_le_const one_pos).exists
  have step : ∀ {s a G}, Eig X (e + s) a G → Eig X (e + s) a (((p : ℂ) ^ s)⁻¹ • der (dir X σ) G) := fun {s a G} h => by
    obtain ⟨c, z, f⟩ := h.fn.isFn
    have reg := (reg_der f.isReg c.isAff.isOpen (dir X σ)).smul ((p : ℂ) ^ s)⁻¹
    refine ⟨.of_isFn ((X.isFn_iff X.isLevel_std.tors c).2 ⟨reg, X.norm_le_of_disc X.isLevel_std c reg (x := 0) (z (map_zero _)) fun x hx => ?_⟩) z,
      fun y hy => funext fun z => ?_⟩
    · have := hC (e + s) _ a (loc_translate X h.fn (y := x ()) hx) a.2 fun y hy => by
        rw [zero_add, add_comm, mul_comm]; exact congrFun (h.eig y hy) _
      rw [h0, mul_zero, sub_zero, der, fderiv_comp_add_right, zero_add, pow_add, ← mul_assoc] at this
      rw [zero_add, Pi.smul_apply, smul_eq_mul, map_mul, norm_mul, map_inv₀, norm_inv, map_pow, map_natCast, norm_pow, norm_p, inv_mul_le_one₀ (by positivity)]
      exact this.trans (mul_le_of_le_one_left (by positivity) he)
    · simp [der, ← fderiv_comp_add_right, h.eig y hy, fderiv_const_smul_field, mul_left_comm]
  have to0 : Tendsto (fun t : ℂ => t • dir X σ) (𝓝 0) (𝓝 0) := (continuous_id.smul continuous_const).tendsto' _ _ (zero_smul ℂ (dir X σ))
  have an : ∀ {G}, Fn X.ι (stdLat X.Φ Unit) {0} G → AnalyticAt ℂ (fun t : ℂ => G (t • dir X σ)) 0 := fun h =>
    (h.an (zero_smul ℂ (dir X σ))).comp (f := (· • dir X σ)) (analyticAt_id.smul analyticAt_const)
  have bound : ∀ (m) {s a G}, Eig X (e + s) a G → ‖X.ι (iteratedDeriv m (fun t : ℂ => G (t • dir X σ)) 0)‖ ≤ ((p : ℝ)⁻¹ ^ s) ^ m := fun m s a G h => by
    induction m generalizing G with
    | zero => simpa using h.fn.norm_le rfl
    | succ m ih =>
      rw [iteratedDeriv_succ', EventuallyEq.iteratedDeriv_eq (g := fun t : ℂ => (p : ℂ) ^ s * (((p : ℂ) ^ s)⁻¹ • der (dir X σ) G) (t • dir X σ)),
        iteratedDeriv_const_mul_field, map_mul, norm_mul, map_pow, map_natCast, norm_pow, norm_p, pow_succ']
      · exact mul_le_mul_of_nonneg_left (ih _ (step h)) (by positivity)
      filter_upwards [to0.eventually (h.fn.an rfl).eventually_analyticAt] with t ht
      exact (ht.differentiableAt.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id' t).smul_const (dir X σ))).deriv.trans (by simp [p0.ne'])
  obtain ⟨h, H⟩ := exists_eig X
  obtain ⟨P⟩ := X.nonempty_params
  have ht : Fn X.ι _ {0} (P.t σ) := .of_isFn (P.isFn σ) (singleton_subset_iff.2 P.zero_mem)
  refine iterated_pow_ne (an ht) (by simpa using (P.zeros 0 (P.c.tube_subset_gen P.zero_mem)).2 (zero_mem _) σ)
    (ne_of_eq_of_ne (by simpa [P.deriv] using (line (ht.an rfl) (dir X σ)).deriv) (P.ω_ne σ)) (h + 1) (g := 1) analyticAt_const one_ne_zero ?_
  rw [mul_one, ← map_eq_zero X.ι, ← norm_le_zero_iff]
  refine ge_of_tendsto' (geom p (((p : ℝ) ^ e) ^ h)) fun s => ?_
  obtain ⟨A, _, a, F, hF, eq⟩ := H (e + s) _ ((loc X).pow_mem ht (h + 1))
  have := IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (s := .univ) (by positivity) fun i _ => bound (h + 1) (hF i)
  rw [← map_sum, ← iteratedDeriv_fun_sum fun i _ => (an (hF i).fn).contDiffAt, ← EventuallyEq.iteratedDeriv_eq _ (to0.eventually eq :),
    iteratedDeriv_const_mul_field] at this
  simp only [map_mul, map_pow, map_natCast, norm_mul, norm_pow, norm_p] at this
  refine ((le_div_iff₀' (by positivity)).2 this).trans_eq ?_
  simp only [inv_pow]; field_simp; ring

end ArtinSoluble.Z.K.WeilPairingLegendre
