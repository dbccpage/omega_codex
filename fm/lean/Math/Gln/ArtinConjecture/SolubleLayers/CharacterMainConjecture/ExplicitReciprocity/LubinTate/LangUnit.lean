import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.LubinTate.LangWitt
open PadicHodge Filter Topology
open scoped TensorProduct
namespace ArtinSoluble.C.Rec.Leg
set_option linter.unusedSectionVars false
variable {p : ℕ} [hp : Fact p.Prime] {K E : PadicCoeffField p} [FiniteDimensional ℚ_[p] K] [FiniteDimensional ℚ_[p] E]
  {𝒢 X : Type} [CommGroup 𝒢] [TopologicalSpace 𝒢] [IsFiniteZpModule p 𝒢] {U : Unif p K} {L : Cover p K (Fin 1)} {D : Disc p (Fin 1) X} {g s : Γ p}

theorem Lang.pow_root {Q : ℕ} (h : 1 < Q) (x : rootsOfUnity (Q - 1) (Fl p)) : x.1.1 ^ Q = x.1.1 := by
  rw [← pow_sub_one_mul (by omega), (mem_rootsOfUnity' _ _).mp x.2, one_mul]

theorem Lang.exists_root {Q : ℕ} (h : 1 < Q) {y : Fl p} (e : y ^ Q = y) : y = 0 ∨ ∃ x : rootsOfUnity (Q - 1) (Fl p), x.1.1 = y :=
  have : NeZero (Q - 1) := ⟨by omega⟩
  or_iff_not_imp_left.mpr fun n => ⟨rootsOfUnity.mkOfPowEq y (mul_right_cancel₀ n (by rw [pow_sub_one_mul (by omega), e, one_mul])), rfl⟩

theorem exists_hasDeg {f : ℕ} (hf : 0 < f) (γ : 𝒢) {β : Fl p →+* Fl p} (h : ∀ y, y ^ p ^ f = y → β y = y) : ∃ a, HasDeg f γ β a := by
  have ex : ∀ n, 0 < n → ∃ m : ℕ, ∀ y, y ^ (p ^ f) ^ n = y → β y = y ^ (p ^ f) ^ m := fun n hn => by
    have lt := Nat.one_lt_pow hn.ne' (Nat.one_lt_pow hf.ne' hp.out.one_lt)
    have : NeZero ((p ^ f) ^ n - 1) := ⟨by omega⟩
    obtain ⟨x, hx⟩ := IsCyclic.exists_monoid_generator (α := rootsOfUnity ((p ^ f) ^ n - 1) (Fl p))
    let F : ℕ → Polynomial (Fl p) := fun i => .X - .C (x.1.1 ^ (p ^ f) ^ i)
    have fix : (∏ i ∈ .range n, F i).map (iterateFrobenius _ p f) = ∏ i ∈ .range n, F i := by
      have e := (Finset.prod_range_succ' F n).symm.trans (Finset.prod_range_succ F n)
      rw [show F n = F 0 by simp only [F, Lang.pow_root lt, pow_zero, pow_one]] at e
      refine .trans ?_ (mul_right_cancel₀ (Polynomial.X_sub_C_ne_zero _) e)
      simp only [Polynomial.map_prod, F, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, iterateFrobenius_def, pow_succ, pow_mul]
    have r : (∏ i ∈ .range n, F i).IsRoot x.1.1 := (Polynomial.isRoot_prod _ _ _).mpr ⟨0, by simpa, by simp [F]⟩
    replace r := r.map (f := β)
    rw [show (∏ i ∈ .range n, F i).map β = ∏ i ∈ .range n, F i from Polynomial.ext fun i => by
      rw [Polynomial.coeff_map]; exact h _ (by rw [← iterateFrobenius_def, ← Polynomial.coeff_map, fix])] at r
    obtain ⟨m, -, e⟩ := (Polynomial.isRoot_prod _ _ _).mp r
    refine ⟨m, fun y hy => ?_⟩
    obtain rfl | ⟨y, rfl⟩ := Lang.exists_root lt hy
    · simp [hp.out.ne_zero]
    obtain ⟨k, rfl⟩ := hx y
    simp only [Subgroup.coe_pow, Units.val_pow_eq_pow_val]
    rw [map_pow, ← Polynomial.root_X_sub_C.mp e, pow_right_comm]
  choose m hm using fun n : ℕ => ex _ n.factorial_pos
  have := IsFiniteZpModule.compactSpace (G := 𝒢)
  refine ⟨_, (Ultrafilter.of atTop).map m, inferInstance, (((Ultrafilter.of atTop).map m).map (γ ^ ·)).le_nhds_lim, fun y n hn hy => ?_⟩
  refine Ultrafilter.of_le atTop ((eventually_ge_atTop n).mono fun N l => hm N y ?_)
  obtain ⟨k, e⟩ := (Nat.dvd_factorial hn l).mul_left f
  rw [← pow_mul, e, pow_mul]
  exact (congrFun (pow_iterate _ k) y).symm.trans (Function.iterate_fixed hy k)

theorem Lang.exists_value {f : ℕ} (γ : 𝒢) (χ : Char p 𝒢) {c : ℕ → Ainf p} (c0 : c 0 = 1)
    (hc : ∀ n, WittVector.map (iterateFrobenius (Fl p) p f) (c (n + 1)) = c (n + 1) + c n) (fin : ∀ n i, ∃ m, 0 < m ∧ (c n).coeff i ^ p ^ m = (c n).coeff i) :
    ∃ s : TensorAinf p, (∀ (L : TensorAinf p →+ ℂ_[p]) (l : Ainf p → ℂ_[p]), (∀ (a : Qp p) b, L (a ⊗ₜ[ℤ_[p]] b) = a * l b) → (∀ b, ‖l b‖ ≤ 1) →
      HasSum (fun n => (χ.toC γ - 1) ^ n * l (c n)) (L s)) ∧ ∀ β a, HasDeg f γ β a → tiltEndomorphismMap β s = (χ a : Qp p) • s := by
  obtain ⟨E, _, mE⟩ : ∃ E : PadicCoeffField p, FiniteDimensional ℚ_[p] E ∧ (χ γ : Qp p) ∈ E :=
    ⟨_, IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _), IntermediateField.mem_adjoin_simple_self _ _⟩
  have zC : algebraMap (Qp p) ℂ_[p] (χ γ - 1) = χ.toC γ - 1 := by rw [map_sub, map_one]; rfl
  have lt : ‖(χ γ - 1 : Qp p)‖ < 1 := by rw [← PadicComplex.norm_extends]; exact (congrArg _ zC).trans_lt (χ.norm_sub_one γ)
  let z : OE E := ⟨χ γ - 1, E.sub_mem mE E.one_mem, lt.le⟩
  have dv : ∀ {n : ℕ} {x : OE E}, ‖x.1‖ < ‖(n : Qp p)‖ → ↑n ∣ x := fun {n x} h =>
    ⟨⟨x / n, E.div_mem x.2.1 (natCast_mem _ _), by rw [norm_div]; exact div_le_one_of_le₀ h.le (norm_nonneg _)⟩,
      Subtype.ext (mul_div_cancel₀ _ (norm_pos_iff.mp ((norm_nonneg _).trans_lt h))).symm⟩
  obtain ⟨d, hd⟩ := exists_pow_lt_of_lt_one (show 0 < ‖(p : Qp p)‖ by simp [hp.out.ne_zero]) lt
  let w : (Fl p →+* Fl p) → Ainf p →ₐ[ℤ_[p]] Ainf p := fun β => ⟨WittVector.map β, wittVector_map_padicInt _⟩
  obtain ⟨s, lim, act⟩ := exists_series (z := z) (d := d) (dv ((norm_pow _ d).trans_lt hd)) (w (iterateFrobenius _ p f)) c0 hc
  obtain ⟨j, hj⟩ : ∃ j : Ainf p ⊗[ℤ_[p]] OE E →+* TensorAinf p, ∀ a b, j (b ⊗ₜ[ℤ_[p]] a) = a.1 ⊗ₜ[ℤ_[p]] b :=
    ⟨((Algebra.TensorProduct.map (OE E).val (.id ℤ_[p] (Ainf p))).comp (Algebra.TensorProduct.comm _ _ _).toAlgHom).toRingHom, fun _ _ => rfl⟩
  refine ⟨j s, fun L l e le => ?_, fun β a ⟨l, _, t, hl⟩ => ?_⟩
  · have bd : ∀ x, L (j x) ∈ padicComplexIntegers₄ p := fun x => by
      induction x with
      | zero => simp
      | add x y a b => rw [j.map_add, L.map_add]; exact add_mem a b
      | tmul b a => rw [hj, e]; exact (padicComplexIntegers₄ p).mul_mem ((PadicComplex.norm_extends _ _).trans_le a.2.2) (le b)
    have nb : ∀ (x : ℂ_[p]) (n : ℕ) {y : ℂ_[p]}, ‖y‖ ≤ 1 → ‖x ^ n * y‖ ≤ ‖x‖ ^ n := fun x n y h => by
      rw [norm_mul, norm_pow]; exact mul_le_of_le_one_right (by positivity) h
    rw [((summable_geometric_of_lt_one (norm_nonneg _) (χ.norm_sub_one γ)).of_norm_bounded fun n => nb _ n (le (c n))).hasSum_iff_tendsto_nat,
      Metric.tendsto_nhds]
    intro ε h
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one h ((LF.norm_p p ℂ_[p]).trans_lt (inv_lt_one_of_one_lt₀ (mod_cast hp.out.one_lt)))
    filter_upwards [lim m] with N ⟨x, hx⟩
    replace hx := congrArg (fun x => L (j x)) (hx.trans (nsmul_eq_mul _ _).symm)
    simp only [map_sub, map_sum, map_nsmul, hj, e, show ∀ n : ℕ, ((z ^ n).1 : ℂ_[p]) = (χ.toC γ - 1) ^ n from fun n => by rw [← zC, ← map_pow]; rfl] at hx
    rw [dist_eq_norm', hx, nsmul_eq_mul, Nat.cast_pow]
    exact (nb _ _ (bd x)).trans_lt hm
  replace t : Tendsto (fun m : ℕ => (χ γ : Qp p) ^ m) l (𝓝 (χ a)) :=
    (((Units.continuous_val.comp (map_continuous χ)).tendsto a).comp t).congr (by simp)
  have := act (w β) ⟨χ a, E.toSubalgebra.toSubmodule.closed_of_finiteDimensional.mem_of_tendsto t (.of_forall fun m => (pow_mem mE m : _ ∈ E)),
    by rw [← PadicComplex.norm_extends]; exact (χ.norm_toC a).le⟩ fun m N => by
      refine Eventually.exists (f := l) (.and ?_ ((Finset.eventually_all _).mpr fun n _ => ?_))
      · exact (Metric.tendsto_nhds.mp t ‖((p ^ m : ℕ) : Qp p)‖ (norm_pos_iff.mpr (by simp [hp.out.ne_zero]))).mono fun k h => dv (by simpa [z, dist_eq_norm] using h)
      filter_upwards [(Finset.range m).eventually_all.mpr fun i _ => let ⟨k, a, b⟩ := fin n i; hl ((c n).coeff i) k a b] with k hk
      rw [Nat.cast_pow]
      refine dvd_of_coeff fun i hi => (hk i (by simpa)).trans ?_
      clear hk
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, pow_mul, ih, pow_succ']; rfl
  have nat : ∀ x, tiltEndomorphismMap β (j x) = j (Algebra.TensorProduct.map (w β) (.id ℤ_[p] _) x) := fun x => by
    induction x with
    | zero => simp
    | add x y a b => simp only [map_add, a, b]
    | tmul b a => rw [Algebra.TensorProduct.map_tmul, hj, hj]; rfl
  rw [nat, this, j.map_mul, hj, Algebra.smul_def]; rfl

variable (K) in
theorem exists_lang {f : ℕ} (hf : 0 < f) (γ : 𝒢) : ∃ u, IsLang K f γ u := by
  obtain ⟨c, c0, hc⟩ := Lang.exists_seq K hf
  choose s sum act using fun χ : Char p 𝒢 => Lang.exists_value γ χ c0 (hc · |>.1) (hc · |>.2.2)
  have lt := Nat.one_lt_pow hf.ne' hp.out.one_lt
  have : NeZero (p ^ f - 1) := ⟨by omega⟩
  let μ := rootsOfUnity (p ^ f - 1) (Fl p)
  have _ := Fintype.ofFinite μ
  have inj := (algebraMap (Qp p) ℂ_[p]).injective
  choose t ht using fun x : μ => minpoly.mem_range_of_degree_eq_one (Qp p) (x.1.1.untilt : ℂ_[p])
    (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible (.of_pow (NeZero.pos (p ^ f - 1)) (by
      rw [show (x.1.1.untilt : ℂ_[p]) ^ (p ^ f - 1) = (x.1.1 ^ (p ^ f - 1)).untilt by rw [map_pow]; rfl, (mem_rootsOfUnity' _ _).mp x.2, map_one]
      exact isIntegral_one))))
  have tmul : ∀ x y, t (x * y) = t x * t y := fun x y => inj (by simp only [map_mul, ht, Subgroup.coe_mul, Units.val_mul]; rfl)
  have mem : ∀ (L : TensorAinf p →+ ℂ_[p]) (l : Ainf p → ℂ_[p]), (∀ (a : Qp p) b, L (a ⊗ₜ[ℤ_[p]] b) = algebraMap _ _ a * l b) → (∀ b, ‖l b‖ ≤ 1) → (∀ n, l (c n) ∈ CompletedUnramifiedIntegers p K) →
      (fun χ => L (s χ)) ∈ iwasawaFunctionRing₂ 𝒢 (CompletedUnramifiedIntegers p K) := fun L l e le m =>
    IwasawaFamilies.hasSum_mem (fun n : ℕ => mul_mem (pow_mem (sub_mem (iwasawaFunctionRing₂.toC_mem_iwasawa γ) (one_mem _)) n) (iwasawaFunctionRing₂.const_mem (m n))) fun χ => sum χ L l e le
  have th_tmul : ∀ (a : Qp p) b, th (a ⊗ₜ[ℤ_[p]] b) = algebraMap _ _ a * (θ p b : ℂ_[p]) := fun a b => by
    rw [th, RingHom.comp_apply, cmp_tmul, map_mul, PadicHodge.G.thetaBdR_algClosureToBdRPlus, PadicHodge.G.thetaBdR_ainfToBdRPlus]; rfl
  obtain ⟨e, he⟩ : ∃ e : TensorAinf p, e = ∑ x : μ, t x⁻¹ ⊗ₜ[ℤ_[p]] tm x.1.1 := ⟨_, rfl⟩
  refine ⟨fun χ => e * s χ, fun Φ => ?_, ?_, fun χ a y hy ha => ?_, fun β a h χ => ?_⟩
  · have m : ∀ b, ∑ x : μ, algebraMap _ ℂ_[p] (t x⁻¹) * algebraMap ℤ_[p] _ (Φ (tm x.1.1 * b)) ∈ CompletedUnramifiedIntegers p K := fun b =>
      sum_mem fun x _ => mul_mem (by rw [ht]; exact Lang.untilt_mem K hf (Lang.pow_root lt _))
        (PadicInt.denseRange_natCast.induction_on (p := fun a => algebraMap ℤ_[p] ℂ_[p] a ∈ CompletedUnramifiedIntegers p K) _
          (IsRingOfIntegersOfClosed.closed.preimage ((continuous_algebraMap ℚ_[p] ℂ_[p]).comp continuous_subtype_val)) (by simp))
    refine mem ((algebraMap (Qp p) ℂ_[p]).toAddMonoidHom.comp ((form Φ).toAddMonoidHom.comp (.mulLeft e))) _ (fun a b => ?_) (fun b => (m b).2) fun _ => m _
    change algebraMap (Qp p) ℂ_[p] (form Φ (e * _)) = _
    simp only [he, Finset.sum_mul, Finset.mul_sum, map_sum, Algebra.TensorProduct.tmul_mul_tmul, form, LinearMap.liftBaseChange_tmul, smul_eq_mul, map_mul]
    exact Finset.sum_congr rfl fun x _ => by rw [mul_assoc, mul_left_comm]; rfl
  · have e1 : th e = Fintype.card μ := by
      rw [he, map_sum, ← nsmul_one]
      refine Finset.sum_eq_card_nsmul fun x _ => ?_
      rw [th_tmul, theta_teichmuller_eq_untilt₂, ← ht, ← map_mul, ← tmul, inv_mul_cancel, ht, Subgroup.coe_one, Units.val_one, map_one]; rfl
    have s1 : th (s 1) = 1 := ((sum 1 th.toAddMonoidHom _ th_tmul fun _ => nOC _).unique (hasSum_single 0 (by simp +contextual))).trans
      (by rw [pow_zero, one_mul, c0, map_one]; rfl)
    have n1 : ‖(Fintype.card μ : ℂ_[p])‖ = 1 := by
      rw [← map_natCast (algebraMap ℚ_[p] _), norm_algebraMap', Padic.norm_natCast_eq_one_iff, ← Nat.card_eq_fintype_card, ← IsCyclic.exponent_eq_card]
      exact .of_dvd (dvd_pow_self p hf.ne') (Monoid.exponent_dvd_of_forall_pow_eq_one (n := p ^ f - 1) fun x : μ => Subtype.ext x.2)
        ((Nat.coprime_self_sub_right lt.le).mpr (Nat.coprime_one_right _))
    obtain ⟨i, hi, h⟩ := iwasawaFunctionRing₂.exists_inv (χ := 1) (mul_mem (natCast_mem _ (Fintype.card μ)) (mem th.toAddMonoidHom _ th_tmul (fun _ => nOC _) (hc · |>.2.1)))
      (by simp [s1, n1])
    exact ⟨i, hi, fun χ => by rw [map_mul, e1]; exact congrFun h χ⟩
  · obtain rfl | ⟨y, rfl⟩ := Lang.exists_root lt hy
    · obtain rfl : a = 0 := inj (ha.trans (by rw [← theta_teichmuller_eq_untilt₂, tm, WittVector.teichmuller_zero, map_zero, map_zero]; rfl))
      simp
    obtain rfl := inj ((ht y).trans ha.symm)
    rw [← smul_mul_assoc, ← mul_assoc, he, Finset.smul_sum, Finset.mul_sum]
    refine congrArg (· * _) (Fintype.sum_equiv (.mulLeft y) _ _ fun x => ?_).symm
    simp [ofA, TensorProduct.smul_tmul', ← tmul]
  · rw [map_mul, act χ β a h, mul_smul_comm]
    congr 2
    rw [he, map_sum]
    refine Finset.sum_congr rfl fun x _ => congrArg (t x⁻¹ ⊗ₜ[ℤ_[p]] ·) ((WittVector.map_teichmuller p β _).trans (congrArg _ ?_))
    obtain ⟨l, _, -, h⟩ := h
    obtain ⟨m, e⟩ := (h _ f hf (Lang.pow_root lt x)).exists
    exact e.trans ((congrFun (pow_iterate _ m) _).symm.trans (Function.iterate_fixed (Lang.pow_root lt x) m))

end ArtinSoluble.C.Rec.Leg
