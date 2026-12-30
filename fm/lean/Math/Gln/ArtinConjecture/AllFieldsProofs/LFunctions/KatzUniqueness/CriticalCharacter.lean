import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzUniqueness.Statement
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzUniqueness.UnitWeights
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Adele
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open ArtinSoluble.Z.K (padicEmb Induces box)
open scoped Classical
namespace ArtinAllFieldsLemmas.KatzCriticalCharacter

variable {K : Type} [Field K] [NumberField K]
variable {p : ℕ} [Fact p.Prime]

theorem exists_box {s : Set (ArtinAllFieldsProofs.Z.FiniteAdeles₆ K)} (hs : s ∈ 𝓝 (1 : ArtinAllFieldsProofs.Z.FiniteAdeles₆ K)) : ∃ m : ℕ, m ≠ 0 ∧
    ∀ a : ArtinAllFieldsProofs.Z.FiniteAdeles₆ K, (∀ w : ArtinAllFieldsProofs.Z.FinitePlaceType K, Valued.v (a w - 1) ≤ w.valuation K (m : K)) → a ∈ s := by
  have hc : Continuous fun f : Unit → ArtinAllFieldsProofs.Z.FiniteAdeles₆ K => f () := continuous_apply ()
  obtain ⟨m, hm, sub⟩ := (ArtinSoluble.Z.K.Ad.hasBasis_box (k := K) (fun _ : Unit => (1 : ArtinAllFieldsProofs.Z.FiniteAdeles₆ K))).mem_iff.1
    ((hc.tendsto _) hs)
  exact ⟨m, hm, fun a ha => sub (fun _ w _ => ha w : (fun _ : Unit => a) ∈ _)⟩

theorem v_one_of_sub {w : ArtinAllFieldsProofs.Z.FinitePlaceType K} {z : w.adicCompletion K} (h : Valued.v (z - 1) < 1) : Valued.v z = 1 := by
  have := Valued.v.map_one_add_of_lt h
  rwa [add_sub_cancel] at this

theorem val_inv (y : (ArtinAllFieldsProofs.Z.FiniteAdeles₆ K)ˣ) (w : ArtinAllFieldsProofs.Z.FinitePlaceType K) : (↑y⁻¹ : ArtinAllFieldsProofs.Z.FiniteAdeles₆ K) w = (y.val w)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  have := congrArg (ArtinSoluble.Z.K.Ad.ev w) y.inv_mul
  rwa [map_mul, map_one] at this

theorem exists_near (n₀ : ℕ) {O : Set (ArtinAllFieldsProofs.Z.FiniteAdeles₆ K)ˣ} (hO : O ∈ 𝓝 (1 : (ArtinAllFieldsProofs.Z.FiniteAdeles₆ K)ˣ)) :
    ∃ n, n₀ ≤ n ∧ ∀ y, ArtinAllFieldsProofs.Z.Near (p := p) n y → y ∈ O := by
  rw [Units.isInducing_embedProduct.nhds_eq_comap, mem_comap] at hO
  obtain ⟨t, ht, htO⟩ := hO
  rw [map_one] at ht
  obtain ⟨s₁, hs₁, s₂, hs₂, hst⟩ := mem_nhds_prod_iff.1 ht
  obtain ⟨m₁, h₁, b₁⟩ := exists_box hs₁
  obtain ⟨m₂, h₂, b₂⟩ := exists_box ((MulOpposite.continuous_op.tendsto (1 : ArtinAllFieldsProofs.Z.FiniteAdeles₆ K)) hs₂)
  obtain ⟨a, m, hm, he⟩ := Nat.exists_eq_pow_mul_and_not_dvd (mul_ne_zero h₁ h₂) p (Fact.out : p.Prime).ne_one
  refine ⟨max n₀ (a + 1), le_max_left _ _, fun y hy => htO ?_⟩
  have key : ∀ w : ArtinAllFieldsProofs.Z.FinitePlaceType K, (Valued.v (y.val w - 1) ≤ w.valuation K ((m₁ * m₂ : ℕ) : K)) ∧
      Valued.v ((↑y⁻¹ : ArtinAllFieldsProofs.Z.FiniteAdeles₆ K) w - 1) ≤ w.valuation K ((m₁ * m₂ : ℕ) : K) := by
    intro w
    rw [val_inv]
    by_cases hw : (p : 𝓞 K) ∈ w.asIdeal
    · have hu : w.valuation K ((m : ℕ) : K) = 1 := by
        refine le_antisymm ?_ (not_lt.1 fun lt => ?_)
        · simpa using w.valuation_le_one (K := K) (m : 𝓞 K)
        · have hmw : (m : 𝓞 K) ∈ w.asIdeal := (w.valuation_lt_one_iff_mem (K := K) _).1 (by simpa using lt)
          obtain ⟨c, d, e⟩ := (((Fact.out : p.Prime).coprime_iff_not_dvd.2 hm).cast (R := 𝓞 K))
          exact w.isPrime.one_notMem (e ▸ add_mem (Ideal.mul_mem_left _ c hw) (Ideal.mul_mem_left _ d hmw))
      have hp : w.valuation K (p : K) < 1 := by
        simpa using (w.valuation_lt_one_iff_mem (K := K) (p : 𝓞 K)).2 hw
      have hpn : Valued.v ((p : w.adicCompletion K) ^ max n₀ (a + 1)) = w.valuation K (p : K) ^ max n₀ (a + 1) := by
        rw [map_pow, ← ArtinSoluble.Z.K.Ad.v_alg, map_natCast (algebraMap K (w.adicCompletion K))]
      have hb : Valued.v (y.val w - 1) ≤ w.valuation K ((m₁ * m₂ : ℕ) : K) := by
        refine ((hy w).1 hw).trans ?_
        rw [hpn, he, Nat.cast_mul, Nat.cast_pow, map_mul, hu, mul_one, map_pow]
        exact pow_le_pow_right_of_le_one' hp.le ((Nat.le_succ a).trans (le_max_right _ _))
      have h1 : Valued.v (y.val w) = 1 := by
        refine v_one_of_sub (((hy w).1 hw).trans_lt ?_)
        rw [hpn]; exact pow_lt_one₀ zero_le hp (by omega)
      have h0 : y.val w ≠ 0 := fun h => by simp [h] at h1
      have : (y.val w)⁻¹ - 1 = -((y.val w - 1) * (y.val w)⁻¹) := by field_simp; ring
      refine ⟨hb, ?_⟩
      rw [this, Valuation.map_neg, map_mul, map_inv₀, h1, inv_one, mul_one]
      exact hb
    · simp [(hy w).2 hw]
  refine hst ⟨b₁ _ fun w => (key w).1.trans ?_, b₂ _ fun w => (key w).2.trans ?_⟩ <;>
    rw [Nat.cast_mul, map_mul]
  · exact mul_le_of_le_one_right' (by simpa using w.valuation_le_one (K := K) (m₂ : 𝓞 K))
  · exact mul_le_of_le_one_left' (by simpa using w.valuation_le_one (K := K) (m₁ : 𝓞 K))

variable (K) in
def allUnits : Subgroup (ArtinAllFieldsProofs.Z.FiniteAdeles₆ K)ˣ where
  carrier := {y | ∀ w : ArtinAllFieldsProofs.Z.FinitePlaceType K, Valued.v (y.val w) = 1}
  one_mem' w := map_one _
  mul_mem' {a b} ha hb w := by
    show Valued.v ((ArtinSoluble.Z.K.Ad.ev w) (a.val * b.val)) = 1
    rw [map_mul, map_mul]
    exact (congrArg₂ (· * ·) (ha w) (hb w)).trans (one_mul 1)
  inv_mem' {a} ha w := by rw [val_inv, map_inv₀, ha w, inv_one]

theorem allUnits_open : IsOpen (allUnits K : Set (ArtinAllFieldsProofs.Z.FiniteAdeles₆ K)ˣ) := by
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
  have o : IsOpen (box (Set.univ : Set (ArtinAllFieldsProofs.Z.FinitePlaceType K)) (fun _ : Unit => (1 : ArtinAllFieldsProofs.Z.FiniteAdeles₆ K)) (1 : K)) :=
    (ArtinSoluble.Z.K.Ad.isClopen_box _ _ one_ne_zero).2
  have c₁ : Continuous fun y : (ArtinAllFieldsProofs.Z.FiniteAdeles₆ K)ˣ => fun _ : Unit => y.val := continuous_pi fun _ => Units.continuous_val
  have c₂ : Continuous fun y : (ArtinAllFieldsProofs.Z.FiniteAdeles₆ K)ˣ => fun _ : Unit => (↑y⁻¹ : ArtinAllFieldsProofs.Z.FiniteAdeles₆ K) :=
    continuous_pi fun _ => Units.continuous_coe_inv
  have le : ∀ {w : ArtinAllFieldsProofs.Z.FinitePlaceType K} {z : w.adicCompletion K}, Valued.v (z - 1) ≤ 1 → Valued.v z ≤ 1 := fun {w z} h => by
    have := Valued.v.map_add_le h (map_one Valued.v).le
    rwa [sub_add_cancel] at this
  have h1 : (fun _ : Unit => (1 : ArtinAllFieldsProofs.Z.FiniteAdeles₆ K)) ∈ box (Set.univ : Set (ArtinAllFieldsProofs.Z.FinitePlaceType K)) (fun _ : Unit => 1) (1 : K) :=
    fun _ w _ => by simp
  refine Filter.mem_of_superset ((((o.preimage c₁).inter (o.preimage c₂)).mem_nhds
    ⟨by simpa using h1, by simpa using h1⟩)) fun y hy w => ?_
  have a : Valued.v (y.val w) ≤ 1 := le ((hy.1 () w trivial).trans_eq (map_one _))
  have b : Valued.v ((↑y⁻¹ : ArtinAllFieldsProofs.Z.FiniteAdeles₆ K) w) ≤ 1 := le ((hy.2 () w trivial).trans_eq (map_one _))
  have h0 : y.val w ≠ 0 := fun h => by
    have := congrArg (ArtinSoluble.Z.K.Ad.ev w) y.mul_inv
    rw [map_mul, map_one, show (ArtinSoluble.Z.K.Ad.ev w) y.val = 0 from h, zero_mul] at this
    exact zero_ne_one this
  rw [val_inv, map_inv₀] at b
  exact a.antisymm ((inv_le_one₀ ((Valuation.pos_iff _).2 h0)).1 b)

theorem exists_omega {E : Type} [Field E] [NumberField E] (ιE : E →+* ℂ) [Algebra E K]
    (hd : Module.finrank ℚ E = 2) (hc : IsTotallyComplex E) :
    ∃ ω : (ArtinAllFieldsProofs.Z.FiniteAdeles₆ K)ˣ →* ℂˣ, (∀ y ∈ allUnits K, ω y = 1) ∧
      ∀ a : Kˣ, (ω (Units.map (algebraMap K (ArtinAllFieldsProofs.Z.FiniteAdeles₆ K)).toMonoidHom a) : ℂ) =
        (∏ σ : K →+* ℂ, σ a ^ ArtinAllFieldsProofs.Z.U.k12 E ιE K σ)⁻¹ := by
  let g : Kˣ →* ℂˣ :=
    { toFun := fun a => (∏ σ : K →+* ℂ, Units.map σ.toMonoidHom a ^ ArtinAllFieldsProofs.Z.U.k12 E ιE K σ)⁻¹
      map_one' := by simp
      map_mul' := fun a b => by simp [mul_zpow, Finset.prod_mul_distrib, mul_comm] }
  obtain ⟨e, he⟩ := exists_extend ((QuotientGroup.mk' (allUnits K)).comp
    (Units.map (algebraMap K (ArtinAllFieldsProofs.Z.FiniteAdeles₆ K)).toMonoidHom)) g (fun a ha => by
      have hU := (QuotientGroup.eq_one_iff _).1 ha
      have hv : ∀ w : ArtinAllFieldsProofs.Z.FinitePlaceType K, w.valuation K (a : K) = 1 := fun w => (ArtinSoluble.Z.K.Ad.v_alg (w := w) (a : K)).symm.trans (hU w)
      obtain ⟨x, hx⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one K (a : K) fun w => (hv w).le
      obtain ⟨x', hx'⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one K (↑a⁻¹ : K) fun w => by
        rw [Units.val_inv_eq_inv_val, map_inv₀, hv, inv_one]
      have hxx : x * x' = 1 := by
        apply FaithfulSMul.algebraMap_injective (𝓞 K) K
        rw [map_mul, map_one, hx, hx', Units.mul_inv]
      have := unit_weight ιE hd hc (Units.mkOfMulEqOne x x' hxx)
      refine MonoidHom.mem_ker.2 (Units.ext ?_)
      show ((∏ σ : K →+* ℂ, Units.map σ.toMonoidHom a ^ ArtinAllFieldsProofs.Z.U.k12 E ιE K σ)⁻¹ : ℂˣ).val = 1
      simp only [Units.val_inv_eq_inv_val, Units.coe_prod, Units.val_zpow_eq_zpow_val, inv_eq_one]
      refine Eq.trans (Finset.prod_congr rfl fun σ _ => ?_) this
      exact congrArg (fun t => σ t ^ _) hx.symm)
  refine ⟨e.comp (QuotientGroup.mk' _), fun y hy => ?_, fun a => ?_⟩
  · show e (QuotientGroup.mk y) = 1
    rw [(QuotientGroup.eq_one_iff y).2 hy, map_one]
  · refine (congrArg Units.val (he a)).trans ?_
    simp [g, Units.coe_prod]

theorem omega_const {ω : (ArtinAllFieldsProofs.Z.FiniteAdeles₆ K)ˣ →* ℂˣ} (h : ∀ y ∈ allUnits K, ω y = 1) :
    IsLocallyConstant fun y => ω y := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
  have : ∀ᶠ y in 𝓝 x, x⁻¹ * y ∈ allUnits K :=
    (continuous_const_mul x⁻¹).continuousAt.preimage_mem_nhds (by
      rw [inv_mul_cancel]; exact allUnits_open.mem_nhds (one_mem _))
  filter_upwards [this] with y hy
  have := h _ hy
  rwa [map_mul, map_inv, inv_mul_eq_one, eq_comm] at this

theorem exists_ringHom_padicEmb (ι : ℂ →+* ℂ_[p]) (σ : K →+* ℂ) : ∃ f : ArtinAllFieldsProofs.Z.FiniteAdeles₆ K →+* ℂ_[p],
    Continuous f ∧ (∀ a : K, f (algebraMap K _ a) = ι (σ a)) ∧ (∀ y, padicEmb ι σ y = f y) ∧
      ∃ w, Induces ι σ w ∧ ∀ y : ArtinAllFieldsProofs.Z.FiniteAdeles₆ K, y w = 1 → f y = 1 := by
  obtain ⟨w, hw, -⟩ := ArtinSoluble.Z.K.Ad.existsUnique_induces ι σ
  obtain ⟨e, ec, ea, -, he⟩ := ArtinSoluble.Z.K.Ad.padicEmb_spec hw
  refine ⟨e.comp (ArtinSoluble.Z.K.Ad.ev w), ec.comp (ArtinSoluble.Z.K.Ad.continuous_ev w), fun a => ea a, he, w, hw, fun y hy => ?_⟩
  exact (congrArg e hy).trans (map_one e)

theorem exists_lam (ι : ℂ →+* ℂ_[p]) {E : Type} [Field E] [NumberField E] (ιE : E →+* ℂ) [Algebra E K]
    (hd : Module.finrank ℚ E = 2) (hc : IsTotallyComplex E) {S : Set (ArtinAllFieldsProofs.Z.FinitePlaceType K)} (hS : ArtinAllFieldsProofs.Z.IsLevel ι E ιE K S) :
    ∃ lam : ArtinAllFieldsProofs.Z.Gal K S →* ℂ_[p]ˣ, ArtinAllFieldsProofs.Z.Cont lam ∧ ∀ y ∈ allUnits K,
      (lam (ArtinAllFieldsProofs.Z.cls K S y) : ℂ_[p]) = ∏ σ : K →+* ℂ, padicEmb ι σ y.val ^ ArtinAllFieldsProofs.Z.U.k12 E ιE K σ := by
  obtain ⟨ω, hω, hωa⟩ := exists_omega (K := K) ιE hd hc
  choose f fc fa fe fw using exists_ringHom_padicEmb (K := K) ι
  let F : (ArtinAllFieldsProofs.Z.FiniteAdeles₆ K)ˣ →* ℂ_[p]ˣ :=
    { toFun := fun y => Units.map ι.toMonoidHom (ω y) *
        ∏ σ : K →+* ℂ, Units.map (f σ).toMonoidHom y ^ ArtinAllFieldsProofs.Z.U.k12 E ιE K σ
      map_one' := by simp
      map_mul' := fun a b => by
        simp only [map_mul, mul_zpow, Finset.prod_mul_distrib]; exact mul_mul_mul_comm _ _ _ _ }
  have hF : ∀ y, (F y : ℂ_[p]) = ι (ω y) * ∏ σ : K →+* ℂ, f σ y.val ^ ArtinAllFieldsProofs.Z.U.k12 E ιE K σ := fun y => by
    simp [F, Units.coe_prod]
  have cF : Continuous fun y => (F y : ℂ_[p]) := by
    simp only [hF]
    refine (((omega_const hω).comp fun u => ι (u : ℂ)).continuous).mul (continuous_finsetProd _ fun σ _ => ?_)
    exact ((fc σ).comp Units.continuous_val).zpow₀ _ fun y => Or.inl (y.isUnit.map (f σ)).ne_zero
  have hk : ArtinAllFieldsProofs.Z.clKer K S ≤ F.ker := by
    refine Subgroup.topologicalClosure_minimal _ (sup_le ?_ ?_) ?_
    · rintro _ ⟨a, rfl⟩
      refine MonoidHom.mem_ker.2 (Units.ext ?_)
      have hs : ∀ σ : K →+* ℂ,
          f σ (Units.map (algebraMap K (ArtinAllFieldsProofs.Z.FiniteAdeles₆ K)).toMonoidHom a).val = ι (σ a) := fun σ => fa σ a
      rw [hF, hωa, map_inv₀, map_prod, Units.val_one]
      simp only [hs, map_zpow₀]
      exact inv_mul_cancel₀ (Finset.prod_ne_zero_iff.2 fun σ _ => zpow_ne_zero _ (by simp))
    · refine (Subgroup.closure_le _).2 fun y hy => ?_
      refine MonoidHom.mem_ker.2 (Units.ext ?_)
      rw [hF, hω y fun w => ?_, Units.val_one, map_one, one_mul, Units.val_one]
      · refine Finset.prod_eq_one fun σ _ => ?_
        obtain ⟨w, hw, h1⟩ := fw σ
        have : w ∈ S := if h : σ ∈ ArtinAllFieldsProofs.Z.Φ E ιE K then hS.P_sub ⟨σ, h, hw⟩ else hS.ConjugatePlaces_subset ⟨σ, h, hw⟩
        rw [h1 _ ((hy w).1 this), one_zpow]
      · by_cases h : w ∈ S
        · rw [(hy w).1 h, map_one]
        · exact (hy w).2 h
    · have : (F.ker : Set (ArtinAllFieldsProofs.Z.FiniteAdeles₆ K)ˣ) = {y | (F y : ℂ_[p]) = 1} := Set.ext fun y => Units.ext_iff
      rw [this]; exact isClosed_eq cF continuous_const
  refine ⟨QuotientGroup.lift _ F hk, (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 cF, fun y hy => ?_⟩
  show (F y : ℂ_[p]) = _
  rw [hF, hω y hy, Units.val_one, map_one, one_mul]
  exact Finset.prod_congr rfl fun σ _ => by rw [fe σ]

theorem ker_nhds {S : Set (ArtinAllFieldsProofs.Z.FinitePlaceType K)} (ε : ArtinAllFieldsProofs.Z.Gal K S →* ℂ_[p]ˣ) (hε : ArtinAllFieldsProofs.Z.Cont ε) {n : ℕ} (hn : 0 < n)
    (h : ∀ g, ε g ^ n = 1) : {y : (ArtinAllFieldsProofs.Z.FiniteAdeles₆ K)ˣ | ε (ArtinAllFieldsProofs.Z.cls K S y) = 1} ∈ 𝓝 (1 : (ArtinAllFieldsProofs.Z.FiniteAdeles₆ K)ˣ) := by
  have hfin : ({x : ℂ_[p] | x ^ n = 1} \ {1}).Finite := by
    refine Set.Finite.sdiff ((Polynomial.nthRoots n (1 : ℂ_[p])).toFinset.finite_toSet.subset fun x hx => ?_)
    simpa [Polynomial.mem_nthRoots hn] using hx
  have c : Continuous fun y : (ArtinAllFieldsProofs.Z.FiniteAdeles₆ K)ˣ => (ε (ArtinAllFieldsProofs.Z.cls K S y) : ℂ_[p]) := hε.comp continuous_quotient_mk'
  refine Filter.mem_of_superset ((hfin.isClosed.isOpen_compl.preimage c).mem_nhds ?_) fun y hy => ?_
  · simp [ArtinAllFieldsProofs.Z.cls]
  · by_contra ne
    exact hy ⟨by simpa using congrArg Units.val (h (ArtinAllFieldsProofs.Z.cls K S y)), fun e => ne (Units.ext e)⟩

end ArtinAllFieldsLemmas.KatzCriticalCharacter

open ArtinAllFieldsLemmas.KatzCriticalCharacter in
theorem ArtinAllFieldsProofs.Z.U.headLambda_holds : ArtinAllFieldsProofs.Z.U.HeadLambda := by
  unfold ArtinAllFieldsProofs.Z.U.HeadLambda
  intro p _ ι E _ _ ιE hstd K _ _ _ S hS
  obtain ⟨lam, hc, hl⟩ := exists_lam ι ιE hstd.quad hstd.imag hS
  refine ⟨lam, hc, fun ε hε ⟨n, hn, hp⟩ => ⟨?_, fun σ => ?_⟩⟩
  · obtain ⟨N, -, hN⟩ := exists_near (p := p) 0
      (Filter.inter_mem (ker_nhds ε hε hn hp) (allUnits_open.mem_nhds (one_mem (allUnits K))))
    refine ⟨N, fun y hy => ?_⟩
    obtain ⟨e1, e2⟩ := hN y hy
    rw [MonoidHom.mul_apply, e1, mul_one]
    exact hl y e2
  · constructor
    · intro h; rw [ArtinAllFieldsProofs.Z.U.k12, if_pos h]; norm_num
    · intro h; rw [ArtinAllFieldsProofs.Z.U.k12, if_neg h]; norm_num
