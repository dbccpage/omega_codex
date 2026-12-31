import Gln.ForMathlib.NumberTheory.ClassFieldTheory.FractionalIdeals
import Gln.ForMathlib.NumberTheory.ClassFieldTheory.RayGroups
import Gln.ForMathlib.NumberTheory.NumberField.Approximation

noncomputable section
namespace ClassFieldTheory
open NumberField IsDedekindDomain WithZero Filter AlgebraicNumberTheory
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

theorem exists_totallyPositive_denominator {m : Ideal (𝓞 K)} (hm : m ≠ ⊥) (x : K)
    (hx : ∀ v : NonzeroPrime K, v.asIdeal ∣ m → v.valuation K x ≤ 1) :
    ∃ b a : 𝓞 K, b ≠ 0 ∧ b - 1 ∈ m ∧ IsTotallyPositive (b : K) ∧ (b : K) * x = a := by
  obtain ⟨d, hd0, z, hz⟩ := exists_coe_mul_eq_coe x
  have hfin : ({v : NonzeroPrime K | v.asIdeal ∣ m} ∪ {v : NonzeroPrime K | v.asIdeal ∣ Ideal.span {d}}).Finite :=
    (Ideal.finite_factors hm).union (Ideal.finite_factors (by simpa using hd0))
  set n := hfin.toFinset.sup (fun v : NonzeroPrime K => multiplicity v.asIdeal m + (-log (v.valuation K x)⁻¹).toNat) with hn
  have hle : ∀ v ∈ hfin.toFinset, multiplicity v.asIdeal m + (-log (v.valuation K x)⁻¹).toNat ≤ n :=
    fun v hv => Finset.le_sup (f := fun v : NonzeroPrime K => multiplicity v.asIdeal m + (-log (v.valuation K x)⁻¹).toNat) hv
  obtain ⟨b, hb0, hb, hs⟩ := exists_sub_mem_pow_and_signs hfin.toFinset
    (fun v => if v.asIdeal ∣ m then 1 else 0) n (fun _ => true)
  have hint : ∀ v : NonzeroPrime K, v.valuation K ((b : K) * x) ≤ 1 := fun v => by
    rw [map_mul]
    by_cases hxv : v.valuation K x ≤ 1
    · exact mul_le_one' (v.valuation_le_one b) hxv
    have hvm : ¬ v.asIdeal ∣ m := fun h => hxv (hx v h)
    have hvd : v.asIdeal ∣ Ideal.span {d} := by
      refine (v.valuation_lt_one_iff_dvd (K := K) d).1 (lt_of_not_ge fun h => hxv ?_)
      have h1 : v.valuation K (d : K) = 1 := le_antisymm (v.valuation_le_one d) h
      have h2 := congrArg (v.valuation K) hz
      rw [map_mul, h1, one_mul] at h2
      exact h2.trans_le (v.valuation_le_one z)
    have hv : v ∈ hfin.toFinset := hfin.mem_toFinset.2 (Or.inr hvd)
    have h1 := hb v hv
    rw [if_neg hvm, sub_zero] at h1
    have hne : v.valuation K x ≠ 0 := fun h => hxv (by simp [h])
    calc v.valuation K (b : K) * v.valuation K x ≤ (v.valuation K x)⁻¹ * v.valuation K x :=
          mul_le_mul_left (((valuation_coe_le_exp_neg_iff v b n).2 h1).trans (exp_neg_le_of_toNat_neg_log_le (inv_ne_zero hne)
            ((Nat.le_add_left _ _).trans (hle v hv)))) _
      _ = 1 := inv_mul_cancel₀ hne
  obtain ⟨a, ha⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one K _ hint
  refine ⟨b, a, hb0, (congOneMod_coe_iff m hm b).1 fun v hv => ?_, isTotallyPositive_of_signs hs, ha.symm⟩
  have hv' : v ∈ hfin.toFinset := hfin.mem_toFinset.2 (Or.inl hv)
  have h1 := hb v hv'
  rw [if_pos hv] at h1
  have h2 := (valuation_coe_le_exp_neg_iff v _ n).2 h1
  push_cast at h2
  refine h2.trans (exp_le_exp.2 ?_)
  have := hle v hv'
  rw [untopD_emultiplicity_eq_multiplicity v hm]
  omega

theorem exists_mul_eq_of_mem_rayElements {m : Ideal (𝓞 K)} (hm : m ≠ ⊥) {x : Kˣ} (hx : x ∈ rayElements m) :
    ∃ b a : 𝓞 K, (b ≠ 0 ∧ b - 1 ∈ m ∧ IsTotallyPositive (b : K)) ∧ (a ≠ 0 ∧ a - 1 ∈ m ∧ IsTotallyPositive (a : K)) ∧
      (b : K) * x = a := by
  obtain ⟨hc, hp⟩ := (mem_rayElements m hm x).1 hx
  obtain ⟨b, a, hb0, hb1, hbp, hba⟩ := exists_totallyPositive_denominator hm (x : K) fun v hv => (hc.valuation_eq_one hv).le
  exact ⟨b, a, ⟨hb0, hb1, hbp⟩, ⟨RingOfIntegers.coe_ne_zero_iff.1
    (hba.symm.trans_ne (mul_ne_zero (RingOfIntegers.coe_ne_zero_iff.2 hb0) x.ne_zero)),
    (congOneMod_coe_iff m hm a).1 (hba ▸ CongOneMod.mul m _ _ ((congOneMod_coe_iff m hm b).2 hb1) hc),
    fun φ => by rw [← hba, map_mul]; exact mul_pos (hbp φ) (hp φ)⟩, hba⟩

theorem rayIdeals_eq_map_rayElements {m : Ideal (𝓞 K)} (hm : m ≠ ⊥) : rayIdeals m = (rayElements m).map (principalIdealHom K) := by
  refine le_antisymm ((Subgroup.closure_le _).2 ?_) ?_
  · rintro d ⟨a, h0, h1, h2, rfl⟩
    exact ⟨Units.mk0 (a : K) (RingOfIntegers.coe_ne_zero_iff.2 h0),
      Subgroup.subset_closure ⟨(congOneMod_coe_iff m hm a).2 h1, h2⟩, rfl⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨b, a, ⟨hb0, hb⟩, ⟨ha0, ha⟩, hba⟩ := exists_mul_eq_of_mem_rayElements hm hx
  refine (mul_mem_cancel_left (principalIdeal_coe_mem_rayIdeals hb0 hb.1 hb.2)).1 ?_
  rw [principalIdealHom_apply, ← principalIdeal_mul _ _ (RingOfIntegers.coe_ne_zero_iff.2 hb0) x.ne_zero, hba]
  exact principalIdeal_coe_mem_rayIdeals ha0 ha.1 ha.2

theorem mem_rayIdeals (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) (d : IdealGroup K) : d ∈ rayIdeals m ↔ ∃ x ∈ rayElements m, d = principalIdeal (x : K) := by
  rw [rayIdeals_eq_map_rayElements hm, Subgroup.mem_map]
  exact exists_congr fun x => and_congr_right fun _ => eq_comm

theorem exists_mem_rayIdeals_ord_mul_eq_zero (S : Finset (NonzeroPrime K)) {m : Ideal (𝓞 K)} (hm : m ≠ ⊥) {d : IdealGroup K} (hd : d ∈ coprimeIdeals m) :
    ∃ e ∈ rayIdeals m, d * e ∈ coprimeIdeals m ∧ ∀ v ∈ S, ord v (d * e) = 0 := by
  have hu : ∀ v : NonzeroPrime K, ∃ t : K, v.valuation K t = exp (ord v d) := fun v => v.valuation_surjective K _
  choose t ht using hu
  set T := S ∪ (Ideal.finite_factors hm).toFinset with hT
  set k := T.sup (fun v : NonzeroPrime K => multiplicity v.asIdeal m + (ord v d).natAbs) + 1 with hk
  have hle : ∀ v ∈ T, multiplicity v.asIdeal m + (ord v d).natAbs < k := fun v hv =>
    Nat.lt_succ_of_le (Finset.le_sup (f := fun v : NonzeroPrime K => multiplicity v.asIdeal m + (ord v d).natAbs) hv)
  obtain ⟨a, ha0, ha, hs⟩ := exists_valuation_sub_le_and_signs T (fun v => if v.asIdeal ∣ m then 1 else t v) k (fun _ => true)
  have hK1 : Units.mk0 a ha0 ∈ rayElements m := Subgroup.subset_closure ⟨fun v hv => by
    have hvT : v ∈ T := Finset.mem_union_right _ ((Ideal.finite_factors hm).mem_toFinset.2 hv)
    have h := ha v hvT
    rw [if_pos hv] at h
    refine h.trans (exp_le_exp.2 ?_)
    have := hle v hvT
    rw [untopD_emultiplicity_eq_multiplicity v hm]
    omega, isTotallyPositive_of_signs hs⟩
  have hmem : principalIdealHom K (Units.mk0 a ha0) ∈ rayIdeals m := by
    rw [rayIdeals_eq_map_rayElements hm]
    exact Subgroup.mem_map_of_mem _ hK1
  have hone : ∀ v : NonzeroPrime K, v.asIdeal ∣ m → v.valuation K a = 1 := fun v hv =>
    CongOneMod.valuation_eq_one ((mem_rayElements m hm _).1 hK1).1 hv
  refine ⟨principalIdeal a, hmem, mul_mem hd (principalIdeal_mem_coprimeIdeals ha0 hone), fun v hv => ?_⟩
  have hvT : v ∈ T := Finset.mem_union_left _ hv
  rw [ord_mul]
  by_cases hvm : v.asIdeal ∣ m
  · rw [(mem_coprimeIdeals m d).1 hd v hvm, (mem_coprimeIdeals m _).1 (principalIdeal_mem_coprimeIdeals ha0 hone) v hvm, add_zero]
  · have h := ha v hvT
    rw [if_neg hvm] at h
    have h1 : v.valuation K (a - t v) < v.valuation K (t v) := by
      rw [ht]
      refine h.trans_lt (exp_lt_exp.2 ?_)
      have := hle v hvT
      omega
    have h2 := Valuation.map_eq_of_sub_lt _ h1
    rw [ht, valuation_eq_exp_neg_ord_principalIdeal v a ha0, exp_inj] at h2
    omega

theorem coprimeIdeals_le_closure_sup_rayIdeals (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) (T : Set (NonzeroPrime K)) (hT : T.Finite) :
    coprimeIdeals m ≤ Subgroup.closure {d | ∃ v : NonzeroPrime K, v ∉ T ∧ ¬ v.asIdeal ∣ m ∧ d = ofPrime v} ⊔ rayIdeals m := by
  intro d hd
  obtain ⟨e, he, hde, h0⟩ := exists_mem_rayIdeals_ord_mul_eq_zero hT.toFinset hm hd
  have h2 := Subgroup.mul_mem_sup (mem_closure_ofPrime_of_ord (fun v => v ∉ T ∧ ¬ v.asIdeal ∣ m) (d * e)
    fun v hv => ⟨fun h => hv (h0 v (hT.mem_toFinset.2 h)), fun h => hv ((mem_coprimeIdeals m _).1 hde v h)⟩) (inv_mem he)
  simpa only [mul_inv_cancel_right, and_assoc] using h2

theorem coprimeIdeals_le_inf_sup_rayIdeals (m m' : Ideal (𝓞 K)) (hm : m ≠ ⊥) (hm' : m' ≠ ⊥) : coprimeIdeals m ≤ (coprimeIdeals m ⊓ coprimeIdeals m') ⊔ rayIdeals m := by
  refine (coprimeIdeals_le_closure_sup_rayIdeals m hm _ (Ideal.finite_factors hm')).trans
    (sup_le_sup_right ((Subgroup.closure_le _).2 ?_) _)
  rintro _ ⟨v, h', h, rfl⟩
  exact ⟨ofPrime_mem_coprimeIdeals m v h, ofPrime_mem_coprimeIdeals m' v h'⟩

theorem relIndex_rayElements_ne_zero (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) :
    (rayElements m).relIndex (coprimeElements m) ≠ 0 := by
  set C := coprimeElements m
  have hden := fun x : C => exists_totallyPositive_denominator hm ((x : Kˣ) : K) fun v hv => ((mem_coprimeElements m _).1 x.2 v hv).le
  choose b a hb0 hb1 hbp hba using hden
  have : Finite (𝓞 K ⧸ m) := m.finiteQuotientOfFreeOfNeBot hm
  let f : C → (𝓞 K ⧸ m) × ((K →+* ℝ) → Bool) := fun x =>
    (Ideal.Quotient.mk m (a x), fun φ => decide (0 < φ ((x : Kˣ) : K)))
  have hf : ∀ x y : C, f x = f y → (((x : Kˣ)⁻¹ * y : Kˣ)) ∈ rayElements m := by
    intro x y h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    refine Subgroup.subset_closure ⟨fun v hv => ?_, fun φ => ?_⟩
    · have hxa : ∀ z : C, v.valuation K ((a z : K) - ((z : Kˣ) : K)) ≤
          exp (-((emultiplicity v.asIdeal m).untopD 1 : ℕ) : ℤ) := by
        intro z
        rw [← hba z, show (b z : K) * ((z : Kˣ) : K) - ((z : Kˣ) : K) = ((b z : K) - 1) * ((z : Kˣ) : K) by ring,
          map_mul, (mem_coprimeElements m _).1 z.2 v hv, mul_one]
        have := valuation_coe_le_exp_neg_untopD_emultiplicity_of_mem _ (hb1 z) v
        push_cast at this
        exact this
      have hxy := valuation_coe_le_exp_neg_untopD_emultiplicity_of_mem _ (Ideal.Quotient.eq.1 h1.symm) v
      push_cast at hxy
      have e : (((x : Kˣ)⁻¹ * y : Kˣ) : K) - 1 =
          (((a y : K) - (a x : K)) - ((a y : K) - ((y : Kˣ) : K)) + ((a x : K) - ((x : Kˣ) : K))) / ((x : Kˣ) : K) := by
        rw [Units.val_mul, Units.val_inv_eq_inv_val, eq_div_iff (Units.ne_zero _), sub_mul,
          mul_comm (((x : Kˣ) : K)⁻¹), inv_mul_cancel_right₀ (Units.ne_zero _)]
        ring
      rw [e, map_div₀, (mem_coprimeElements m _).1 x.2 v hv, div_one]
      exact Valuation.map_add_le _ ((v.valuation K).map_sub_le hxy (hxa y)) (hxa x)
    · have h3 := congrFun h2 φ
      simp only [f, decide_eq_decide] at h3
      rw [Units.val_mul, Units.val_inv_eq_inv_val, map_mul, map_inv₀]
      rcases lt_or_gt_of_ne ((map_ne_zero φ).2 (x : Kˣ).ne_zero) with hx | hx
      · have hy : φ ((y : Kˣ) : K) < 0 :=
          ((map_ne_zero φ).2 (y : Kˣ).ne_zero).lt_or_gt.resolve_right fun hy => lt_asymm hx (h3.2 hy)
        exact mul_pos_of_neg_of_neg (inv_lt_zero.2 hx) hy
      · exact mul_pos (inv_pos.2 hx) (h3.1 hx)
  have : Finite (C ⧸ (rayElements m).subgroupOf C) := Finite.of_injective (fun q => f q.out) fun p q h => by
    rw [← QuotientGroup.out_eq' p, ← QuotientGroup.out_eq' q, QuotientGroup.eq]
    exact hf _ _ h
  exact Nat.card_pos.ne'

theorem relIndex_rayIdeals_ne_zero (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) : (rayIdeals m).relIndex (coprimeIdeals m) ≠ 0 := by
  set C := coprimeElements m
  have h1 : (rayIdeals m).relIndex (C.map (principalIdealHom K)) ≠ 0 := by
    rw [← Subgroup.relIndex_comap, rayIdeals_eq_map_rayElements hm]
    refine fun h => relIndex_rayElements_ne_zero m hm ?_
    exact Subgroup.relIndex_eq_zero_of_le_left (Subgroup.le_comap_map (principalIdealHom K) _) h
  have h2 : coprimeIdeals m ⊓ (principalIdealHom K).range ≤ C.map (principalIdealHom K) := by
    rintro d ⟨hd, x, rfl⟩
    refine ⟨x, (mem_coprimeElements m x).2 fun v hv => ?_, rfl⟩
    exact (valuation_eq_one_iff_ord_principalIdeal_eq_zero v x.ne_zero).2 ((mem_coprimeIdeals m _).1 hd v hv)
  have h3 : (rayIdeals m).relIndex (coprimeIdeals m ⊓ (principalIdealHom K).range) ≠ 0 := fun h =>
    h1 (Subgroup.relIndex_eq_zero_of_le_right h2 h)
  have h4 : (principalIdealHom K).range.index ≠ 0 := by
    obtain ⟨e, -, he⟩ := exists_mulEquiv_fractionalIdeal (K := K)
    have hmap : (principalIdealHom K).range.map (e : IdealGroup K →* _) = (toPrincipalIdeal (𝓞 K) K).range := by
      rw [MonoidHom.map_range]
      refine congrArg MonoidHom.range (MonoidHom.ext fun x => Units.ext ?_)
      rw [coe_toPrincipalIdeal]
      exact he x x.ne_zero
    have hfin : Finite ((FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ ⧸ (toPrincipalIdeal (𝓞 K) K).range) :=
      Finite.of_equiv _ (ClassGroup.equiv (R := 𝓞 K) K).toEquiv
    have : (toPrincipalIdeal (𝓞 K) K).range.index ≠ 0 := Nat.card_pos.ne'
    rwa [← hmap, Subgroup.index_map_equiv] at this
  have h5 : (principalIdealHom K).range.relIndex (coprimeIdeals m) ≠ 0 := fun h =>
    h4 ((Subgroup.relIndex_top_right _).symm.trans (Subgroup.relIndex_eq_zero_of_le_right le_top h))
  refine Subgroup.relIndex_ne_zero_trans h3 ?_
  rwa [Subgroup.inf_relIndex_left]

theorem exists_isIntegralIdeal_inv_mul_mem_rayIdeals (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) (d : IdealGroup K) (hd : d ∈ coprimeIdeals m) :
    ∃ c ∈ coprimeIdeals m, IsIntegralIdeal c ∧ d⁻¹ * c ∈ rayIdeals m := by
  set P := (rayIdeals m).subgroupOf (coprimeIdeals m)
  set n := P.index
  have hn : n ≠ 0 := relIndex_rayIdeals_ne_zero m hm
  let f : IdealGroup K := Multiplicative.ofAdd (Finsupp.mapRange (fun z : ℤ => max (-z) 0) (by simp) (Multiplicative.toAdd d))
  have hf : ∀ v, ord v f = max (-ord v d) 0 := fun v => rfl
  have hfm : f ∈ coprimeIdeals m := (mem_coprimeIdeals m f).2 fun v hv => by
    rw [hf, (mem_coprimeIdeals m d).1 hd v hv]; simp
  refine ⟨d * f ^ n, mul_mem hd (pow_mem hfm n), fun v => ?_, ?_⟩
  · rw [ord_mul, ord_pow, hf]
    have : (1 : ℤ) ≤ n := by omega
    nlinarith [le_max_left (-ord v d) 0, le_max_right (-ord v d) 0]
  · rw [inv_mul_cancel_left]
    exact Subgroup.mem_subgroupOf.1 (P.pow_index_mem ⟨f, hfm⟩)

theorem exists_principalIdeal_eq_of_mem_rayIdeals (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) (c d : IdealGroup K) (hc : IsIntegralIdeal c) (hd : IsIntegralIdeal d) (h : c * d ∈ rayIdeals m) :
    ∃ a : 𝓞 K, a ≠ 0 ∧ a - 1 ∈ m ∧ IsTotallyPositive (a : K) ∧ principalIdeal (a : K) = c * d := by
  obtain ⟨x, hx, hxd⟩ := (mem_rayIdeals m hm _).1 h
  obtain ⟨hcong, hpos⟩ := (mem_rayElements m hm x).1 hx
  obtain ⟨a, ha⟩ := exists_coe_eq_of_isIntegralIdeal_principalIdeal (x : K) x.ne_zero fun v => by
    rw [← hxd, ord_mul]; linarith [hc v, hd v]
  refine ⟨a, fun h0 => x.ne_zero (by rw [← ha, h0]; simp), ?_, ha ▸ hpos, ha ▸ hxd.symm⟩
  exact (congOneMod_coe_iff m hm a).1 (ha ▸ hcong)

abbrev RayClassGroup (m : Ideal (𝓞 K)) : Type := ↥(coprimeIdeals m) ⧸ (rayIdeals m).subgroupOf (coprimeIdeals m)

theorem index_sUnits_sup_rayElements_ne_zero (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) : (sUnits m ⊔ rayElements m).index ≠ 0 := by
  have hIm : (principalIdealAway m).range ≤ coprimeIdeals m := by
    rintro _ ⟨x, rfl⟩
    exact dropPrimes_mem_coprimeIdeals m _
  have hle : (rayIdeals m).comap (principalIdealAway m) ≤ sUnits m ⊔ rayElements m := by
    intro x hx
    obtain ⟨y, hy, he⟩ := (mem_rayIdeals m hm _).1 hx
    have hfy : principalIdealAway m y = principalIdeal (y : K) :=
      dropPrimes_of_mem_coprimeIdeals m _ (rayIdeals_le_coprimeIdeals m ((mem_rayIdeals m hm _).2 ⟨y, hy, rfl⟩))
    have h1 : principalIdealAway m (x / y) = 1 := by rw [map_div, hfy, he, div_self']
    rw [← div_mul_cancel x y]
    exact Subgroup.mul_mem_sup (ker_principalIdealAway_le_sUnits m h1) hy
  intro h0
  have h1 : ((rayIdeals m).comap (principalIdealAway m)).index = 0 :=
    Nat.eq_zero_of_zero_dvd (h0 ▸ Subgroup.index_dvd_of_le hle)
  rw [Subgroup.index_comap] at h1
  exact relIndex_rayIdeals_ne_zero m hm (Subgroup.relIndex_eq_zero_of_le_right hIm h1)

theorem IsRayCharacter.exists_pow_eq_one (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) (χ : NonzeroPrime K → ℂˣ) (h : IsRayCharacter m χ) :
    ∃ n : ℕ, 0 < n ∧ ∀ v : NonzeroPrime K, ¬ v.asIdeal ∣ m → χ v ^ n = 1 := by
  refine ⟨((rayIdeals m).relIndex (coprimeIdeals m)).factorial, Nat.factorial_pos _, fun v hv => ?_⟩
  have := h (Subgroup.pow_mem_of_relIndex_ne_zero_of_dvd (relIndex_rayIdeals_ne_zero m hm) (ofPrime_mem_coprimeIdeals m v hv)
    fun j hj hj' => Nat.dvd_factorial hj hj').1
  rwa [MonoidHom.mem_ker, map_pow, idealLift_ofPrime] at this

theorem IsRayCharacter.pow_eq_one_of_eventually (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) (χ : NonzeroPrime K → ℂˣ) (hχ : IsRayCharacter m χ) (l : ℕ)
    (h : ∀ᶠ v : NonzeroPrime K in cofinite, χ v ^ l = 1) (v : NonzeroPrime K) (hv : ¬ v.asIdeal ∣ m) : χ v ^ l = 1 := by
  have hle : coprimeIdeals m ≤ ((powMonoidHom l).comp (idealLift χ)).ker := by
    refine (coprimeIdeals_le_closure_sup_rayIdeals m hm {u | ¬ χ u ^ l = 1} (eventually_cofinite.1 h)).trans (sup_le ?_ ?_)
    · rw [Subgroup.closure_le]
      rintro d ⟨u, hu, -, rfl⟩
      simpa [idealLift_ofPrime] using hu
    · intro d hd
      have hd' : idealLift χ d = 1 := hχ hd
      simp [hd']
  have := hle (ofPrime_mem_coprimeIdeals m v hv)
  simpa [idealLift_ofPrime] using this

theorem exists_forall_dropPrimes_principalIdeal_eq : ∃ c : ℕ, 0 < c ∧ ∀ m : Ideal (𝓞 K), m ≠ ⊥ → Ideal.span {(c : 𝓞 K)} ∣ m →
    ∀ d ∈ coprimeIdeals m, ∃ x : K, x ≠ 0 ∧ dropPrimes m (principalIdeal x) = d := by
  choose g hg using ClassGroup.mk0_surjective (R := 𝓞 K)
  refine ⟨∏ C, Ideal.absNorm (g C).1,
    Finset.prod_pos fun C _ => Ideal.absNorm_pos_of_nonZeroDivisors (g C), ?_⟩
  intro m hm hc d hd
  let C := (ClassGroup.mk K (toFractionalIdeal d))⁻¹
  have hI : (g C).1 ≠ 0 := nonZeroDivisors.coe_ne_zero (g C)
  have hIm : (g C).1 ∣ m := by
    refine dvd_trans (Ideal.dvd_span_singleton.2 ?_) hc
    exact Ideal.mem_of_dvd _ (Nat.cast_dvd_cast (Finset.dvd_prod_of_mem _ (Finset.mem_univ C)))
      (Ideal.absNorm_mem _)
  have h1 : ClassGroup.mk K (toFractionalIdeal (d * ofIdeal (g C).1)) = 1 := by
    rw [map_mul, map_mul, show toFractionalIdeal (ofIdeal (g C).1) = FractionalIdeal.mk0 K (g C) from
      Units.ext (coe_toFractionalIdeal_ofIdeal hI), ClassGroup.mk_mk0, hg, mul_inv_cancel]
  obtain ⟨x, hx⟩ := (FractionalIdeal.isPrincipal_iff _).1 (ClassGroup.mk_eq_one_iff.1 h1)
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [FractionalIdeal.spanSingleton_zero] at hx
    exact Units.ne_zero _ hx
  refine ⟨x, hx0, ?_⟩
  have : principalIdeal x = d * ofIdeal (g C).1 :=
    toFractionalIdeal_bijective.1 (Units.ext ((coe_toFractionalIdeal_principalIdeal hx0).trans hx.symm))
  rw [this, map_mul]
  have hI' : dropPrimes m (ofIdeal (g C).1) = 1 := by
    refine Finset.prod_eq_one fun v hv => ?_
    have h2 : ord v (ofIdeal (g C).1) ≠ 0 := Finsupp.mem_support_iff.1 hv
    dsimp only
    rw [if_pos, one_zpow]
    refine dvd_trans ?_ hIm
    by_contra h3
    exact h2 (by rw [ord_ofIdeal hI, multiplicity_asIdeal_eq_zero h3, Nat.cast_zero])
  rw [dropPrimes_of_mem_coprimeIdeals m d hd, hI', mul_one]

end ClassFieldTheory
