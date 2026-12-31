import Gln.ForMathlib.Analysis.HomogeneousLatticeSum
import Gln.ForMathlib.NumberTheory.ClassFieldTheory.RayClassGroup
import Gln.ForMathlib.NumberTheory.ClassFieldTheory.RayLSeries.EulerProduct
import Gln.ForMathlib.NumberTheory.ClassFieldTheory.RayLSeries.UnitPartition

noncomputable section
namespace ClassFieldTheory
open NumberField Filter MeasureTheory Topology AlgebraicNumberTheory AnalyticNumberTheory
open scoped Classical Pointwise nonZeroDivisors

variable {K : Type} [Field K] [NumberField K]

theorem units_pow_sub_one_mem (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) :
    0 < Nat.card (𝓞 K ⧸ m)ˣ ∧
      ∀ w : (𝓞 K)ˣ, ((w ^ (2 * Nat.card (𝓞 K ⧸ m)ˣ) : (𝓞 K)ˣ) : 𝓞 K) - 1 ∈ m := by
  have : Finite (𝓞 K ⧸ m) := Ideal.finiteQuotientOfFreeOfNeBot m hm
  refine ⟨Nat.card_pos, fun w => ?_⟩
  rw [← Ideal.Quotient.eq, map_one]
  have h := pow_card_eq_one' (x := Units.map (Ideal.Quotient.mk m : 𝓞 K →* 𝓞 K ⧸ m) w)
  rw [Units.val_pow_eq_pow_val, map_pow, mul_comm 2, pow_mul]
  have h2 := congrArg Units.val h
  simp only [Units.val_pow_eq_pow_val, Units.val_one, Units.coe_map, MonoidHom.coe_coe] at h2
  rw [h2, one_pow]

theorem apply_zero_eq_zero_of_homogeneous (F : ℝ → mixedEmbedding.mixedSpace K → ℝ)
    (hhom : ∀ (s t : ℝ) (x : mixedEmbedding.mixedSpace K), 0 < t → F s (t • x) = t ^ (-((Module.finrank ℝ (mixedEmbedding.mixedSpace K) : ℝ) * s)) * F s x)
    (s : ℝ) (hs : 0 < s) : F s 0 = 0 := by
  have h := hhom s 2 0 two_pos
  rw [smul_zero] at h
  by_contra h0
  have h1 : (2 : ℝ) ^ (-((Module.finrank ℝ (mixedEmbedding.mixedSpace K) : ℝ) * s)) < 1 := by
    apply Real.rpow_lt_one_of_one_lt_of_neg one_lt_two
    rw [mixedEmbedding.finrank, neg_lt_zero]
    exact mul_pos (by exact_mod_cast Module.finrank_pos) hs
  exact h1.ne (mul_right_cancel₀ h0 (by rw [one_mul]; exact h.symm))

def rayClassZeta (m : Ideal (𝓞 K)) (c : IdealGroup K) (s : ℝ) : ℝ :=
  ∑' d : {d : IdealGroup K // IsIntegralIdeal d ∧ c * d ∈ rayIdeals m}, idealAbsNorm d.1 ^ (-s)

theorem tsum_coset_eq_relIndex_mul_tsum (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) (c : IdealGroup K) (hc : IsIntegralIdeal c) (I : Ideal (𝓞 K))
    (hI : ∀ a : 𝓞 K, a ≠ 0 → (IsIntegralIdeal (principalIdeal (a : K) * c⁻¹) ↔ a ∈ I))
    (U : Subgroup (𝓞 K)ˣ) (hU : U.index ≠ 0) (hUP : U ≤ rayUnits m)
    (F : ℝ → mixedEmbedding.mixedSpace K → ℝ) (hnn : ∀ s x, 0 ≤ F s x)
    (hsum : ∀ (s : ℝ) (a : K), a ≠ 0 → HasSum (fun u : U => F s (mixedEmbedding K (((u.1 : 𝓞 K) : K) * a)))
      (if IsTotallyPositive a then |(Algebra.norm ℚ a : ℝ)| ^ (-s) else 0))
    (s : ℝ) (hF0 : F s 0 = 0)
    (hS : Summable fun a : {a : 𝓞 K // a ∈ I ∧ a - 1 ∈ m} => F s (mixedEmbedding K (a.1 : K))) :
    ∑' a : {a : 𝓞 K // a ∈ I ∧ a - 1 ∈ m}, F s (mixedEmbedding K (a.1 : K)) =
      (U.relIndex (rayUnits m) : ℝ) * idealAbsNorm c ^ (-s) * rayClassZeta m c s := by
  set U' := U.subgroupOf (rayUnits m)
  have : U'.FiniteIndex :=
    ⟨fun h0 => hU (Nat.eq_zero_of_zero_dvd (h0 ▸ Subgroup.relIndex_dvd_index_of_normal U (rayUnits m)))⟩
  choose A hA0 hA1 hAp hAd using fun d : {d : IdealGroup K // IsIntegralIdeal d ∧ c * d ∈ rayIdeals m} =>
    exists_principalIdeal_eq_of_mem_rayIdeals m hm c d.1 hc d.2.1 d.2.2
  have hmem : ∀ (d : {d : IdealGroup K // IsIntegralIdeal d ∧ c * d ∈ rayIdeals m}) (u : (𝓞 K)ˣ), u ∈ rayUnits m →
      (u : 𝓞 K) * A d ∈ I ∧ (u : 𝓞 K) * A d - 1 ∈ m := by
    intro d u hu
    refine ⟨I.mul_mem_left _ ((hI _ (hA0 d)).1 ?_), ?_⟩
    · rw [hAd d, mul_comm c, mul_inv_cancel_right]; exact d.2.1
    · rw [show (u : 𝓞 K) * A d - 1 = ((u : 𝓞 K) - 1) + u * (A d - 1) by ring]
      exact m.add_mem hu.1 (m.mul_mem_left _ (hA1 d))
  let g : {d : IdealGroup K // IsIntegralIdeal d ∧ c * d ∈ rayIdeals m} × (↥(rayUnits m) ⧸ U') × U' → {a : 𝓞 K // a ∈ I ∧ a - 1 ∈ m} :=
    fun p => ⟨((p.2.1.out * (p.2.2 : ↥(rayUnits m)) : ↥(rayUnits m)) : (𝓞 K)ˣ) * A p.1, hmem _ _ (SetLike.coe_mem _)⟩
  have hg : Function.Injective g := by
    rintro ⟨d, q, u⟩ ⟨d', q', u'⟩ h
    have h1 : (((q.out * (u : ↥(rayUnits m)) : ↥(rayUnits m)) : (𝓞 K)ˣ) : 𝓞 K) * A d
        = (((q'.out * (u' : ↥(rayUnits m)) : ↥(rayUnits m)) : (𝓞 K)ˣ) : 𝓞 K) * A d' := congrArg Subtype.val h
    have hp : ∀ (w : (𝓞 K)ˣ) (e : {d : IdealGroup K // IsIntegralIdeal d ∧ c * d ∈ rayIdeals m}),
        principalIdeal (((w : 𝓞 K) * A e : 𝓞 K) : K) = c * e.1 := by
      intro w e
      rw [RingOfIntegers.val, map_mul, principalIdeal_mul _ _ (by simp) (by simpa using hA0 e),
        (principalIdeal_eq_one_iff _ (by simp)).2 ⟨w, rfl⟩, one_mul, hAd e]
    have hdd : d = d' := Subtype.ext <| mul_left_cancel (a := c) <| by
      rw [← hp ((q.out * (u : ↥(rayUnits m)) : ↥(rayUnits m)) : (𝓞 K)ˣ) d, h1, hp]
    subst hdd
    have h2 : q.out * (u : ↥(rayUnits m)) = q'.out * (u' : ↥(rayUnits m)) :=
      Subtype.ext (Units.ext (mul_right_cancel₀ (hA0 d) h1))
    have h3 : q = q' := by
      have := congrArg (QuotientGroup.mk (s := U')) h2
      rwa [QuotientGroup.mk_mul_of_mem _ u.2, QuotientGroup.mk_mul_of_mem _ u'.2,
        QuotientGroup.out_eq', QuotientGroup.out_eq'] at this
    subst h3
    rw [Subtype.ext (mul_left_cancel h2)]
  have hsupp : Function.support (fun a : {a : 𝓞 K // a ∈ I ∧ a - 1 ∈ m} => F s (mixedEmbedding K (a.1 : K)))
      ⊆ Set.range g := by
    rintro ⟨a, haI, ham⟩ ha
    rw [Function.mem_support] at ha
    have ha0 : a ≠ 0 := by rintro rfl; exact ha (by simpa using hF0)
    have haK : (a : K) ≠ 0 := by simpa using ha0
    have hpos : IsTotallyPositive (a : K) := by
      by_contra hn
      have h := hsum s (a : K) haK
      rw [if_neg hn] at h
      have := congrFun ((hasSum_zero_iff_of_nonneg fun u => hnn _ _).1 h) 1
      exact ha (by simpa using this)
    have hcd : c * (principalIdeal (a : K) * c⁻¹) ∈ rayIdeals m := by
      rw [mul_comm c, inv_mul_cancel_right]
      exact principalIdeal_coe_mem_rayIdeals ha0 ham hpos
    let d : {d : IdealGroup K // IsIntegralIdeal d ∧ c * d ∈ rayIdeals m} := ⟨_, (hI a ha0).2 haI, hcd⟩
    have hAK : (A d : K) ≠ 0 := by simpa using hA0 d
    have hpd : principalIdeal (A d : K) = principalIdeal (a : K) := by
      rw [hAd]; exact (mul_comm _ _).trans (inv_mul_cancel_right _ _)
    have h1 : principalIdeal ((a : K) / A d) = 1 := by
      apply mul_right_cancel (b := principalIdeal (A d : K))
      rw [← principalIdeal_mul _ _ (div_ne_zero haK hAK) hAK, div_mul_cancel₀ _ hAK, hpd, one_mul]
    obtain ⟨w, hw⟩ := (principalIdeal_eq_one_iff _ (div_ne_zero haK hAK)).1 h1
    have hwa : a = (w : 𝓞 K) * A d := by
      apply RingOfIntegers.coe_injective
      change (a : K) = (((w : 𝓞 K) * A d : 𝓞 K) : K)
      exact (by rw [hw, div_mul_cancel₀ _ hAK] : (a : K) = (w : 𝓞 K) * (A d : K)).trans (map_mul _ _ _).symm
    have hwP : w ∈ rayUnits m := by
      refine ⟨?_, fun φ => ?_⟩
      · rw [show (w : 𝓞 K) - 1 = (a - 1) - w * (A d - 1) by rw [hwa]; ring]
        exact m.sub_mem ham (m.mul_mem_left _ (hA1 d))
      · rw [hw, map_div₀]; exact div_pos (hpos φ) (hAp d φ)
    let q : ↥(rayUnits m) ⧸ U' := QuotientGroup.mk ⟨w, hwP⟩
    have hu : q.out⁻¹ * (⟨w, hwP⟩ : ↥(rayUnits m)) ∈ U' := QuotientGroup.eq.1 (QuotientGroup.out_eq' q)
    refine ⟨(d, q, ⟨_, hu⟩), Subtype.ext ?_⟩
    simp only [g]
    rw [mul_inv_cancel_left, hwa]
  rw [← hg.tsum_eq hsupp]
  have hsg := hS.comp_injective hg
  have exists_place_above₆ : ∀ (d : {d : IdealGroup K // IsIntegralIdeal d ∧ c * d ∈ rayIdeals m}) (q : ↥(rayUnits m) ⧸ U'),
      HasSum (fun u : U' => F s (mixedEmbedding K ((g (d, q, u)).1 : K)))
        (idealAbsNorm c ^ (-s) * idealAbsNorm d.1 ^ (-s)) := by
    intro d q
    have hq := (q.out : ↥(rayUnits m)).2
    have ha0 : ((((q.out : ↥(rayUnits m)) : (𝓞 K)ˣ) : 𝓞 K) * A d) ≠ 0 := mul_ne_zero (Units.ne_zero _) (hA0 d)
    have hp : IsTotallyPositive (((((q.out : ↥(rayUnits m)) : (𝓞 K)ˣ) : 𝓞 K) * A d : 𝓞 K) : K) := fun φ => by
      rw [RingOfIntegers.val, map_mul, map_mul]
      exact mul_pos (hq.2 φ) (hAp d φ)
    have h := hsum s (((((q.out : ↥(rayUnits m)) : (𝓞 K)ˣ) : 𝓞 K) * A d : 𝓞 K) : K) (by exact_mod_cast ha0)
    rw [if_pos hp, ← idealAbsNorm_principalIdeal_coe _ ha0, RingOfIntegers.coe_eq_algebraMap (_ * _), map_mul, principalIdeal_mul _ _ (by simp) (by simpa using hA0 d),
      (principalIdeal_eq_one_iff _ (by simp)).2 ⟨_, rfl⟩, one_mul, hAd, idealAbsNorm_mul,
      Real.mul_rpow (idealAbsNorm_pos _).le (idealAbsNorm_pos _).le] at h
    rw [← (Subgroup.subgroupOfEquivOfLe hUP).toEquiv.hasSum_iff] at h
    convert h using 1
    funext u
    simp [g, mul_comm, mul_left_comm]
  have hT : ∀ d, ∑' p : (↥(rayUnits m) ⧸ U') × U', F s (mixedEmbedding K ((g (d, p)).1 : K)) =
      (U.relIndex (rayUnits m) : ℝ) * idealAbsNorm c ^ (-s) * idealAbsNorm d.1 ^ (-s) := by
    intro d
    have hs' := hsg.comp_injective (i := fun p => (d, p)) (Prod.mk_right_injective d)
    rw [Summable.tsum_prod' (f := fun p => F s (mixedEmbedding K ((g (d, p)).1 : K))) hs' fun q => (exists_place_above₆ d q).summable]
    simp_rw [fun q => (exists_place_above₆ d q).tsum_eq]
    rw [tsum_const, nsmul_eq_mul, mul_assoc]
    rfl
  rw [rayClassZeta, ← tsum_mul_left, Summable.tsum_prod (f := fun p => F s (mixedEmbedding K ((g p).1 : K))) hsg]
  exact tsum_congr hT

section
open NumberField.InfinitePlace

theorem exists_tendsto_rayClassZeta_sub (m : Ideal (𝓞 K)) (hm : m ≠ ⊥)
    (U : Subgroup (𝓞 K)ˣ) (hU : U.index ≠ 0) (hUP : U ≤ rayUnits m)
    (F : ℝ → mixedEmbedding.mixedSpace K → ℝ) (hnn : ∀ s x, 0 ≤ F s x)
    (hhom : ∀ (s t : ℝ) (x : mixedEmbedding.mixedSpace K), 0 < t → F s (t • x) = t ^ (-((Module.finrank ℝ (mixedEmbedding.mixedSpace K) : ℝ) * s)) * F s x)
    (hsum : ∀ (s : ℝ) (a : K), a ≠ 0 → HasSum (fun u : U => F s (mixedEmbedding K (((u.1 : 𝓞 K) : K) * a)))
      (if IsTotallyPositive a then |(Algebra.norm ℚ a : ℝ)| ^ (-s) else 0))
    (I₀ : ℝ → ℝ) (κ : ℝ) (hκ : Tendsto (fun s => (s - 1) * I₀ s) (𝓝[>] 1) (𝓝 κ))
    (hlat : ∀ (Λ : Submodule ℤ (mixedEmbedding.mixedSpace K)) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
        (x₀ : mixedEmbedding.mixedSpace K),
        (∀ s ∈ Set.Ioo (1 : ℝ) 2, Summable fun a : Λ => F s (x₀ + a)) ∧
        ∃ D : ℝ, Tendsto (fun s => (∑' a : Λ, F s (x₀ + a)) - I₀ s / ZLattice.covolume Λ) (𝓝[>] 1) (𝓝 D))
    (c : IdealGroup K) (hcm : c ∈ coprimeIdeals m) (hc : IsIntegralIdeal c) :
    ∃ l, Tendsto (fun s => rayClassZeta m c s -
      I₀ s / ((U.relIndex (rayUnits m) : ℝ) * (Ideal.absNorm m * ((2⁻¹) ^ nrComplexPlaces K * √|discr K|))))
      (𝓝[>] 1) (𝓝 l) := by
  obtain ⟨I, hI0, hord, hnmI, hI⟩ := IsIntegralIdeal.exists_ideal c hc
  have hcop := sup_eq_top_of_mem_coprimeIdeals m hm c hcm I fun v => by rw [untopD_emultiplicity_eq_multiplicity v hI0, hord]
  obtain ⟨x₀, hx₀, y, hy, hxy⟩ := Submodule.mem_sup.1 (hcop.symm ▸ Submodule.mem_top : (1 : 𝓞 K) ∈ I ⊔ m)
  have hx₁ : x₀ - 1 ∈ m := by
    rw [← hxy, sub_add_cancel_left]; exact m.neg_mem hy
  have hIm : I * m ≠ 0 := mul_ne_zero hI0 hm
  let J : (FractionalIdeal (𝓞 K)⁰ K)ˣ := FractionalIdeal.mk0 K ⟨I * m, mem_nonZeroDivisors_of_ne_zero hIm⟩
  let Λ := mixedEmbedding.idealLattice K J
  have hmem : ∀ x : mixedEmbedding.mixedSpace K, x ∈ Λ ↔ ∃ b ∈ I * m, mixedEmbedding K (b : K) = x := by
    intro x
    refine (mixedEmbedding.mem_idealLattice K J).trans ⟨?_, ?_⟩
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨b, hb, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 hz
      exact ⟨b, hb, rfl⟩
    · rintro ⟨b, hb, rfl⟩
      exact ⟨b, (FractionalIdeal.mem_coeIdeal _).2 ⟨b, hb, rfl⟩, rfl⟩
  let φ : {a : 𝓞 K // a ∈ I ∧ a - 1 ∈ m} → Λ := fun a => ⟨mixedEmbedding K ((a.1 - x₀ : 𝓞 K) : K),
    (hmem _).2 ⟨_, by
      rw [Ideal.mul_eq_inf_of_coprime hcop]
      exact ⟨I.sub_mem a.2.1 hx₀, by simpa using m.sub_mem a.2.2 hx₁⟩, rfl⟩⟩
  have hφ : Function.Bijective φ := by
    refine ⟨fun a b h => ?_, fun x => ?_⟩
    · have h1 := RingOfIntegers.coe_injective ((mixedEmbedding K).injective (congrArg Subtype.val h))
      exact Subtype.ext (sub_left_injective h1)
    · obtain ⟨b, hb, hbx⟩ := (hmem x.1).1 x.2
      rw [Ideal.mul_eq_inf_of_coprime hcop] at hb
      refine ⟨⟨x₀ + b, I.add_mem hx₀ hb.1, ?_⟩, Subtype.ext ?_⟩
      · rw [add_sub_right_comm]; exact m.add_mem hx₁ hb.2
      · simpa [φ] using hbx
  let e := Equiv.ofBijective φ hφ
  obtain ⟨hS, D, hD⟩ := hlat Λ (mixedEmbedding K (x₀ : K))
  have he : ∀ (s : ℝ) a, F s (mixedEmbedding K (x₀ : K) + (e a : mixedEmbedding.mixedSpace K)) = F s (mixedEmbedding K (a.1 : K)) := by
    intro s a
    simp [e, φ]
  have hcov : ZLattice.covolume Λ = idealAbsNorm c * (Ideal.absNorm m * ((2⁻¹) ^ nrComplexPlaces K * √|discr K|)) := by
    rw [mixedEmbedding.covolume_idealLattice, FractionalIdeal.coe_mk0, FractionalIdeal.coeIdeal_absNorm, map_mul, hnmI]
    push_cast
    ring
  set κ₀ : ℝ := Ideal.absNorm m * ((2⁻¹) ^ nrComplexPlaces K * √|discr K|)
  set j : ℝ := ((U.relIndex (rayUnits m) : ℕ) : ℝ)
  have hj : 0 < j := by
    have : U.relIndex (rayUnits m) ≠ 0 := fun h0 =>
      hU (Nat.eq_zero_of_zero_dvd (h0 ▸ Subgroup.relIndex_dvd_index_of_normal U (rayUnits m)))
    exact Nat.cast_pos.2 (Nat.pos_of_ne_zero this)
  have hb := idealAbsNorm_pos c
  obtain ⟨l, hl⟩ := exists_tendsto_mul_rpow_sub_one I₀ κ hκ (idealAbsNorm c) hb
  have h1 : Tendsto (fun s : ℝ => idealAbsNorm c ^ s / j) (𝓝[>] 1) (𝓝 (idealAbsNorm c ^ (1 : ℝ) / j)) :=
    ((Real.continuous_const_rpow hb.ne').tendsto 1 |>.mono_left nhdsWithin_le_nhds).div_const j
  refine ⟨_, ((h1.mul hD).add (hl.div_const (j * κ₀))).congr' ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (show (1 : ℝ) < 2 by norm_num)] with s hs
  have hsum' : Summable fun a : {a : 𝓞 K // a ∈ I ∧ a - 1 ∈ m} => F s (mixedEmbedding K (a.1 : K)) :=
    ((e.summable_iff).2 (hS s hs)).congr (he s)
  have hcount := tsum_coset_eq_relIndex_mul_tsum m hm c hc I hI U hU hUP F hnn hsum s (apply_zero_eq_zero_of_homogeneous F hhom s (by linarith [hs.1])) hsum'
  rw [← tsum_congr (he s), e.tsum_eq (fun a => F s (mixedEmbedding K (x₀ : K) + (a : mixedEmbedding.mixedSpace K)))] at hcount
  rw [hcount, hcov]
  rw [Real.rpow_sub hb, Real.rpow_one, Real.rpow_neg hb.le]
  have : idealAbsNorm c ^ s ≠ 0 := (Real.rpow_pos_of_pos hb s).ne'
  field_simp
  ring

end

def rayClassSigmaEquiv (m : Ideal (𝓞 K)) (c : RayClassGroup m → IdealGroup K) (hcm : ∀ q, c q ∈ coprimeIdeals m)
    (hc : ∀ q, (QuotientGroup.mk ⟨c q, hcm q⟩ : RayClassGroup m) = q⁻¹) :
    (Σ q : RayClassGroup m, {d : IdealGroup K // IsIntegralIdeal d ∧ c q * d ∈ rayIdeals m}) ≃ {d : IdealGroup K // d ∈ coprimeIdeals m ∧ IsIntegralIdeal d} :=
  Equiv.ofBijective (fun p => ⟨p.2.1, by
      have := mul_mem (inv_mem (hcm p.1)) (rayIdeals_le_coprimeIdeals m p.2.2.2)
      rwa [inv_mul_cancel_left] at this, p.2.2.1⟩) <| by
    have key : ∀ q d (hd : d ∈ coprimeIdeals m), c q * d ∈ rayIdeals m ↔ (QuotientGroup.mk ⟨d, hd⟩ : RayClassGroup m) = q := by
      intro q d hd
      have h1 : c q * d ∈ rayIdeals m ↔ (⟨c q, hcm q⟩ * ⟨d, hd⟩ : ↥(coprimeIdeals m)) ∈ (rayIdeals m).subgroupOf (coprimeIdeals m) := by
        rw [Subgroup.mem_subgroupOf]; rfl
      rw [h1, ← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, hc, inv_mul_eq_one, eq_comm]
    refine ⟨?_, fun d => ⟨⟨QuotientGroup.mk ⟨d.1, d.2.1⟩, d.1, d.2.2, (key _ _ d.2.1).2 rfl⟩, rfl⟩⟩
    rintro ⟨q, d, hd⟩ ⟨q', d', hd'⟩ h
    obtain rfl : d = d' := congrArg Subtype.val h
    have hI : d ∈ coprimeIdeals m := by
      have := mul_mem (inv_mem (hcm q)) (rayIdeals_le_coprimeIdeals m hd.2)
      rwa [inv_mul_cancel_left] at this
    obtain rfl : q = q' := ((key q d hI).1 hd.2).symm.trans ((key q' d hI).1 hd'.2)
    rfl

theorem rayLSeries_eq_sum_rayClassZeta (m : Ideal (𝓞 K)) [Fintype (RayClassGroup m)] (χ : NonzeroPrime K → ℂˣ) (ψ : RayClassGroup m →* ℂˣ)
    (hψ : ∀ d (hd : d ∈ coprimeIdeals m), ψ (QuotientGroup.mk ⟨d, hd⟩) = idealLift χ d)
    (c : RayClassGroup m → IdealGroup K) (hcm : ∀ q, c q ∈ coprimeIdeals m)
    (hc : ∀ q, (QuotientGroup.mk ⟨c q, hcm q⟩ : RayClassGroup m) = q⁻¹) (s : ℝ) (hs : 1 < s) :
    rayLSeries m χ s = ∑ q : RayClassGroup m, (ψ q : ℂ) * (rayClassZeta m (c q) s : ℂ) := by
  let e := rayClassSigmaEquiv m c hcm hc
  have hsm : ∀ q, Summable fun d : {d : IdealGroup K // IsIntegralIdeal d ∧ c q * d ∈ rayIdeals m} => idealAbsNorm d.1 ^ (-s) := fun q => by
    have hi : Function.Injective (fun d : {d : IdealGroup K // IsIntegralIdeal d ∧ c q * d ∈ rayIdeals m} => (⟨d.1, d.2.1⟩ : {d : IdealGroup K // IsIntegralIdeal d})) := by
      intro a b h
      apply Subtype.ext
      exact congrArg (fun x : {d : IdealGroup K // IsIntegralIdeal d} => x.1) h
    exact ((summable_idealAbsNorm_rpow (K := K) s hs).comp_injective hi).congr fun d => rfl
  have hval : ∀ (q : RayClassGroup m) (d : {d : IdealGroup K // IsIntegralIdeal d ∧ c q * d ∈ rayIdeals m}), idealLift χ (e ⟨q, d⟩).1 = ψ q := by
    intro q d
    have h1 : ψ (QuotientGroup.mk ⟨c q * d.1, rayIdeals_le_coprimeIdeals m d.2.2⟩) = 1 := by
      rw [(QuotientGroup.eq_one_iff _).2 (Subgroup.mem_subgroupOf.2 d.2.2), map_one]
    rw [hψ, map_mul, ← hψ _ (hcm q), hc, map_inv, inv_mul_eq_one] at h1
    exact h1.symm
  unfold rayLSeries
  rw [← e.tsum_eq, Summable.tsum_sigma']
  · rw [tsum_fintype]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp_rw [hval]
    rw [tsum_mul_left, rayClassZeta, Complex.ofReal_tsum]
    rfl
  · intro q
    simp_rw [hval]
    exact ((Complex.summable_ofReal.2 (hsm q))).mul_left _
  · have h : Summable fun p : Σ q : RayClassGroup m, {d : IdealGroup K // IsIntegralIdeal d ∧ c q * d ∈ rayIdeals m} =>
        ‖((idealLift χ (e p).1 : ℂˣ) : ℂ) * ((idealAbsNorm (e p).1 ^ (-s) : ℝ) : ℂ)‖ := by
      rw [summable_sigma_of_nonneg fun _ => norm_nonneg _]
      refine ⟨fun q => ?_, Summable.of_finite⟩
      simp_rw [hval]
      exact (((Complex.summable_ofReal.2 (hsm q))).mul_left _).norm
    exact h.of_norm

theorem exists_tendsto_rayLSeries (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) (χ : NonzeroPrime K → ℂˣ) (h : IsRayCharacter m χ) (hne : ¬ coprimeIdeals m ≤ (idealLift χ).ker) :
    ∃ l : ℂ, Tendsto (rayLSeries m χ) (𝓝[>] 1) (𝓝 l) := by
  obtain ⟨hN, hw⟩ := units_pow_sub_one_mem m hm
  obtain ⟨U, hU, hUw, F, hF, hnn, hsum⟩ := exists_unit_partition (K := K) _ hN
  have hUP : U ≤ rayUnits m := fun u hu => by
    obtain ⟨w, rfl⟩ := hUw u hu
    exact ⟨hw w, (realCoordsPos_mixedEmbedding_iff _).1 (mixedEmbedding_units_pow_fst_pos w (even_two_mul _))⟩
  have hn : 0 < Module.finrank ℝ (mixedEmbedding.mixedSpace K) := by
    rw [mixedEmbedding.finrank]; exact Module.finrank_pos
  obtain ⟨I₀, ⟨κ, hκ⟩, hlat⟩ := exists_tendsto_tsum_sub_div_covolume (volume : Measure (mixedEmbedding.mixedSpace K)) hn F hF
  have : ((rayIdeals m).subgroupOf (coprimeIdeals m)).FiniteIndex := ⟨relIndex_rayIdeals_ne_zero m hm⟩
  let _ : Fintype (RayClassGroup m) := Fintype.ofFinite _
  let ψ : RayClassGroup m →* ℂˣ := QuotientGroup.lift _ ((idealLift χ).comp (coprimeIdeals m).subtype) fun x hx => by
    exact h (Subgroup.mem_subgroupOf.1 hx)
  have hψ : ∀ d (hd : d ∈ coprimeIdeals m), ψ (QuotientGroup.mk ⟨d, hd⟩) = idealLift χ d := fun d hd => rfl
  have hψ0 : ∑ q : RayClassGroup m, (ψ q : ℂ) = 0 := by
    refine sum_hom_units_eq_zero ((Units.coeHom ℂ).comp ψ) fun h1 => hne fun d hd => ?_
    have h2 := DFunLike.congr_fun h1 (QuotientGroup.mk ⟨d, hd⟩)
    simp only [MonoidHom.comp_apply, MonoidHom.one_apply, Units.coeHom_apply] at h2
    rw [MonoidHom.mem_ker, ← hψ d hd]
    exact Units.ext h2
  have hrep : ∀ q : RayClassGroup m, ∃ c : IdealGroup K, ∃ hcm : c ∈ coprimeIdeals m,
      IsIntegralIdeal c ∧ (QuotientGroup.mk ⟨c, hcm⟩ : RayClassGroup m) = q⁻¹ := by
    intro q
    obtain ⟨⟨d, hd⟩, hdq⟩ := QuotientGroup.mk_surjective q⁻¹
    obtain ⟨c, hcm, hce, hcd⟩ := exists_isIntegralIdeal_inv_mul_mem_rayIdeals m hm d hd
    refine ⟨c, hcm, hce, ?_⟩
    rw [← hdq, eq_comm, QuotientGroup.eq, Subgroup.mem_subgroupOf]
    exact hcd
  choose c hcm hce hc using hrep
  choose l hl using fun q => exists_tendsto_rayClassZeta_sub m hm U hU hUP F hnn hF.1 hsum I₀ κ hκ hlat (c q) (hcm q) (hce q)
  refine ⟨∑ q : RayClassGroup m, (ψ q : ℂ) * (l q : ℂ), (tendsto_finsetSum _ fun q _ =>
    ((Complex.continuous_ofReal.tendsto _).comp (hl q)).const_mul (ψ q : ℂ)).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [rayLSeries_eq_sum_rayClassZeta m χ ψ hψ c hcm hc s hs]
  simp only [Function.comp_def, Complex.ofReal_sub, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hψ0,
    zero_mul, sub_zero]

end ClassFieldTheory
