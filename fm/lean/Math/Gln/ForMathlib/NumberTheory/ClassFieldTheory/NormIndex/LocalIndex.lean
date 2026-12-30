import Gln.ForMathlib.GroupTheory.HerbrandQuotient.Quotient
import Gln.ForMathlib.NumberTheory.ClassFieldTheory.NormIndex.CyclicAction
import Gln.ForMathlib.NumberTheory.ClassFieldTheory.NormIndex.NormalBasisGroup
import Gln.ForMathlib.NumberTheory.ClassFieldTheory.NormIndex.RamifiedPlaces
import Gln.ForMathlib.NumberTheory.ClassFieldTheory.RayClassGroup
import Gln.ForMathlib.NumberTheory.ClassFieldTheory.SUnits

noncomputable section
namespace ClassFieldTheory
open NumberField AlgebraicNumberTheory HerbrandQuotient
open scoped Classical

set_option linter.unusedSectionVars false

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

def integralAtNat (L : Type) [Field L] [NumberField L] (c : ℕ) : Subring L where
  carrier := Set.integer {w : NonzeroPrime L | (c : 𝓞 L) ∉ w.asIdeal} L
  mul_mem' := mul_mem
  one_mem' := one_mem _
  add_mem' := add_mem
  zero_mem' := zero_mem _
  neg_mem' := neg_mem

theorem mem_integralAtNat {c : ℕ} {x : L} :
    x ∈ integralAtNat L c ↔ ∀ w : NonzeroPrime L, (c : 𝓞 L) ∈ w.asIdeal → w.valuation L x ≤ 1 :=
  forall_congr' fun _ => imp_congr_left not_not

theorem apply_mem_integralAtNat (c : ℕ) (τ : Gal(L/K)) (s : L) (hs : s ∈ integralAtNat L c) : τ s ∈ integralAtNat L c := by
  rw [mem_integralAtNat] at hs ⊢
  intro w hw
  obtain ⟨w', h1, h2⟩ := exists_valuation_gal_apply_eq w τ
  refine h2 s ▸ hs w' ?_
  rw [← map_natCast (algebraMap (𝓞 K) (𝓞 L))] at hw ⊢
  exact (h1.symm ▸ hw : (c : 𝓞 K) ∈ (w'.under (𝓞 K)).asIdeal)

theorem mem_integralAtNat_of_isIntegral (c : ℕ) (x : L) (hx : IsIntegral ℤ x) : x ∈ integralAtNat L c :=
  fun w _ => w.valuation_le_one (K := L) (⟨x, hx⟩ : 𝓞 L)

theorem valuation_one_add_natCast_mul (c : ℕ) (s : L) (hs : s ∈ integralAtNat L c) (w : NonzeroPrime L) (hw : (c : 𝓞 L) ∈ w.asIdeal) :
    w.valuation L (1 + c * s) = 1 := by
  apply Valuation.map_one_add_of_lt
  have h1 : w.valuation L (c : L) < 1 := by
    have := (w.valuation_lt_one_iff_mem (K := L) (c : 𝓞 L)).mpr hw
    simpa using this
  rw [map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right' (mem_integralAtNat.1 hs w hw)) h1

theorem div_mem_integralAtNat_of_congOneMod (c : ℕ) (hc : 0 < c) (x : L) (hx : CongOneMod (Ideal.span {(c : 𝓞 L) ^ 3}) x) :
    (x - 1) / (c : L) ^ 3 ∈ integralAtNat L c := by
  refine mem_integralAtNat.2 fun w hw => ?_
  have hc0 : (c : 𝓞 L) ^ 3 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hc.ne')
  have h1 := (congOneMod_iff_multiplicity (by simpa using hc0) x).1 hx w (by
    rw [Ideal.dvd_span_singleton]; exact w.asIdeal.pow_mem_of_mem hw 3 (by norm_num))
  rw [← w.intValuation_eq_exp_neg_multiplicity hc0, ← w.valuation_of_algebraMap (K := L)] at h1
  have h2 : (algebraMap (𝓞 L) L ((c : 𝓞 L) ^ 3)) = (c : L) ^ 3 := by simp
  rw [map_div₀]
  apply div_le_one_of_le₀ _ zero_le
  rw [← h2]
  exact h1

theorem exists_subgroup_invariant_classes_descend [IsGalois K L] (σ : Gal(L/K)) (hσ : ∀ τ : Gal(L/K), τ ∈ Subgroup.zpowers σ) :
    ∃ c₀ : ℕ, 0 < c₀ ∧ ∀ c : ℕ, 0 < c → c₀ ∣ c → ∃ A : Subgroup Lˣ,
      (∀ x ∈ A, galUnits σ x ∈ A) ∧
      (∀ x ∈ A, ∀ w : NonzeroPrime L, w.asIdeal ∣ Ideal.span {(c : 𝓞 L)} → w.valuation L (x : L) = 1) ∧
      (∀ x : Lˣ, CongOneMod (Ideal.span {(c : 𝓞 L) ^ 3}) (x : L) → x ∈ A) ∧
      (∀ x : Lˣ, galUnits σ x / x ∈ A → ∃ z : Kˣ, x / unitsAlgebraMap K L z ∈ A) := by
  obtain ⟨θ, θ', h1, hexp⟩ := exists_normalBasis_trace_eq_one (K := K) (L := L)
  obtain ⟨d, hd, hdθ, hdθ'⟩ := exists_nat_mul_isIntegral_pair θ θ'
  refine ⟨d ^ 3, pow_pos hd 3, ?_⟩
  rintro c hc ⟨f, hf⟩
  by_cases hw : ∃ w : NonzeroPrime L, (c : 𝓞 L) ∈ w.asIdeal
  swap
  · refine ⟨⊤, fun _ _ => trivial, fun x _ w h => ?_, fun _ _ => trivial, fun _ _ => ⟨1, trivial⟩⟩
    exact absurd ⟨w, Ideal.dvd_span_singleton.mp h⟩ hw
  obtain ⟨w₀, hw₀⟩ := hw
  have hcL : (d : L) ^ 3 * f = c := by rw [hf]; push_cast; rfl
  have hc0 : (c : L) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  have h : NormalBasisData (integralAtNat L c) (Algebra.traceForm K L θ') θ d f :=
    { stab := apply_mem_integralAtNat c
      d0 := Nat.cast_ne_zero.mpr hd.ne'
      f0 := right_ne_zero_of_mul (hcL ▸ hc0)
      inv := fun s hs => by
        rw [hcL]
        refine ⟨(1 + c * s)⁻¹, mem_integralAtNat.2 fun w hw => ?_, mul_inv_cancel₀ fun h0 => ?_⟩
        · rw [map_inv₀, valuation_one_add_natCast_mul c s hs w hw, inv_one]
        · have := valuation_one_add_natCast_mul c s hs w₀ hw₀
          rw [h0, map_zero] at this
          exact zero_ne_one this
      one := by simpa using h1
      exp := hexp
      dθ := mem_integralAtNat_of_isIntegral c _ hdθ
      dε := fun s hs => by
        rw [Algebra.traceForm_apply, trace_eq_sum_automorphisms, Finset.mul_sum]
        refine Subring.sum_mem _ fun τ _ => ?_
        have := apply_mem_integralAtNat c τ _ ((integralAtNat L c).mul_mem (mem_integralAtNat_of_isIntegral c _ hdθ') hs)
        rwa [mul_assoc, map_mul, map_natCast] at this }
  refine ⟨h.unitGroup, fun x hx => h.map_mem_unitGroup σ hx, fun x hx w hw => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨s, hs, hx⟩ := h.exists_eq_one_add_of_mem_unitGroup hx
    rw [hx, hcL]
    exact valuation_one_add_natCast_mul c s hs w (Ideal.dvd_span_singleton.mp hw)
  · refine h.mem_unitGroup_of_eq_one_add (div_mem_integralAtNat_of_congOneMod c hc _ hx) ?_
    rw [hcL]
    field_simp
    ring
  · exact h.exists_div_mem_unitGroup x (map_div_mem_of_generator σ hσ (fun x hx => h.map_mem_unitGroup σ hx) x hx)

theorem extendIdeal_span_natCast_cube (c : ℕ) :
    extendIdeal L (Ideal.span {(c : 𝓞 K) ^ 3}) = Ideal.span {(c : 𝓞 L) ^ 3} := by
  rw [extendIdeal, Ideal.map_span, Set.image_singleton, map_pow, map_natCast]

theorem congOneMod_algebraMap_cube (c : ℕ) (hc : 0 < c) (z : K) (h : CongOneMod (Ideal.span {(c : 𝓞 K) ^ 3}) z) :
    CongOneMod (Ideal.span {(c : 𝓞 L) ^ 3}) (algebraMap K L z) := by
  have hK : (c : 𝓞 K) ^ 3 ≠ 0 := pow_ne_zero 3 (by exact_mod_cast hc.ne')
  have hL : (c : 𝓞 L) ^ 3 ≠ 0 := pow_ne_zero 3 (by exact_mod_cast hc.ne')
  rw [congOneMod_span_singleton_iff _ hK] at h
  rw [congOneMod_span_singleton_iff _ hL]
  intro w hw
  rw [← extendIdeal_span_natCast_cube (K := K) c, dvd_extendIdeal_iff] at hw
  have e : algebraMap K L ((((c : 𝓞 K) ^ 3 : 𝓞 K) : K)) = (((c : 𝓞 L) ^ 3 : 𝓞 L) : L) := by simp
  rw [← map_one (algebraMap K L), ← map_sub, ← e, valuation_algebraMap_eq_under_pow, valuation_algebraMap_eq_under_pow]
  exact pow_le_pow_left₀ zero_le (h _ hw) _

theorem mem_coprimeElements_of_unitsAlgebraMap (m : Ideal (𝓞 K)) (z : Kˣ)
    (h : ∀ w : NonzeroPrime L, w.asIdeal ∣ extendIdeal L m → w.valuation L ((unitsAlgebraMap K L z : Lˣ) : L) = 1) : z ∈ coprimeElements m := by
  refine (mem_coprimeElements m z).2 fun v hv => ?_
  obtain ⟨w, rfl⟩ := exists_under_eq (L := L) v
  have he := h w ((dvd_extendIdeal_iff m w).2 hv)
  change w.valuation L (algebraMap K L (z : K)) = 1 at he
  rw [valuation_algebraMap_eq_under_pow] at he
  have := w.isPrime
  exact (pow_eq_one_iff_of_nonneg zero_le (Ideal.ramificationIdx_pos (q := w.asIdeal) (R := 𝓞 K)).ne').1 he

theorem cardH0_units_quotient_ne_zero_and_le [IsGalois K L] (σ : Gal(L/K)) (hσ : ∀ τ : Gal(L/K), τ ∈ Subgroup.zpowers σ)
    (M : Ideal (𝓞 L)) (hM : M ≠ ⊥) (a : (𝓞 L)ˣ →* (𝓞 L)ˣ)
    (ha : ∀ u, unitsAlgebraMap (𝓞 L) L (a u) = galUnits σ (unitsAlgebraMap (𝓞 L) L u)) (e : sUnits M →* sUnits M)
    (he : ∀ x, (e x : Lˣ) = galUnits σ x) (A : Subgroup Lˣ) (hA1 : A ≤ A.comap (galUnits σ)) (hK1A : rayElements M ≤ A)
    (hA2 : ∀ x ∈ A, ∀ w : NonzeroPrime L, w.asIdeal ∣ M → w.valuation L ((x : Lˣ) : L) = 1) :
    cardH0 (M := Lˣ ⧸ A) (QuotientGroup.map A A (galUnits σ) hA1) (Module.finrank K L) ≠ 0 ∧
    cardH0 e (Module.finrank K L) * cardH1 a (Module.finrank K L) ≤ cardH1 e (Module.finrank K L)
      * cardH0 a (Module.finrank K L) * cardH0 (M := Lˣ ⧸ A) (QuotientGroup.map A A (galUnits σ) hA1) (Module.finrank K L) := by
  have := fg_sUnits M hM
  have : Group.FG (𝓞 L)ˣ := fg_units_ringOfIntegers
  refine cardH0_quotient_ne_zero_and_le _ (sUnits M) A (galUnits σ) (hasPeriod_finrank_of_injective _ Units.val Units.val_injective σ fun _ => rfl) hA1 e he a (unitsAlgebraMap (𝓞 L) L) (Units.map_injective RingOfIntegers.coe_injective) ha ?_ ?_ ?_ ?_
  · exact (sUnits_inf_coprimeElements M).ge.trans inf_le_left
  · exact (inf_le_inf_left _ fun x hx => (mem_coprimeElements M x).2 (hA2 x hx)).trans (sUnits_inf_coprimeElements M).le
  · exact fun h => index_sUnits_sup_rayElements_ne_zero _ hM
      (Nat.eq_zero_of_zero_dvd (h ▸ Subgroup.index_dvd_of_le (sup_le_sup_left hK1A _)))
  · exact fun h => relIndex_rayElements_ne_zero M hM (Subgroup.relIndex_eq_zero_of_le_left hK1A
      (Subgroup.relIndex_eq_zero_of_le_right ((sUnits_inf_coprimeElements M).ge.trans inf_le_right) h))

theorem index_norm_sup_rayElements_ge_of_subgroup [IsGalois K L] (σ : Gal(L/K)) (hσ : ∀ τ : Gal(L/K), τ ∈ Subgroup.zpowers σ)
    (c : ℕ) (hc : 0 < c) (m : Ideal (𝓞 K)) (hm : m = Ideal.span {(c : 𝓞 K) ^ 3}) (hm0 : m ≠ ⊥)
    (a : (𝓞 L)ˣ →* (𝓞 L)ˣ) (ha : ∀ u, (((a u : (𝓞 L)ˣ) : 𝓞 L) : L) = σ ((u : 𝓞 L) : L))
    (e : sUnits (extendIdeal L m) →* sUnits (extendIdeal L m)) (he : ∀ x, (e x : Lˣ) = galUnits σ x)
    (A : Subgroup Lˣ) (hA1 : ∀ x ∈ A, galUnits σ x ∈ A)
    (hA2 : ∀ x ∈ A, ∀ w : NonzeroPrime L, w.asIdeal ∣ Ideal.span {(c : 𝓞 L)} → w.valuation L ((x : Lˣ) : L) = 1)
    (hA3 : ∀ x : Lˣ, CongOneMod (Ideal.span {(c : 𝓞 L) ^ 3}) (x : L) → x ∈ A)
    (hA4 : ∀ x : Lˣ, galUnits σ x / x ∈ A → ∃ z : Kˣ, x / unitsAlgebraMap K L z ∈ A) :
    ((normUnits K L).range ⊔ rayElements m).index ≠ 0 ∧
    2 ^ nrRamifiedPlaces K L * cardH0 e (Module.finrank K L) * cardH1 a (Module.finrank K L) ≤
      ((normUnits K L).range ⊔ rayElements m).index * cardH1 e (Module.finrank K L) * cardH0 a (Module.finrank K L) := by
  have hup : extendIdeal L m = Ideal.span {(c : 𝓞 L) ^ 3} := hm ▸ extendIdeal_span_natCast_cube c
  have hA2' : ∀ x ∈ A, ∀ w : NonzeroPrime L, w.asIdeal ∣ extendIdeal L m → w.valuation L ((x : Lˣ) : L) = 1 :=
    fun x hx w hw => hA2 x hx w ((asIdeal_dvd_span_cube_iff _ w).1 (hup ▸ hw))
  have hK1A : rayElements (extendIdeal L m) ≤ A := (Subgroup.closure_le _).2 fun x hx => hA3 x (hup ▸ hx.1)
  obtain ⟨hb0, hle1⟩ := cardH0_units_quotient_ne_zero_and_le σ hσ _ (extendIdeal_ne_bot m hm0) a (fun u => Units.ext (ha u)) e he A hA1 hK1A hA2'
  have hidx := index_range_sup_comap_eq_cardH0 (unitsAlgebraMap K L) (normUnits K L) (galUnits σ) _ A hA1 (fun z => Units.ext (σ.commutes _))
    (unitsAlgebraMap_normUnits σ hσ) hA4
  have hK1K : rayElements m ≤ A.comap (unitsAlgebraMap K L) :=
    (Subgroup.closure_le _).2 fun z hz => hA3 _ (congOneMod_algebraMap_cube c hc _ (hm ▸ hz.1))
  have hle : (normUnits K L).range ⊔ rayElements m ≤ (normUnits K L).range ⊔ A.comap (unitsAlgebraMap K L) := sup_le_sup_left hK1K _
  have hrel : ((normUnits K L).range ⊔ rayElements m).relIndex ((normUnits K L).range ⊔ A.comap (unitsAlgebraMap K L)) ≠ 0 := by
    rw [show (normUnits K L).range ⊔ A.comap (unitsAlgebraMap K L) = A.comap (unitsAlgebraMap K L) ⊔ ((normUnits K L).range ⊔ rayElements m) by
      rw [sup_left_comm, sup_eq_left.2 hK1K], Subgroup.relIndex_sup_right]
    intro h
    refine relIndex_rayElements_ne_zero m hm0 (Subgroup.relIndex_eq_zero_of_le_right ?_
      (Subgroup.relIndex_eq_zero_of_le_left le_sup_right h))
    exact fun z hz => mem_coprimeElements_of_unitsAlgebraMap m z fun w hw => hA2' _ hz w hw
  have hdvd : 2 ^ nrRamifiedPlaces K L ∣
      ((normUnits K L).range ⊔ rayElements m).relIndex ((normUnits K L).range ⊔ A.comap (unitsAlgebraMap K L)) := by
    have hker : (normUnits K L).range ⊔ rayElements m ≤ (ramifiedSigns K L).ker := sup_le (by
      rintro _ ⟨x, rfl⟩
      exact ramifiedSigns_normUnits x) (rayElements_le_ker_ramifiedSigns m)
    refine dvd_trans ?_ (Subgroup.relIndex_dvd_of_le_left _ hker)
    rw [Subgroup.relIndex_ker, ← card_ramifiedPlace_fun_units_int]
    refine dvd_of_eq ?_
    rw [show ((normUnits K L).range ⊔ A.comap (unitsAlgebraMap K L)).map (ramifiedSigns K L) = ⊤ from eq_top_iff.2 fun t _ => ?_,
      Subgroup.card_top]
    obtain ⟨z, hz, hzt⟩ := exists_congOneMod_ramifiedSigns_eq c hc t
    exact ⟨z, Subgroup.mem_sup_right (hA3 _ (congOneMod_algebraMap_cube c hc _ hz)), hzt⟩
  rw [← Subgroup.relIndex_mul_index hle, hidx]
  refine ⟨mul_ne_zero hrel hb0, ?_⟩
  calc 2 ^ nrRamifiedPlaces K L * cardH0 e (Module.finrank K L) * cardH1 a (Module.finrank K L)
      ≤ _ * (cardH1 e (Module.finrank K L) * cardH0 a (Module.finrank K L) * cardH0 _ (Module.finrank K L)) := by
        rw [mul_assoc]
        exact Nat.mul_le_mul (Nat.le_of_dvd (Nat.pos_of_ne_zero hrel) hdvd) hle1
    _ = _ := by ring

theorem index_norm_sup_rayElements_ge [IsGalois K L] (σ : Gal(L/K)) (hσ : ∀ τ : Gal(L/K), τ ∈ Subgroup.zpowers σ) :
    ∃ c₀ : ℕ, 0 < c₀ ∧ ∀ c : ℕ, 0 < c → c₀ ∣ c → ∀ m : Ideal (𝓞 K), m = Ideal.span {(c : 𝓞 K) ^ 3} →
    ∀ (a : (𝓞 L)ˣ →* (𝓞 L)ˣ) (_ : ∀ u, (((a u : (𝓞 L)ˣ) : 𝓞 L) : L) = σ ((u : 𝓞 L) : L))
      (e : sUnits (extendIdeal L m) →* sUnits (extendIdeal L m)) (_ : ∀ x, (e x : Lˣ) = galUnits σ x),
      ((normUnits K L).range ⊔ rayElements m).index ≠ 0 ∧
      2 ^ nrRamifiedPlaces K L * cardH0 e (Module.finrank K L) * cardH1 a (Module.finrank K L) ≤
        ((normUnits K L).range ⊔ rayElements m).index * cardH1 e (Module.finrank K L) * cardH0 a (Module.finrank K L) := by
  obtain ⟨c₀, hc₀, H⟩ := exists_subgroup_invariant_classes_descend σ hσ
  refine ⟨c₀, hc₀, fun c hc hcd m hm a ha e he => ?_⟩
  obtain ⟨A, hA1, hA2, hA3, hA4⟩ := H c hc hcd
  have hK : (c : 𝓞 K) ^ 3 ≠ 0 := pow_ne_zero 3 (by exact_mod_cast hc.ne')
  have hm0 : m ≠ ⊥ := by simpa [hm] using hK
  exact index_norm_sup_rayElements_ge_of_subgroup σ hσ c hc m hm hm0 a ha e he A hA1 hA2 hA3 hA4

end ClassFieldTheory
