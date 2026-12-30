import Gln.ForMathlib.NumberTheory.ClassFieldTheory.NormGroup
import Gln.ForMathlib.NumberTheory.ClassFieldTheory.NormIndex.LocalIndex
import Gln.ForMathlib.NumberTheory.ClassFieldTheory.NormIndex.UnitHerbrand

noncomputable section
namespace ClassFieldTheory
open NumberField AlgebraicNumberTheory GroupIndex HerbrandQuotient
open scoped Classical IsMulCommutative

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

theorem normGroup_le_map_principalIdealAway (m : Ideal (𝓞 K)) (hm : m ≠ ⊥)
    (h : ∀ d ∈ coprimeIdeals (extendIdeal L m), ∃ x : L, x ≠ 0 ∧ dropPrimes (extendIdeal L m) (principalIdeal x) = d) :
    normGroup L m ≤ ((normUnits K L).range ⊔ rayElements m).map (principalIdealAway m) := by
  apply sup_le
  · intro d hd
    obtain ⟨x, hx, rfl⟩ := (mem_rayIdeals m hm d).1 hd
    exact ⟨x, Subgroup.mem_sup_right hx, dropPrimes_of_mem_coprimeIdeals m _ (rayIdeals_le_coprimeIdeals m hd)⟩
  · rintro _ ⟨d, hd, rfl⟩
    obtain ⟨x, hx, rfl⟩ := h d hd
    refine ⟨normUnits K L (Units.mk0 x hx), Subgroup.mem_sup_left ⟨_, rfl⟩, ?_⟩
    rw [← dropPrimes_idealNorm, idealNorm_principalIdeal x hx]
    rfl

theorem relIndex_ker_principalIdealAway_le_cardH0 [IsGalois K L] (σ : Gal(L/K)) (hσ : ∀ τ : Gal(L/K), τ ∈ Subgroup.zpowers σ)
    (m : Ideal (𝓞 K)) (e : sUnits (extendIdeal L m) →* sUnits (extendIdeal L m)) (he : ∀ x, (e x : Lˣ) = galUnits σ x)
    (h : cardH0 e (Module.finrank K L) ≠ 0) (H : Subgroup Kˣ) (hH : (normUnits K L).range ≤ H) :
    H.relIndex (principalIdealAway m).ker ≤ cardH0 e (Module.finrank K L) := by
  set i := unitsAlgebraMap K L
  have hinj : Function.Injective i := Units.map_injective (algebraMap K L).injective
  unfold cardH0 at h ⊢
  rw [← Subgroup.relIndex_map_map_of_injective _ _ (sUnits (extendIdeal L m)).subtype_injective] at h ⊢
  rw [← Subgroup.relIndex_map_map_of_injective H _ hinj]
  have h1 : (normMap e (Module.finrank K L)).range.map (sUnits (extendIdeal L m)).subtype ≤ H.map i := by
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    refine ⟨normUnits K L x, hH ⟨_, rfl⟩, ?_⟩
    apply Units.ext
    exact (coe_normMap_eq_norm σ hσ _ e he x).symm
  have h2 : (principalIdealAway m).ker.map i ≤ (diffMap e).ker.map (sUnits (extendIdeal L m)).subtype := by
    rintro _ ⟨x, hx, rfl⟩
    have hx' := (mem_sUnits m x).1 (ker_principalIdealAway_le_sUnits m hx)
    have hs : i x ∈ sUnits (extendIdeal L m) := by
      rw [mem_sUnits]
      intro w hw
      rw [dvd_extendIdeal_iff] at hw
      change w.valuation L (algebraMap K L x) = 1
      rw [valuation_algebraMap_eq_under_pow, hx' _ hw, one_pow]
    refine ⟨⟨i x, hs⟩, ?_, rfl⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker, diffMap_apply, div_eq_one]
    apply Subtype.ext
    rw [he]
    apply Units.ext
    exact σ.commutes (x : K)
  have h3 := Subgroup.relIndex_le_of_le_left h1 h
  have h4 : (H.map i).relIndex ((diffMap e).ker.map (sUnits (extendIdeal L m)).subtype) ≠ 0 :=
    fun h0 => h (Subgroup.relIndex_eq_zero_of_le_left h1 h0)
  exact (Subgroup.relIndex_le_of_le_right h2 h4).trans h3

theorem valuation_pow_apply_eq (σ : Gal(L/K)) (m : Ideal (𝓞 K)) (x : L)
    (hx : ∀ w : NonzeroPrime L, ¬ (w.under (𝓞 K)).asIdeal ∣ m → w.valuation L (σ x) = w.valuation L x) (i : ℕ) :
    ∀ w : NonzeroPrime L, ¬ (w.under (𝓞 K)).asIdeal ∣ m → w.valuation L ((σ ^ i) x) = w.valuation L x := by
  induction i with
  | zero => intro w _; simp
  | succ i ih =>
    intro w hw
    obtain ⟨w', hb, hv⟩ := exists_valuation_gal_apply_eq w σ
    rw [pow_succ', AlgEquiv.mul_apply, hv, ih w' (hb ▸ hw), ← hv, hx w hw]

theorem exists_valuation_algebraMap_eq [IsGalois K L] (σ : Gal(L/K)) (hσ : ∀ τ : Gal(L/K), τ ∈ Subgroup.zpowers σ)
    (m : Ideal (𝓞 K)) (hr : UnramifiedOutside L m)
    (h : ∀ d ∈ coprimeIdeals m, ∃ x : K, x ≠ 0 ∧ dropPrimes m (principalIdeal x) = d) (x : L) (hx0 : x ≠ 0)
    (hx : ∀ w : NonzeroPrime L, ¬ (w.under (𝓞 K)).asIdeal ∣ m → w.valuation L (σ x) = w.valuation L x) :
    ∃ a : K, a ≠ 0 ∧ ∀ w : NonzeroPrime L, ¬ (w.under (𝓞 K)).asIdeal ∣ m →
      w.valuation L (algebraMap K L a) = w.valuation L x := by
  choose s hs using (exists_under_eq : ∀ v : NonzeroPrime K, ∃ w : NonzeroPrime L, w.under (𝓞 K) = v)
  have hinj : Function.Injective s := Function.LeftInverse.injective hs
  let d : IdealGroup K := Multiplicative.ofAdd
    (Finsupp.comapDomain s (Multiplicative.toAdd (principalIdeal x)) hinj.injOn)
  have hd : ∀ v, ord v d = ord (s v) (principalIdeal x) := fun v => rfl
  obtain ⟨a, ha, had⟩ := h _ (dropPrimes_mem_coprimeIdeals m d)
  refine ⟨a, ha, fun w hw => ?_⟩
  have h1 := congrArg (ord (w.under (𝓞 K))) had
  rw [ord_dropPrimes, ord_dropPrimes, if_neg hw, if_neg hw, hd] at h1
  rw [valuation_algebraMap_of_isUnramifiedIn _ (hr _ hw) w rfl, valuation_eq_exp_neg_ord_principalIdeal _ a ha, h1, ← valuation_eq_exp_neg_ord_principalIdeal _ x hx0]
  obtain ⟨τ, hτ'⟩ := exists_gal_smul_eq_of_under_eq (K := K) (hs (w.under (𝓞 K))).symm
  have hτ := hτ' ▸ valuation_gal_smul τ (s (w.under (𝓞 K)))
  obtain ⟨i, rfl⟩ := (Submonoid.mem_powers_iff τ σ).1 (mem_powers_iff_mem_zpowers.2 (hσ τ))
  rw [← hτ, valuation_pow_apply_eq σ m x hx i w hw]

theorem cardH1_sUnits_eq_one [IsGalois K L] [IsCyclic Gal(L/K)] (σ : Gal(L/K))
    (hσ : ∀ τ : Gal(L/K), τ ∈ Subgroup.zpowers σ)
    (m : Ideal (𝓞 K)) (hr : UnramifiedOutside L m)
    (h : ∀ d ∈ coprimeIdeals m, ∃ x : K, x ≠ 0 ∧ dropPrimes m (principalIdeal x) = d)
    (e : sUnits (extendIdeal L m) →* sUnits (extendIdeal L m)) (he : ∀ x, (e x : Lˣ) = galUnits σ x) :
    cardH1 e (Module.finrank K L) = 1 := by
  unfold cardH1
  rw [Subgroup.relIndex_eq_one]
  intro u hu
  have hn := coe_normMap_eq_norm σ hσ _ e he u
  rw [MonoidHom.mem_ker.1 hu] at hn
  have hn' : Algebra.norm K ((u : Lˣ) : L) = 1 := by
    apply (algebraMap K L).injective
    rw [← hn, map_one]
    rfl
  obtain ⟨y, hy⟩ := groupCohomology.exists_div_of_norm_eq_one hσ hn'
  have hu' := (mem_sUnits _ _).1 u.2
  have hy0 : (y : L) ≠ 0 := y.ne_zero
  have hσy : σ (y : L) ≠ 0 := (map_ne_zero σ).2 hy0
  obtain ⟨a, ha, hav⟩ := exists_valuation_algebraMap_eq σ hσ m hr h y hy0 (fun w hw => by
    have := hu' w (by rwa [dvd_extendIdeal_iff])
    rw [← hy, map_div₀, div_eq_one_iff_eq ((Valuation.ne_zero_iff _).2 hσy)] at this
    exact this.symm)
  have ha' : algebraMap K L a ≠ 0 := (map_ne_zero _).2 ha
  have hs : Units.mk0 _ ha' / y ∈ sUnits (extendIdeal L m) := by
    rw [mem_sUnits]
    intro w hw
    rw [dvd_extendIdeal_iff] at hw
    rw [Units.val_div_eq_div_val, Units.val_mk0, map_div₀, hav w hw,
      div_self ((Valuation.ne_zero_iff _).2 hy0)]
  refine ⟨⟨_, hs⟩, ?_⟩
  apply Subtype.ext
  rw [diffMap_apply, Subgroup.coe_div, he]
  apply Units.ext
  rw [Units.val_div_eq_div_val, ← hy]
  change σ ((Units.mk0 _ ha' / y : Lˣ) : L) / ((Units.mk0 _ ha' / y : Lˣ) : L) = _
  rw [Units.val_div_eq_div_val, Units.val_mk0, map_div₀, AlgEquiv.commutes]
  field_simp

theorem exists_finrank_le_relIndex_normGroup [IsGalois K L] [IsCyclic Gal(L/K)] :
    ∃ m₀ : Ideal (𝓞 K), m₀ ≠ ⊥ ∧ ∀ m : Ideal (𝓞 K), m ≠ ⊥ → m₀ ∣ m →
      Module.finrank K L ≤ (normGroup L m).relIndex (coprimeIdeals m) := by
  obtain ⟨σ, hσ⟩ := IsCyclic.exists_generator (α := Gal(L/K))
  obtain ⟨c₀, hc₀, hloc⟩ := index_norm_sup_rayElements_ge σ hσ
  obtain ⟨c₁, hc₁, hK⟩ := exists_forall_dropPrimes_principalIdeal_eq (K := K)
  obtain ⟨c₂, hc₂, hL⟩ := exists_forall_dropPrimes_principalIdeal_eq (K := L)
  obtain ⟨r, hr, hrv⟩ := exists_ideal_dvd_iff_not_isUnramifiedIn (K := K) (L := L)
  have hc₃ : 0 < Ideal.absNorm r := Nat.pos_of_ne_zero (by rwa [Ne, Ideal.absNorm_eq_zero_iff])
  set c := c₀ * c₁ * c₂ * Ideal.absNorm r with hc
  have hcpos : 0 < c := by positivity
  set m : Ideal (𝓞 K) := Ideal.span {(c : 𝓞 K) ^ 3} with hm
  have hm0 : m ≠ ⊥ := by
    rw [hm, Ne, Ideal.span_singleton_eq_bot]
    exact pow_ne_zero _ (Nat.cast_ne_zero.2 hcpos.ne')
  have hdv : ∀ (R : Type) [CommRing R] (k : ℕ), k ∣ c → (k : R) ∣ (c : R) ^ 3 := fun R _ k hk =>
    (Nat.cast_dvd_cast hk).trans (dvd_pow_self _ three_ne_zero)
  have hK' := hK m hm0 (by
    rw [hm, Ideal.dvd_span_singleton, Ideal.mem_span_singleton]
    exact hdv _ _ ⟨c₀ * c₂ * Ideal.absNorm r, by rw [hc]; ring⟩)
  have hL' := hL (extendIdeal L m) (extendIdeal_ne_bot m hm0) (by
    rw [hm, extendIdeal, Ideal.map_span, Set.image_singleton, map_pow, map_natCast,
      Ideal.dvd_span_singleton, Ideal.mem_span_singleton]
    exact hdv _ _ ⟨c₀ * c₁ * Ideal.absNorm r, by rw [hc]; ring⟩)
  have hram : UnramifiedOutside L m := by
    intro v hv
    by_contra hu
    apply hv
    refine ((hrv v).2 hu).trans ?_
    rw [hm, Ideal.dvd_span_singleton]
    exact Ideal.mem_of_dvd _ (hdv _ _ (Dvd.intro_left _ hc.symm)) (Ideal.absNorm_mem r)
  refine ⟨m, hm0, fun m' hm' hd => le_trans ?_ (relIndex_normGroup_le_and_ne_zero m m' hm' hd).1⟩
  obtain ⟨⟨a, ha⟩, ⟨e, he⟩⟩ := exists_units_action_and_sUnits_action σ m
  obtain ⟨-, hle⟩ := hloc c hcpos ⟨c₁ * c₂ * Ideal.absNorm r, by rw [hc]; ring⟩ m hm a ha e he
  have hunit := finrank_mul_cardH0_units σ hσ a ha
  have := fg_units_ringOfIntegers (K := L)
  have := fg_sUnits (extendIdeal L m) (extendIdeal_ne_bot m hm0)
  have hPa : HasPeriod a (Module.finrank K L) := hasPeriod_finrank_of_injective a (fun u => ((u : 𝓞 L) : L))
    (fun u v huv => Units.ext (RingOfIntegers.coe_injective huv)) σ ha
  have hPe : HasPeriod e (Module.finrank K L) := hasPeriod_finrank_of_injective e (fun u => ((u : Lˣ) : L))
    (fun u v huv => Subtype.ext (Units.ext huv)) σ (fun x => by rw [he]; rfl)
  have ha0 := (cardH0_ne_zero_and_cardH1_ne_zero a _ hPa).1
  have he0 := (cardH0_ne_zero_and_cardH1_ne_zero e _ hPe).1
  rw [cardH1_sUnits_eq_one σ hσ m hram hK' e he, mul_one, index_eq_relIndex_ker_mul_relIndex_range (principalIdealAway m), range_principalIdealAway m hK'] at hle
  have hk := relIndex_ker_principalIdealAway_le_cardH0 σ hσ m e he he0 ((normUnits K L).range ⊔ rayElements m) le_sup_left
  have h2 := Subgroup.relIndex_le_of_le_left (normGroup_le_map_principalIdealAway m hm0 hL')
    (relIndex_normGroup_le_and_ne_zero (L := L) m m hm0 dvd_rfl).2
  have h3 : Module.finrank K L * (cardH0 e (Module.finrank K L) * cardH0 a (Module.finrank K L)) ≤
      (normGroup L m).relIndex (coprimeIdeals m) * (cardH0 e (Module.finrank K L) * cardH0 a (Module.finrank K L)) := by
    calc _ = (Module.finrank K L * cardH0 a (Module.finrank K L)) * cardH0 e (Module.finrank K L) := by ring
      _ = 2 ^ nrRamifiedPlaces K L * cardH0 e (Module.finrank K L) * cardH1 a (Module.finrank K L) := by
        rw [hunit]; ring
      _ ≤ _ := hle
      _ ≤ cardH0 e (Module.finrank K L) * (normGroup L m).relIndex (coprimeIdeals m) * cardH0 a (Module.finrank K L) := by
        gcongr
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_right h3 (Nat.pos_of_ne_zero (mul_ne_zero he0 ha0))

end ClassFieldTheory
