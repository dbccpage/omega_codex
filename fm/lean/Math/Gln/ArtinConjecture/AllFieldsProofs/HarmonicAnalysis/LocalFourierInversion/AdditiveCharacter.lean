import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasure.Defs
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.KatzMeasures.OrdinaryPlaces
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open ArtinSoluble.Z.K (psi idem)
open scoped Classical

namespace ArtinAllFieldsLemmas.LocalFourierInversion
variable {K : Type} [Field K] [NumberField K] (w : ArtinSoluble.Z.K.Pl K)
local notation3 "Kw" => HeightOneSpectrum.adicCompletion K w

def sg : Kw →+ ArtinSoluble.Z.K.Af K :=
  .mk' (RestrictedProduct.single (fun v : ArtinSoluble.Z.K.Pl K => v.adicCompletionIntegers K) w) fun _ _ => RestrictedProduct.single_add ..

theorem eval_single_self₂ (x : Kw) : ArtinSoluble.Z.K.Ad.ev w (sg w x) = x :=
  Pi.single_eq_same (M := fun v : ArtinSoluble.Z.K.Pl K => v.adicCompletion K) w x

theorem eval_single_of_ne₂ {v : ArtinSoluble.Z.K.Pl K} (h : v ≠ w) (x : Kw) : ArtinSoluble.Z.K.Ad.ev v (sg w x) = 0 :=
  Pi.single_eq_of_ne (M := fun v : ArtinSoluble.Z.K.Pl K => v.adicCompletion K) h x

theorem continuous_rsingle {I : Type} [DecidableEq I] {G C : I → Type} [∀ i, SetLike (C i) (G i)] [∀ i, Zero (G i)]
    [∀ i, ZeroMemClass (C i) (G i)] [∀ i, TopologicalSpace (G i)] (B : ∀ i, C i) (w : I) :
    Continuous (RestrictedProduct.single B w) := by
  let f (x : G w) : RestrictedProduct G (fun i => B i) (𝓟 {v | v ≠ w}) :=
    ⟨Pi.single w x, eventually_principal.2 fun v (h : v ≠ w) => by simp [h]⟩
  have c : Continuous f := RestrictedProduct.continuous_rng_of_principal.2 (continuous_single w)
  exact ((RestrictedProduct.continuous_inclusion (le_principal_iff.2 (eventually_cofinite_ne w))).comp c).congr fun _ => rfl

theorem continuous_adeleSingle₅ : Continuous (sg w) := continuous_rsingle (fun v : ArtinSoluble.Z.K.Pl K => v.adicCompletionIntegers K) w

theorem idem_mul (z : ArtinSoluble.Z.K.Af K) : idem {w} * z = sg w (ArtinSoluble.Z.K.Ad.ev w z) := ArtinSoluble.Z.K.Ad.ev_ext fun v => by
  by_cases h : v = w
  · subst h
    simp [eval_single_self₂, ArtinSoluble.Z.K.Ad.ev_idem]
  · simp [eval_single_of_ne₂ w h, ArtinSoluble.Z.K.Ad.ev_idem, h]

theorem singleAdele_mul (x : Kw) (z : ArtinSoluble.Z.K.Af K) : sg w x * z = sg w (x * ArtinSoluble.Z.K.Ad.ev w z) := ArtinSoluble.Z.K.Ad.ev_ext fun v => by
  by_cases h : v = w
  · subst h
    simp [eval_single_self₂]
  · simp [eval_single_of_ne₂ w h]

theorem single_mem_ints_iff_valuation_le_one {x : Kw} : sg w x ∈ ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K ↔ Valued.v x ≤ 1 := by
  refine ⟨fun h => by simpa [ArtinSoluble.Z.K.Ad.val_eq, eval_single_self₂] using h w, fun h v => ?_⟩
  by_cases e : v = w
  · subst e
    simpa [ArtinSoluble.Z.K.Ad.val_eq, eval_single_self₂] using h
  · simp [ArtinSoluble.Z.K.Ad.val_eq, eval_single_of_ne₂ w e]

def chi : AddChar Kw ℂ := (psi K).compAddMonoidHom (sg w)

theorem chi_apply (x : Kw) : chi w x = psi K (sg w x) := rfl

theorem chi_lc : IsLocallyConstant (chi w) := ArtinSoluble.Z.K.Ad.psi_spec.1.comp_continuous (continuous_adeleSingle₅ w)

theorem localAddChar_eq_chi (x : Kw) : ArtinAllFieldsProofs.Z.localAdditiveCharacter w x = chi w x := by
  have : NeBot ((𝓝 x).comap (algebraMap K Kw)) := comap_neBot fun t ht => by
    obtain ⟨U, hU, o, m⟩ := mem_nhds_iff.1 ht
    obtain ⟨a, ha⟩ := (w.denseRange_algebraMap K).exists_mem_open o ⟨x, m⟩
    exact ⟨a, hU ha⟩
  refine Filter.Tendsto.limUnder_eq ?_
  refine (((chi_lc w).continuous.tendsto x).comp tendsto_comap).congr fun y => ?_
  rw [Function.comp_apply, chi_apply, idem_mul]
  rfl

theorem chi_perp (u : Kw) :
    (∀ x : Kw, Valued.v x ≤ 1 → chi w (u * x) = 1) ↔
      ∀ d ∈ differentIdeal ℤ (𝓞 K), Valued.v (u * algebraMap K Kw (d : K)) ≤ 1 := by
  obtain ⟨a, ha⟩ := ArtinSoluble.Z.K.Ad.approx (sg w u)
  have e : ∀ t ∈ ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K, psi K (sg w u * t) = psi K (algebraMap K _ a * t) := fun t ht => by
    rw [← sub_add_cancel (sg w u) (algebraMap K _ a), add_mul, AddChar.map_add_eq_mul,
      ArtinSoluble.Z.K.Katz.psi_eq_one_of_integral (mul_mem ha ht), one_mul]
  have h1 : (∀ x : Kw, Valued.v x ≤ 1 → chi w (u * x) = 1) ↔
      a ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) := by
    rw [FractionalIdeal.mem_dual (one_ne_zero' (FractionalIdeal (nonZeroDivisors (𝓞 K)) K))]
    refine ⟨fun h b hb => ?_, fun h x hx => ?_⟩
    · obtain ⟨t, rfl⟩ := (FractionalIdeal.mem_one_iff _).1 hb
      have q := e _ (ArtinSoluble.Z.K.Ad.alg_mem t)
      rw [singleAdele_mul, ← chi_apply, ← map_mul, ArtinSoluble.Z.K.Ad.psi_spec.2] at q
      rw [h _ ((ArtinSoluble.Z.K.Ad.val_alg (w := w) _).trans_le (w.valuation_le_one t)), eq_comm, ArtinSoluble.Z.K.Ad.eQ_eq_one] at q
      exact q
    · have m : ∀ t ∈ ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K, psi K (algebraMap K _ a * t) = 1 := fun t ht =>
        ArtinSoluble.Z.K.Ad.of_dense ArtinSoluble.Z.K.denseRange_algebraMap ArtinSoluble.Z.K.Ad.isOpen_integral_finiteAdeles₂
          ((ArtinSoluble.Z.K.psi_const.isClosed_fiber 1).preimage (continuous_const_mul (algebraMap K (ArtinSoluble.Z.K.Af K) a)))
          (fun b hb => by
            obtain ⟨b, rfl⟩ := ArtinSoluble.Z.K.Ad.of_alg_mem hb
            show psi K (algebraMap K (ArtinSoluble.Z.K.Af K) a * algebraMap K (ArtinSoluble.Z.K.Af K) (b : K)) = 1
            rw [← map_mul, ArtinSoluble.Z.K.Ad.psi_spec.2, ArtinSoluble.Z.K.Ad.eQ_eq_one]
            exact h _ ((FractionalIdeal.mem_one_iff _).2 ⟨b, rfl⟩)) ht
      have q := e _ ((single_mem_ints_iff_valuation_le_one w).2 hx)
      rw [singleAdele_mul, eval_single_self₂, m _ ((single_mem_ints_iff_valuation_le_one w).2 hx)] at q
      exact q
  rw [h1, ← inv_inv (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (nonZeroDivisors (𝓞 K)) K)),
    ← coeIdeal_differentIdeal ℤ ℚ, FractionalIdeal.mem_inv_iff (FractionalIdeal.coeIdeal_ne_zero.2 differentIdeal_ne_bot)]
  refine ⟨fun h d hd => ?_, fun h y hy => ?_⟩
  · obtain ⟨c, hc⟩ := (FractionalIdeal.mem_one_iff _).1 (h _ (FractionalIdeal.mem_coeIdeal_of_mem _ hd))
    have := add_mem (mul_mem ha (ArtinSoluble.Z.K.Ad.alg_mem d)) (ArtinSoluble.Z.K.Ad.alg_mem c)
    rw [show ((c : 𝓞 K) : K) = a * (d : K) from hc, map_mul, ← add_mul, sub_add_cancel, singleAdele_mul, single_mem_ints_iff_valuation_le_one] at this
    exact this
  · obtain ⟨d, hd, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 hy
    have m : sg w u * algebraMap K _ (d : K) ∈ ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K := by
      rw [singleAdele_mul, single_mem_ints_iff_valuation_le_one]; exact h d hd
    have := sub_mem m (mul_mem ha (ArtinSoluble.Z.K.Ad.alg_mem d))
    rw [← sub_mul, sub_sub_cancel, ← map_mul] at this
    obtain ⟨c, hc⟩ := ArtinSoluble.Z.K.Ad.of_alg_mem this
    exact (FractionalIdeal.mem_one_iff _).2 ⟨c, hc⟩

def delta : ℕ := multiplicity w.asIdeal (differentIdeal ℤ (𝓞 K))

theorem mem_pow_iff (r : 𝓞 K) (n : ℕ) :
    r ∈ w.asIdeal ^ n ↔ Valued.v (algebraMap K Kw (r : K)) ≤ WithZero.exp (-(n : ℤ)) := by
  rw [ArtinSoluble.Z.K.Ad.v_alg, RingOfIntegers.coe_eq_algebraMap, w.valuation_of_algebraMap, w.intValuation_le_pow_iff_mem]

theorem exists_d0 : ∃ D : Kw, D ≠ 0 ∧ Valued.v D = WithZero.exp (-(delta w : ℤ)) ∧
    ∀ u : Kw, (∀ x : Kw, Valued.v x ≤ 1 → chi w (u * x) = 1) ↔ Valued.v (u * D) ≤ 1 := by
  have fm : FiniteMultiplicity w.asIdeal (differentIdeal ℤ (𝓞 K)) :=
    FiniteMultiplicity.of_prime_left w.prime differentIdeal_ne_bot
  have le : ∀ d ∈ differentIdeal ℤ (𝓞 K), Valued.v (algebraMap K Kw (d : K)) ≤ WithZero.exp (-(delta w : ℤ)) := fun d hd =>
    (mem_pow_iff w d _).1 (Ideal.le_of_dvd (pow_multiplicity_dvd _ _) hd)
  obtain ⟨d, hd, hn⟩ := SetLike.not_le_iff_exists.1 fun h : differentIdeal ℤ (𝓞 K) ≤ w.asIdeal ^ (delta w + 1) =>
    fm.not_pow_dvd_of_multiplicity_lt (Nat.lt_succ_self _) (Ideal.dvd_iff_le.2 h)
  have e : Valued.v (algebraMap K Kw (d : K)) = WithZero.exp (-(delta w : ℤ)) := by
    refine (le d hd).antisymm ?_
    rw [mem_pow_iff, not_le, Nat.cast_succ] at hn
    generalize Valued.v (algebraMap K Kw (d : K)) = g at hn
    cases g using WithZero.expRecOn with
    | zero => simp at hn
    | exp i =>
      rw [WithZero.exp_lt_exp] at hn
      rw [WithZero.exp_le_exp]
      omega
  refine ⟨_, fun z => ?_, e, fun u => (chi_perp w u).trans ⟨fun h => h d hd, fun h d' hd' => ?_⟩⟩
  · rw [z, map_zero] at e
    exact WithZero.exp_ne_zero e.symm
  · rw [map_mul, e] at h
    rw [map_mul]
    exact (mul_le_mul_right (le d' hd') _).trans h

theorem relIndex_ball (n : ℕ) (T : AddSubgroup Kw) (hT : ∀ x, x ∈ T ↔ Valued.v x ≤ WithZero.exp (-(n : ℤ))) :
    T.relIndex (w.adicCompletionIntegers K).toAddSubgroup = Ideal.absNorm w.asIdeal ^ n := by
  let f : 𝓞 K →+ Kw := ((algebraMap K Kw).comp (algebraMap (𝓞 K) K)).toAddMonoidHom
  have hc : T.comap f = (w.asIdeal ^ n).toAddSubgroup := AddSubgroup.ext fun r =>
    (hT _).trans (mem_pow_iff w r n).symm
  have le1 : WithZero.exp (-(n : ℤ)) ≤ (1 : WithZero (Multiplicative ℤ)) := by
    rw [← WithZero.exp_zero, WithZero.exp_le_exp]; omega
  have hs : f.range ⊔ T = (w.adicCompletionIntegers K).toAddSubgroup := by
    refine le_antisymm (sup_le ?_ fun x hx => ((hT x).1 hx).trans le1) fun z hz => ?_
    · rintro _ ⟨r, rfl⟩
      exact (ArtinSoluble.Z.K.Ad.v_alg _).trans_le (w.valuation_le_one r)
    obtain ⟨p, hp, p0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (pow_ne_zero n w.ne_bot)
    have hp' := (mem_pow_iff w p n).1 hp
    have p0' : (p : K) ≠ 0 := by simpa using p0
    obtain ⟨a, ha⟩ := ArtinSoluble.Z.K.Ad.approx_loc z p0'
    rw [← ArtinSoluble.Z.K.Ad.v_alg] at ha
    replace ha := ha.trans hp'
    obtain ⟨b, hb⟩ := w.exists_valuation_sub_lt_of_integer (x := a)
      (by simpa only [sub_sub_cancel, ArtinSoluble.Z.K.Ad.v_alg] using Valuation.map_sub_le Valued.v hz (ha.trans le1))
      (.mk0 _ (WithZero.exp_ne_zero (a := -(n : ℤ))))
    refine AddSubgroup.mem_sup.2 ⟨f b, ⟨b, rfl⟩, z - f b, (hT _).2 ?_, add_sub_cancel _ _⟩
    have e : z - f b = (z - algebraMap K Kw a) - algebraMap K Kw ((b : K) - a) := by
      simp only [f, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe, RingHom.comp_apply, map_sub,
        RingOfIntegers.coe_eq_algebraMap]
      ring
    rw [e]
    exact Valuation.map_sub_le _ ha ((ArtinSoluble.Z.K.Ad.v_alg _).trans_le hb.le)
  rw [← hs, AddSubgroup.relIndex_sup_right, ← AddSubgroup.index_comap, hc, ← map_pow, Ideal.absNorm_apply]
  rfl

end ArtinAllFieldsLemmas.LocalFourierInversion
