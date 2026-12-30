import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.VirtualRestriction.GaloisOrbitSums
import Gln.ArtinConjecture.GaloisFields.Adeles.HeckeCharacters.FormOfCharacter
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Complex UniqueFactorizationMonoid
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.InvariantMultiplierVirtual
open ArtinGalois.Pair ArtinGalois.Aut ArtinGaloisProofs.HeckeCharacterOfForm

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M]

def infiniteIdeleInclusion : (InfiniteAdeleRing K)ˣ →* (RamanujanSelberg.Ad K)ˣ :=
  Units.map (MonoidHom.inl (InfiniteAdeleRing K) _)

def atInf : Kˣ →* (InfiniteAdeleRing K)ˣ := Units.map (algebraMap K (InfiniteAdeleRing K)).toMonoidHom

def prj (u : RamanujanSelberg.Pl K) : (RamanujanSelberg.Ad K)ˣ →* (u.adicCompletion K)ˣ := Units.map
  { toFun := fun y => y.2 u, map_one' := rfl, map_mul' := fun _ _ => rfl }

def unif (u : RamanujanSelberg.Pl K) : (u.adicCompletion K)ˣ := (ArtinGaloisProofs.WeakTransferDataEquality.exists_unif u).choose

theorem unif_spec (u : RamanujanSelberg.Pl K) : Valued.v (unif u).val = WithZero.exp (-1 : ℤ) :=
  (ArtinGaloisProofs.WeakTransferDataEquality.exists_unif u).choose_spec

theorem finiteLocalIdele_fst_eq_one (u : RamanujanSelberg.Pl K) (x : (u.adicCompletion K)ˣ) : (uF u x).val.1 = 1 := by
  rw [uF, RamanujanSelberg.finitePlaceEmbedding, ← uu, nonUnitalUnitsMap_val]
  exact add_zero _

theorem finiteLocalIdele_snd_eq_dite (u w : RamanujanSelberg.Pl K) (x : (u.adicCompletion K)ˣ) :
    (uF u x).val.2 w = if h : w = u then h ▸ (x : u.adicCompletion K) else 1 := by
  rw [uF, RamanujanSelberg.finitePlaceEmbedding, ← uu, nonUnitalUnitsMap_val]
  show 1 + RestrictedProduct.single (fun w : RamanujanSelberg.Pl K => w.adicCompletionIntegers K) u _ w = _
  by_cases h : w = u
  · subst h
    rw [RestrictedProduct.single_eq_same, dif_pos rfl]
    simp
  · rw [RestrictedProduct.single_eq_of_ne' _ _ (Ne.symm h), dif_neg h, add_zero]

def piI (χ : (RamanujanSelberg.Ad K)ˣ →* Circle) (P : Ideal (𝓞 K)) : Circle :=
  if h : P.IsPrime ∧ P ≠ ⊥ then χ (uF ⟨P, h.1, h.2⟩ (unif ⟨P, h.1, h.2⟩)) else 1

theorem idealValue_asIdeal_eq_apply_uniformizer (χ : (RamanujanSelberg.Ad K)ˣ →* Circle) (u : RamanujanSelberg.Pl K) : piI χ u.asIdeal = χ (uF u (unif u)) := by
  rw [piI, dif_pos ⟨u.isPrime, u.ne_bot⟩]

def psi (χ : (RamanujanSelberg.Ad K)ˣ →* Circle) (I : Ideal (𝓞 K)) : Circle := ((normalizedFactors I).map (piI χ)).prod

theorem psi_mul (χ : (RamanujanSelberg.Ad K)ˣ →* Circle) {I J : Ideal (𝓞 K)} (hI : I ≠ 0) (hJ : J ≠ 0) :
    psi χ (I * J) = psi χ I * psi χ J := by
  simp [psi, normalizedFactors_mul hI hJ]

theorem psi_one (χ : (RamanujanSelberg.Ad K)ˣ →* Circle) : psi χ 1 = 1 := by rw [psi, normalizedFactors_one]; rfl

theorem psi_pow (χ : (RamanujanSelberg.Ad K)ˣ →* Circle) (u : RamanujanSelberg.Pl K) (n : ℕ) : psi χ (u.asIdeal ^ n) = χ (uF u (unif u)) ^ n := by
  rw [psi, normalizedFactors_pow, normalizedFactors_irreducible u.irreducible, normalize_eq, Multiset.nsmul_singleton,
    Multiset.map_replicate, Multiset.prod_replicate, idealValue_asIdeal_eq_apply_uniformizer]

theorem val_count {y : 𝓞 K} (hy : y ≠ 0) (u : RamanujanSelberg.Pl K) : Valued.v (((y : K) : u.adicCompletion K)) =
    WithZero.exp (-((normalizedFactors (Ideal.span {y})).count u.asIdeal : ℤ)) := by
  have e : Valued.v (((y : K) : u.adicCompletion K)) = u.intValuation y := by
    rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation' u (y : K)]
    exact HeightOneSpectrum.valuation_of_algebraMap u y
  have hI : Ideal.span {y} ≠ 0 := by simpa using hy
  have k : ∀ n : ℕ, u.intValuation y ≤ WithZero.exp (-(n : ℤ)) ↔
      n ≤ (normalizedFactors (Ideal.span {y})).count u.asIdeal := fun n => by
    rw [u.intValuation_le_pow_iff_dvd, dvd_iff_normalizedFactors_le_normalizedFactors (pow_ne_zero _ u.ne_bot) hI,
      normalizedFactors_pow, normalizedFactors_irreducible u.irreducible, normalize_eq, Multiset.nsmul_singleton,
      Multiset.le_count_iff_replicate_le]
  rw [e, u.intValuation_if_neg hy]
  congr 2
  have k' := k
  simp only [u.intValuation_if_neg hy, WithZero.exp_le_exp, neg_le_neg_iff, Nat.cast_le] at k'
  exact_mod_cast (le_antisymm ((k' _).1 le_rfl) ((k' _).2 le_rfl))

theorem comp_pow (I : Multiset (Ideal (𝓞 K))) (hI : ∀ P ∈ I, P.IsPrime ∧ P ≠ ⊥) (χ : (RamanujanSelberg.Ad K)ˣ →* Circle) :
    ∃ z : (RamanujanSelberg.Ad K)ˣ, χ z = (I.map (piI χ)).prod ∧ z.val.1 = 1 ∧
      ∀ u : RamanujanSelberg.Pl K, z.val.2 u = (unif u).val ^ I.count u.asIdeal := by
  induction I using Multiset.induction with
  | empty => exact ⟨1, by simp, rfl, fun u => by simp; rfl⟩
  | cons P s ih =>
    obtain ⟨z, hz, h1, h2⟩ := ih fun Q hQ => hI Q (Multiset.mem_cons_of_mem hQ)
    let p : RamanujanSelberg.Pl K := ⟨P, (hI P (Multiset.mem_cons_self P s)).1, (hI P (Multiset.mem_cons_self P s)).2⟩
    refine ⟨uF p (unif p) * z, ?_, ?_, fun u => ?_⟩
    · rw [map_mul, hz, Multiset.map_cons, Multiset.prod_cons]
      exact congrArg (· * _) (idealValue_asIdeal_eq_apply_uniformizer χ p).symm
    · show (uF p (unif p)).val.1 * z.val.1 = 1
      rw [finiteLocalIdele_fst_eq_one, h1, one_mul]
    · show (uF p (unif p)).val.2 u * z.val.2 u = _
      rw [finiteLocalIdele_snd_eq_dite, h2, Multiset.count_cons]
      by_cases h : u = p
      · subst h
        rw [dif_pos rfl, if_pos rfl, pow_succ']
      · rw [dif_neg h, if_neg (fun e => h (HeightOneSpectrum.ext e)), one_mul, add_zero]

theorem principal {χ : (RamanujanSelberg.Ad K)ˣ →* Circle} (hχ : ArtinGalois.LocalGlobalCompatibilityInputs.IsUnitaryHeckeCharacter₇ χ) : ∃ m : ℕ, 0 < m ∧
    ∀ y : Kˣ, ∀ y₀ : 𝓞 K, (y₀ : K) = y → (m : 𝓞 K) ∣ y₀ - 1 →
      χ (infiniteIdeleInclusion (atInf y)) * psi χ (Ideal.span {y₀}) = 1 := by
  have hc : Continuous fun x : (R K)ˣ => (χ (Units.map inR x) : ℂ) :=
    continuous_subtype_val.comp (hχ.1.comp (Continuous.units_map _ inR_cont))
  have hN : (fun x : (R K)ˣ => (χ (Units.map inR x) : ℂ)) ⁻¹' Metric.ball 1 (1 / 2) ∈ 𝓝 1 :=
    hc.continuousAt.preimage_mem_nhds (by simpa using Metric.ball_mem_nhds (1 : ℂ) (by norm_num))
  rw [Units.isInducing_embedProduct.nhds_eq_comap, mem_comap] at hN
  obtain ⟨t, ht, hs⟩ := hN
  rw [map_one, Prod.one_eq_mk, nhds_prod_eq, mem_prod_iff] at ht
  obtain ⟨A, hA, B, hB, hAB⟩ := ht
  have hN' : A ∩ MulOpposite.op ⁻¹' B ∈ 𝓝 (1 : R K) :=
    inter_mem hA (MulOpposite.continuous_op.continuousAt.preimage_mem_nhds hB)
  rw [nhds_pi, Filter.mem_pi] at hN'
  obtain ⟨I, hI, T, hT, hTs⟩ := hN'
  have hball : ∀ u : RamanujanSelberg.Pl K, ∃ n : ℕ, ∀ k : u.adicCompletionIntegers K,
      Valued.v ((k : u.adicCompletion K) - 1) ≤ WithZero.exp (-(n : ℤ)) → k ∈ T u := by
    intro u
    obtain ⟨U, hU, hUs⟩ := mem_nhds_subtype _ _ _ |>.1 (hT u)
    obtain ⟨γ, hγ⟩ := Valued.mem_nhds.1 hU
    set e := MonoidWithZeroHom.ValueGroup₀.embedding γ.val with he
    have he0 : e ≠ 0 := (map_ne_zero _).2 γ.ne_zero
    obtain ⟨a, ha⟩ : ∃ a : ℤ, e = WithZero.exp a := ⟨_, (WithZero.exp_log he0).symm⟩
    refine ⟨a.natAbs + 1, fun k hk => hUs (hγ ?_)⟩
    refine (Valuation.restrict_lt_iff_lt_embedding _).2 (lt_of_le_of_lt ?_ (ha ▸
      (WithZero.exp_lt_exp.2 (by omega) : WithZero.exp (-((a.natAbs + 1 : ℕ) : ℤ)) < WithZero.exp a)))
    exact hk
  choose n hn using hball
  refine ⟨∏ u ∈ hI.toFinset, Ideal.absNorm u.asIdeal ^ (n u + 1), Finset.prod_pos fun u _ =>
    pow_pos (Nat.pos_of_ne_zero fun e => u.ne_bot (Ideal.absNorm_eq_zero_iff.1 e)) _, fun y y₀ hy hdvd => ?_⟩
  have hy0 : y₀ ≠ 0 := fun e => y.ne_zero (by rw [← hy, e]; simp)
  set J := normalizedFactors (Ideal.span {y₀}) with hJ
  obtain ⟨z, hz, hz1, hz2⟩ := comp_pow J (fun P hP => ⟨Ideal.isPrime_of_prime (prime_of_normalized_factor P hP),
    (prime_of_normalized_factor P hP).ne_zero⟩) χ
  set d : (RamanujanSelberg.Ad K)ˣ := Units.map (algebraMap K (RamanujanSelberg.Ad K)).toMonoidHom y with hd
  have hd2 : ∀ u : RamanujanSelberg.Pl K, d.val.2 u = ((y₀ : K) : u.adicCompletion K) := fun u => by rw [hy]; rfl
  set c : ∀ u : RamanujanSelberg.Pl K, (u.adicCompletion K)ˣ := fun u => prj u (d * z⁻¹) with hcdef
  have cv : ∀ u, (c u).val = ((y₀ : K) : u.adicCompletion K) * ((unif u).val ^ J.count u.asIdeal)⁻¹ := by
    intro u
    have e : prj u z = unif u ^ J.count u.asIdeal := Units.ext (by rw [Units.val_pow_eq_pow_val]; exact hz2 u)
    simp only [hcdef, map_mul, map_inv, e, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]
    exact congrArg (· * _) (hd2 u)
  have v1 : ∀ u, Valued.v (c u).val = 1 := by
    intro u
    rw [cv, map_mul, map_inv₀, map_pow, unif_spec, val_count hy0, ← WithZero.exp_nsmul, nsmul_eq_mul, mul_neg_one]
    exact mul_inv_cancel₀ WithZero.exp_ne_zero
  have small : ∀ u ∈ hI.toFinset, (c u).val = ((y₀ : K) : u.adicCompletion K) ∧
      Valued.v ((c u).val - 1) ≤ WithZero.exp (-(n u : ℤ)) := by
    intro u hu
    have hm : y₀ - 1 ∈ u.asIdeal ^ (n u + 1) := by
      obtain ⟨q, hq⟩ := (Finset.dvd_prod_of_mem (fun u : RamanujanSelberg.Pl K => ((Ideal.absNorm u.asIdeal : 𝓞 K)) ^ (n u + 1)) hu).trans
        (by simpa [Nat.cast_prod] using hdvd)
      rw [hq]
      exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (Ideal.absNorm_mem _) _)
    have h0 : J.count u.asIdeal = 0 := by
      refine Multiset.count_eq_zero.2 fun hmem => u.isPrime.ne_top ?_
      have h1 : y₀ ∈ u.asIdeal := Ideal.dvd_span_singleton.1 (dvd_of_mem_normalizedFactors hmem)
      exact (Ideal.eq_top_iff_one _).2 (by simpa using sub_mem h1 (Ideal.pow_le_self (by omega) hm))
    have e : (c u).val = ((y₀ : K) : u.adicCompletion K) := by rw [cv, h0]; simp
    refine ⟨e, ?_⟩
    rw [e, show ((y₀ : K) : u.adicCompletion K) - 1 = (((y₀ - 1 : 𝓞 K) : K) : u.adicCompletion K) by
      rw [show ((y₀ - 1 : 𝓞 K) : K) = (y₀ : K) - 1 from map_sub (algebraMap (𝓞 K) K) y₀ 1]
      exact ((map_sub (algebraMap K (u.adicCompletion K)) _ _).trans (congrArg (_ - ·) (map_one _))).symm,
      HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
    refine (HeightOneSpectrum.valuation_of_algebraMap u _).trans_le ?_
    exact ((u.intValuation_le_pow_iff_mem _ _).2 hm).trans (WithZero.exp_le_exp.2 (by omega))
  have hint : ∀ u, ∃ k : (u.adicCompletionIntegers K)ˣ, ((k : u.adicCompletionIntegers K) : u.adicCompletion K) = c u := by
    intro u
    obtain ⟨k, hk⟩ := sub_unit (u.adicCompletionIntegers K).toSubring (c u)
      ((HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).2 (v1 u).le)
      ((HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).2 (by rw [Units.val_inv_eq_inv_val, map_inv₀, v1 u, inv_one]))
    exact ⟨k, congrArg Units.val hk⟩
  choose k hk using hint
  let x : (R K)ˣ := MulEquiv.piUnits.symm k
  have hx : ∀ j : ℕ, ‖(χ (Units.map inR x) : ℂ) ^ j - 1‖ < 1 / 2 := by
    intro j
    have pw : ∀ u ∈ hI.toFinset, ∀ j : ℕ, Valued.v (((c u).val) ^ j - 1) ≤ WithZero.exp (-(n u : ℤ)) := by
      intro u hu j
      induction j with
      | zero => simp
      | succ j ih =>
        rw [show (c u).val ^ (j + 1) - 1 = (c u).val * ((c u).val ^ j - 1) + ((c u).val - 1) by ring]
        refine (Valuation.map_add _ _ _).trans (max_le ?_ (small u hu).2)
        rw [map_mul, v1 u, one_mul]; exact ih
    have hmem : (x ^ j).val ∈ A ∩ MulOpposite.op ⁻¹' B ∧ ((x ^ j)⁻¹).val ∈ A ∩ MulOpposite.op ⁻¹' B := by
      refine ⟨hTs fun u hu => hn u _ ?_, hTs fun u hu => hn u _ ?_⟩
      · show Valued.v (((k u : u.adicCompletionIntegers K) : u.adicCompletion K) ^ j - 1) ≤ _
        rw [hk]
        exact pw u (hI.mem_toFinset.2 hu) j
      · show Valued.v (((((k u ^ j)⁻¹ : (u.adicCompletionIntegers K)ˣ) : u.adicCompletionIntegers K) : u.adicCompletion K) - 1) ≤ _
        have e : ((((k u ^ j)⁻¹ : (u.adicCompletionIntegers K)ˣ) : u.adicCompletionIntegers K) : u.adicCompletion K) =
            ((c u).val ^ j)⁻¹ := eq_inv_of_mul_eq_one_left (by
          rw [← hk, ← SubmonoidClass.coe_pow, ← MulMemClass.coe_mul, ← Units.val_pow_eq_pow_val, Units.inv_mul]; rfl)
        have p := pw u (hI.mem_toFinset.2 hu) j
        rw [e, show ((c u).val ^ j)⁻¹ - 1 = -(((c u).val ^ j)⁻¹ * ((c u).val ^ j - 1)) by
          rw [mul_sub, inv_mul_cancel₀ (pow_ne_zero _ (c u).ne_zero)]; ring, Valuation.map_neg, map_mul, map_inv₀,
          map_pow, v1 u, one_pow, inv_one, one_mul]
        exact p
    have := hs (show Units.embedProduct (R K) (x ^ j) ∈ t from hAB ⟨hmem.1.1, hmem.2.2⟩)
    rw [Set.mem_preimage, Metric.mem_ball, dist_eq_norm, map_pow, map_pow] at this
    simpa using this
  have split : d = infiniteIdeleInclusion (atInf y) * Units.map inR x * z := by
    refine Units.ext (Prod.ext ?_ (RestrictedProduct.ext _ _ fun u => ?_))
    · show d.val.1 = (atInf y).val * 1 * z.val.1
      rw [hz1, mul_one, mul_one]; rfl
    · show d.val.2 u = 1 * ((k u : u.adicCompletionIntegers K) : u.adicCompletion K) * z.val.2 u
      rw [hk, cv, hd2, hz2, one_mul, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (unif u).ne_zero), mul_one]
  have h1 : χ (Units.map inR x) = 1 := Circle.ext (nss hx)
  have := hχ.2 y
  rw [← hd, split, map_mul, map_mul, h1, mul_one, hz] at this
  exact this

theorem eventually_formDatum_heckeCharacter_eq_pow {χ : (RamanujanSelberg.Ad K)ˣ →* Circle} (h : ArtinGalois.LocalGlobalCompatibilityInputs.IsUnitaryHeckeCharacter₇ χ) :
    ∀ᶠ u : RamanujanSelberg.Pl K in cofinite, ∀ j : ℕ,
      cuspFormDatum (⟨1, one_pos, toG χ, isCuspForm_formOfCharacter h⟩ : RamanujanSelberg.Form K) u j = (χ (uF u (unif u)) : ℂ) ^ j := by
  filter_upwards [spherical_formOfCharacter h] with u hu j
  obtain ⟨a, ha⟩ := hu
  obtain ⟨z, rfl⟩ := Multiset.card_eq_one.1 ha.1
  have e := ha.2.2 (unif u) (unif_spec u) 1 le_rfl 1
  rw [hecke_cen u _ (scalarMatrix_mul_comm₆ _) _ ha.2.1, one_mul] at e
  simp [Multiset.esymm, Multiset.powersetCard_one] at e
  rw [cuspFormDatum, ArtinGaloisProofs.WeakTransferDataEquality.sat_eq _ ha]
  simp only [ps, Multiset.map_singleton, Multiset.sum_singleton]
  congr 1
  rw [← show toG χ (RamanujanSelberg.finitePlaceEmbedding u (RamanujanSelberg.blockScalarDiagonal 1 (unif u))) = (χ (uF u (unif u)) : ℂ) from rfl, e]
  simp [toG]

end ArtinGaloisProofs.InvariantMultiplierVirtual
