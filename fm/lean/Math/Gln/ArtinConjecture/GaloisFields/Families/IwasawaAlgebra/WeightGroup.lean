import Gln.ArtinConjecture.GaloisFields.Families.IwasawaAlgebra.PrincipalUnits
set_option autoImplicit false
open IsDedekindDomain NumberField ArtinGalois.Fam
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.F8R_S
variable {B : Base} (D : Datum B)

theorem p_mem {v : RamanujanSelberg.Pl D.F} (hv : v ∈ D.P) : (B.p : 𝓞 D.F) ∈ v.asIdeal := by
  unfold Datum.P at hv
  split_ifs at hv
  · obtain ⟨w, ⟨P, _, hw, hP⟩, _, ⟨Q, _, hw', hQ⟩⟩ := hv
    have h1 : (B.p : 𝓞 D.kF) ∈ w.asIdeal := by
      rw [← hw', Ideal.under, Ideal.mem_comap, map_natCast]
      have := D.hvv
      rw [← hQ, Ideal.under, Ideal.mem_comap, map_natCast] at this
      exact this
    rw [← hP, Ideal.under, Ideal.mem_comap, map_natCast]
    rw [← hw, Ideal.under, Ideal.mem_comap, map_natCast] at h1
    exact h1
  · exact hv.elim

theorem finite_P : Finite D.P :=
  (D.S0.finite_toSet.subset fun v hv => D.hS0 v (p_mem D hv)).to_subtype

section place
variable {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

theorem compactSpace_O : CompactSpace (v.adicCompletionIntegers K) :=
  isCompact_iff_compactSpace.1 (WeilDeligneTheory.F.compact_O v)

theorem dvd_O_iff (a b : v.adicCompletionIntegers K) (ha : a ≠ 0) :
    a ∣ b ↔ Valued.v (b : v.adicCompletion K) ≤ Valued.v (a : v.adicCompletion K) := by
  constructor
  · rintro ⟨c, rfl⟩
    rw [MulMemClass.coe_mul, map_mul]
    exact mul_le_of_le_one_right zero_le c.2
  · intro h
    have ha' : (a : v.adicCompletion K) ≠ 0 := fun e => ha (Subtype.ext e)
    refine ⟨⟨(a : v.adicCompletion K)⁻¹ * b, ?_⟩, Subtype.ext ?_⟩
    · show Valued.v ((a : v.adicCompletion K)⁻¹ * b) ≤ 1
      rw [map_mul, map_inv₀]
      exact (inv_mul_le_iff₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 ha'))).2 (by simpa using h)
    · rw [MulMemClass.coe_mul, mul_inv_cancel_left₀ ha']

theorem pRing_adicCompletionIntegers {p : ℕ} (hp : p.Prime) (hpv : (p : 𝓞 K) ∈ v.asIdeal) : IsCompactPadicRing p (v.adicCompletionIntegers K) := by
  have p0 : ((p : v.adicCompletionIntegers K) : v.adicCompletion K) ≠ 0 := by
    rw [show ((p : v.adicCompletionIntegers K) : v.adicCompletion K) = algebraMap K _ (p : K) by simp]
    simp [hp.ne_zero]
  have p1 : Valued.v ((p : v.adicCompletionIntegers K) : v.adicCompletion K) < 1 := by
    rw [show ((p : v.adicCompletionIntegers K) : v.adicCompletion K) = algebraMap K _ (p : K) by simp, WeilDeligneTheory.F.val_alg]
    exact_mod_cast (v.valuation_lt_one_iff_mem (K := K) (p : 𝓞 K)).2 hpv
  have pn0 : (p : v.adicCompletionIntegers K) ≠ 0 := fun e => p0 (by rw [e]; rfl)
  refine ⟨fun a ha => ?_, fun j => ?_, fun a ha => ?_, fun a => ?_⟩
  · exact (mul_eq_zero.1 ha).resolve_left pn0
  · have : {a : v.adicCompletionIntegers K | (p : v.adicCompletionIntegers K) ^ j ∣ a} =
        Subtype.val ⁻¹' {x | Valued.v x ≤ WithZero.exp (WithZero.log
          (Valued.v (((p : v.adicCompletionIntegers K) ^ j : v.adicCompletionIntegers K) : v.adicCompletion K)))} := by
      ext a
      rw [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_ofPred_eq, WithZero.exp_log, dvd_O_iff v _ _ (pow_ne_zero j pn0)]
      rw [SubmonoidClass.coe_pow, map_pow]
      exact pow_ne_zero _ ((Valuation.ne_zero_iff _).2 p0)
    rw [this]
    exact (WeilDeligneTheory.F.open_le v _).preimage continuous_subtype_val
  · by_contra ha0
    have hv0 : Valued.v (a : v.adicCompletion K) ≠ 0 := (Valuation.ne_zero_iff _).2 fun e => ha0 (Subtype.ext e)
    obtain ⟨j, hj⟩ := exists_pow_lt₀ p1 (Units.mk0 _ hv0)
    have := (dvd_O_iff v _ _ (pow_ne_zero j pn0)).1 (ha j)
    rw [SubmonoidClass.coe_pow, map_pow] at this
    exact absurd hj (not_lt.2 this)
  · have h1 : Valued.v ((1 + (p : v.adicCompletionIntegers K) * a : v.adicCompletionIntegers K) : v.adicCompletion K) = 1 := by
      rw [AddMemClass.coe_add, OneMemClass.coe_one, MulMemClass.coe_mul]
      exact Valued.v.map_one_add_of_lt (by
        rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le a.2) p1)
    exact isUnit_of_dvd_one ((dvd_O_iff v _ _ (fun e => by rw [e] at h1; simp at h1)).2 (by
      rw [h1, OneMemClass.coe_one, map_one]))

end place

abbrev LocalIntegersProduct : Type := ∀ v : D.P, v.1.adicCompletionIntegers D.F

theorem isCompactPadicRing_localIntegersProduct : IsCompactPadicRing B.p (LocalIntegersProduct D) := by
  have hv := fun v : D.P => pRing_adicCompletionIntegers v.1 B.fp.out (p_mem D v.2)
  have : Finite D.P := finite_P D
  have hd : ∀ (j : ℕ) (a : LocalIntegersProduct D), (B.p : LocalIntegersProduct D) ^ j ∣ a ↔ ∀ v, (B.p : v.1.adicCompletionIntegers D.F) ^ j ∣ a v := by
    intro j a
    constructor
    · rintro ⟨c, rfl⟩ v; exact ⟨c v, rfl⟩
    · intro h; choose c hc using h; exact ⟨c, funext fun v => hc v⟩
  refine ⟨fun a ha => funext fun v => (hv v).reg _ (congrFun ha v), fun j => ?_, fun a ha => funext fun v =>
    (hv v).sep _ fun j => (hd j a).1 (ha j) v, fun a => Pi.isUnit_iff.2 fun v => (hv v).unit (a v)⟩
  rw [show {a : LocalIntegersProduct D | (B.p : LocalIntegersProduct D) ^ j ∣ a} = ⋂ v, (fun a : LocalIntegersProduct D => a v) ⁻¹' {c | (B.p : v.1.adicCompletionIntegers D.F) ^ j ∣ c} by
    ext a; simp [hd]]
  exact isOpen_iInter_of_finite fun v => ((hv v).opn j).preimage (continuous_apply v)

abbrev LocalUnitsProduct₂ : Type := ∀ v : D.P, (v.1.adicCompletionIntegers D.F)ˣ

def toU : LocalUnitsProduct₂ D →* (LocalIntegersProduct D)ˣ := (MulEquiv.piUnits (M := fun v : D.P => v.1.adicCompletionIntegers D.F)).symm.toMonoidHom

theorem continuous_toUnitsProduct : Continuous (toU D) :=
  Units.continuous_iff.2 ⟨continuous_pi fun v => Units.continuous_val.comp (continuous_apply v),
    continuous_pi fun v => Units.continuous_coe_inv.comp (continuous_apply v)⟩

theorem toUnitsProduct_injective : Function.Injective (toU D) :=
  (MulEquiv.piUnits (M := fun v : D.P => v.1.adicCompletionIntegers D.F)).symm.injective

theorem compactSpace_localUnitsProduct : CompactSpace (LocalUnitsProduct₂ D) := by
  have := fun v : D.P => compactSpace_O v.1
  infer_instance

set_option maxHeartbeats 800000 in
theorem exists_weightGroup_equiv_padicInt_pi : ArtinSoluble.IsFiniteZpModule B.p (WeightGroup D) ∧ ∃ m, Nonempty (WeightGroup D ≃ₜ* Multiplicative (Fin m → ℤ_[B.p])) := by
  have := fun v : D.P => compactSpace_O v.1
  have := compactSpace_localUnitsProduct D
  have hR := isCompactPadicRing_localIntegersProduct D
  have hp : B.p.Prime := B.fp.out
  have h3 : 3 ≤ B.p := le_trans (by norm_num) B.h7
  have hZ := hR.zpFinite hp h3
  have : Finite ((LocalIntegersProduct D)ˣ ⧸ UnitsCongruentOne B.p (LocalIntegersProduct D) 1) := (UnitsCongruentOne B.p (LocalIntegersProduct D) 1).quotient_finite_of_isOpen (hR.isOpen_unitsCongruentOne 1)
  set N := (UnitsCongruentOne B.p (LocalIntegersProduct D) 1).index with hNdef
  have hN : N ≠ 0 := Subgroup.index_ne_zero_of_finite
  let ψ : LocalUnitsProduct₂ D →* UnitsCongruentOne B.p (LocalIntegersProduct D) 1 :=
    ((powMonoidHom N).comp (toU D)).codRestrict _ fun g => (UnitsCongruentOne B.p (LocalIntegersProduct D) 1).pow_index_mem _
  have hψ : Continuous ψ := ((continuous_pow N).comp (continuous_toUnitsProduct D)).subtype_mk _
  have tf : ∀ (u : UnitsCongruentOne B.p (LocalIntegersProduct D) 1) (n : ℕ), n ≠ 0 → u ^ n = 1 → u = 1 := fun u n hn he => by
    refine Subtype.ext (Units.ext (hR.torsionFree hp h3 (by simpa using mem_unitsCongruentOne.1 u.2) hn ?_))
    simpa using congrArg (fun x : UnitsCongruentOne B.p (LocalIntegersProduct D) 1 => ((x : (LocalIntegersProduct D)ˣ) : LocalIntegersProduct D)) he
  have hker : ψ.ker = CommGroup.torsion (LocalUnitsProduct₂ D) := by
    ext g
    rw [MonoidHom.mem_ker, CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one]
    constructor
    · intro h
      refine ⟨N, Nat.pos_of_ne_zero hN, toUnitsProduct_injective D ?_⟩
      exact (map_pow (toU D) g N).trans ((congrArg Subtype.val h).trans (map_one (toU D)).symm)
    · rintro ⟨n, hn, he⟩
      exact tf _ n hn.ne' (by rw [← map_pow, he, map_one])
  let θ : WeightGroup D →* UnitsCongruentOne B.p (LocalIntegersProduct D) 1 := QuotientGroup.lift _ ψ hker.ge
  have hθ : Continuous θ := hψ.quotient_lift _
  have hinj : Function.Injective θ := by
    rw [← MonoidHom.ker_eq_bot_iff]
    ext x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    show ψ g = 1 ↔ _
    rw [← MonoidHom.mem_ker, hker, Subgroup.mem_bot, QuotientGroup.eq_one_iff]
  have : CompactSpace (WeightGroup D) := Quotient.compactSpace
  have hcl : IsClosed (θ.range : Set (UnitsCongruentOne B.p (LocalIntegersProduct D) 1)) := (isCompact_range hθ).isClosed
  have : IsClosed (θ.range : Set (UnitsCongruentOne B.p (LocalIntegersProduct D) 1)) := hcl
  have hH : ArtinSoluble.IsFiniteZpModule B.p θ.range := ArtinSoluble.IsFiniteZpModule.subgroup θ.range hcl
  let e : WeightGroup D ≃ₜ* θ.range :=
    { MonoidHom.ofInjective hinj with
      continuous_toFun := hθ.subtype_mk _
      continuous_invFun := (Continuous.continuous_symm_of_equiv_compact_to_t2
        (f := (MonoidHom.ofInjective hinj).toEquiv) (hθ.subtype_mk _)) }
  have : IsMulTorsionFree θ.range := ⟨fun n hn x y hxy => inv_mul_eq_one.1 (Subtype.ext (tf _ n hn (by
    rw [← SubgroupClass.coe_pow, mul_pow, inv_pow, show x ^ n = y ^ n from hxy, inv_mul_cancel]; rfl)))⟩
  obtain ⟨m, ⟨f⟩⟩ := ArtinSoluble.IsFiniteZpModule.exists_basis (p := B.p) θ.range
  exact ⟨ArtinSoluble.IsFiniteZpModule.of_equiv e, m, ⟨e.trans f⟩⟩

end ArtinGaloisProofs.F8R_S
