import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.Statement
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.ReciprocityStatements
section
open scoped NumberField Pointwise Classical nonZeroDivisors
open CharactersWithLocalConditions AutomorphyLiftingStatement IsDedekindDomain NumberField Filter Topology WithZero
noncomputable section
namespace WeilDeligneTheory
section
variable {k : Type} [Field k] [NumberField k]
def cl (v : HeightOneSpectrum (𝓞 k)) : ClassGroup (𝓞 k) :=
  ClassGroup.mk0 ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩
lemma hasFiniteMulSupport_class_zpow (y : (FiniteAdeleRing (𝓞 k) k)ˣ) :
    Function.HasFiniteMulSupport fun v => cl v ^ (-log (vl v y)) :=
  (eventually_cofinite.1 (FiniteAdeleRing.isUnit_iff.1 y.isUnit).2).subset fun v hv e => hv (by
    simp [show vl v y = 1 from e])
def clI : (FiniteAdeleRing (𝓞 k) k)ˣ →* ClassGroup (𝓞 k) :=
  MonoidHom.mk' (fun y => ∏ᶠ v, cl v ^ (-log (vl v y))) fun a b => by
    rw [← finprod_mul_distrib (hasFiniteMulSupport_class_zpow a) (hasFiniteMulSupport_class_zpow b)]
    refine finprod_congr fun v => ?_
    rw [map_mul, log_mul (adelicValuation_ne_zero _ _) (adelicValuation_ne_zero _ _), neg_add, zpow_add]
lemma ideleClass_apply (y : (FiniteAdeleRing (𝓞 k) k)ˣ) : clI y = ∏ᶠ v, cl v ^ (-log (vl v y)) := rfl
lemma finprod_cl (I : (Ideal (𝓞 k))⁰) :
    ∏ᶠ v, cl v ^ FractionalIdeal.count k v (I.1 : FractionalIdeal (𝓞 k)⁰ k) = ClassGroup.mk0 I := by
  have hf : Function.HasFiniteMulSupport fun v : HeightOneSpectrum (𝓞 k) => FractionalIdeal.mk0 k
      ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩ ^
        FractionalIdeal.count k v (I.1 : FractionalIdeal (𝓞 k)⁰ k) :=
    (eventually_cofinite.1 (FractionalIdeal.finite_factors (I.1 : FractionalIdeal (𝓞 k)⁰ k))).subset
      fun v hv e => hv (by simp only [e, zpow_zero])
  have h := FractionalIdeal.finprod_heightOneSpectrum_factorization' k (FractionalIdeal.mk0 k I).ne_zero
  have h1 : ∏ᶠ v : HeightOneSpectrum (𝓞 k), FractionalIdeal.mk0 k
      ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩ ^
        FractionalIdeal.count k v (I.1 : FractionalIdeal (𝓞 k)⁰ k) = FractionalIdeal.mk0 k I := by
    refine Units.ext (Eq.trans ((Units.coeHom _).map_finprod hf) (Eq.trans ?_ h))
    refine finprod_congr fun v => ?_
    simp
  rw [← ClassGroup.mk_mk0 k, ← h1, (ClassGroup.mk k).map_finprod hf]
  refine finprod_congr fun v => ?_
  rw [map_zpow, ClassGroup.mk_mk0]; rfl
lemma clI_unitEmbedding_eq_one (u : kˣ) : clI (FiniteAdeleRing.unitEmbedding (𝓞 k) k u) = 1 := by
  have h : ∀ (a : 𝓞 k) (u : kˣ), (u : k) = a → clI (FiniteAdeleRing.unitEmbedding (𝓞 k) k u) = 1 :=
    fun a u e => by
      have ha : a ≠ 0 := fun h => u.ne_zero (by rw [e, h]; rfl)
      have := finprod_cl ⟨Ideal.span {a}, mem_nonZeroDivisors_of_ne_zero (by simpa using ha)⟩
      rw [(ClassGroup.mk0_eq_one_iff _).2 ⟨a, rfl⟩] at this
      rw [ideleClass_apply, ← this]
      refine finprod_congr fun v => ?_
      have h2 : v.valuation k (a : k) = v.intValuation a := v.valuation_of_algebraMap a
      rw [adelicValuation_unitEmbedding, e, FractionalIdeal.count_coe k v (by simpa using ha), h2, v.intValuation_if_neg ha]
      simp
  obtain ⟨a, b, hb, e⟩ := IsFractionRing.div_surjective (A := 𝓞 k) (u : k)
  have hb' : (b : k) ≠ 0 := by simpa using nonZeroDivisors.ne_zero hb
  have h1 := h a (u * Units.mk0 _ hb') (by rw [Units.val_mul, ← e]; exact div_mul_cancel₀ _ hb')
  rwa [map_mul, map_mul, h b (Units.mk0 _ hb') rfl, mul_one] at h1
lemma ideleClass_of_isLocalIdeleAtFinitePlace {v : HeightOneSpectrum (𝓞 k)} {b a} (h : IsLocalIdeleAtFinitePlace v b a) :
    clI a.2 = cl v ^ (-log (Valued.v (b : v.adicCompletion k))) := by
  rw [ideleClass_apply, finprod_eq_single _ v fun w hw => by
    rw [show vl w a.2 = Valued.v (a.2.val w) from rfl, h.2.2 w hw]; simp, ← h.2.1]; rfl
end

lemma classCheb_fld (hc : CharactersWithLocalConditions.Chebotarev) (hH : T.Hecke) (hR : T.Rec) (hW : T.Weil) (k : Fld)
    [NumberField k] (B : Finset (HeightOneSpectrum (𝓞 k))) (κ : ClassGroup (𝓞 k)) :
    ∃ w ∉ B, (Ideal.absNorm w.asIdeal).Prime ∧ cl w = κ := by
  obtain ⟨χ, N, hN, h1, -, -, h3⟩ := exists_gal hH (k := k) (clI.comp (MonoidHom.snd _ _))
    (Subgroup.isOpen_mono (H₁ := IdelesUnitOutside₂ ∅) (fun a ha => by
      show clI a.2 = 1
      rw [ideleClass_apply]
      exact finprod_eq_one_of_forall_eq_one fun v => by
        rw [show vl v a.2 = 1 from mem_idelesUnitOutside₂.1 ha v (Set.notMem_empty _)]; simp) (isOpen_idelesUnitOutside _)) clI_unitEmbedding_eq_one
  have hF : ∀ v P, P.IsMaximal → P.under (𝓞 k) = v.asIdeal → ∀ g : Gal k, IsFrob k P g →
      χ g = (cl v)⁻¹ := fun v P hP ho g hg => by
    obtain ⟨w, e, hw⟩ := exists_valued_weilReciprocityMap_of_isFrob hW hR ⟨k, inferInstance, v, P, hP, ho⟩ hg
    obtain ⟨a, ha⟩ := exists_isLocalIdeleAtFinitePlace v (weilReciprocityMap ⟨k, inferInstance, v, P, hP, ho⟩ w)
    rw [← h3 v P hP ho w g a e ha]
    refine (ideleClass_of_isLocalIdeleAtFinitePlace ha).trans ?_
    erw [hw]; simp
  obtain ⟨g, hg⟩ : κ⁻¹ ∈ χ.range := by
    obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective κ
    rw [inv_mem_iff, ← finprod_cl]
    refine finprod_induction (· ∈ χ.range) (one_mem _) (fun _ _ => mul_mem) fun v => zpow_mem ?_ _
    obtain ⟨P, hP, ho⟩ := exists_over k v
    obtain ⟨φ, hφ⟩ := exists_frob k P
    rw [← inv_mem_iff]
    exact ⟨⟨φ, hφ.1⟩, hF v P hP ho _ hφ⟩
  obtain ⟨L, hL, hle, hn⟩ := exists_normal (k ⊔ N)
  obtain ⟨P, hP, hB, -, φ, hφ, e⟩ := hc ⊥ L hL ⟨bot_le, fun g _ => hn g⟩ g (Gal_bot _)
    (B.biUnion fun w => (Ideal.absNorm w.asIdeal).primeFactors) fun p hp => by
      obtain ⟨w, -, h⟩ := Finset.mem_biUnion.1 hp
      exact Nat.prime_of_mem_primeFactors h
  obtain ⟨e1, e2⟩ := mem_Gal_sup.1 (Gal_anti hle e)
  have hφk : φ ∈ Gal k := by simpa using mul_mem g.2 (inv_mem e1)
  obtain ⟨p, hp, hpP⟩ := exists_prime_under P
  let x := ptP ⊥ inferInstance P hP
  let y : Pt := ⟨k, inferInstance, placeUnderMaximalIdeal₃ k P, P, hP, rfl⟩
  obtain ⟨s1, f, -, s2, s3, -⟩ := hW.sub x y ⟨bot_le, rfl⟩
  have m1 : φ ∈ x.W := Subgroup.subset_closure hφ
  have m2 : φ ∈ y.W := s1 ▸ ⟨m1, hφk⟩
  have d1 := s3 φ m2
  rw [(hW.ker x φ m1).2.2 hφ] at d1
  have f1 : (f : ℤ) = 1 := Int.eq_one_of_mul_eq_one_right (Nat.cast_nonneg _) d1.symm
  rw [f1, one_mul] at d1
  have hq : Ideal.absNorm (placeUnderMaximalIdeal₃ k P).asIdeal = p := by
    rw [← (hW.phi y).2.2.2, s2, show f = 1 by exact_mod_cast f1, pow_one]
    exact card_bot hp hP hpP
  refine ⟨placeUnderMaximalIdeal₃ k P, fun h => hB p (Finset.mem_biUnion.2 ⟨_, h, by simp [hq, hp]⟩) hpP,
    hq ▸ hp, inv_injective ?_⟩
  rw [← hg, ← hF _ P hP rfl ⟨φ, hφk⟩ ((hW.ker y φ m2).2.1 d1.symm), ← inv_mul_eq_one, ← map_inv,
    ← map_mul]
  exact h1 _ e2

theorem classCheb (hc : CharactersWithLocalConditions.Chebotarev) (hH : T.Hecke) (hR : T.Rec) (hW : T.Weil) : AutomorphyLiftingStatement.ClassCheb := by
  intro E _ _ B κ
  let f : E →ₐ[ℚ] Qb := IsAlgClosed.lift
  let k : Fld := f.fieldRange
  let e₀ : E ≃ₐ[ℚ] k := AlgEquiv.ofInjectiveField f
  have : FiniteDimensional ℚ k := e₀.toLinearEquiv.finiteDimensional
  have := nf k
  let e : 𝓞 k ≃+* 𝓞 E := RingOfIntegers.mapRingEquiv e₀.symm.toRingEquiv
  let q := HeightOneSpectrum.equivOfRingEquiv e
  have hq : ∀ v, (q v).asIdeal = v.asIdeal.map e := fun v => (Ideal.map_comap_of_equiv e).symm
  obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective κ
  obtain ⟨w, h1, h2, h3⟩ := classCheb_fld hc hH hR hW k (B.map q.symm.toEmbedding)
    (ClassGroup.mk0 ⟨I.1.map e.symm, mem_nonZeroDivisors_of_ne_zero fun h =>
      nonZeroDivisors.coe_ne_zero I ((Ideal.map_eq_bot_iff_of_injective e.symm.injective).1 h)⟩)
  refine ⟨q w, fun h => h1 (by simpa using h), ?_, ?_⟩
  · convert h2 using 1
    rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply, Submodule.cardQuot_apply]
    exact (Nat.card_congr (Ideal.quotientEquiv _ _ e (hq w)).toEquiv).symm
  · obtain ⟨x, y, hx, hy, h⟩ := ClassGroup.mk0_eq_mk0_iff.1 h3
    refine ClassGroup.mk0_eq_mk0_iff.2 ⟨e x, e y, by simpa using hx, by simpa using hy, ?_⟩
    have := congrArg (Ideal.map e) h
    simp only [Ideal.map_mul, Ideal.map_span, Set.image_singleton] at this
    rw [← hq] at this
    refine this.trans ?_
    congr 1
    exact Ideal.map_of_equiv e.symm
end WeilDeligneTheory
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement
namespace WeilDeligneTheory
theorem nt (hc : Cheb) (ha : SolvableExtPrescribedCompletions) (hG : GlobRec) (hH : T.Hecke) (hR : T.Rec) (hW : T.Weil)
    (hk : GaloisComparison.Kummer) : GaloisComparison.NumberTheoryFacts :=
  ⟨chebotarev hc, a21 ha, poitouTate hG hH hR hW, chebDen hc, classCheb (chebotarev hc) hH hR hW,
    hermite, hk, brauer0⟩
end WeilDeligneTheory
end
