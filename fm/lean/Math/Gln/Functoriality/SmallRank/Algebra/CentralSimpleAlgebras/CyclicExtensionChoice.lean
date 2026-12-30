import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.AutomorphicHypotheses
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.LocalCoefficientSystems
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.UnitaryGroupDefs
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.IntermediateStatements
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.CMCompositum
section

open scoped NumberField Pointwise
open IsDedekindDomain NumberField AutomorphyLiftingStatement CharactersWithLocalConditions Polynomial

namespace DefiniteUnitaryGroup.LocalNormsAndGaloisExtensions

theorem ex_b {E : Type} [Field E] [NumberField E] [IsCMField E] (S : Finset (Pl E))
    (hS : ∀ w ∈ S, conjPlace E w ≠ w ∧ conjPlace E w ∈ S) : ∃ b : 𝓞 E, ∀ w ∈ S,
      w.valuation E (b / star (b : E)) = WithZero.exp (-1 : ℤ) ∨
      w.valuation E (b / star (b : E)) = WithZero.exp (1 : ℤ) := by
  classical
  obtain ⟨T, -, h1, h2⟩ := ex_half (conjPlace E) cPl_cPl S ∅ hS (Set.empty_subset _) (by simp)
  choose π hπ using fun w : Pl E => w.intValuation_exists_uniformizer
  obtain ⟨b, hb⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := S) (fun w : Pl E => w.asIdeal)
    (fun _ => 2) (fun w _ => w.prime) (fun w _ u _ h e => h (HeightOneSpectrum.ext e))
    fun w => if w.1 ∈ T then π w else 1
  have key : ∀ w ∈ S, w.valuation E b = if w ∈ T then WithZero.exp (-1 : ℤ) else 1 := fun w hw => by
    have := (w.intValuation_le_pow_iff_mem _ 2).2 (hb w hw)
    refine (w.valuation_of_algebraMap b).trans ?_
    rw [← sub_add_cancel b (if w ∈ T then π w else 1), Valuation.map_add_eq_of_lt_right]
    · split_ifs <;> simp [hπ]
    · refine this.trans_lt ?_
      split_ifs
      · rw [hπ, WithZero.exp_lt_exp]; norm_num
      · rw [map_one, ← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num
  refine ⟨b, fun w hw => ?_⟩
  rw [map_div₀, show w.valuation E (star (b : E)) = _ from val_cPl w b, key w hw, key _ (hS w hw).2]
  by_cases h : w ∈ T
  · simp [h, h2 w h]
  · simp [h, ((h1 w).1 hw).resolve_left h]

attribute [local instance] Ideal.Quotient.field in
theorem res_fix (k : Fld) [NumberField k] (P : Ideal Zb) [P.IsMaximal] (β : Zb)
    (h : ∀ g ∈ CharactersWithLocalConditions.Dec P ⊓ Gal k, g • β = β) : ∃ x : 𝓞 k, algebraMap _ Zb x - β ∈ P := by
  obtain ⟨φ, hφ⟩ := exists_frob k P
  have : Finite (𝓞 k ⧸ P.under (𝓞 k)) := Ideal.finiteQuotientOfFreeOfNeBot _ (under_ne_bot k P)
  let _ := Fintype.ofFinite (𝓞 k ⧸ P.under (𝓞 k))
  have h1 := hφ.2 β
  rw [h φ ⟨frob_Dec hφ, hφ.1⟩, ← Ideal.Quotient.eq, map_pow, Nat.card_eq_fintype_card] at h1
  have h2 := prod_multiset_X_sub_C_of_monic_of_roots_card_eq
    (p := (X ^ Fintype.card (𝓞 k ⧸ P.under (𝓞 k)) - X : (𝓞 k ⧸ P.under (𝓞 k))[X]))
    (monic_X_pow_sub (by simpa using Fintype.one_lt_card)) (by
      rw [FiniteField.roots_X_pow_card_sub_X,
        FiniteField.X_pow_card_sub_X_natDegree_eq _ Fintype.one_lt_card]; rfl)
  have h3 := congrArg (aeval (Ideal.Quotient.mk P β)) h2
  rw [map_sub, map_pow, aeval_X, ← h1, sub_self, map_multiset_prod, Multiset.prod_eq_zero_iff,
    Multiset.map_map, Multiset.mem_map] at h3
  obtain ⟨c, -, hc⟩ := h3
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective c
  refine ⟨x, Ideal.Quotient.eq.1 ?_⟩
  simp only [Function.comp, map_sub, aeval_X, aeval_C, sub_eq_zero] at hc
  exact hc.symm

variable {F E₀ : Fld} [NumberField ↥(F ⊔ E₀)] [IsCMField ↥(F ⊔ E₀)] (hF : TR F) (hE : ImaginaryQuadratic E₀)
include hF hE

theorem glob (hC : Chebotarev) (hPT : PoitouTate) {n : ℕ} (hn : n.Prime) (h2 : n ≠ 2)
    (S : Finset (Pl ↥(F ⊔ E₀))) (hS : ∀ w ∈ S, conjPlace _ w ≠ w ∧ conjPlace _ w ∈ S) (a : ↥(F ⊔ E₀))
    (ha : a * star a = 1) (c : 𝓞 ↥(F ⊔ E₀)) (c0 : c ≠ 0) (hc : ∀ w ∈ S, c ∈ w.asIdeal) :
    ∃ (F' : Fld) (ξ : Gal F →* Multiplicative (ZMod n)), F ≤ F' ∧ TR F' ∧
      (∀ g : Gal F, (g : G) ∈ Gal F' ↔ ξ g = 1) ∧
      ∀ (P : Ideal Zb) (w : Pl ↥(F ⊔ E₀)), P.IsMaximal → P.under _ = w.asIdeal →
        (w ∈ S → Ine P ⊓ Gal F ≤ Gal F' ∧ ∃ φ ∈ CharactersWithLocalConditions.Dec P ⊓ Gal (F ⊔ E₀), φ ∉ Gal F') ∧
        (w ∉ S → CharactersWithLocalConditions.Dec P ⊓ Gal F ≤ Gal F' ∨ ((n : Zb) ∉ P ∧ c ∉ w.asIdeal ∧
          (Ine P ⊓ Gal F ≤ Gal F' ∨ ∃ α : Qb, α ^ n = a ∧ ∀ g ∈ CharactersWithLocalConditions.Dec P ⊓ Gal F, g α = α))) := by
  classical
  have := hF.1
  have := nf F
  have := hE.fd
  have : NeZero n := ⟨hn.ne_zero⟩
  have := Fact.mk hn
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb n
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq (a : Qb) hn.pos
  have := fd_adjoin ζ
  have := fd_adjoin α
  set M := F ⊔ E₀ ⊔ IntermediateField.adjoin ℚ {ζ} ⊔ IntermediateField.adjoin ℚ {α} with hM
  have l1 : F ≤ M := (le_sup_left.trans le_sup_left).trans le_sup_left
  obtain ⟨N, N0, hN⟩ := exists_nat_dvd (algebraMap _ Zb c) (fun e => c0 (RingOfIntegers.ext
    (Subtype.ext (congrArg (fun y : Zb => (y : Qb)) e))))
  set B := insert n N.primeFactors with hBd
  have hB : ∀ p ∈ B, p.Prime := fun p hp =>
    (Finset.mem_insert.1 hp).elim (· ▸ hn) Nat.prime_of_mem_primeFactors
  have hnB : n ∈ B := Finset.mem_insert_self _ _
  obtain ⟨A, hA⟩ := exists_places F B hB
  obtain ⟨U, hU⟩ := vFinite F n hn.pos A
  choose y hy using fun u : Fˣ => IsAlgClosed.exists_pow_nat_eq ((u : F) : Qb) hn.pos
  choose Q hQ hQB hQs hQy using fun u : Fˣ => exists_t hC l1 B hB (y u)
  have hplc : ∀ (P : Ideal Zb) [P.IsMaximal] (p : ℕ), (p : 𝓞 F) ∈ (placeUnderMaximalIdeal₃ F P).asIdeal ↔ (p : Zb) ∈ P :=
    fun P _ p => nat_mem_under F P p
  let T := U.image fun u => placeUnderMaximalIdeal₃ F (Q u)
  have hAT : Disjoint A T := Finset.disjoint_left.2 fun v hv hT => by
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hT
    obtain ⟨p, hp, h⟩ := (hA _).1 hv
    exact hQB u p hp ((hplc _ _).1 h)
  obtain ⟨ξ, ho, hre, hun, hfr⟩ := criterion_of_PT hPT F n hn A T hAT
    (fun v hv => (hA v).2 ⟨n, hnB, hv⟩)
    (fun v => if ∃ P : Ideal Zb, P.IsMaximal ∧ P.under _ = v.asIdeal ∧ ∃ w ∈ S, P.under _ = w.asIdeal
      then 1 else 0) (by
      intro u hu hT
      obtain ⟨u₀, hu₀, b, rfl⟩ := hU u hu
      have hyN : y u₀ ∈ M := by
        by_contra hc
        obtain ⟨φ, hφ, hne⟩ := hQy u₀ hc
        obtain ⟨z, hz⟩ := hT _ (Finset.mem_image_of_mem _ hu₀)
        refine hne (fix_of_loc (hQB u₀ n hnB) u₀
          (z / CharactersWithLocalConditions.loc _ b) ?_ (hy u₀) hφ.2 hφ.1 fun e he => NumberField.RingOfIntegers.ext ?_)
        · rw [div_pow, ← hz, map_mul, map_pow, mul_div_cancel_right]
        · exact fix_mu hn hζ (mem_Gal_adjoin.1 (Gal_anti (le_sup_right.trans le_sup_left) (hQs u₀ hφ)))
            (congrArg (fun x : Zb => (x : Qb)) he)
      refine Finset.sum_eq_zero fun v _ => mul_eq_zero_of_right _ ?_
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd, ord_mul, ord_pow]
      exact (dvd_ord_of_mem_kummer_compositum hF hE hn h2 hζ a ha hα u₀ (hy u₀) hyN v).add (dvd_mul_right _ _))
  obtain ⟨F', hs, hk', hm⟩ := cut_field hF.2 ξ ho hre
  have := hs.2.1
  have hI : ∀ (P : Ideal Zb) [P.IsMaximal], placeUnderMaximalIdeal₃ F P ∉ T → Ine P ⊓ Gal F ≤ Gal F' :=
    fun P hP h g hg => (hm ⟨g, hg.2⟩).2 (hun _ h P hP rfl ⟨g, hg.2⟩ hg.1)
  refine ⟨F', ξ, hs.1, ⟨this, hk'⟩, hm, fun P w hP e => ?_⟩
  have hcA : c ∈ w.asIdeal → placeUnderMaximalIdeal₃ F P ∈ A := fun h => by
    rw [← e] at h
    obtain ⟨p, a1, a2⟩ := exists_prime_mem N0 (P.mem_of_dvd hN h)
    exact (hA _).2 ⟨p, Finset.mem_insert_of_mem a1, (hplc _ _).2 a2⟩
  obtain ⟨φ, hφ⟩ := exists_frob F P
  obtain ⟨t1, -, -, t2, -⟩ := (tPl F E₀ hF hE).2 P w hP e
  refine ⟨fun hw => ?_, fun hw => ?_⟩
  · have h1 := hcA (hc w hw)
    have h3 := hfr _ h1 P hP rfl ⟨φ, hφ.1⟩ hφ
    rw [if_pos ⟨P, hP, rfl, w, hw, e⟩] at h3
    refine ⟨hI P (Finset.disjoint_left.1 hAT h1), φ, ⟨frob_Dec hφ,
      mem_Gal_sup.2 ⟨hφ.1, t1.1 (hS w hw).1 ⟨frob_Dec hφ, hφ.1⟩⟩⟩, fun h => ?_⟩
    rw [(hm ⟨φ, hφ.1⟩).1 h, eq_comm, ofAdd_eq_one] at h3
    exact one_ne_zero h3
  by_cases h1 : placeUnderMaximalIdeal₃ F P ∈ A
  · refine .inl fun g hg => ?_
    obtain ⟨j, i, hi, m, hm', rfl⟩ := CharactersWithLocalConditions.cyc F' hs.1 hφ hg.2 hg.1
    have h3 := hfr _ h1 P hP rfl ⟨φ, hφ.1⟩ hφ
    rw [if_neg] at h3
    · exact mul_mem (mul_mem (pow_mem ((hm ⟨φ, hφ.1⟩).2 h3) j)
        (hI P (Finset.disjoint_left.1 hAT h1) hi)) hm'
    rintro ⟨P', hP', e1, w', hw', e2⟩
    rcases (t2 P' w' hP' e2).1 (trans_primes F P P' e1.symm) with rfl | rfl
    · exact hw hw'
    · exact hw (by simpa [cPl_cPl] using (hS _ hw').2)
  refine .inr ⟨fun h => h1 ((hA _).2 ⟨n, hnB, (hplc _ _).2 h⟩), fun h => h1 (hcA h), ?_⟩
  by_cases h : placeUnderMaximalIdeal₃ F P ∈ T
  swap
  · exact .inl (hI P h)
  obtain ⟨u, -, e⟩ := Finset.mem_image.1 h
  have := hQ u
  obtain ⟨g, hg, rfl⟩ := trans_primes F (Q u) P (congrArg HeightOneSpectrum.asIdeal e)
  have h4 : ∀ d ∈ CharactersWithLocalConditions.Dec (g • Q u) ⊓ Gal F, d (g α) = g α := fun d hd => by
    have h1 : g⁻¹ * d * g ∈ CharactersWithLocalConditions.Dec (Q u) := by
      rw [mem_Dec, mul_smul, mul_smul, mem_Dec.1 hd.1, inv_smul_smul]
    have h2 := mem_Gal_adjoin.1 (Gal_anti le_sup_right
      (hQs u ⟨h1, (Gal F).mul_mem (mul_mem (inv_mem hg) hd.2) hg⟩))
    conv_rhs => rw [← h2, ← AlgEquiv.mul_apply, mul_assoc, mul_inv_cancel_left, AlgEquiv.mul_apply]
  by_cases hg' : g ∈ Gal E₀
  · exact .inr ⟨g α, by rw [← map_pow, hα, mem_Gal.1 (mem_Gal_sup.2 ⟨hg, hg'⟩) _ a.2], h4⟩
  · refine .inr ⟨(g α)⁻¹, ?_, fun d hd => by rw [map_inv₀, h4 d hd]⟩
    rw [inv_pow, ← map_pow, hα, cc_eq hF hE hg hg']
    exact inv_eq_of_mul_eq_one_left (congrArg Subtype.val ha :)

end DefiniteUnitaryGroup.LocalNormsAndGaloisExtensions
end
section

open scoped NumberField Pointwise TensorProduct
open IsDedekindDomain NumberField AutomorphyLiftingStatement CharactersWithLocalConditions

namespace DefiniteUnitaryGroup.LocalNormsAndGaloisExtensions

theorem gal_ext {k N : Fld} (hN : GalOver k N) : IsGalois k (IntermediateField.extendScalars hN.1) := by
  have : IsGalois k Qb := IsGalois.tower_top_of_isGalois ℚ k Qb
  rw [← InfiniteGalois.normal_iff_isGalois]
  refine ⟨fun n hn s => ?_⟩
  rw [IntermediateField.mem_fixingSubgroup_iff] at hn ⊢
  exact mem_Gal.1 (hN.2 (s.restrictScalars ℚ) (mem_Gal.2 fun x hx => s.commutes ⟨x, hx⟩)
    (n.restrictScalars ℚ) (mem_Gal.2 hn))

theorem deg_ext {k N : Fld} [FiniteDimensional ℚ k] (h : k ≤ N) :
    Module.finrank k (IntermediateField.extendScalars h) = (Gal N).relIndex (Gal k) := by
  have h1 := Module.finrank_mul_finrank ℚ k (IntermediateField.extendScalars h)
  have h2 := Subgroup.relIndex_mul_index (Gal_anti h)
  have h3 : Module.finrank ℚ k = (Gal k).index := IntermediateField.finrank_eq_fixingSubgroup_index Qb k
  have h4 : Module.finrank ℚ N = (Gal N).index := IntermediateField.finrank_eq_fixingSubgroup_index Qb N
  rw [← h3, ← h4, mul_comm] at h2
  exact Nat.eq_of_mul_eq_mul_left Module.finrank_pos (h1.trans h2.symm)

section
variable {k : Fld} [NumberField k] {L : Type} [Field L] [NumberField L] [Algebra k L] [Algebra L Qb]
  [IsScalarTower k L Qb] [FiniteDimensional k L] [IsGalois k L] {n : ℕ} (hn : n.Prime)
  (dim : Module.finrank k L = n) (P : Ideal Zb) [P.IsMaximal] (w : Pl k) (e : P.under _ = w.asIdeal)
include hn dim e

theorem loc_in (h1 : Ine P ⊓ Gal k ≤ GaloisFixingSubgroupOfAlgebra L) (h2 : ¬ CharactersWithLocalConditions.Dec P ⊓ Gal k ≤ GaloisFixingSubgroupOfAlgebra L) (a : k)
    (ha : w.valuation _ a = WithZero.exp (-1 : ℤ) ∨ w.valuation _ a = WithZero.exp (1 : ℤ)) :
    IsField (Ew k w ⊗[k] L) ∧ ∀ y : Ew k w ⊗[k] L, Algebra.norm (Ew k w) y ≠ algebraMap k _ a := by
  have : (P.under (𝓞 L)).LiesOver w.asIdeal := ⟨by rw [← e]; simp only [Ideal.under_under]⟩
  have : (P.under (𝓞 L)).IsMaximal := Ideal.IsMaximal.under _ P
  rw [← galoisFixingSubgroupOfAlgebra_eq_gal] at h1 h2
  have he := (dict k L P).1.2 h1
  obtain ⟨q1, q2⟩ := (prime_split_inert_dichotomy w (P.under (𝓞 L)) (dim ▸ hn) he).2 fun hf => h2 ((dict k L P).2.1 ⟨he, hf⟩)
  refine ⟨inert_field w _ q1 q2, fun y hy => ?_⟩
  obtain ⟨t, t0, ht⟩ := inert w _ q1 q2 y (fun e => by
    rw [e, Algebra.norm_zero, eq_comm, map_eq_zero] at hy
    rcases ha with h | h <;> rw [hy, map_zero] at h <;> exact WithZero.exp_ne_zero h.symm)
  rw [hy, v_alg, dim, ← WithZero.exp_log ((Valuation.ne_zero_iff Valued.v).2 t0), ← WithZero.exp_nsmul,
    nsmul_eq_mul] at ht
  have : (n : ℤ) ∣ 1 := by
    rcases ha with h | h <;> rw [ht, WithZero.exp_inj] at h
    exacts [dvd_neg.1 (Dvd.intro _ h), Dvd.intro _ h]
  exact hn.one_lt.ne' (Nat.dvd_one.1 (by exact_mod_cast this))

theorem loc_out (b b' : 𝓞 k) (b1 : (b' : k) ≠ 0) (a : k) (ha : a = b / b')
    (H : CharactersWithLocalConditions.Dec P ⊓ Gal k ≤ GaloisFixingSubgroupOfAlgebra L ∨ ((n : Zb) ∉ P ∧ b * b' ∉ w.asIdeal ∧
      (Ine P ⊓ Gal k ≤ GaloisFixingSubgroupOfAlgebra L ∨ ∃ α : Qb, α ^ n = a ∧ ∀ g ∈ CharactersWithLocalConditions.Dec P ⊓ Gal k, g α = α))) :
    ∃ y : Ew k w ⊗[k] L, Algebra.norm (Ew k w) y = algebraMap k _ a := by
  have : (P.under (𝓞 L)).LiesOver w.asIdeal := ⟨by rw [← e]; simp only [Ideal.under_under]⟩
  have : (P.under (𝓞 L)).IsMaximal := Ideal.IsMaximal.under _ P
  rcases H with h | ⟨p1, p2, h⟩
  · obtain ⟨he, hf⟩ := (dict k L P).2.2 (by rwa [galoisFixingSubgroupOfAlgebra_eq_gal])
    exact (prime_split_inert_dichotomy w (P.under (𝓞 L)) (dim ▸ hn) he).1 hf _
  have e1 : ((b * b' ^ (n - 1) : 𝓞 k) : k) = a * b' ^ n := by
    rw [ha, ← pow_sub_one_mul hn.ne_zero (b' : k)]
    simp only [RingOfIntegers.coe_eq_algebraMap, map_mul, map_pow] at b1 ⊢
    field_simp
  have key : ∀ x : 𝓞 L, RingOfIntegers.norm _ x - b * b' ^ (n - 1) ∈ w.asIdeal →
      ∃ y : Ew k w ⊗[k] L, Algebra.norm (Ew k w) y = algebraMap _ _ a := fun x hx => by
    obtain ⟨y, hy⟩ := norm_of_cong w (by rwa [dim, ← e, nat_mem_under]) _ (fun h =>
      p2 ((w.isPrime.mem_or_mem h).elim (w.asIdeal.mul_mem_right _)
        fun h => w.asIdeal.mul_mem_left _ (w.isPrime.mem_of_pow_mem _ h))) x hx
    refine ⟨y * algebraMap (Ew k w) _ (algebraMap k _ (b' : k)⁻¹), ?_⟩
    rw [map_mul, hy, Algebra.norm_algebraMap, Module.finrank_baseChange, dim, ← map_pow, ← map_mul,
      e1, mul_assoc, ← mul_pow, mul_inv_cancel₀ b1, one_pow, mul_one]
  rcases h with h | ⟨α, hα, h⟩
  · have he := (dict k L P).1.2 (by rwa [galoisFixingSubgroupOfAlgebra_eq_gal])
    obtain ⟨d1, d2⟩ := prime_split_inert_dichotomy w (P.under (𝓞 L)) (dim ▸ hn) he
    by_cases hf : (P.under (𝓞 L)).inertiaDeg (𝓞 k) = 1
    · exact d1 hf _
    · obtain ⟨x, hx⟩ := exists_ringOfIntegers_norm_sub_mem w _ (d2 hf).1 (d2 hf).2 (b * b' ^ (n - 1))
      exact key x hx
  · have e2 : (α * ((b' : k) : Qb)) ^ n = (algebraMap _ Zb (b * b' ^ (n - 1)) : Zb) := by
      rw [coe_alg, e1, mul_pow, hα]; rfl
    let β : Zb := ⟨α * _, IsIntegral.of_pow hn.pos (by rw [e2]; exact (algebraMap _ Zb (b * b' ^ (n - 1))).2)⟩
    obtain ⟨x, hx⟩ := res_fix k P β fun g hg => RingOfIntegers.ext (by
      change g (α * _) = α * _
      rw [map_mul, h g hg, mem_Gal.1 hg.2 _ (b' : k).2])
    refine key (algebraMap _ _ x) ?_
    rw [RingOfIntegers.norm_algebraMap, dim, ← e]
    change algebraMap _ Zb _ ∈ P
    rw [map_sub, map_pow, ← (RingOfIntegers.ext e2 : β ^ n = _)]
    exact P.mem_of_dvd (sub_dvd_pow_sub_pow _ _ n) hx
end

theorem ex_a {E : Type} [Field E] [NumberField E] [IsCMField E] (S : Finset (Pl E))
    (hS : ∀ w ∈ S, conjPlace E w ≠ w ∧ conjPlace E w ∈ S) (w₀) (hw₀ : w₀ ∈ S) : ∃ (b b' : 𝓞 E) (a : E),
      b * b' ≠ 0 ∧ (b' : E) ≠ 0 ∧ a = b / b' ∧ a * star a = 1 ∧
      (∀ w ∈ S, w.valuation E a = WithZero.exp (-1 : ℤ) ∨ w.valuation E a = WithZero.exp (1 : ℤ)) ∧
      ∀ w ∈ S, b * b' ∈ w.asIdeal := by
  obtain ⟨b, hb⟩ := ex_b S hS
  let b' := IsCMField.ringOfIntegersComplexConj _ b
  have hb' : star (b : E) = b' := rfl
  have b0 : (b : E) ≠ 0 := fun e => by
    rcases hb w₀ hw₀ with h | h <;> rw [e, zero_div, map_zero] at h <;> exact WithZero.exp_ne_zero h.symm
  have b1 : (b' : E) ≠ 0 := hb' ▸ star_ne_zero.2 b0
  refine ⟨b, b', _, mul_ne_zero (fun e => b0 (by simp [e])) fun e => b1 (by simp [e]), b1, rfl, ?_, hb,
    fun w hw => by_contra fun hc => ?_⟩
  · rw [← hb', star_div₀, star_star, hb']; field_simp
  have h1 := (w.valuation_eq_one_iff_notMem (K := E)).2 fun h => hc (w.asIdeal.mul_mem_right b' h)
  have h3 := (w.valuation_eq_one_iff_notMem (K := E)).2 fun h => hc (w.asIdeal.mul_mem_left b h)
  have h4 : w.valuation _ (b / star (b : E)) = 1 := by
    rw [hb', map_div₀]; exact (congrArg₂ (· / ·) h1 h3).trans (div_one 1)
  rcases hb w hw with h | h <;> rw [h4, ← WithZero.exp_zero, WithZero.exp_inj] at h <;> omega

theorem ex_cL {k F E₀ : Fld} (hF : TR F) (hE : ImaginaryQuadratic E₀) (h : k ≤ F ⊔ E₀) :
    ∃ c : IntermediateField.extendScalars h ≃+* IntermediateField.extendScalars h,
      ∀ (φ : IntermediateField.extendScalars h →+* ℂ) x, φ (c x) = star (φ x) := by
  obtain ⟨fL, cm⟩ := isCMField_sup_of_totallyReal_imaginaryQuadratic hF hE
  have := nf (F ⊔ E₀)
  exact ⟨(IsCMField.complexConj ↥(F ⊔ E₀)).toRingEquiv,
    fun φ x => IsCMField.complexEmbedding_complexConj ↥(F ⊔ E₀) φ x⟩

end DefiniteUnitaryGroup.LocalNormsAndGaloisExtensions
end
section

open scoped NumberField Pointwise TensorProduct
open IsDedekindDomain NumberField AutomorphyLiftingStatement CharactersWithLocalConditions

namespace DefiniteUnitaryGroup
open LocalNormsAndGaloisExtensions

theorem LocalNormsAndGaloisExtensions.nf_ext {k N : Fld} (h : k ≤ N) (f : FiniteDimensional ℚ N) :
    NumberField (IntermediateField.extendScalars h) ∧
      FiniteDimensional k (IntermediateField.extendScalars h) := by
  have : FiniteDimensional ℚ (IntermediateField.extendScalars h) := f
  exact ⟨NumberField.mk, Module.Finite.of_restrictScalars_finite ℚ _ _⟩

theorem LocalNormsAndGaloisExtensions.galOver_sup_of_ker_eq {F F' E₀ : Fld} {A : Type} [Group A] (ξ : Gal F →* A) (hle : F ≤ F')
    (hm : ∀ g : Gal F, (g : G) ∈ Gal F' ↔ ξ g = 1) : GalOver (F ⊔ E₀) (F' ⊔ E₀) := by
  refine ⟨sup_le_sup_right hle _, fun g hg h hh => ?_⟩
  rw [mem_Gal_sup] at hg hh ⊢
  have := (hm (⟨g, hg.1⟩ * ⟨h, Gal_anti hle hh.1⟩ * ⟨g, hg.1⟩⁻¹)).2 (by
    rw [map_mul, map_mul, (hm ⟨h, Gal_anti hle hh.1⟩).1 hh.1]; simp)
  rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv] at this
  exact ⟨this, (Gal E₀).mul_mem ((Gal E₀).mul_mem hg.2 hh.2) ((Gal E₀).inv_mem hg.2)⟩

theorem cyclicExtensionChoice_of_chebotarev_of_poitouTate (hC : Chebotarev) (hPT : PoitouTate) : CyclicExtensionChoice := by
  intro n F E₀ _ _ S hF hE hn h2 ⟨w₀, hw₀⟩ hS
  have := Fact.mk hn
  obtain ⟨b, b', a, b0, b1, ha, a1, hb, hc⟩ := ex_a S hS w₀ hw₀
  obtain ⟨F', ξ, hle, hF', hm, H⟩ := glob hF hE hC hPT hn h2 S hS a a1 (b * b') b0 hc
  obtain ⟨fL, -⟩ := isCMField_sup_of_totallyReal_imaginaryQuadratic hF' hE
  have hG : GalOver (F ⊔ E₀) (F' ⊔ E₀) := galOver_sup_of_ker_eq ξ hle hm
  let L := IntermediateField.extendScalars hG.1
  have gal : IsGalois ↥(F ⊔ E₀) L := gal_ext hG
  have : NumberField L := (nf_ext hG.1 fL).1
  have fd : FiniteDimensional ↥(F ⊔ E₀) L := (nf_ext hG.1 fL).2
  have dim : Module.finrank ↥(F ⊔ E₀) L = n := by
    let f := ξ.comp (Subgroup.inclusion (Gal_sup_le_left : Gal (F ⊔ E₀) ≤ _))
    have hk : (Gal (F' ⊔ E₀)).subgroupOf (Gal (F ⊔ E₀)) = f.ker := by
      ext g
      rw [Subgroup.mem_subgroupOf, mem_Gal_sup, and_iff_left (Gal_sup_le_right g.2)]
      exact hm ⟨g, Gal_sup_le_left g.2⟩
    rw [deg_ext, Subgroup.relIndex, hk, Subgroup.index_ker]
    have h1 := Subgroup.card_subgroup_dvd_card f.range
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, Nat.dvd_prime hn] at h1
    refine h1.resolve_left fun e => ?_
    obtain ⟨P, hP, e'⟩ := ex_above _ w₀
    obtain ⟨-, φ, p1, p2⟩ := (H P w₀ hP e').1 hw₀
    rw [Subgroup.card_eq_one, MonoidHom.range_eq_bot_iff] at e
    exact p2 ((hm ⟨φ, Gal_sup_le_left p1.2⟩).2 (DFunLike.congr_fun e ⟨φ, p1.2⟩))
  have : IsCyclic (L ≃ₐ[↥(F ⊔ E₀)] L) :=
    isCyclic_of_prime_card (p := n) (by rw [IsGalois.card_aut_eq_finrank, dim])
  obtain ⟨σ, hσ⟩ := IsCyclic.exists_generator (α := L ≃ₐ[↥(F ⊔ E₀)] L)
  have eL : GaloisFixingSubgroupOfAlgebra L = Gal (F' ⊔ E₀) := galoisFixingSubgroupOfAlgebra_eq_gal (F' ⊔ E₀)
  have up : ∀ J : Subgroup G, J ⊓ Gal F ≤ Gal F' → J ⊓ Gal (F ⊔ E₀) ≤ GaloisFixingSubgroupOfAlgebra L := fun J h g hg => by
    rw [eL]
    exact mem_Gal_sup.2 ⟨h ⟨hg.1, Gal_sup_le_left hg.2⟩, Gal_sup_le_right hg.2⟩
  have inS : ∀ w ∈ S, IsField (Ew _ w ⊗[↥(F ⊔ E₀)] L) ∧
      ∀ y : Ew _ w ⊗[↥(F ⊔ E₀)] L, Algebra.norm (Ew _ w) y ≠ algebraMap _ _ a := fun w hw => by
    obtain ⟨P, hP, e⟩ := ex_above _ w
    obtain ⟨p0, φ, p1, p2⟩ := (H P w hP e).1 hw
    exact loc_in hn dim P w e (up _ p0) (fun h => p2 (Gal_sup_le_left (eL.le (h p1)))) a (hb w hw)
  obtain ⟨cL, hcL⟩ := ex_cL hF' hE hG.1
  refine ⟨L, inferInstance, inferInstance, fd, σ, cL, a,
    gal, dim, hσ, hcL, a1,
    fun w hw => ?_, fun w hw => (inS w hw).1, fun w hw => (inS w hw).2⟩
  obtain ⟨P, hP, e⟩ := ex_above _ w
  exact loc_out hn dim P w e b b' b1 a ha (((H P w hP e).2 hw).imp (up _) fun ⟨p1, p2, h⟩ =>
    ⟨p1, p2, h.imp (up _) fun ⟨α, h1, h2⟩ => ⟨α, h1, fun g hg => h2 g ⟨hg.1, Gal_sup_le_left hg.2⟩⟩⟩)

end DefiniteUnitaryGroup
end
