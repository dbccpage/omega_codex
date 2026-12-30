import Gln.ForMathlib.GroupTheory.FiniteAbelian.Duality
import Gln.ForMathlib.NumberTheory.ClassFieldTheory.Kummer.PowerIndex
import Gln.ForMathlib.NumberTheory.ClassFieldTheory.Kummer.PowerResidueSymbol
import Gln.ForMathlib.NumberTheory.ClassFieldTheory.Reciprocity.ArtinReciprocity

noncomputable section
namespace ClassFieldTheory
open NumberField AlgebraicNumberTheory GroupIndex
open scoped Classical IsMulCommutative

variable {K : Type} [Field K] [NumberField K]

def oneOnDivisors (s : Ideal (𝓞 K)) (χ : NonzeroPrime K → ℂˣ) (v : NonzeroPrime K) : ℂˣ := if v.asIdeal ∣ s then 1 else χ v

theorem idealLift_dropPrimes (s : Ideal (𝓞 K)) (χ : NonzeroPrime K → ℂˣ) (d : IdealGroup K) :
    idealLift χ (dropPrimes s d) = idealLift (oneOnDivisors s χ) d := by
  have : (idealLift χ).comp (dropPrimes s) = idealLift (oneOnDivisors s χ) := IdealGroup.hom_ext fun v => by
    rw [MonoidHom.comp_apply, dropPrimes_ofPrime, idealLift_ofPrime, oneOnDivisors]
    split_ifs
    · exact map_one _
    · exact idealLift_ofPrime _ _
  exact DFunLike.congr_fun this d

def elementCharacter (s : Ideal (𝓞 K)) (χ : NonzeroPrime K → ℂˣ) : Kˣ →* ℂˣ :=
  (idealLift (oneOnDivisors s χ)).comp (principalIdealHom K)

theorem elementCharacter_apply (s : Ideal (𝓞 K)) (χ : NonzeroPrime K → ℂˣ) (y : Kˣ) :
    elementCharacter s χ y = idealLift (oneOnDivisors s χ) (principalIdeal (y : K)) := rfl

theorem elementCharacter_mul (s : Ideal (𝓞 K)) (χ χ' : NonzeroPrime K → ℂˣ) : elementCharacter s (χ * χ') = elementCharacter s χ * elementCharacter s χ' := by
  have : idealLift (oneOnDivisors s (χ * χ')) = idealLift (oneOnDivisors s χ) * idealLift (oneOnDivisors s χ') := IdealGroup.hom_ext fun v => by
    rw [MonoidHom.mul_apply, idealLift_ofPrime, idealLift_ofPrime, idealLift_ofPrime]
    unfold oneOnDivisors
    split_ifs <;> simp
  ext y
  rw [MonoidHom.mul_apply, elementCharacter_apply, elementCharacter_apply, elementCharacter_apply, this, MonoidHom.mul_apply]

def elementCharacterHom (s : Ideal (𝓞 K)) : (NonzeroPrime K → ℂˣ) →* (Kˣ →* ℂˣ) := MonoidHom.mk' (elementCharacter s) (elementCharacter_mul s)

theorem elementCharacter_eq_one_of_mem_sUnits (s : Ideal (𝓞 K)) (χ : NonzeroPrime K → ℂˣ) (y : Kˣ) (hy : y ∈ sUnits s) : elementCharacter s χ y = 1 := by
  rw [elementCharacter_apply, ← idealLift_one (principalIdeal (y : K))]
  refine idealLift_congr _ _ _ fun v hv => ?_
  have : v.asIdeal ∣ s := by
    by_contra h
    exact hv ((valuation_eq_one_iff_ord_principalIdeal_eq_zero v y.ne_zero).1 ((mem_sUnits s y).1 hy v h))
  simp [oneOnDivisors, this]

theorem elementCharacter_eq_one_of_mem_nthPowers (n : ℕ) (s : Ideal (𝓞 K)) (χ : NonzeroPrime K → ℂˣ) (h : ∀ v : NonzeroPrime K, ¬ v.asIdeal ∣ s → χ v ^ n = 1)
    (y : Kˣ) (hy : y ∈ nthPowers K n) : elementCharacter s χ y = 1 := by
  obtain ⟨z, rfl⟩ := hy
  have : idealLift (oneOnDivisors s χ) ^ n = 1 := IdealGroup.hom_ext fun v => by
    rw [MonoidHom.pow_apply, idealLift_ofPrime, MonoidHom.one_apply, oneOnDivisors]
    split_ifs with hv
    · exact one_pow _
    · exact h v hv
  rw [powMonoidHom_apply, map_pow, elementCharacter_apply, ← MonoidHom.pow_apply, this, MonoidHom.one_apply]

theorem eq_of_elementCharacter_eq (s : Ideal (𝓞 K)) (hs : ∀ d ∈ coprimeIdeals s, ∃ x : K, x ≠ 0 ∧ dropPrimes s (principalIdeal x) = d)
    (χ χ' : NonzeroPrime K → ℂˣ) (h : elementCharacter s χ = elementCharacter s χ') (v : NonzeroPrime K) (hv : ¬ v.asIdeal ∣ s) : χ v = χ' v := by
  obtain ⟨x, hx, hd⟩ := hs (ofPrime v) (ofPrime_mem_coprimeIdeals s v hv)
  have := DFunLike.congr_fun h (Units.mk0 x hx)
  rwa [elementCharacter_apply, elementCharacter_apply, ← idealLift_dropPrimes, ← idealLift_dropPrimes, Units.val_mk0, hd, idealLift_ofPrime, idealLift_ofPrime] at this

theorem principalIdeal_mem_rayIdeals_of_mem_congruenceClosure [IsTotallyComplex K] (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) (T : Finset (NonzeroPrime K)) (k : ℕ) (hk : 0 < k)
    (h : ∀ v : NonzeroPrime K, v.asIdeal ∣ m → v ∈ T ∧ multiplicity v.asIdeal m ≤ k) (y : Kˣ) (hy : y ∈ congruenceClosure T k) :
    principalIdeal (y : K) ∈ rayIdeals m := by
  refine (mem_rayIdeals m hm _).2 ⟨y, (mem_rayElements m hm y).2 ⟨fun v hv => ?_, fun φ => ?_⟩, rfl⟩
  · exact (valuation_sub_one_le_of_mem_congruenceClosure T k hk y hy v (h v hv).1).trans (exp_neg_natCast_anti ((untopD_emultiplicity_eq_multiplicity v hm).trans_le (h v hv).2))
  · refine absurd (?_ : ComplexEmbedding.IsReal (Complex.ofRealHom.comp φ))
      (IsTotallyComplex.complexEmbedding_not_isReal _)
    rw [ComplexEmbedding.isReal_iff]
    ext z
    simp [ComplexEmbedding.conjugate_coe_eq]

theorem elementCharacter_eq_one_of_mem_congruenceClosure [IsTotallyComplex K] (n : ℕ) (hn : 0 < n) (ζ : K) (hζ : IsPrimitiveRoot ζ n)
    (s : Ideal (𝓞 K)) (hs : s ≠ ⊥) (hns : Ideal.span {(n : 𝓞 K)} ∣ s) (x : Kˣ) (hx : x ∈ sUnits s)
    (χ : NonzeroPrime K → ℂˣ) (M : Type) [Field M] [NumberField M] [Algebra K M] [IsAbelianGalois K M]
    (θ : M) (ψ : Gal(M/K) →* ℂˣ) (hθ : θ ^ n = algebraMap K M x) (ht : IntermediateField.adjoin K {θ} = ⊤)
    (hψ : ∀ v : NonzeroPrime K, v.valuation K (x : K) = 1 → ¬ v.asIdeal ∣ Ideal.span {(n : 𝓞 K)} →
      ∀ σ : Gal(M/K), IsFrobeniusAbove v σ → ψ σ = χ v) :
    ∃ k₀ : ℕ, ∀ k, k₀ ≤ k → ∀ S₁ S₂ : Finset (NonzeroPrime K), (∀ v : NonzeroPrime K, v.asIdeal ∣ s → v ∈ S₁ ∨ v ∈ S₂) →
      x ∈ nthPowers K n ⊔ congruenceClosure S₂ k → ∀ y ∈ congruenceClosure S₁ k, elementCharacter s χ y = 1 := by
  obtain ⟨k₁, hk₁0, hk₁⟩ := exists_split_of_mem_nthPowers_sup n hn ζ hζ (Ideal.finite_factors hs).toFinset
  obtain ⟨m₀, hm₀, hram, hker⟩ := exists_rayIdeals_le_ker_artinMap (K := K) (L := M)
  obtain ⟨k₂, hk₂⟩ := exists_forall_multiplicity_le m₀ hm₀
  refine ⟨max k₁ k₂, fun k hk S₁ S₂ hS hxD y hy => ?_⟩
  have hk1 : k₁ ≤ k := le_trans (le_max_left _ _) hk
  have hk2 : k₂ ≤ k := le_trans (le_max_right _ _) hk
  have hsp : ∀ v : NonzeroPrime K, v.asIdeal ∣ s → v ∈ S₂ → Algebra.IsUnramifiedIn (𝓞 M) v.asIdeal ∧ IsFrobeniusAbove v (1 : Gal(M/K)) :=
    fun v hv h2 => hk₁ k hk1 S₂ x hxD M θ hθ ht v (by simpa using hv) h2
  have hxv := (mem_sUnits s x).1 hx
  have hP : principalIdeal (y : K) ∈ rayIdeals m₀ := by
    refine principalIdeal_mem_rayIdeals_of_mem_congruenceClosure m₀ hm₀ S₁ k (by omega) (fun v hv => ⟨?_, (hk₂ v hv).trans hk2⟩) y hy
    have hr := (hram v).1 hv
    have hvs : v.asIdeal ∣ s := by
      by_contra h
      exact hr (isUnramifiedIn_of_radical n hn ζ hζ θ x hθ ht v (hxv v h) fun h' => h (h'.trans hns))
    exact (hS v hvs).resolve_right fun h2 => hr (hsp v hvs h2).1
  have h2 : idealLift (ψ ∘ frobeniusElement M) (principalIdeal (y : K)) = 1 := by
    rw [← comp_idealLift, MonoidHom.comp_apply, ← artinMap, MonoidHom.mem_ker.1 (hker hP), map_one]
  rw [elementCharacter_apply, ← h2]
  refine idealLift_congr _ _ _ fun v hv => ?_
  unfold oneOnDivisors
  split_ifs with hvs
  · have h3 : v ∈ S₂ := (hS v hvs).resolve_left fun h => hv ((valuation_eq_one_iff_ord_principalIdeal_eq_zero v y.ne_zero).1
      (valuation_eq_one_of_sub_one_lt_one v (valuation_lt_one_of_le_exp_neg (by omega)
        (valuation_sub_one_le_of_mem_congruenceClosure S₁ k (by omega) y hy v h))))
    have h4 := isConj_of_isFrobeniusAbove v (hsp v hvs h3).1 _ _ (hsp v hvs h3).2 (isFrobeniusAbove_frobeniusElement v)
    rw [Function.comp_apply, isConj_one_right.1 h4, map_one]
  · exact (hψ v (hxv v hvs) (fun h' => hvs (h'.trans hns)) _ (isFrobeniusAbove_frobeniusElement v)).symm

theorem exists_matchesCofinitely_of_pow_eq_one [IsTotallyComplex K] (n : ℕ) (hn : 0 < n) (ζ : K) (hζ : IsPrimitiveRoot ζ n) (m : Ideal (𝓞 K)) (hm : m ≠ ⊥)
    (χ : NonzeroPrime K → ℂˣ) (h : IsRayCharacter m χ) (hχ : ∀ v : NonzeroPrime K, ¬ v.asIdeal ∣ m → χ v ^ n = 1)
    (T : Finset (NonzeroPrime K)) (hT : ∀ v ∈ T, ¬ v.asIdeal ∣ m ∧ χ v = 1) :
    ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : Algebra K M) (_ : IsGalois K M) (ψ : Gal(M/K) →* ℂˣ),
      MatchesCofinitely ψ χ ∧ ∀ v ∈ T, Algebra.IsUnramifiedIn (𝓞 M) v.asIdeal ∧ IsFrobeniusAbove v (1 : Gal(M/K)) := by
  obtain ⟨φ⟩ : Nonempty (K →+* ℂ) := inferInstance
  let ι : rootsOfUnity n K →* ℂˣ := (Units.map (φ : K →* ℂ)).comp (rootsOfUnity n K).subtype
  have hι : Function.Injective ι :=
    (Units.map_injective φ.injective).comp Subtype.val_injective
  obtain ⟨c, hc1, hc2, hc3⟩ := exists_powerResidue_character n hn ζ hζ ι hι
  obtain ⟨c₀, hc₀, hgen⟩ := exists_forall_dropPrimes_principalIdeal_eq (K := K)
  obtain ⟨s, hs, hms, hns, hcs, hTs⟩ : ∃ s : Ideal (𝓞 K), s ≠ ⊥ ∧ m ∣ s ∧ Ideal.span {(n : 𝓞 K)} ∣ s ∧
      Ideal.span {(c₀ : 𝓞 K)} ∣ s ∧ ∀ v ∈ T, v.asIdeal ∣ s := by
    have h0 : ∀ j : ℕ, 0 < j → Ideal.span {(j : 𝓞 K)} ≠ ⊥ := fun j hj => by
      rw [Ne, Ideal.span_singleton_eq_bot]; exact_mod_cast hj.ne'
    refine ⟨m * Ideal.span {(n : 𝓞 K)} * Ideal.span {(c₀ : 𝓞 K)} * ∏ v ∈ T, v.asIdeal, ?_, ?_, ?_, ?_, ?_⟩
    · exact mul_ne_zero (mul_ne_zero (mul_ne_zero hm (h0 n hn)) (h0 c₀ hc₀))
        (Finset.prod_ne_zero_iff.2 fun v _ => v.ne_bot)
    · exact ((dvd_mul_right _ _).mul_right _).mul_right _
    · exact ((dvd_mul_left _ _).mul_right _).mul_right _
    · exact (dvd_mul_left _ _).mul_right _
    · exact fun v hv => (Finset.dvd_prod_of_mem _ hv).mul_left _
  have hgen := hgen s hs hcs
  obtain ⟨S, hS⟩ : ∃ S : Finset (NonzeroPrime K), ∀ v, v ∈ S ↔ v.asIdeal ∣ s :=
    ⟨(Ideal.finite_factors hs).toFinset, fun v => by simp⟩
  have hTS : T ⊆ S := fun v hv => (hS v).2 (hTs v hv)
  have hcard : Nat.card {v : NonzeroPrime K // v.asIdeal ∣ s} = S.card := Nat.subtype_card S hS
  have hE := relIndex_nthPowers_sUnits hn hζ s hs
  rw [hcard] at hE
  have hfin : Finite (sUnits s ⧸ (nthPowers K n).subgroupOf (sUnits s)) :=
    Nat.finite_of_card_ne_zero (show (nthPowers K n).relIndex (sUnits s) ≠ 0 by rw [hE]; positivity)
  let B : Kˣ →* (Kˣ →* ℂˣ) := (elementCharacterHom s).comp c
  have hB : ∀ x, B x = 1 ↔ x ∈ nthPowers K n := by
    intro x
    constructor
    · intro hx
      refine hc2 x (Filter.eventually_cofinite.2 ((Ideal.finite_factors hs).subset fun v hv => ?_))
      by_contra hvs
      exact hv (eq_of_elementCharacter_eq s hgen (c x) 1 (hx.trans (map_one (elementCharacterHom s)).symm) v hvs)
    · rintro ⟨y, rfl⟩
      have : c (powMonoidHom n y) = 1 := by
        rw [powMonoidHom_apply, map_pow]
        exact funext fun v => hc1 y v
      rw [MonoidHom.comp_apply, this, map_one]
  have hkey : ∀ x : sUnits s, ∃ k₀ : ℕ, ∀ k, k₀ ≤ k → ∀ S₁ S₂ : Finset (NonzeroPrime K),
      (∀ v : NonzeroPrime K, v.asIdeal ∣ s → v ∈ S₁ ∨ v ∈ S₂) →
      (x : Kˣ) ∈ nthPowers K n ⊔ congruenceClosure S₂ k → ∀ y ∈ congruenceClosure S₁ k, B x y = 1 := by
    intro x
    obtain ⟨M, _, _, _, _, θ, ψ, hθ, ht, hψ⟩ := hc3 x
    exact elementCharacter_eq_one_of_mem_congruenceClosure n hn ζ hζ s hs hns x x.2 (c x) M θ ψ hθ ht hψ
  choose kk hkk using hkey
  obtain ⟨k₀, hk₀⟩ := (Set.finite_range
    fun q : sUnits s ⧸ (nthPowers K n).subgroupOf (sUnits s) => kk q.out).bddAbove
  have hpair : ∀ k, k₀ ≤ k → ∀ S₁ S₂ : Finset (NonzeroPrime K), (∀ v : NonzeroPrime K, v.asIdeal ∣ s → v ∈ S₁ ∨ v ∈ S₂) →
      ∀ x ∈ (nthPowers K n ⊔ congruenceClosure S₂ k) ⊓ sUnits s, ∀ y ∈ (nthPowers K n ⊔ congruenceClosure S₁ k) ⊔ sUnits s, B x y = 1 := by
    intro k hk S₁ S₂ h12 x hx
    obtain ⟨p, hp⟩ := QuotientGroup.mk_out_eq_mul ((nthPowers K n).subgroupOf (sUnits s)) ⟨x, hx.2⟩
    have hp' : ((p : sUnits s) : Kˣ) ∈ nthPowers K n := p.2
    have h1 := hkk _ k ((hk₀ ⟨QuotientGroup.mk ⟨x, hx.2⟩, rfl⟩).trans hk) S₁ S₂ h12
    rw [hp, Subgroup.coe_mul, map_mul, (hB _).2 hp'] at h1
    have h2 : ∀ y ∈ congruenceClosure S₁ k, B x y = 1 := fun y hy => by
      simpa using h1 (mul_mem hx.1 (Subgroup.mem_sup_left hp')) y hy
    exact sup_le (a := nthPowers K n ⊔ congruenceClosure S₁ k) (c := (B x).ker)
      (sup_le (elementCharacter_eq_one_of_mem_nthPowers n s _ fun v _ => hc1 x v) h2) (elementCharacter_eq_one_of_mem_sUnits s _)
  obtain ⟨k₁, hk₁⟩ := index_nthPowers_sup_congruence_le n hn ζ hζ (S \ T)
  obtain ⟨k₂, hk₂⟩ := index_nthPowers_sup_congruence_le n hn ζ hζ T
  obtain ⟨k₃, hk₃⟩ := exists_forall_multiplicity_le m hm
  obtain ⟨k₄, hk₄0, hk₄⟩ := exists_split_of_mem_nthPowers_sup n hn ζ hζ T
  obtain ⟨k, e0, e1, e2, e3, e4⟩ : ∃ k, k₀ ≤ k ∧ k₁ ≤ k ∧ k₂ ≤ k ∧ k₃ ≤ k ∧ k₄ ≤ k :=
    ⟨k₀ + k₁ + k₂ + k₃ + k₄, by omega, by omega, by omega, by omega, by omega⟩
  have hk : 0 < k := by omega
  have hcov : ∀ v : NonzeroPrime K, v.asIdeal ∣ s → v ∈ S \ T ∨ v ∈ T := fun v hv => by
    have := (hS v).2 hv
    rw [Finset.mem_sdiff]; tauto
  obtain ⟨x, hx, hxχ⟩ := exists_pairing_eq_of_index_mul_le (nthPowers K n) (sUnits s) (nthPowers K n ⊔ congruenceClosure (S \ T) k) (nthPowers K n ⊔ congruenceClosure T k) B
    le_sup_left le_sup_left hB (hpair k e0 _ _ hcov) (hpair k e0 _ _ fun v hv => (hcov v hv).symm)
    (hk₁ k e1).1 (hk₂ k e2).1 (by
      refine (Nat.mul_le_mul (hk₁ k e1).2 (hk₂ k e2).2).trans ?_
      rw [Finset.prod_sdiff hTS, Finset.prod_mul_distrib, Finset.prod_const, hE]
      have := prod_absNorm_pow_multiplicity_le (K := K) n hn S
      rw [IsTotallyComplex.finrank] at this
      refine (Nat.mul_le_mul_left _ this).trans (le_of_eq ?_)
      ring) (elementCharacter s χ) (by
      refine sup_le (a := nthPowers K n ⊔ congruenceClosure (S \ T) k) (c := (elementCharacter s χ).ker)
        (sup_le (elementCharacter_eq_one_of_mem_nthPowers n s _ fun v hv => hχ v fun h' => hv (h'.trans hms)) fun y hy => ?_) (elementCharacter_eq_one_of_mem_sUnits s _)
      have hP := principalIdeal_mem_rayIdeals_of_mem_congruenceClosure m hm (S \ T) k hk (fun v hv => ⟨Finset.mem_sdiff.2
        ⟨(hS v).2 (hv.trans hms), fun h' => (hT v h').1 hv⟩, (hk₃ v hv).trans e3⟩) y hy
      rw [MonoidHom.mem_ker, elementCharacter_apply, ← MonoidHom.mem_ker.1 (h hP)]
      refine idealLift_congr _ _ _ fun v hv => ?_
      unfold oneOnDivisors
      split_ifs with hvs
      · have h3 : v ∈ T := (hcov v hvs).resolve_left fun h' => hv ((valuation_eq_one_iff_ord_principalIdeal_eq_zero v y.ne_zero).1
          (valuation_eq_one_of_sub_one_lt_one v (valuation_lt_one_of_le_exp_neg hk
        (valuation_sub_one_le_of_mem_congruenceClosure _ k hk y hy v h'))))
        exact (hT v h3).2.symm
      · rfl)
  obtain ⟨M, _, _, _, _, θ, ψ, hθ, ht, hψ⟩ := hc3 x
  refine ⟨M, inferInstance, inferInstance, inferInstance, inferInstance, ψ, ?_,
    fun v hv => hk₄ k e4 T x hx.1 M θ hθ ht v hv hv⟩
  refine Filter.eventually_cofinite.2 ((Ideal.finite_factors hs).subset fun v hv => ?_)
  by_contra hvs
  refine hv fun σ hσ => ?_
  rw [hψ v ((mem_sUnits s x).1 hx.2 v hvs) (fun h' => hvs (h'.trans hns)) σ hσ]
  exact eq_of_elementCharacter_eq s hgen _ _ hxχ v hvs

end ClassFieldTheory
