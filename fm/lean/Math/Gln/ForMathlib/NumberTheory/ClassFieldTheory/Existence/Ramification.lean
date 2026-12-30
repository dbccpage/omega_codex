import Gln.ForMathlib.NumberTheory.ClassFieldTheory.Existence.Matching
import Gln.ForMathlib.NumberTheory.ClassFieldTheory.Kummer.Existence

noncomputable section
namespace ClassFieldTheory
open NumberField IsDedekindDomain AlgebraicNumberTheory
open scoped Classical IsMulCommutative

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

theorem exists_isTotallyComplex_root_of_odd_prime (l : ℕ) (hl : l.Prime) (h2 : l ≠ 2) :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (_ : Algebra K F) (_ : IsGalois K F)
      (_ : IsTotallyComplex F) (ζ : F), IsPrimitiveRoot ζ l ∧
        ∀ t : NonzeroPrime F, ¬ l ∣ t.asIdeal.ramificationIdx (𝓞 K) := by
  have : NeZero l := ⟨hl.ne_zero⟩
  let F := CyclotomicField l K
  have : IsGalois K F := IsCyclotomicExtension.isGalois {l} K F
  have hζ := IsCyclotomicExtension.zeta_spec l K F
  have htc : IsTotallyComplex F := isTotallyComplex_of_forall_ringHom_real fun φ => by
    have h1 : φ (IsCyclotomicExtension.zeta l K F) ^ l = 1 := by rw [← map_pow, hζ.pow_eq_one, map_one]
    have h3 : φ (IsCyclotomicExtension.zeta l K F) = φ 1 := by
      rw [map_one]
      exact (hl.odd_of_ne_two h2).pow_injective (by simpa using h1)
    exact hζ.ne_one hl.one_lt (φ.injective h3)
  refine ⟨F, inferInstance, inferInstance, inferInstance, inferInstance, htc, _, hζ, fun t hd => ?_⟩
  have hdeg : Module.finrank K F ≤ l - 1 := by
    rw [(hζ.powerBasis K).finrank, IsPrimitiveRoot.powerBasis_dim, ← Nat.totient_prime hl,
      ← Polynomial.natDegree_cyclotomic l K]
    refine Polynomial.natDegree_le_of_dvd (minpoly.dvd _ _ ?_) (Polynomial.cyclotomic_ne_zero l K)
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic]
    exact hζ.isRoot_cyclotomic hl.pos
  have hle := Nat.le_of_dvd Module.finrank_pos (hd.trans (dvd_of_mul_right_dvd (ramificationIdx_mul_inertiaDeg_dvd_finrank t)))
  have := hl.two_le
  omega

theorem exists_isTotallyComplex_odd_ramificationIdx (v : NonzeroPrime K) :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (_ : Algebra K F) (_ : IsGalois K F)
      (_ : IsTotallyComplex F) (ζ : F), IsPrimitiveRoot ζ 2 ∧
        ∀ t : NonzeroPrime F, t.under (𝓞 K) = v → ¬ 2 ∣ t.asIdeal.ramificationIdx (𝓞 K) := by
  have hneg : IsPrimitiveRoot (-1 : K) 2 := IsPrimitiveRoot.neg_one 0 (by decide)
  obtain ⟨k₀, hk⟩ := exists_split_of_valuation_sub_one_le 2 two_pos (-1 : K) hneg v
  obtain ⟨δ, hδ0, hδ, hφ⟩ := exists_valuation_sub_le_and_signs {v} (fun _ => 1) k₀ (fun _ => false)
  obtain ⟨F, _, _, _, _, θ, hθ2, htop⟩ := exists_kummerExtension 2 two_pos _ hneg (Units.mk0 δ hδ0)
  rw [Units.val_mk0] at hθ2
  have hu := hk F θ δ hθ2 htop (hδ v (by simp))
  have htc : IsTotallyComplex F := isTotallyComplex_of_forall_ringHom_real fun φ => by
    have h1 : φ.comp (algebraMap K F) δ < 0 := by simpa using hφ (φ.comp (algebraMap K F))
    rw [RingHom.comp_apply, ← hθ2, map_pow] at h1
    nlinarith [sq_nonneg (φ θ)]
  refine ⟨F, inferInstance, inferInstance, inferInstance, inferInstance, htc, -1,
    IsPrimitiveRoot.neg_one 0 (by decide), fun t ht hd => ?_⟩
  rw [isUnramifiedIn_iff.1 hu.1 t ht] at hd
  norm_num at hd

theorem exists_isTotallyComplex_root_not_dvd_ramificationIdx (l : ℕ) (hl : l.Prime) (v : NonzeroPrime K) :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (_ : Algebra K F) (_ : IsGalois K F)
      (_ : IsTotallyComplex F) (ζ : F), IsPrimitiveRoot ζ l ∧
        ∀ t : NonzeroPrime F, t.under (𝓞 K) = v → ¬ l ∣ t.asIdeal.ramificationIdx (𝓞 K) := by
  rcases eq_or_ne l 2 with rfl | h2
  · exact exists_isTotallyComplex_odd_ramificationIdx v
  · obtain ⟨F, i1, i2, i3, i4, i5, ζ, h1, h3⟩ := exists_isTotallyComplex_root_of_odd_prime (K := K) l hl h2
    exact ⟨F, i1, i2, i3, i4, i5, ζ, h1, fun t _ => h3 t⟩

theorem ramificationIdx_dvd_of_matchesCofinitely [IsGalois K L] (χ : NonzeroPrime K → ℂˣ) (ψ : Gal(L/K) →* ℂˣ) (hi : Function.Injective ψ)
    (h : MatchesCofinitely ψ χ) {F M : Type} [Field F] [NumberField F] [Algebra K F] [Field M] [NumberField M] [Algebra F M]
    [IsGalois F M] (ψM : Gal(M/F) →* ℂˣ) (hM : MatchesCofinitely ψM (normPullback F χ)) (v : NonzeroPrime K)
    (hT : ∀ t : NonzeroPrime F, t.under (𝓞 K) = v → Algebra.IsUnramifiedIn (𝓞 M) t.asIdeal) (w : NonzeroPrime L) (hw : w.under (𝓞 K) = v) :
    ∃ t : NonzeroPrime F, t.under (𝓞 K) = v ∧ w.asIdeal.ramificationIdx (𝓞 K) ∣ t.asIdeal.ramificationIdx (𝓞 K) := by
  obtain ⟨N, _, _, _, _, _, _, _, _⟩ := exists_isGalois_over (K := K) (L := L) (E := F)
  have : IsGalois F N := IsGalois.tower_top_of_isGalois K F N
  let r : Gal(N/F) →* Gal(L/K) :=
    (AlgEquiv.restrictNormalHom L).comp (AlgEquiv.restrictScalarsHom K)
  have hr : ∀ (τ : Gal(N/F)) (x : L), algebraMap L N (r τ x) = τ (algebraMap L N x) := fun τ x =>
    AlgEquiv.restrictNormal_commutes (τ.restrictScalars K) L x
  let S : IntermediateField F N := IntermediateField.fixedField r.ker
  have hLS : ∀ x : L, algebraMap L N x ∈ S := fun x g => by
    change (g : Gal(N/F)) (algebraMap L N x) = algebraMap L N x
    rw [← hr, MonoidHom.mem_ker.1 g.2, AlgEquiv.one_apply]
  let _ : Algebra L S := ((algebraMap L N).codRestrict S hLS).toAlgebra
  have : IsScalarTower K L S := IsScalarTower.of_algebraMap_eq fun x => Subtype.ext <| by
    change algebraMap K N x = algebraMap L N (algebraMap K L x)
    exact IsScalarTower.algebraMap_apply K L N x
  have : NumberField S := NumberField.of_module_finite F S
  have : IsGalois F S := IsGalois.of_fixedField_normal_subgroup r.ker
  let q : Gal(S/F) →* Gal(L/K) :=
    (AlgEquiv.restrictNormalHom L).comp (AlgEquiv.restrictScalarsHom K)
  have hq : ∀ (τ : Gal(S/F)) (x : L), algebraMap L S (q τ x) = τ (algebraMap L S x) := fun τ x =>
    AlgEquiv.restrictNormal_commutes (τ.restrictScalars K) L x
  have hqi : Function.Injective q := by
    rw [injective_iff_map_eq_one]
    intro τ hτ
    have hker : τ.liftNormal N ∈ r.ker := by
      refine MonoidHom.mem_ker.2 (AlgEquiv.ext fun x => (algebraMap L N).injective ?_)
      rw [hr, AlgEquiv.one_apply]
      have h1 : τ (algebraMap L S x) = algebraMap L S x := by rw [← hq, hτ, AlgEquiv.one_apply]
      have h2 := τ.liftNormal_commutes N (algebraMap L S x)
      rw [h1] at h2
      exact h2
    refine AlgEquiv.ext fun x => Subtype.ext ?_
    exact (τ.liftNormal_commutes N x).symm.trans (x.2 ⟨_, hker⟩)
  have hm : MatchesCofinitely (ψ.comp q) (normPullback F χ) := MatchesCofinitely.normPullback_of_restrict (M := S) χ ψ h _ fun _ => rfl
  obtain ⟨f⟩ := nonempty_algHom_of_matchesCofinitely (K := F) (L := S) (M := M) (normPullback F χ) (ψ.comp q) ψM (hi.comp hqi) hm hM
  let _ : Algebra S M := f.toRingHom.toAlgebra
  have : IsScalarTower F S M := IsScalarTower.of_algebraMap_eq fun x => (f.commutes x).symm
  obtain ⟨u, rfl⟩ := exists_under_eq (L := S) w
  have ht : HeightOneSpectrum.under (𝓞 K) (u.under (𝓞 F)) = v := by rw [under_under_eq, ← under_under_eq (L := L) u, hw]
  refine ⟨u.under (𝓞 F), ht, ?_⟩
  have h1 : u.asIdeal.ramificationIdx (𝓞 F) = 1 :=
    isUnramifiedIn_iff.1 ((isUnramifiedIn_tower_iff (L := S) (u.under (𝓞 F))).1 (hT _ ht)).1 u rfl
  have h2 := Ideal.ramificationIdx_tower (R := 𝓞 K) (u.under (𝓞 F)).asIdeal u.asIdeal
  rw [h1, mul_one, Ideal.ramificationIdx_tower (u.under (𝓞 L)).asIdeal u.asIdeal] at h2
  exact Dvd.intro _ h2

theorem isGaloisCofinitely_of_isPrimitiveRoot (n : ℕ) (hn : 0 < n) (ζ : K) (hζ : IsPrimitiveRoot ζ (4 * n)) (m : Ideal (𝓞 K)) (hm : m ≠ ⊥)
    (χ : NonzeroPrime K → ℂˣ) (hχ : IsRayCharacter m χ) (hp : ∀ v : NonzeroPrime K, ¬ v.asIdeal ∣ m → χ v ^ n = 1) : IsGaloisCofinitely χ := by
  have hi : IsPrimitiveRoot (ζ ^ n) 4 := hζ.pow (by omega) (mul_comm 4 n)
  have : IsTotallyComplex K := isTotallyComplex_of_forall_ringHom_real fun φ => by
    have h2 : φ (ζ ^ n) ^ 4 = 1 := by rw [← map_pow, hi.pow_eq_one, map_one]
    have h3 : (φ (ζ ^ n)) ^ 2 = 1 := by nlinarith [sq_nonneg (φ (ζ ^ n))]
    have h4 : (ζ ^ n) ^ 2 = 1 := φ.injective (by rw [map_pow, h3, map_one])
    exact hi.pow_ne_one_of_pos_of_lt (by decide) (by decide) h4
  obtain ⟨M, i1, i2, i3, i4, ψ, h, -⟩ :=
    exists_matchesCofinitely_of_pow_eq_one n hn (ζ ^ 4) (hζ.pow (by omega) rfl) m hm χ hχ hp ∅ (by simp)
  exact ⟨M, i1, i2, i3, i4, ψ, h⟩

theorem isGaloisCofinitely_of_abelian_extension_root (n : ℕ) (hn : 0 < n) (d : ℕ) : ∀ (K : Type) [Field K] [NumberField K] (C : Type) [Field C]
    [NumberField C] [Algebra K C] [IsAbelianGalois K C] (ζ : C), IsPrimitiveRoot ζ (4 * n) → Module.finrank K C = d →
    ∀ (m : Ideal (𝓞 K)) (χ : NonzeroPrime K → ℂˣ), m ≠ ⊥ → IsRayCharacter m χ →
      (∀ v : NonzeroPrime K, ¬ v.asIdeal ∣ m → χ v ^ n = 1) → IsGaloisCofinitely χ := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro K _ _ C _ _ _ _ ζ hζ hd m χ hm hχ hp
    by_cases hd1 : d = 1
    · subst hd1
      have hbot : (⊥ : Subalgebra K C) = ⊤ := Subalgebra.bot_eq_top_of_finrank_eq_one hd
      obtain ⟨z, rfl⟩ := Algebra.mem_bot.1 (hbot ▸ Algebra.mem_top : ζ ∈ (⊥ : Subalgebra K C))
      exact isGaloisCofinitely_of_isPrimitiveRoot n hn z (hζ.of_map_of_injective (algebraMap K C).injective) m hm χ hχ hp
    · have : Nontrivial Gal(C/K) := by
        rw [← Finite.one_lt_card_iff_nontrivial, IsGalois.card_aut_eq_finrank, hd]
        have := hd ▸ (Module.finrank_pos : 0 < Module.finrank K C)
        omega
      obtain ⟨g, hg⟩ := exists_ne (1 : Gal(C/K))
      obtain ⟨φ, hφ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity Gal(C/K) ℂ hg
      let E : IntermediateField K C := IntermediateField.fixedField φ.ker
      have : IsCyclic Gal(E/K) := isCyclic_of_surjective
        (((QuotientGroup.quotientKerEquivRange φ).symm.trans (IsGalois.normalAutEquivQuotient φ.ker)).toMonoidHom)
        (MulEquiv.surjective _)
      have hlt : Module.finrank E C < d := by
        rw [IntermediateField.finrank_fixedField_eq_card, ← hd, ← IsGalois.card_aut_eq_finrank]
        refine lt_of_le_of_ne (Subgroup.card_le_card_group _) fun he => hφ ?_
        have := Subgroup.eq_top_of_card_eq _ he
        exact MonoidHom.mem_ker.1 (this ▸ Subgroup.mem_top g)
      refine isGaloisCofinitely_of_normPullback (L := E) m hm χ hχ
        (ih _ hlt E C ζ hζ rfl (extendIdeal E m) (normPullback E χ) (extendIdeal_ne_bot m hm) (isRayCharacter_normPullback m hm χ hχ) fun w hw => ?_)
      have hb := hp (w.under (𝓞 K)) fun hd => hw ((dvd_extendIdeal_iff m w).2 hd)
      rw [normPullback, ← pow_mul, mul_comm, pow_mul, hb, one_pow]

theorem IsRayCharacter.isGaloisCofinitely (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) (χ : NonzeroPrime K → ℂˣ) (hχ : IsRayCharacter m χ) : IsGaloisCofinitely χ := by
  obtain ⟨n, hn, hp⟩ := IsRayCharacter.exists_pow_eq_one m hm χ hχ
  have : NeZero (4 * n) := ⟨by omega⟩
  let C := CyclotomicField (4 * n) K
  have : IsAbelianGalois K C := IsCyclotomicExtension.isAbelianGalois {4 * n} K C
  exact isGaloisCofinitely_of_abelian_extension_root n hn _ K C _ (IsCyclotomicExtension.zeta_spec (4 * n) K C) rfl m χ hm hχ hp

theorem isUnramifiedIn_of_matchesCofinitely_of_prime [IsAbelianGalois K L] (hl : (Module.finrank K L).Prime) (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) (χ : NonzeroPrime K → ℂˣ)
    (hχ : IsRayCharacter m χ) (ψ : Gal(L/K) →* ℂˣ) (hi : Function.Injective ψ) (h : MatchesCofinitely ψ χ) (v : NonzeroPrime K) (hv : ¬ v.asIdeal ∣ m) :
    Algebra.IsUnramifiedIn (𝓞 L) v.asIdeal := by
  by_contra hu
  obtain ⟨w, rfl, he⟩ := exists_ramificationIdx_ne_one_of_not_isUnramifiedIn v hu
  have hd := ramificationIdx_mul_inertiaDeg_dvd_finrank (K := K) w
  have hel : w.asIdeal.ramificationIdx (𝓞 K) = Module.finrank K L :=
    (hl.eq_one_or_self_of_dvd _ (dvd_of_mul_right_dvd hd)).resolve_left he
  have hf : w.asIdeal.inertiaDeg (𝓞 K) = 1 := by
    rw [hel] at hd
    have h2 : Module.finrank K L * w.asIdeal.inertiaDeg (𝓞 K) ≤ Module.finrank K L * 1 := by
      rw [mul_one]; exact Nat.le_of_dvd hl.pos hd
    have := Nat.le_of_mul_le_mul_left h2 hl.pos
    have := w.asIdeal.inertiaDeg_pos (𝓞 K)
    omega
  have hp := IsRayCharacter.pow_eq_one_of_eventually m hm χ hχ _ (MatchesCofinitely.eventually_pow_finrank_eq_one χ ψ h)
  have h1 : χ (w.under (𝓞 K)) = 1 := MatchesCofinitely.eq_one_of_inertiaDeg_eq_one m hm χ hχ ψ h w hv hf
  obtain ⟨F, _, _, _, _, _, ζ, hζ, hF⟩ := exists_isTotallyComplex_root_not_dvd_ramificationIdx (Module.finrank K L) hl (w.under (𝓞 K))
  let T : Finset (NonzeroPrime F) := (finite_setOf_under_eq (L := F) (w.under (𝓞 K))).toFinset
  have hT : ∀ t ∈ T, ¬ t.asIdeal ∣ extendIdeal F m ∧ normPullback F χ t = 1 := by
    intro t ht
    have ht' : t.under (𝓞 K) = w.under (𝓞 K) := by simpa [T] using ht
    exact ⟨fun hd => hv (ht' ▸ (dvd_extendIdeal_iff m t).1 hd), by rw [normPullback, ht', h1, one_pow]⟩
  obtain ⟨M, _, _, _, _, ψM, hM, hTM⟩ := exists_matchesCofinitely_of_pow_eq_one (Module.finrank K L) hl.pos ζ hζ (extendIdeal F m) (extendIdeal_ne_bot m hm)
    (normPullback F χ) (isRayCharacter_normPullback m hm χ hχ)
    (fun t ht => by
      rw [normPullback, ← pow_mul, mul_comm, pow_mul, hp _ fun hd => ht ((dvd_extendIdeal_iff m t).2 hd), one_pow])
    T hT
  obtain ⟨t, ht, hdvd⟩ := ramificationIdx_dvd_of_matchesCofinitely χ ψ hi h ψM hM (w.under (𝓞 K))
    (fun t ht => (hTM t (by simpa [T] using ht)).1) w rfl
  exact hF t ht (hel ▸ hdvd)

theorem isUnramifiedIn_of_matchesCofinitely [IsAbelianGalois K L] (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) (χ : NonzeroPrime K → ℂˣ)
    (hχ : IsRayCharacter m χ) (ψ : Gal(L/K) →* ℂˣ) (hi : Function.Injective ψ) (h : MatchesCofinitely ψ χ) (v : NonzeroPrime K) (hv : ¬ v.asIdeal ∣ m) :
    Algebra.IsUnramifiedIn (𝓞 L) v.asIdeal := by
  by_contra hu
  obtain ⟨w, rfl, -⟩ := exists_ramificationIdx_ne_one_of_not_isUnramifiedIn v hu
  let I : Subgroup Gal(L/K) := w.asIdeal.inertia Gal(L/K)
  have hI : I ≠ ⊥ := fun hI => hu ((isUnramifiedIn_under_iff_inertia_eq_bot w).2 hI)
  have hcard : Nat.card I ≠ 1 := fun hc => hI (Subgroup.card_eq_one.1 hc)
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hcard
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := I) p hpd
  let σ : Gal(L/K) := x
  have hσ : orderOf σ = p := (Subgroup.orderOf_coe x).trans hx
  let P : Subgroup Gal(L/K) := Subgroup.zpowers σ
  let E : IntermediateField K L := IntermediateField.fixedField P
  have hdeg : (Module.finrank E L).Prime := by
    rw [IntermediateField.finrank_fixedField_eq_card, Nat.card_zpowers, hσ]; exact hp
  let r : Gal(L/E) →* Gal(L/K) := AlgEquiv.restrictScalarsHom K
  have hm' : MatchesCofinitely (ψ.comp r) (normPullback E χ) :=
    MatchesCofinitely.normPullback_of_restrict (L := L) (M := L) χ ψ h _ fun τ => congrArg ψ (restrictNormal_self _).symm
  have hu' : Algebra.IsUnramifiedIn (𝓞 L) (w.under (𝓞 E)).asIdeal := isUnramifiedIn_of_matchesCofinitely_of_prime hdeg (extendIdeal E m) (extendIdeal_ne_bot m hm) (normPullback E χ) (isRayCharacter_normPullback m hm χ hχ)
    (ψ.comp r) (hi.comp (AlgEquiv.restrictScalarsHom_injective K)) hm' (w.under (𝓞 E))
    fun hd => hv (under_under_eq (K := K) (L := E) w ▸ (dvd_extendIdeal_iff m (w.under (𝓞 E))).1 hd)
  have hbot := (isUnramifiedIn_under_iff_inertia_eq_bot w).1 hu'
  obtain ⟨τ, hτσ⟩ := exists_restrictScalars_eq_of_mem P σ (Subgroup.mem_zpowers σ)
  have hτ : τ ∈ w.asIdeal.inertia Gal(L/E) := fun y => (hτσ ▸ x.2 : τ.restrictScalars K ∈ I) y
  rw [hbot, Subgroup.mem_bot] at hτ
  have h1 : σ = 1 := by rw [← hτσ, hτ]; rfl
  exact hp.ne_one (by rw [← hσ, h1, orderOf_one])

end ClassFieldTheory
