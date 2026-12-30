import Gln.ForMathlib.GroupTheory.CharacterExtension
import Gln.ForMathlib.NumberTheory.ClassFieldTheory.Chebotarev

noncomputable section
namespace ClassFieldTheory
open NumberField Filter AlgebraicNumberTheory GroupIndex
open scoped Classical IsMulCommutative

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

theorem IsGaloisCofinitely.exists_isCyclic (χ : NonzeroPrime K → ℂˣ) (h : IsGaloisCofinitely χ) :
    ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : Algebra K M) (_ : IsAbelianGalois K M) (_ : IsCyclic Gal(M/K))
      (ψ : Gal(M/K) →* ℂˣ), Function.Injective ψ ∧ MatchesCofinitely ψ χ := by
  obtain ⟨L, _, _, _, _, ψ, hψ⟩ := h
  obtain ⟨F, _, _, ψF, hi, hap⟩ := exists_isCyclic_character_descend ψ
  have : NumberField F := NumberField.of_module_finite K F
  refine ⟨F, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ψF, hi, ?_⟩
  filter_upwards [hψ] with v hv σ hσ
  obtain ⟨τ, hτ, rfl⟩ := IsFrobeniusAbove.exists_restrictNormal_eq (M := L) v σ hσ
  exact (hap τ).trans (hv τ hτ)

theorem nonempty_algHom_of_matchesCofinitely {M : Type} [Field M] [NumberField M] [Algebra K M] [IsGalois K L] [IsGalois K M] (χ : NonzeroPrime K → ℂˣ)
    (ψ : Gal(L/K) →* ℂˣ) (ψ' : Gal(M/K) →* ℂˣ) (hi : Function.Injective ψ) (h : MatchesCofinitely ψ χ) (h' : MatchesCofinitely ψ' χ) :
    Nonempty (L →ₐ[K] M) := by
  obtain ⟨N, _, _, _, _, _, _, _, _⟩ := exists_isGalois_over (K := K) (L := L) (E := M)
  have : IsGalois M N := IsGalois.tower_top_of_isGalois K M N
  have key : ∀ x : L, algebraMap L N x ∈ (IsScalarTower.toAlgHom K M N).range := by
    intro x
    refine (IsGalois.mem_range_algebraMap_iff_fixed (F := M) _).2 fun g => ?_
    obtain ⟨v, -, hv, hvψ, hvψ'⟩ := exists_isFrobeniusAbove_of_eventually (g.restrictScalars K) (h.and h')
    have e1 := hvψ _ (IsFrobeniusAbove.restrictNormal (L := L) v _ hv)
    have e2 := hvψ' _ (IsFrobeniusAbove.restrictNormal (L := M) v _ hv)
    rw [restrictNormal_restrictScalars_eq_one, map_one] at e2
    rw [← e2] at e1
    have e4 := (injective_iff_map_eq_one ψ).1 hi _ e1
    have e5 := (g.restrictScalars K).restrictNormal_commutes L x
    rw [e4] at e5
    exact e5.symm
  exact ⟨(AlgEquiv.ofInjective (IsScalarTower.toAlgHom K M N) (algebraMap M N).injective).symm.toAlgHom.comp
    ((IsScalarTower.toAlgHom K L N).codRestrict _ key)⟩

theorem MatchesCofinitely.apply_eq_of_isRayCharacter [IsGalois K L] (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) (χ : NonzeroPrime K → ℂˣ) (hχ : IsRayCharacter m χ) (ψ : Gal(L/K) →* ℂˣ)
    (h : MatchesCofinitely ψ χ) (v : NonzeroPrime K) (hv : ¬ v.asIdeal ∣ m) (hu : Algebra.IsUnramifiedIn (𝓞 L) v.asIdeal) (σ : Gal(L/K)) (hσ : IsFrobeniusAbove v σ) : ψ σ = χ v := by
  obtain ⟨m', χ', hm', hr, hχ', hψ'⟩ := exists_isRayCharacter_of_galoisCharacter K L ψ
  have hv' : ¬ v.asIdeal ∣ m' := fun hd => hr v hd hu
  rw [hψ' v hv' σ hσ]
  have hMv : ¬ v.asIdeal ∣ m * m' := fun hd => (v.prime.dvd_or_dvd hd).elim hv hv'
  have hT := eventually_cofinite.1 h
  have hle := coprimeIdeals_le_closure_sup_rayIdeals (m * m') (mul_ne_zero hm hm') _ hT
  have key : coprimeIdeals (m * m') ≤ (idealLift χ').eqLocus (idealLift χ) := by
    refine hle.trans (sup_le ((Subgroup.closure_le _).2 ?_) fun d hd => ?_)
    · rintro d ⟨u, hu, hum, rfl⟩
      change idealLift χ' (ofPrime u) = idealLift χ (ofPrime u)
      rw [idealLift_ofPrime, idealLift_ofPrime, ← hψ' u (fun hd => hum (dvd_mul_of_dvd_right hd _)) _ (isFrobeniusAbove_frobeniusElement u)]
      exact (not_not.1 hu) _ (isFrobeniusAbove_frobeniusElement u)
    · change idealLift χ' d = idealLift χ d
      rw [hχ' (rayIdeals_anti _ _ (dvd_mul_left _ _) hd), hχ (rayIdeals_anti _ _ (dvd_mul_right _ _) hd)]
  have h2 := key (ofPrime_mem_coprimeIdeals _ v hMv)
  change idealLift χ' (ofPrime v) = idealLift χ (ofPrime v) at h2
  rwa [idealLift_ofPrime, idealLift_ofPrime] at h2

theorem MatchesCofinitely.normPullback_of_restrict {E M : Type} [Field E] [NumberField E] [Field M] [NumberField M] [Algebra K E] [Algebra K M] [Algebra E M] [Algebra L M]
    [IsScalarTower K E M] [IsScalarTower K L M] [IsGalois K L] (χ : NonzeroPrime K → ℂˣ) (ψ : Gal(L/K) →* ℂˣ) (h : MatchesCofinitely ψ χ)
    (ψ' : Gal(M/E) →* ℂˣ) (hψ : ∀ τ, ψ' τ = ψ ((τ.restrictScalars K).restrictNormal L)) : MatchesCofinitely ψ' (normPullback E χ) := by
  filter_upwards [eventually_cofinite_under (L := E) (h.and (eventually_cofinite.2 (finite_setOf_not_isUnramifiedIn (K := K) (L := L))))] with w hw τ hτ
  obtain ⟨σ, hσ, e⟩ := IsFrobeniusAbove.exists_restrictNormal_eq_pow (K := K) (L := L) w hw.2 τ hτ
  rw [hψ, e, map_pow, hw.1 σ hσ]
  rfl

theorem MatchesCofinitely.eventually_pow_finrank_eq_one [IsGalois K L] (χ : NonzeroPrime K → ℂˣ) (ψ : Gal(L/K) →* ℂˣ) (h : MatchesCofinitely ψ χ) :
    ∀ᶠ v : NonzeroPrime K in cofinite, χ v ^ Module.finrank K L = 1 :=
  Eventually.mono h fun v hv => by
    rw [← hv _ (isFrobeniusAbove_frobeniusElement v), ← map_pow, ← IsGalois.card_aut_eq_finrank K L, pow_card_eq_one', map_one]

theorem MatchesCofinitely.eq_one_of_inertiaDeg_eq_one [IsGalois K L] (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) (χ : NonzeroPrime K → ℂˣ) (hχ : IsRayCharacter m χ)
    (ψ : Gal(L/K) →* ℂˣ) (h : MatchesCofinitely ψ χ) (w : NonzeroPrime L) (hw : ¬ (w.under (𝓞 K)).asIdeal ∣ m)
    (hf : w.asIdeal.inertiaDeg (𝓞 K) = 1) : χ (w.under (𝓞 K)) = 1 := by
  have hT := eventually_cofinite.1 (eventually_cofinite_under (L := L)
    (h.and (eventually_cofinite.2 (finite_setOf_not_isUnramifiedIn (K := K) (L := L)))))
  have hg : ∀ u : NonzeroPrime L, idealLift χ (idealNorm K L (ofPrime u)) = χ (u.under (𝓞 K)) ^ u.asIdeal.inertiaDeg (𝓞 K) := by
    intro u; simp [idealNorm, idealLift_ofPrime]
  have hle : coprimeIdeals (extendIdeal L m) ≤ ((idealLift χ).comp (idealNorm K L)).ker := by
    refine (coprimeIdeals_le_closure_sup_rayIdeals (extendIdeal L m) (extendIdeal_ne_bot m hm) _ hT).trans (sup_le ?_ ?_)
    · rw [Subgroup.closure_le]
      rintro d ⟨u, hu, -, rfl⟩
      replace hu := not_not.1 hu
      obtain ⟨σ, hσ⟩ := exists_isArithFrobAt (K := K) u
      have hψ : ψ σ = χ (u.under (𝓞 K)) := hu.1 σ ⟨u, rfl, hσ⟩
      simp only [SetLike.mem_coe, MonoidHom.mem_ker, MonoidHom.comp_apply, hg]
      rw [← hψ, ← map_pow, ← (orderOf_eq_inertiaDeg_of_isArithFrobAt u hu.2 σ hσ).1, pow_orderOf_eq_one, map_one]
    · intro d hd
      exact hχ (map_idealNorm_rayIdeals_le (L := L) m hm (Subgroup.mem_map_of_mem _ hd))
  have := hle (ofPrime_mem_coprimeIdeals _ w fun hd => hw ((dvd_extendIdeal_iff m w).1 hd))
  simpa [hg, hf] using this

theorem isGaloisCofinitely_of_normPullback [IsAbelianGalois K L] [IsCyclic Gal(L/K)] (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) (χ : NonzeroPrime K → ℂˣ) (hχ : IsRayCharacter m χ)
    (h : IsGaloisCofinitely (normPullback L χ)) : IsGaloisCofinitely χ := by
  obtain ⟨L', _, _, _, _, ψ', hψ'⟩ := h
  let : Algebra K L' := ((algebraMap L L').comp (algebraMap K L)).toAlgebra
  have : IsScalarTower K L L' := IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨N, fN, nN, aKN, -, aL'N, -, tw, gN⟩ := exists_isGalois_over (K := K) (L := L') (E := K)
  let : Algebra L N := ((algebraMap L' N).comp (algebraMap L L')).toAlgebra
  have : IsScalarTower L L' N := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower K L N := IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply K L' N, IsScalarTower.algebraMap_apply K L L']
    rfl
  have : IsGalois L N := IsGalois.tower_top_of_isGalois K L N
  let ψN : Gal(N/L) →* ℂˣ := ψ'.comp (AlgEquiv.restrictNormalHom L')
  have hN : MatchesCofinitely ψN (normPullback L χ) := by
    filter_upwards [hψ'] with w hw τ hτ
    exact hw _ (IsFrobeniusAbove.restrictNormal w τ hτ)
  have hinv : ∀ (g : Gal(N/K)) (h h' : Gal(N/L)),
      g * AlgEquiv.restrictScalarsHom K h * g⁻¹ = AlgEquiv.restrictScalarsHom K h' → ψN h' = ψN h := by
    intro g h h' e
    obtain ⟨v, -, hv, hvN⟩ := exists_isFrobeniusAbove_of_eventually (AlgEquiv.restrictScalarsHom K h) (eventually_cofinite_forall_under_eq hN)
    have hv' := IsFrobeniusAbove.conj v _ g hv
    rw [e] at hv'
    obtain ⟨w, hw, hf, hwF⟩ := exists_isFrobeniusAbove_of_restrictScalars v h hv
    obtain ⟨w', hw', hf', hwF'⟩ := exists_isFrobeniusAbove_of_restrictScalars v h' hv'
    rw [hvN w' hw' h' hwF', hvN w hw h hwF, normPullback, normPullback, hw, hw', hf, hf']
  have hfr : (AlgEquiv.restrictScalarsHom K : Gal(N/L) →* Gal(N/K)).range
      = (AlgEquiv.restrictNormalHom L : Gal(N/K) →* Gal(L/K)).ker := by
    ext g
    constructor
    · rintro ⟨h, rfl⟩
      exact restrictNormal_restrictScalars_eq_one h
    · intro hg
      refine ⟨AlgEquiv.ofRingEquiv (f := g.toRingEquiv) fun y => ?_, rfl⟩
      have e := g.restrictNormal_commutes L y
      rw [show g.restrictNormal L = 1 from hg] at e
      exact e.symm
  obtain ⟨φ, hφ⟩ := exists_character_extend_of_isCyclic (AlgEquiv.restrictScalarsHom K : Gal(N/L) →* Gal(N/K))
    (AlgEquiv.restrictScalarsHom_injective K) (AlgEquiv.restrictNormalHom L)
    (AlgEquiv.restrictNormalHom_surjective N) hfr ψN hinv
  obtain ⟨m', χ', hm', -, hχ', hφ'⟩ := exists_isRayCharacter_of_galoisCharacter K N φ
  obtain ⟨m₀, hm₀, -, hA⟩ := artin_reciprocity K L
  set M := m * m' * m₀
  have hM : M ≠ ⊥ := mul_ne_zero (mul_ne_zero hm hm') hm₀
  have hM' : extendIdeal L M ≠ ⊥ := extendIdeal_ne_bot M hM
  obtain ⟨hart, honto, hker⟩ := hA M hM (dvd_mul_left _ _)
  set η : NonzeroPrime K → ℂˣ := fun v => χ v / χ' v with hη
  have hlift : idealLift η = idealLift χ / idealLift χ' := IdealGroup.hom_ext fun v => by
    rw [MonoidHom.div_apply, idealLift_ofPrime, idealLift_ofPrime, idealLift_ofPrime]
  have hP : rayIdeals M ≤ (idealLift η).ker := fun d hd => by
    have h1 := hχ (rayIdeals_anti m M ((dvd_mul_right _ _).trans (dvd_mul_right _ _)) hd)
    have h2 := hχ' (rayIdeals_anti m' M ((dvd_mul_left _ _).trans (dvd_mul_right _ _)) hd)
    rw [MonoidHom.mem_ker] at h1 h2 ⊢
    rw [hlift, MonoidHom.div_apply, h1, h2, div_one]
  have hev : ∀ᶠ w : NonzeroPrime L in cofinite,
      Algebra.IsUnramifiedIn (𝓞 N) (w.under (𝓞 K)).asIdeal ∧ (∀ σ : Gal(N/K), IsFrobeniusAbove (w.under (𝓞 K)) σ → φ σ = χ' (w.under (𝓞 K))) ∧
        (∀ τ : Gal(N/L), IsFrobeniusAbove w τ → ψN τ = normPullback L χ w) := by
    filter_upwards [eventually_cofinite_under (L := L) ((eventually_cofinite.2 (finite_setOf_not_isUnramifiedIn (K := K) (L := N))).and (eventually_cofinite_not_asIdeal_dvd m' hm')), hN] with w hw hw'
    exact ⟨hw.1, hφ' _ hw.2, hw'⟩
  have hNG : normGroup L M ≤ (idealLift η).ker := by
    refine sup_le hP (Subgroup.map_le_iff_le_comap.2 ?_)
    refine (coprimeIdeals_le_closure_sup_rayIdeals (extendIdeal L M) hM' _ (eventually_cofinite.1 hev)).trans
      (sup_le ((Subgroup.closure_le _).2 ?_) ?_)
    · rintro d ⟨w, hw, -, rfl⟩
      obtain ⟨hu, h1, h2⟩ := not_not.1 hw
      obtain ⟨σ, hσ, e⟩ := IsFrobeniusAbove.exists_restrictNormal_eq_pow w hu (frobeniusElement N w) (isFrobeniusAbove_frobeniusElement w)
      have e1 : φ (σ ^ w.asIdeal.inertiaDeg (𝓞 K)) = normPullback L χ w := by
        rw [← h2 _ (isFrobeniusAbove_frobeniusElement w), ← hφ, AlgEquiv.restrictScalarsHom_apply, ← e, restrictNormal_self]
      rw [map_pow, h1 σ hσ] at e1
      change idealLift η (idealNorm K L (ofPrime w)) = 1
      rw [idealNorm_ofPrime, map_pow, idealLift_ofPrime, hη, div_pow, e1, normPullback, div_self']
    · exact Subgroup.map_le_iff_le_comap.1 ((map_idealNorm_rayIdeals_le M hM).trans hP)
  let a : coprimeIdeals M →* Gal(L/K) := (artinMap L).comp (coprimeIdeals M).subtype
  have ha : Function.Surjective a := fun g => by
    obtain ⟨d, hd, e⟩ := (honto.symm ▸ Subgroup.mem_top g : g ∈ (coprimeIdeals M).map (artinMap L))
    exact ⟨⟨d, hd⟩, e⟩
  have hab : a.ker ≤ ((idealLift η).comp (coprimeIdeals M).subtype).ker := fun d hd => hNG (hker ▸ ⟨hd, d.2⟩)
  let ψL : Gal(L/K) →* ℂˣ := MonoidHom.liftOfSurjective a ha ⟨_, hab⟩
  have hL : ∀ d : coprimeIdeals M, ψL (a d) = idealLift η d := fun d =>
    MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ d
  refine ⟨N, fN, nN, aKN, gN, φ * ψL.comp (AlgEquiv.restrictNormalHom L), ?_⟩
  filter_upwards [eventually_cofinite_not_asIdeal_dvd M hM] with v hv σ hσ
  have e1 : σ.restrictNormal L = artinMap L (ofPrime v) := (hart v hv _).1 (IsFrobeniusAbove.restrictNormal v σ hσ)
  have e2 : φ σ = χ' v := hφ' v (fun hd => hv ((hd.mul_left _).mul_right _)) σ hσ
  have e3 := hL ⟨ofPrime v, ofPrime_mem_coprimeIdeals _ v hv⟩
  change φ σ * ψL (σ.restrictNormal L) = χ v
  rw [e1, e2]
  exact (congrArg (χ' v * ·) (e3.trans (idealLift_ofPrime η v))).trans (mul_div_cancel _ _)

end ClassFieldTheory
