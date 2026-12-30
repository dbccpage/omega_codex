import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.AnalyticRingDefs
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Ribbons
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open ArtinAllFields ArtinAllFields.EF
open scoped Classical
namespace ArtinAllFieldsProofs.ArcExistence
variable {U : Type} [CommRing U] {I 𝔭 : Ideal U} [𝔭.IsPrime]

theorem exists_clear [IsNoetherianRing (U ⧸ I)] : ∃ u ∉ 𝔭, ∀ r ∈ sat I 𝔭, u * r ∈ I := by
  obtain ⟨G, hG⟩ := IsNoetherian.noetherian ((sat I 𝔭).map (Ideal.Quotient.mk I))
  have lift (g : U ⧸ I) : ∃ u, u ∉ 𝔭 ∧ (g ∈ G → Ideal.Quotient.mk I u * g = 0) := by
    by_cases m : g ∈ G
    · obtain ⟨r, hr, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 (show g ∈ (sat I 𝔭).map (Ideal.Quotient.mk I) from by rw [← hG]; exact Submodule.subset_span m)
      obtain ⟨u, hu, h⟩ := (mem_sat inferInstance).1 hr
      exact ⟨u, hu, fun _ => by rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]; exact h⟩
    · exact ⟨1, Ideal.IsPrime.one_notMem inferInstance, fun h => (m h).elim⟩
  choose u hu hg using lift
  refine ⟨∏ g ∈ G, u g, fun h => ?_, fun r hr => ?_⟩
  · obtain ⟨g, -, hg⟩ := (Ideal.IsPrime.prod_mem_iff (p := 𝔭)).1 h
    exact hu g hg
  · have : (sat I 𝔭).map (Ideal.Quotient.mk I) ≤ LinearMap.ker (LinearMap.mulLeft (U ⧸ I) (Ideal.Quotient.mk I (∏ g ∈ G, u g))) := by
      rw [← hG, Submodule.span_le]
      intro g m
      rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.mulLeft_apply, map_prod, ← Finset.prod_erase_mul _ _ m, mul_assoc, hg g m, mul_zero]
    have := this (Ideal.mem_map_of_mem _ hr)
    rw [LinearMap.mem_ker, LinearMap.mulLeft_apply, ← map_mul, Ideal.Quotient.eq_zero_iff_mem] at this
    exact this

variable {n : ℕ} (t : Fin n → U)

theorem exists_form (m : ℕ) {x : U} (h : x ∈ Ideal.span (Set.range t) ^ m) :
    ∃ P : MvPolynomial (Fin n) U, P.IsHomogeneous m ∧ MvPolynomial.eval t P = x := by
  induction m generalizing x with
  | zero => exact ⟨MvPolynomial.C x, MvPolynomial.isHomogeneous_C _ _, MvPolynomial.eval_C x⟩
  | succ m ih =>
    rw [pow_succ] at h
    refine Submodule.mul_induction_on h (fun a ha b hb => ?_) fun a b ha hb => ?_
    ·
      obtain ⟨P, hP, rfl⟩ := ih ha
      obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 hb
      refine ⟨∑ j, MvPolynomial.C (c j) * (P * MvPolynomial.X j), .sum _ _ _ fun j _ => ?_, ?_⟩
      · exact (hP.mul (MvPolynomial.isHomogeneous_X U j)).C_mul _
      · simp [Finset.mul_sum, mul_left_comm]
    · obtain ⟨P, hP, rfl⟩ := ha
      obtain ⟨Q, hQ, rfl⟩ := hb
      exact ⟨P + Q, hP.add hQ, map_add _ _ _⟩

theorem exists_lead [IsNoetherianRing (U ⧸ I)] (le : I ≤ 𝔭) (tm : ∀ j, t j ∈ 𝔭)
    (gen : ∀ r ∈ 𝔭, ∃ u ∉ 𝔭, u * r ∈ I ⊔ Ideal.span (Set.range t)) {f : U} (hf : f ∉ sat I 𝔭) :
    ∃ (m : ℕ), ∃ u ∉ 𝔭, ∃ P : MvPolynomial (Fin n) U, P.IsHomogeneous m ∧ u * f - MvPolynomial.eval t P ∈ I ∧ ∃ ν, P.coeff ν ∉ 𝔭 := by
  have : (𝔭.map (Ideal.Quotient.mk I)).IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])
  let R := Localization.AtPrime (𝔭.map (Ideal.Quotient.mk I))
  have : IsNoetherianRing R := IsLocalization.isNoetherianRing (𝔭.map (Ideal.Quotient.mk I)).primeCompl R inferInstance
  let φ : U →+* R := (algebraMap (U ⧸ I) R).comp (Ideal.Quotient.mk I)
  have mem_iff (x : U) : Ideal.Quotient.mk I x ∈ 𝔭.map (Ideal.Quotient.mk I) ↔ x ∈ 𝔭 := by
    rw [← Ideal.mem_comap, Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker, sup_eq_left.2 le]
  have φI {x} (h : x ∈ I) : φ x = 0 := by simp [φ, Ideal.Quotient.eq_zero_iff_mem.2 h]
  have φu {x} (h : x ∉ 𝔭) : IsUnit (φ x) := IsLocalization.map_units (M := (𝔭.map (Ideal.Quotient.mk I)).primeCompl) R ⟨_, mt (mem_iff x).1 h⟩
  let J : Ideal R := (Ideal.span (Set.range t)).map φ
  have hJ : J ≠ ⊤ := by
    refine ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal R).ne_top ?_
    rw [Ideal.map_le_iff_le_comap, Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff R (𝔭.map (Ideal.Quotient.mk I)) _).2 ((mem_iff _).2 (tm j))
  have φf : φ f ≠ 0 := fun h => hf <| by
    obtain ⟨⟨s, hs⟩, e⟩ := (IsLocalization.map_eq_zero_iff (𝔭.map (Ideal.Quotient.mk I)).primeCompl R _).1 h
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective s
    exact (mem_sat inferInstance).2 ⟨s, fun m => hs ((mem_iff s).2 m), by rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul]; exact e⟩
  obtain ⟨m, hm, hm'⟩ : ∃ m, φ f ∈ J ^ m ∧ φ f ∉ J ^ (m + 1) := by
    by_contra! h
    refine φf ?_
    have all : ∀ m, φ f ∈ J ^ m := fun m => by
      induction m with
      | zero => simp
      | succ m ih => exact h m ih
    have := Ideal.mem_iInf.2 all
    rwa [Ideal.iInf_pow_eq_bot_of_isLocalRing J hJ] at this
  rw [← Ideal.map_pow, ← Ideal.map_map, IsLocalization.mem_map_algebraMap_iff (𝔭.map (Ideal.Quotient.mk I)).primeCompl] at hm
  obtain ⟨⟨⟨x, hx⟩, ⟨s, hs⟩⟩, e⟩ := hm
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective s
  obtain ⟨x, hx', rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 hx
  have e' : φ (f * s - x) = 0 := by rw [map_sub, map_mul, sub_eq_zero]; exact e
  obtain ⟨⟨r, hr⟩, er⟩ := (IsLocalization.map_eq_zero_iff (𝔭.map (Ideal.Quotient.mk I)).primeCompl R _).1 e'
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
  obtain ⟨P, hP, eP⟩ := exists_form t m (Ideal.mul_mem_left _ r hx')
  have hsr : s * r ∉ 𝔭 := Ideal.IsPrime.mul_notMem inferInstance (fun m => hs ((mem_iff s).2 m)) fun m => hr ((mem_iff r).2 m)
  have hPf : s * r * f - MvPolynomial.eval t P ∈ I := by
    rw [eP, show s * r * f - r * x = r * (f * s - x) by ring, ← Ideal.Quotient.eq_zero_iff_mem, map_mul]; exact er
  refine ⟨m, s * r, hsr, P, hP, hPf, ?_⟩
  by_contra! all
  refine hm' ?_
  rw [← Ideal.unit_mul_mem_iff_mem _ (φu hsr), ← map_mul, sub_eq_zero.1 ((map_sub φ _ _).symm.trans (φI hPf)), MvPolynomial.eval_eq,
    map_sum]
  refine Ideal.sum_mem _ fun ν hν => ?_
  rw [map_mul, pow_succ']
  refine Ideal.mul_mem_mul ?_ ?_
  · obtain ⟨u, hu, h⟩ := gen _ (all ν)
    obtain ⟨i, hi, w, hw, e⟩ := Submodule.mem_sup.1 h
    rw [← Ideal.unit_mul_mem_iff_mem _ (φu hu), ← map_mul, ← e, map_add, φI hi, zero_add]
    exact Ideal.mem_map_of_mem _ hw
  · rw [← Ideal.map_pow]
    refine Ideal.mem_map_of_mem _ ?_
    have hdeg : ∑ i ∈ ν.support, ν i = m := by
      simpa [Finsupp.weight_apply, Finsupp.sum] using hP (MvPolynomial.mem_support_iff.1 hν)
    rw [← hdeg, ← Finset.prod_pow_eq_pow_sum]
    exact Ideal.prod_mem_prod fun i _ => Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self i)) _

end ArtinAllFieldsProofs.ArcExistence
