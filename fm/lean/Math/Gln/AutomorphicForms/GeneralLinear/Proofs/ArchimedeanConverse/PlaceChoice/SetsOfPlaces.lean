import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.GodementJacquetDenominator
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.DiagonalSigns
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.RealGammaFactors
import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.SeveralPlaceOperators
import Gln.AutomorphicForms.GeneralLinear.JacquetShalikaBound.Estimates
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.SatakeParameters.Uniqueness

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ConverseSetsOfPlaces
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanConverse

variable {k : Type} [Field k] [NumberField k]

theorem cop (v : Pl k) (a b : ℕ) (h : Nat.Coprime a b) (ha : (a : 𝓞 k) ∈ v.asIdeal) (hb : (b : 𝓞 k) ∈ v.asIdeal) : False := by
  have h1 : ((a : ℤ) * Nat.gcdA a b + (b : ℤ) * Nat.gcdB a b) = 1 := by
    rw [← Nat.gcd_eq_gcd_ab, h]; rfl
  have h2 : (1 : 𝓞 k) = (a : 𝓞 k) * ((Nat.gcdA a b : ℤ) : 𝓞 k) + (b : 𝓞 k) * ((Nat.gcdB a b : ℤ) : 𝓞 k) := by
    have := congrArg (fun z : ℤ => (z : 𝓞 k)) h1
    push_cast at this; exact this.symm
  apply v.isPrime.ne_top
  rw [Ideal.eq_top_iff_one, h2]
  exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ ha) (Ideal.mul_mem_right _ _ hb)

theorem nS (S : Finset (Pl k)) : ∃ N : ℕ, N ≠ 0 ∧ ∀ v ∈ S, (N : 𝓞 k) ∈ v.asIdeal := by
  refine ⟨∏ v ∈ S, Ideal.absNorm v.asIdeal, Finset.prod_ne_zero_iff.2 fun v _ => by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot, fun v hv => ?_⟩
  have h1 : ((Ideal.absNorm v.asIdeal : ℕ) : 𝓞 k) ∈ v.asIdeal := Ideal.absNorm_mem _
  obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun v : Pl k => Ideal.absNorm v.asIdeal) hv
  rw [hc]; push_cast
  exact Ideal.mul_mem_right _ _ h1

theorem ovr (N : ℕ) (hN : N ≠ 0) : ∃ S : Finset (Pl k), ∀ v, v ∈ S ↔ (N : 𝓞 k) ∈ v.asIdeal := by
  have hNc : ((N : ℕ) : 𝓞 k) ≠ 0 := by exact_mod_cast hN
  have hI : Ideal.span {((N : ℕ) : 𝓞 k)} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact hNc
  have hfin : {v : Pl k | ((N : ℕ) : 𝓞 k) ∈ v.asIdeal}.Finite := by
    refine (Ideal.finite_factors hI).subset fun v hv => ?_
    exact Ideal.dvd_span_singleton.2 hv
  exact ⟨hfin.toFinset, fun v => by rw [Set.Finite.mem_toFinset]; rfl⟩

theorem dvd_mem (v : Pl k) {a b : ℕ} (h : a ∣ b) (ha : (a : 𝓞 k) ∈ v.asIdeal) : (b : 𝓞 k) ∈ v.asIdeal := by
  obtain ⟨c, rfl⟩ := h; push_cast; exact Ideal.mul_mem_right _ _ ha

theorem off (h2 : EigenvectorFromZeros.St_two) (hk : 1 < Module.finrank ℚ k) (S : Finset (Pl k)) : ∃ v, v ∉ S := by
  obtain ⟨N, hN, hS⟩ := nS S
  obtain ⟨p, u, _, _, _, hp, hpN, _, _, _, _, _, hu, _⟩ := h2 k hk N hN
  exact ⟨u, fun h => cop u p N ((Nat.Prime.coprime_iff_not_dvd hp).2 hpN) hu (hS u h)⟩

theorem unramified_mono {c : k} {S S' : Set (Pl k)} (h : S ⊆ S') (hu : GeneralLinearForms.WhittakerRays.IsUnramifiedCharacterOff c S) : GeneralLinearForms.WhittakerRays.IsUnramifiedCharacterOff c S' :=
  ⟨hu.1, fun D hD u hu' => hu.2 D hD u fun h' => hu' (h h')⟩

theorem exists_place_sets_of_degree_gt_one (h2 : EigenvectorFromZeros.St_two) (K : Type) [Field K] [NumberField K] (hk : 1 < Module.finrank ℚ k) (S₀ : Finset (Pl k)) (B' : Finset (Pl K)) :
    ∃ (N : ℕ) (S : Finset (Pl k)) (S' : Finset (Pl K)) (u₀ : Pl k), ArePlacesDividing N S S' ∧ u₀ ∈ S ∧ S₀ ⊆ S.erase u₀ ∧ B' ⊆ S' := by
  obtain ⟨N₁, hN₁, hS₁⟩ := nS S₀
  obtain ⟨N₂, hN₂, hS₂⟩ := nS B'
  have hdF : (6 * discr k).natAbs ≠ 0 := Int.natAbs_ne_zero.2 (mul_ne_zero (by norm_num) (discr_ne_zero k))
  have hdK : (6 * discr K).natAbs ≠ 0 := Int.natAbs_ne_zero.2 (mul_ne_zero (by norm_num) (discr_ne_zero K))
  set M : ℕ := (6 * discr k).natAbs * (6 * discr K).natAbs * N₁ * N₂ with hM
  have hM0 : M ≠ 0 := by positivity
  obtain ⟨p, u, _, _, _, hp, hpM, _, _, _, _, _, hu, _⟩ := h2 k hk M hM0
  have hN0 : M * p ≠ 0 := mul_ne_zero hM0 hp.ne_zero
  obtain ⟨S, hS⟩ := ovr (k := k) (M * p) hN0
  obtain ⟨S', hS'⟩ := ovr (k := K) (M * p) hN0
  refine ⟨M * p, S, S', u, ⟨hN0, ?_, ?_, hS, hS'⟩, (hS u).2 (dvd_mem u (Dvd.intro_left _ rfl) hu), fun v hv => ?_, fun w hw => ?_⟩
  · rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
    exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.intro _ rfl) _) _) _
  · rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
    exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.intro_left _ rfl) _) _) _
  · have hvM : (M : 𝓞 k) ∈ v.asIdeal := dvd_mem v (Dvd.dvd.mul_right (Dvd.intro_left _ rfl) _) (hS₁ v hv)
    refine Finset.mem_erase.2 ⟨?_, (hS v).2 (dvd_mem v (Dvd.intro _ rfl) hvM)⟩
    rintro rfl
    exact cop v p M ((Nat.Prime.coprime_iff_not_dvd hp).2 hpM) hu hvM
  · exact (hS' w).2 (dvd_mem w (Dvd.dvd.mul_right (Dvd.intro_left _ rfl) _) (hS₂ w hw))

theorem prodAt [IsTotallyReal k] (h0 : LiftsAndProducts) {N : ℕ} (hN : N ≠ 0) {S : Finset (Pl k)} (hS : ∀ v, v ∈ S ↔ (N : 𝓞 k) ∈ v.asIdeal) : ProductsExactOff S :=
  (h0 k).2 (fun _ h1 _ => h1 k (Or.inl inferInstance)) _ ⟨N, hN, Or.inl inferInstance, hS⟩

theorem two (h2 : EigenvectorFromZeros.St_two) (hp2 : EigenvectorFromZeros.St_pi2) (hk : 1 < Module.finrank ℚ k) (m : ℕ) {N : ℕ} (hN : N ≠ 0) {S : Finset (Pl k)} (hS : ∀ v, v ∈ S ↔ (N : 𝓞 k) ∈ v.asIdeal) :
    ∃ u u' ϖ ϖ' p f f' P d, Two (m := m) S u u' ϖ ϖ' p f f' P d := by
  obtain ⟨p, u, u', f, f', hp, hpN, hne, hf, hf', hq, hq', hu, hu'⟩ := h2 k hk N hN
  obtain ⟨P, d, hP, hh, hv⟩ := hp2 m f f' hf hf'
  obtain ⟨ϖ, hϖ⟩ := SatakeParameterUniqueness₂.exUnif u
  obtain ⟨ϖ', hϖ'⟩ := SatakeParameterUniqueness₂.exUnif u'
  have hc := (Nat.Prime.coprime_iff_not_dvd hp).2 hpN
  exact ⟨u, u', ϖ, ϖ', p, f, f', P, d, ⟨fun h => cop u p N hc hu ((hS u).1 h), fun h => cop u' p N hc hu' ((hS u').1 h), hne⟩, ⟨hϖ, hϖ'⟩, ⟨hp, hf, hf', hq, hq'⟩, hP, hh, hv⟩

end GeneralLinearForms.Proofs₂.ConverseSetsOfPlaces
