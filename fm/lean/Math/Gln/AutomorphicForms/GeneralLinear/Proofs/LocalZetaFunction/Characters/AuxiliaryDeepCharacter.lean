import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.GodementJacquet.DeepTwistCharacters
import Gln.AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.Newforms.IntegralRootGroup

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

namespace GeneralLinearForms.Proofs₂.AuxiliaryDeepCharacter
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.AdelicAnalysis GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.DeepCharacters

variable {k : Type} [Field k] [NumberField k]

theorem abs_ne (u : Pl k) : Ideal.absNorm u.asIdeal ≠ 0 := fun h => u.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)

theorem mem_of_dvd (u : Pl k) {l : ℕ} (hp : l.Prime) (h : l ∣ Ideal.absNorm u.asIdeal) : (l : 𝓞 k) ∈ u.asIdeal := by
  have hc : Nat.card (𝓞 k ⧸ u.asIdeal) = Ideal.absNorm u.asIdeal := by rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  have : Finite (𝓞 k ⧸ u.asIdeal) := Nat.finite_of_card_ne_zero (by rw [hc]; exact abs_ne u)
  have : Fact l.Prime := ⟨hp⟩
  have := u.isPrime
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' (G := 𝓞 k ⧸ u.asIdeal) l (by rw [hc]; exact h)
  have x0 : x ≠ 0 := fun e => by rw [e, addOrderOf_zero] at hx; exact hp.one_lt.ne hx
  have h1 := addOrderOf_nsmul_eq_zero x
  rw [hx, nsmul_eq_mul] at h1
  have h2 : ((l : ℕ) : 𝓞 k ⧸ u.asIdeal) = 0 := (mul_eq_zero.1 h1).resolve_right x0
  rw [← map_natCast (Ideal.Quotient.mk u.asIdeal)] at h2
  exact Ideal.Quotient.eq_zero_iff_mem.1 h2

theorem not_mem_of_lt (u : Pl k) {l : ℕ} (hp : l.Prime) (h : Ideal.absNorm u.asIdeal < l) : (l : 𝓞 k) ∉ u.asIdeal := fun hm => by
  have co : Nat.Coprime l (Ideal.absNorm u.asIdeal) := (Nat.Prime.coprime_iff_not_dvd hp).2 (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero (abs_ne u)) h)
  obtain ⟨a, b, hab⟩ := (Nat.isCoprime_iff_coprime.2 co).map (Int.castRingHom (𝓞 k))
  have h1 : (1 : 𝓞 k) ∈ u.asIdeal := by
    rw [← hab]
    refine u.asIdeal.add_mem (u.asIdeal.mul_mem_left _ (by simpa using hm)) (u.asIdeal.mul_mem_left _ ?_)
    simpa using Ideal.absNorm_mem u.asIdeal
  exact u.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1)

theorem norm_dirichletCharacter_at_place (u : Pl k) {l j : ℕ} (hp : l.Prime) (χ : DirichletCharacter ℂ (l ^ j)) (h : (l : 𝓞 k) ∉ u.asIdeal) : ‖dc χ u‖ = 1 := by
  have co : Nat.Coprime (Ideal.absNorm u.asIdeal) (l ^ j) := Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hp).2 fun d => h (mem_of_dvd u hp d)).symm
  obtain ⟨a, ha⟩ := (ZMod.isUnit_iff_coprime _ _).2 co
  unfold dc
  rw [← ha]
  exact χ.unit_norm_eq_one a

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_dif → NumberFieldPlaces.St_q1 → DeepCharacters.HighlyRamifiedCharacterFamily → MatrixZetaIntegrals.St_T → AdelicAnalysis.St_cmp → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → GodementJacquet.ZetaIntegrandIntegrable → LocalZetaFunction.St_mod → ModulusWithGivenComponent → LevelIffLocalLevel → NumberFieldPlaces.St_q3 → St_aux := by
  intro hbas hdif _ hdch hT _ _ _ _ _ hmod _ _ hq3 k _ _ _ v S₀ M hM hv
  have Bs : AdeleComponentProperties k := hbas k
  obtain ⟨D, hD⟩ := hdif k
  have fD : {u : Pl k | ¬ ‖pv u D.val‖ ≤ 1}.Finite := Filter.eventually_cofinite.1 (Bs.ae D.val)
  have D1 : ∀ u, u ∉ fD.toFinset → ‖pv u D.val‖ = 1 := fun u hu => by
    have h1 : ‖pv u D.val‖ ≤ 1 := by
      by_contra h; exact hu (fD.mem_toFinset.2 h)
    have h2 : ‖pv u (D⁻¹).val‖ ≤ 1 := hD.2.1 u
    have h3 : ‖pv u D.val‖ * ‖pv u (D⁻¹).val‖ = 1 := by rw [← norm_mul, ← map_mul, Units.mul_inv, map_one, norm_one]
    nlinarith [norm_nonneg (pv u D.val), norm_nonneg (pv u (D⁻¹).val)]
  obtain ⟨S', M₂, hsub, hMd, hle, hlt⟩ := hmod k (S₀ ∪ {v} ∪ fD.toFinset) M M
  obtain ⟨S, hS⟩ : ∃ S : Finset (Pl k), S = S'.filter fun u => ‖pv u M₂.val‖ < 1 := ⟨_, rfl⟩
  have sub : S₀ ∪ {v} ∪ fD.toFinset ⊆ S := fun u hu => by rw [hS]; exact Finset.mem_filter.2 ⟨hsub hu, hlt u hu⟩
  have vS : v ∈ S := sub (by simp)
  have a0 : pv v M₂.val ≠ 0 := (M₂.isUnit.map (pv v)).ne_zero
  have b0 : pv v M.val ≠ 0 := (M.isUnit.map (pv v)).ne_zero
  obtain ⟨P, hP1, hPv, hPw⟩ := GeneralLinearForms.Proofs₂.NewformConstruction.idele_full Bs v (Units.mk0 ((pv v M₂.val)⁻¹ * pv v M.val) (mul_ne_zero (inv_ne_zero a0) b0))
  have pvv : pv v (M₂ * P).val = pv v M.val := by rw [Units.val_mul, map_mul, hPv, Units.val_mk0, mul_inv_cancel_left₀ a0]
  have pvw : ∀ u, u ≠ v → pv u (M₂ * P).val = pv u M₂.val := fun u hu => by rw [Units.val_mul, map_mul, hPw u hu, mul_one]
  have lt1 : ∀ u ∈ S, ‖pv u (M₂ * P).val‖ < 1 := fun u hu => by
    by_cases e : u = v
    · subst e; rw [pvv]; exact hv
    · rw [pvw u e]; rw [hS] at hu; exact (Finset.mem_filter.1 hu).2
  have off : ∀ u, u ∉ S → ‖pv u (M₂ * P).val‖ = 1 := fun u hu => by
    have e : u ≠ v := fun e => hu (e ▸ vS)
    rw [pvw u e]
    by_cases h' : u ∈ S'
    · refine le_antisymm (hMd.2.1 u) (not_lt.1 fun h => hu ?_)
      rw [hS]; exact Finset.mem_filter.2 ⟨h', h⟩
    · exact hMd.2.2 u (by simpa using h')
  obtain ⟨l, hl, hp⟩ := Nat.exists_infinite_primes (S.sup (fun u => Ideal.absNorm u.asIdeal) + 1)
  have l0 : ((l : ℕ) : 𝓞 k) ≠ 0 := by exact_mod_cast hp.ne_zero
  obtain ⟨T, hTm, -⟩ := hq3 k (l : 𝓞 k) l0
  have hEx : IsPlacesOverModulus l T := ⟨hp.two_le, hTm⟩
  obtain ⟨J, ⟨χ₀, hχ₀⟩, hJ, -⟩ := hdch l 2 hp.two_le le_rfl
  obtain ⟨N, a, χ, hDp, hCh, hN⟩ := hT k l 2 T χ₀ hEx (by norm_num) (hJ χ₀ hχ₀)
  refine ⟨S, T, D, M₂ * P, N, a, χ, dc χ₀, fun u hu => sub (Finset.mem_union_left _ (Finset.mem_union_left _ hu)), ⟨⟨hD, fun u hu => D1 u fun h => hu (sub (Finset.mem_union_right _ h))⟩, ⟨vS, ?_, GeneralLinearForms.Proofs₂.GodementJacquetDeepTwist₂.exNe l T hEx⟩,
    ⟨hDp, fun u hu => ?_⟩, ⟨⟨?_, fun u => ?_, fun u hu => off u (by simpa using hu)⟩, lt1⟩, fun u hu => ⟨hCh u hu, norm_dirichletCharacter_at_place u hp χ₀ fun h => hu ((hTm u).2 h)⟩⟩, pvv, fun u => ?_⟩
  · refine Finset.disjoint_left.2 fun u hu hu' => not_mem_of_lt u hp ?_ ((hTm u).1 hu')
    have := Finset.le_sup (f := fun u : Pl k => Ideal.absNorm u.asIdeal) hu
    exact lt_of_le_of_lt this (by omega)
  · rw [hN u hu, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) (GeneralLinearForms.Proofs₂.MatrixZetaLocalNorms.nat_lt_one Bs u l ((hTm u).1 hu)) (by norm_num)
  · rw [Units.val_mul, map_mul, hMd.1, hP1, one_mul]
  · by_cases h : u ∈ S
    · exact (lt1 u h).le
    · exact (off u h).le
  · by_cases e : u = v
    · subst e; rw [pvv]
    · rw [pvw u e]; exact (hle u).1

end GeneralLinearForms.Proofs₂.AuxiliaryDeepCharacter
