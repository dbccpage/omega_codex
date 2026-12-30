import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.ResidualEigenform.Model.CoefficientSystem.ConjugateEmbedding
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinAllFieldsProofs.ResidualEigenfunction.ModelCoefficientSystem
open NumberField IsDedekindDomain
open AutomorphyLiftingStatement (Ql conjPlace)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open UnitaryLift (cP)
open UnitaryBaseChange
open scoped TensorProduct Matrix Classical
attribute [local instance] UnitaryBaseChange.DefiniteFrameBoxes.dS UnitaryBaseChange.DefiniteFrameBoxes.starModule_matrixAlgebra

variable {k : Type} [Field k] [NumberField k] [IsCMField k] {n : ℕ}

theorem exists_unitary_component_eq_and_trivial_elsewhere (Z : Fr k n (MatrixAlgebraWithInvolution₂ n k)) (w : Pl k) (hc : cP w ≠ w) (a : (LocalisedAlgebra (MatrixAlgebraWithInvolution₂ n k) w)ˣ) :
    ∃ g : FiniteAdelicUnitaryGroup₃ k (MatrixAlgebraWithInvolution₂ n k), prW w g.1 = a ∧ ∀ u, u ≠ w → u ≠ cP w → prW u g.1 = 1 := by
  set A := Z.inc w a with hA
  set b := prW (cP w) (star A)⁻¹ with hb
  set B := Z.inc (cP w) b with hB
  have cc : ∀ u : Pl k, cP (cP u) = u := fun u => AutomorphyLiftingStatement.cPl_cPl u
  have sA : prW w (A * B) = a := by
    rw [map_mul, hA, Z.inc_self, hB, Z.inc_ne _ _ _ hc.symm, mul_one]
  have sC : prW (cP w) (A * B) = b := by
    rw [map_mul, hA, Z.inc_ne _ _ _ hc, hB, Z.inc_self, one_mul]
  have sO : ∀ u, u ≠ w → u ≠ cP w → prW u (A * B) = 1 := fun u h1 h2 => by
    rw [map_mul, hA, Z.inc_ne _ _ _ h1, hB, Z.inc_ne _ _ _ h2, one_mul]
  have key : star (A * B) * (A * B) = 1 := by
    refine Z.ext _ _ fun u => ?_
    rw [map_one, map_mul]
    by_cases h1 : u = w
    · rw [h1]
      have h := Z.star_loc (cP w) (A * B) (star A)⁻¹ (by rw [sC])
      rw [cc w] at h
      rw [h, sA, star_inv, star_star, map_inv, hA, Z.inc_self, inv_mul_cancel]
    by_cases h2 : u = cP w
    · subst h2
      rw [Z.star_loc w (A * B) A (by rw [sA, hA, Z.inc_self]), sC, hb, map_inv, mul_inv_cancel]
    have h := Z.star_loc (cP u) (A * B) 1 (by
      rw [map_one]
      exact sO _ (fun h => h2 (by rw [← h, cc])) (fun h => h1 (by
        have := congrArg (cP (E := k)) h
        rwa [cc, cc] at this)))
    rw [cc, star_one, map_one] at h
    rw [h, sO u h1 h2, one_mul]
  exact ⟨⟨A * B, key⟩, sA, sO⟩

theorem unitaryElementAtSplitPlace_components {k : CharactersWithLocalConditions.Fld} [NumberField k] [IsCMField k] {n : ℕ} (Z : Fr k n (MatrixAlgebraWithInvolution₂ n k)) (w : Pl k) (hw : w ∉ Z.SB)
    (hc : cP w ≠ w) (x : GLv (Fin (2 * n + 1)) w) :
    Z.gl hw (prW w (ArtinAllFieldsProofs.EligibleFormCount.Count.unitaryElementAtSplitPlace Z w hw x).1) = x ∧
      ∀ u, u ≠ w → u ≠ cP w → prW u (ArtinAllFieldsProofs.EligibleFormCount.Count.unitaryElementAtSplitPlace Z w hw x).1 = 1 := by
  have : ∃ g : FiniteAdelicUnitaryGroup₃ k (MatrixAlgebraWithInvolution₂ n k), Z.gl hw (prW w g.1) = x ∧ ∀ u, u ≠ w → u ≠ cP w → prW u g.1 = 1 := by
    obtain ⟨g, g1, g2⟩ := exists_unitary_component_eq_and_trivial_elsewhere Z w hc (Units.map (Z.ψ w hw).symm.toRingEquiv.toRingHom.toMonoidHom x)
    refine ⟨g, ?_, g2⟩
    rw [g1]
    apply Units.ext
    exact (Z.ψ w hw).apply_symm_apply _
  exact Classical.epsilon_spec this

variable {p : ℕ} [hp : Fact p.Prime]

theorem norm_lt_iff (τ : k →+* Ql p) (x : k) : (DefiniteUnitaryGroup.placeOfEmbedding₄ τ).valuation k x < 1 ↔ ‖τ x‖ < 1 := by
  rcases eq_or_ne x 0 with rfl | h
  · simp
  have hv : (DefiniteUnitaryGroup.placeOfEmbedding₄ τ).valuation k x ≠ 0 := by simpa using h
  have hn : 0 < ‖τ x‖ := norm_pos_iff.2 ((map_ne_zero τ).2 h)
  have h1 := not_congr (DefiniteUnitaryGroup.placeOfEmbedding_valuation_le_one_iff τ x⁻¹)
  rw [map_inv₀, map_inv₀, norm_inv, not_le, not_le, one_lt_inv₀ (zero_lt_iff.2 hv), one_lt_inv₀ hn] at h1
  exact h1

theorem mem_placeOfEmbedding_asIdeal_iff (τ : k →+* Ql p) (x : 𝓞 k) : x ∈ (DefiniteUnitaryGroup.placeOfEmbedding₄ τ).asIdeal ↔ ‖τ x‖ < 1 := by
  rw [← norm_lt_iff, HeightOneSpectrum.valuation_lt_one_iff_mem]

theorem exists_pi (w : Pl k) (hpw : (p : 𝓞 k) ∈ w.asIdeal) :
    ∃ π : 𝓞 k, π ∈ w.asIdeal ∧ π ∉ w.asIdeal ^ 2 ∧
      ∀ u : Pl k, (p : 𝓞 k) ∈ u.asIdeal → u ≠ w → π ∉ u.asIdeal := by
  obtain ⟨π₀, h0, h0'⟩ : ∃ π₀ ∈ w.asIdeal, π₀ ∉ w.asIdeal ^ 2 :=
    Set.exists_of_ssubset (Ideal.pow_right_strictAnti w.asIdeal w.ne_bot w.isPrime.ne_top one_lt_two |>.trans_le
      (le_of_eq (pow_one _)))
  have hfin : {u : Pl k | u.asIdeal ∣ Ideal.span {(p : 𝓞 k)}}.Finite :=
    Ideal.finite_factors (by simpa using hp.out.ne_zero)
  obtain ⟨π, hπ⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := hfin.toFinset) (fun u : Pl k => u.asIdeal)
    (fun _ => 2) (fun u _ => u.prime) (fun u _ v _ h e => h (HeightOneSpectrum.ext e))
    (fun u => if u.1 = w then π₀ else 1)
  have mem : ∀ u : Pl k, (p : 𝓞 k) ∈ u.asIdeal → u ∈ hfin.toFinset := fun u hu =>
    hfin.mem_toFinset.2 (Ideal.dvd_span_singleton.2 hu)
  have hw := hπ w (mem w hpw)
  rw [if_pos rfl] at hw
  refine ⟨π, ?_, fun h => h0' ?_, fun u hu hne h => ?_⟩
  · have := add_mem (Ideal.pow_le_self two_ne_zero hw) h0
    simpa using this
  · have := sub_mem h hw
    simpa using this
  · have h1 := hπ u (mem u hu)
    rw [if_neg hne] at h1
    have := sub_mem h (Ideal.pow_le_self two_ne_zero h1)
    exact u.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (by simpa using this))

theorem coprime_absNorm (J : Ideal (𝓞 k)) (hJ : J ≠ ⊥) (h : ∀ u : Pl k, J ≤ u.asIdeal → (p : 𝓞 k) ∉ u.asIdeal) :
    ¬ p ∣ Ideal.absNorm J := by
  intro hd
  have hu : J ⊔ Ideal.span {(p : 𝓞 k)} = ⊤ := by
    by_contra hne
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
    rw [sup_le_iff, Ideal.span_singleton_le_iff_mem] at hle
    exact h ⟨M, hM.isPrime, fun e => hJ (le_bot_iff.1 (e ▸ hle.1))⟩ hle.1 hle.2
  obtain ⟨j, hj, b, hb, e⟩ := Submodule.mem_sup.1 ((Ideal.eq_top_iff_one _).1 hu)
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hb
  have : Finite (𝓞 k ⧸ J) := Ideal.finiteQuotientOfFreeOfNeBot J hJ
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply] at hd
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' (G := 𝓞 k ⧸ J) p hd
  have h0 : (p : 𝓞 k ⧸ J) * x = 0 := by
    rw [← nsmul_eq_mul, ← hx]
    exact addOrderOf_nsmul_eq_zero x
  have h1 : (Ideal.Quotient.mk J c) * (p : 𝓞 k ⧸ J) = 1 := by
    have := congrArg (Ideal.Quotient.mk J) e
    rw [map_add, Ideal.Quotient.eq_zero_iff_mem.2 hj, zero_add, map_mul, map_natCast, map_one] at this
    exact this
  have : x = 0 := by rw [← one_mul x, ← h1, mul_assoc, h0, mul_zero]
  rw [this, addOrderOf_zero] at hx
  exact hp.out.one_lt.ne hx

theorem prod_ge (w : Pl k) (hpw : (p : 𝓞 k) ∈ w.asIdeal) :
    ∃ π : 𝓞 k, π ∈ w.asIdeal ∧ π ∉ w.asIdeal ^ 2 ∧
      ∀ T : Finset (k →+* Ql p), ‖(Ideal.absNorm w.asIdeal : Ql p)‖ ≤ ∏ τ ∈ T, ‖τ (π : k)‖ := by
  obtain ⟨π, h1, h2, h3⟩ := exists_pi w hpw
  refine ⟨π, h1, h2, fun T => ?_⟩
  obtain ⟨J, hJ⟩ := Ideal.dvd_span_singleton.2 h1
  have hπ0 : π ≠ 0 := fun h => h2 (h ▸ zero_mem _)
  have hJ0 : J ≠ ⊥ := by
    rintro rfl
    rw [Ideal.mul_bot] at hJ
    exact hπ0 (Ideal.span_singleton_eq_bot.1 hJ)
  have hcop : ¬ p ∣ Ideal.absNorm J := coprime_absNorm J hJ0 fun u hu hpu => by
    have hπ : π ∈ w.asIdeal * J := hJ ▸ Ideal.mem_span_singleton_self π
    rcases eq_or_ne u w with he | hne
    · have hu' : J ≤ w.asIdeal := he ▸ hu
      have hle : w.asIdeal * J ≤ w.asIdeal * w.asIdeal := Ideal.mul_mono (le_refl w.asIdeal) hu'
      have hsq : w.asIdeal ^ 2 = w.asIdeal * w.asIdeal := pow_two _
      exact h2 (hsq ▸ hle hπ)
    · have hle : w.asIdeal * J ≤ w.asIdeal ⊓ J := Ideal.mul_le_inf
      exact h3 u hpu hne (hu (hle hπ).2)
  have hint : ∀ σ : k →+* Ql p, ‖σ (π : k)‖ ≤ 1 := fun σ =>
    (DefiniteUnitaryGroup.placeOfEmbedding_valuation_le_one_iff σ _).1 (HeightOneSpectrum.valuation_le_one _ _)
  have hN : ‖(Ideal.absNorm w.asIdeal : Ql p)‖ = ∏ σ : k →ₐ[ℚ] Ql p, ‖σ (π : k)‖ := by
    have e1 : algebraMap ℚ (Ql p) (Algebra.norm ℚ (π : k)) = ∏ σ : k →ₐ[ℚ] Ql p, σ (π : k) :=
      Algebra.norm_eq_prod_embeddings ℚ (Ql p) _
    rw [← norm_prod, ← e1, ← Algebra.coe_norm_int, map_intCast]
    have e2 : Ideal.absNorm w.asIdeal * Ideal.absNorm J = (Algebra.norm ℤ π).natAbs := by
      rw [← map_mul, ← hJ, Ideal.absNorm_span_singleton]
    have e3 : ‖((Algebra.norm ℤ π : ℤ) : Ql p)‖ = ‖(((Algebra.norm ℤ π).natAbs : ℕ) : Ql p)‖ := by
      rcases Int.natAbs_eq (Algebra.norm ℤ π) with h | h <;> conv_lhs => rw [h]
      all_goals simp
    rw [e3, ← e2, Nat.cast_mul, norm_mul]
    have hJn : ‖(Ideal.absNorm J : Ql p)‖ = 1 := by
      rw [← map_natCast (algebraMap ℚ_[p] (Ql p)), PadicAlgCl.norm_extends, Padic.norm_natCast_eq_one_iff]
      exact hp.out.coprime_iff_not_dvd.2 hcop
    rw [hJn, mul_one]
  have him : ∏ σ ∈ T.image RingHom.toRatAlgHom, ‖σ (π : k)‖ = ∏ τ ∈ T, ‖τ (π : k)‖ :=
    Finset.prod_image fun a _ b _ h => RingHom.ext fun x => DFunLike.congr_fun h x
  rw [hN, ← Finset.prod_sdiff (Finset.subset_univ (T.image RingHom.toRatAlgHom)), him]
  exact mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun σ _ => hint σ.toRingHom)

theorem norm_unif (τ : k →+* Ql p) (π : 𝓞 k) (h1 : π ∈ (DefiniteUnitaryGroup.placeOfEmbedding₄ τ).asIdeal) (h2 : π ∉ (DefiniteUnitaryGroup.placeOfEmbedding₄ τ).asIdeal ^ 2) :
    ‖modelCompletionExtension τ (SymplecticTransfer.unif (DefiniteUnitaryGroup.placeOfEmbedding₄ τ)).val‖ = ‖τ (π : k)‖ := by
  set w := DefiniteUnitaryGroup.placeOfEmbedding₄ τ
  have hu : Valued.v (SymplecticTransfer.unif w).val = WithZero.exp (-1) :=
    (GT.Loc.unif_iff' _).1 ((GT.Loc.unif_iff _).2 (SymplecticTransfer.norm_unif w))
  have hπ : Valued.v (algebraMap k (Fv k w) (π : k)) = WithZero.exp (-1) := by
    rw [DefiniteUnitaryGroup.v_alg, HeightOneSpectrum.valuation_of_algebraMap]
    refine le_antisymm ?_ (not_lt.1 fun hlt => h2 ?_)
    · rw [show (-1 : ℤ) = -((1 : ℕ) : ℤ) from rfl, HeightOneSpectrum.intValuation_le_pow_iff_mem, pow_one]
      exact h1
    · have := ArtinGaloisProofs.CoefficientPlaceEmbedding.lt_exp_neg_one hlt
      rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) from rfl] at this
      exact (HeightOneSpectrum.intValuation_le_pow_iff_mem _ _ _).1 this
  have P0 : algebraMap k (Fv k w) (π : k) ≠ 0 := fun h => by
    rw [h, map_zero] at hπ
    exact WithZero.exp_ne_zero hπ.symm
  set u := (SymplecticTransfer.unif w).val * (algebraMap k (Fv k w) (π : k))⁻¹ with hud
  have hv1 : Valued.v u = 1 := by rw [hud, map_mul, map_inv₀, hu, hπ, mul_inv_cancel₀ WithZero.exp_ne_zero]
  have n1 := (valued_le_one_iff_norm_modelCompletionExtension_le_one τ u).1 hv1.le
  have n2 := (valued_le_one_iff_norm_modelCompletionExtension_le_one τ u⁻¹).1 (by rw [map_inv₀, hv1, inv_one])
  have u0 : modelCompletionExtension τ u ≠ 0 := (map_ne_zero (modelCompletionExtension τ)).2 fun h => by rw [h, map_zero] at hv1; exact zero_ne_one hv1
  rw [map_inv₀, norm_inv] at n2
  have nu : ‖modelCompletionExtension τ u‖ = 1 := le_antisymm n1 ((inv_le_one₀ (norm_pos_iff.2 u0)).1 n2)
  have e : (SymplecticTransfer.unif w).val = algebraMap k (Fv k w) (π : k) * u := by
    rw [hud, mul_comm, mul_assoc, inv_mul_cancel₀ P0, mul_one]
  rw [e, map_mul, norm_mul, nu, mul_one, modelCompletionExtension_algebraMap]

end ArtinAllFieldsProofs.ResidualEigenfunction.ModelCoefficientSystem
