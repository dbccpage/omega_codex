import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Unit.Main
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Reciprocity.ExtensionToAllCharacters
noncomputable section
namespace ArtinSoluble.C.Loc10
open Rec Rec.LF Filter Topology
section
variable {p : ℕ} [Fact p.Prime] {K : Type} [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] (z : P.Roots p) (U : Unif p K)

theorem invGamma_mul : ∃ c ≠ 0, ∀ η η' : K →*₀ ℂ_[p], (∀ a ≠ 0, ∀ᶠ x in 𝓝 a, η x = η a) → (∀ a ≠ 0, ∀ᶠ x in 𝓝 a, η' x = η' a) →
    (∀ a (j : ℤ), ‖a‖ = ‖U.π‖ ^ j → ((p : ℂ_[p]) ^ U.f) ^ j * η a * η' a = 1) → (∃ a ≠ 0, η a ≠ 1) → (invGamma z U η ≠ 0 ∨ ∃ a ≠ 0, η' a ≠ 1) →
    (∃ a ≠ 0, η' a ≠ 1) ∧ invGamma z U η * invGamma z U η' = c * η (-1) := by
  obtain ⟨c, hc, inv⟩ := Rec.exists_fourier_fourier K z
  refine ⟨c, norm_pos_iff.1 (hc ▸ pow_pos Rec.rootDisc_pos 2), fun η η' s s' e h1 g0 => ?_⟩
  have π0 := U.ne
  have un (a) (h : ‖a‖ = 1) : η' a = (η a)⁻¹ := eq_inv_of_mul_eq_one_right (by simpa using e a 0 (by simpa))
  obtain ⟨u, u0, u1⟩ := id h1
  have h2 : ∃ a ≠ 0, η' a ≠ 1 := g0.symm.elim id fun g0 => by
    by_contra! n
    obtain ⟨m, -, f⟩ := Rec.exists_invGamma_unr z U
    have e : (p : ℂ_[p]) ^ U.f * η U.π = 1 := by simpa [n _ π0] using e U.π 1 (by simp)
    refine g0 ((f η (fun a h => inv_eq_one.1 ((un a h).symm.trans (n a (norm_pos_iff.1 (by simp [h]))))) (by simpa) fun h => ?_).trans (by rw [e]; simp))
    rw [h, mul_one] at e
    exact (pow_lt_one₀ (norm_nonneg _) (IwasawaFamilies.norm_p (p := p)) U.f_pos.ne').ne (by rw [← norm_pow, e, norm_one])
  let Z (Ψ : K → ℂ_[p]) := ∑' j : ℤ, η U.π ^ j * (Ψ (U.π ^ j) - Ψ (U.π ^ j * u))
  have an := zpow_right_strictAnti₀ (norm_pos_iff.2 π0) U.lt
  have sm {Ψ : K → ℂ_[p]} (h : IsSchwartz Ψ) : Summable fun j : ℤ => η U.π ^ j * (Ψ (U.π ^ j) - Ψ (U.π ^ j * u)) := by
    have h := isSchwartz_add h (isSchwartz_smul (-1) (isSchwartz_dilate h u0))
    obtain ⟨R, hR⟩ := h.2.isBounded.exists_norm_le
    obtain ⟨r, r0, hr⟩ := isSchwartz_uniformly_locally_constant h
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt R ((one_lt_inv₀ (norm_pos_iff.2 π0)).2 U.lt)
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one r0 U.lt
    refine summable_of_ne_finset_zero (s := .Ioo (-n : ℤ) m) fun j hj => mul_eq_zero_of_right _ (by_contra fun ne => hj ?_)
    rw [sub_eq_add_neg, mul_comm] at ne
    exact Finset.mem_Ioo.2 ⟨an.lt_iff_gt.1 (by simpa using (hR (U.π ^ j) (subset_tsupport _ (by simpa using ne))).trans_lt hn),
      an.lt_iff_gt.1 (by simpa using hm.trans_le (not_lt.1 (mt (hr (U.π ^ j) 0) (by simpa using ne))))⟩
  have add {Ψ Φ} (a : IsSchwartz Ψ) (b : IsSchwartz Φ) : Z (Ψ + Φ) = Z Ψ + Z Φ :=
    (tsum_congr fun j => by simp only [Pi.add_apply]; ring).trans ((sm a).tsum_add (sm b))
  have smul (Ψ) (c : ℂ_[p]) : Z (c • Ψ) = c * Z Ψ :=
    (tsum_congr fun j => by simp only [Pi.smul_apply, smul_eq_mul]; ring).trans tsum_mul_left
  have dil (Ψ) (j : ℤ) : Z Ψ = η U.π ^ j * Z fun x => Ψ (U.π ^ j * x) :=
    ((Equiv.addLeft j).tsum_eq _).symm.trans ((tsum_congr fun i => by simp [zpow_add₀, π0, mul_assoc]).trans tsum_mul_left)
  have val (u) (u0 : u ≠ 0) : HasSum (fun j : ℤ => η U.π ^ j * onUnits η (U.π ^ j * u)) (η u)⁻¹ := by
    obtain ⟨i, hi⟩ := U.exists_zpow (inv_ne_zero u0)
    convert hasSum_ite_eq i (η u)⁻¹ using 2 with j
    have : ‖U.π ^ j * u‖ = 1 ↔ j = i := by
      rw [norm_mul, mul_eq_one_iff_eq_inv₀ (by simpa), ← norm_inv, hi, norm_zpow, an.injective.eq_iff]
    simp only [onUnits, this, mul_ite, mul_zero, map_mul, map_zpow₀, mul_inv, mul_inv_cancel_left₀ (zpow_ne_zero j ((map_ne_zero η).2 π0))]
  have Z0 : Z (onUnits η) ≠ 0 := by
    have := ((val 1 one_ne_zero).sub (val u u0)).tsum_eq
    simp only [mul_one, ← mul_sub] at this
    exact this.trans_ne (by simpa [sub_eq_zero])
  have t1 := Rec.CoverLemmas.tate U z η s h1 Z add (fun _ => smul _) fun _ => dil _
  have t2 := Rec.CoverLemmas.tate U z η' s' h2 (fun Ψ => Z (Rec.fourier z Ψ)) (fun a b => by rw [LF.fourier_add, add a.fourier b.fourier])
    (fun _ c => by rw [LF.fourier_smul, smul]; rfl) fun {Ψ} h j => by
      have : (fun y => Rec.fourier z (fun x => Ψ (U.π ^ j * x)) (U.π ^ j * y)) = ((p : ℂ_[p]) ^ U.f) ^ j • Rec.fourier z Ψ := funext fun y => by
        have := (isSchwartz_locallyConstant_mul ((isLocallyConstant_psi z).comp_continuous (f := fun x : K => -(x * y)) (by fun_prop)) h).haar_affine U (norm_zpow _ j) 0
        rw [mul_comm _ Ψ] at this
        refine Eq.trans (congrArg (haar p K) (funext fun x => ?_)) this
        simp [mul_assoc, mul_left_comm x]
      rw [dil (Rec.fourier z fun x => Ψ (U.π ^ j * x)) j, this, smul, smul_eq_mul, ← map_zpow₀, ← map_zpow₀]
      linear_combination -Z (Rec.fourier z Ψ) * e _ j (norm_zpow _ _)
  have e1 : onUnits (⇑η')⁻¹ = onUnits η := funext fun a => by simp +contextual [onUnits, un]
  have e2 : onUnits η' = onUnits (⇑η)⁻¹ := funext fun a => by simp +contextual [onUnits, un]
  have e3 : Rec.fourier z (Rec.fourier z (onUnits η)) = (c * η (-1)) • onUnits η := funext fun a => by
    rw [inv _ (isSchwartz_onUnits₂ s)]
    simp only [onUnits, norm_neg, Pi.smul_apply, smul_eq_mul, mul_assoc, mul_ite, mul_zero, ← map_inv₀, ← map_mul, neg_one_mul, inv_neg]
  simp only [e1, e2, e3, t1, smul, smul_eq_mul] at t2
  exact ⟨h2, mul_right_cancel₀ Z0 (by linear_combination -t2)⟩
end
variable {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)} [FiniteDimensional ℚ_[p] K]
  {𝒢 : Type} [CommGroup 𝒢] [TopologicalSpace 𝒢] [IsFiniteZpModule p 𝒢] (A : Ab K 𝒢) (z : P.Roots p) (U : Unif p K)

theorem hasWts_eps_div {χ : Rec.Char p 𝒢} {k} (h : HasIntegerWeights (χ.on A.art) k) : HasIntegerWeights ((A.eps / χ).on A.art) (1 - k) := by
  filter_upwards [h, A.hasIntegerWeights_eps, eventually_ne_nhds one_ne_zero] with a e e' a0
  apply mul_right_cancel₀ (algChar_ne k a0)
  rw [← Ops.algChar_add a0, sub_add_cancel, ← e, ← Ops.on_mul, div_mul_cancel, e']

theorem gammaStar_mul : ∃ c ≠ 0, ∀ (χ : Rec.Char p 𝒢) k, HasIntegerWeights (χ.on A.art) k → (∃ a ≠ 0, smooth (χ.on A.art) k a ≠ 1) →
    (gammaStar z U (χ.on A.art) k ≠ 0 ∨ ∃ a ≠ 0, smooth ((A.eps / χ).on A.art) (1 - k) a ≠ 1) → (∃ a ≠ 0, smooth ((A.eps / χ).on A.art) (1 - k) a ≠ 1) ∧
      gammaStar z U (χ.on A.art) k * gammaStar z U ((A.eps / χ).on A.art) (1 - k) * ∏ τ, (-1) ^ k τ = c := by
  obtain ⟨c, c0, H⟩ := invGamma_mul z U
  refine ⟨c, c0, fun χ k hk h1 g0 => ?_⟩
  obtain ⟨h2, e⟩ := H (smoothHom (χ.on A.art) k) (smoothHom ((A.eps / χ).on A.art) (1 - k)) (fun _ => smooth_eventually hk)
    (fun _ => smooth_eventually (hasWts_eps_div A hk)) (fun a j h => by
      have a0 : a ≠ 0 := norm_pos_iff.1 ((rad_pos U j).trans_eq h.symm)
      have := algChar_ne (p := p) 1 a0; have := zpow_ne_zero j (q_ne U)
      show _ * (χ.on A.art a / algChar k a) * ((A.eps / χ).on A.art a / algChar (1 - k) a) = 1
      rw [mul_assoc, div_mul_div_comm, ← Ops.on_mul, mul_div_cancel, ← Ops.algChar_add a0, add_sub_cancel, A.epsArtin U a j h]
      field_simp) h1 (g0.imp_left left_ne_zero_of_mul)
  have sign : χ.on A.art (-1) = 1 := (mul_self_eq_one_iff.1 (by rw [← map_mul]; simp)).resolve_right fun e => by
    have := χ.norm_sub_one (A.art (.mk0 (-1) (by simp)))
    rw [← UnitDeterminants.on_eq, e, show (-1 - 1 : ℂ_[p]) = -algebraMap ℚ_[p] _ (2 : ℕ) by rw [map_natCast]; norm_num, norm_neg, norm_algebraMap',
      Padic.norm_natCast_lt_one_iff] at this
    exact A.odd ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 this)
  change invGamma z U (smooth _ _) * invGamma z U (smooth _ _) = c * (_ / _) at e
  refine ⟨h2, ?_⟩
  rw [gammaStar, gammaStar, mul_mul_mul_comm, e, ← Finset.prod_mul_distrib, Finset.prod_eq_one fun τ _ => by simp [Nat.factorial_ne_zero],
    sign, show ∏ τ, (-1) ^ k τ = algChar k (-1 : K) by simp [algChar]]
  simp [algChar_ne]

end ArtinSoluble.C.Loc10
