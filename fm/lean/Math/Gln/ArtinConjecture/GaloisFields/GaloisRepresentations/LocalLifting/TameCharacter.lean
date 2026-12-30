import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LocalLifting.CyclotomicCharacter
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.LocalAuxiliaryPrimes
open CharactersWithLocalConditions AutomorphyLiftingStatement

variable {p : ℕ} [hp : Fact p.Prime]

theorem dvd_of_span {w x : ℤ_[p]} (hw : w ≠ 0) {M : ℕ} (hM : w.valuation ≤ M)
    (hx : x ∈ Ideal.span {(p : ℤ_[p]) ^ M}) : w ∣ x := by
  obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.1 hx
  have e := PadicInt.unitCoeff_spec hw
  generalize PadicInt.unitCoeff hw = u at e
  obtain ⟨v, hv⟩ : ∃ v, w.valuation = v := ⟨_, rfl⟩
  rw [hv] at e hM
  refine ⟨(↑u⁻¹ : ℤ_[p]) * p ^ (M - v) * y, ?_⟩
  have h1 : (p : ℤ_[p]) ^ M = p ^ v * p ^ (M - v) := by rw [← pow_add, Nat.add_sub_cancel' hM]
  have hu : (u : ℤ_[p]) * ↑u⁻¹ = 1 := Units.mul_inv u
  rw [e, h1]
  linear_combination (-((p : ℤ_[p]) ^ v * p ^ (M - v) * y)) * hu

theorem mem_of_mul {w s : ℤ_[p]} (hw : w ≠ 0) {M : ℕ}
    (h : w * s ∈ Ideal.span {(p : ℤ_[p]) ^ (M + w.valuation)}) : s ∈ Ideal.span {(p : ℤ_[p]) ^ M} := by
  by_cases hs : s = 0
  · simp [hs]
  rw [PadicInt.mem_span_pow_iff_le_valuation _ (mul_ne_zero hw hs), PadicInt.valuation_mul hw hs] at h
  rw [PadicInt.mem_span_pow_iff_le_valuation _ hs]; omega

theorem eps_cyc {M : ℕ} {u : G} (hu : u ∈ Gal (AutomorphyLiftingStatement.cyc (p ^ M))) :
    PadicInt.toZModPow M (WeilDeligneTheory.padicCyclotomicCharacter₃ p u).val = 1 := by
  obtain ⟨ζ, hζ, -⟩ := WeilDeligneTheory.exists_zeta (l := p)
  have hk : 0 < p ^ M := pow_pos hp.out.pos M
  have h1 := WeilDeligneTheory.padicCyclotomicCharacter_spec u (hζ M).pow_eq_one
  rw [(IntermediateField.mem_fixingSubgroup_iff _ _).1 hu _
    (IntermediateField.subset_adjoin _ _ (hζ M).pow_eq_one)] at h1
  have h2 := (hζ M).pow_inj (Nat.mod_lt 1 hk) (ZMod.val_lt _)
    (by rw [pow_mod_of (hζ M).pow_eq_one, pow_one]; exact h1)
  have : NeZero (p ^ M) := ⟨hk.ne'⟩
  apply ZMod.val_injective
  rw [← h2, ZMod.val_one_eq_one_mod]

theorem span_of_norm {x : ℤ_[p]} {M : ℕ} (h : ‖x‖ < (p : ℝ) ^ (-(M : ℤ) + 1)) :
    x ∈ Ideal.span {(p : ℤ_[p]) ^ M} := by
  rw [← PadicInt.norm_le_pow_iff_mem_span_pow, PadicInt.norm_le_pow_iff_norm_lt_pow_add_one]; exact h


theorem exists_tame {F : Fld} {P : Ideal Zb} (hF : FiniteDimensional ℚ F) (hP : P.IsMaximal)
    (hpP : (p : Zb) ∉ P) {φ : G} (hφ : IsFrob F P φ) {τ : G} (hτ : ArtinGalois.Newton.TameGen p F P τ) {n : ℕ}
    (hq : GaloisComparison.qq F P ≡ 1 [MOD p ^ n]) :
    ∃ t : G → ZMod (p ^ n), (∀ a ∈ loc F P, ∀ b ∈ loc F P, t (a * b) = t a + t b) ∧ t τ = 1 ∧ t φ = 0 ∧
      ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ loc F P, g ∈ Gal N → t g = 0 := by
  have := hP
  obtain ⟨t0, ht0⟩ := WeilDeligneTheory.exists_kummer_character₃ (l := p) (P := P) hpP
  set ε : G → ℤ_[p] := fun g => (WeilDeligneTheory.padicCyclotomicCharacter₃ p g).val with hε
  have εmul : ∀ g h, ε (g * h) = ε g * ε h := fun g h => by simp [ε, map_mul]
  have ε1 : ε 1 = 1 := by simp [ε]
  have εI : ∀ σ ∈ Ine P ⊓ Gal F, ε σ = 1 := fun σ hσ => cyclotomicCharacter_inertia_eq_one₂ hP hpP hσ.1
  have εφ : ε φ = (GaloisComparison.qq F P : ℤ_[p]) := eps_eq φ _ fun k z hz => WeilDeligneTheory.frob_root (prime_pow_not_mem_of_not_mem hP hpP k) hz hφ
  have hq2 : 2 ≤ GaloisComparison.qq F P := TensorProductLifting.ST.two_le_residueCard_of_isMaximal hF hP
  set q : ℕ := GaloisComparison.qq F P with hqdef
  let κ : G → ℤ_[p] := fun g => ((q : ℤ_[p]) - 1) * t0 g - t0 φ * (ε g - 1)
  have coc : ∀ g h, t0 (g * h) = t0 g + ε g * t0 h := ht0.coc
  have κcoc : ∀ g h, κ (g * h) = κ g + ε g * κ h := fun g h => by
    simp only [κ, coc, εmul]; ring
  have κφ : κ φ = 0 := by simp only [κ, εφ]; ring
  have κI : ∀ σ ∈ Ine P ⊓ Gal F, κ σ = ((q : ℤ_[p]) - 1) * t0 σ := fun σ hσ => by
    simp only [κ, εI σ hσ]; ring
  have κ1 : κ 1 = 0 := by
    have := κcoc 1 1
    rw [mul_one, ε1, one_mul] at this
    exact (add_eq_left.1 this.symm)
  have κpow : ∀ a : ℕ, κ (φ ^ a) = 0 := fun a => by
    induction a with
    | zero => simpa using κ1
    | succ a ih => rw [pow_succ, κcoc, ih, κφ, mul_zero, add_zero]
  have t01 : t0 1 = 0 := by
    have := coc 1 1
    rw [mul_one, ε1, one_mul] at this
    exact (add_eq_left.1 this.symm)
  have deep : ∀ M : ℕ, ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ u ∈ Gal N,
      t0 u ∈ Ideal.span {(p : ℤ_[p]) ^ M} ∧ κ u ∈ Ideal.span {(p : ℤ_[p]) ^ M} := fun M => by
    have h1 : t0 ⁻¹' Metric.ball 0 ((p : ℝ) ^ (-(M : ℤ) + 1)) ∈ nhds (1 : G) :=
      ht0.cont.continuousAt.preimage_mem_nhds (by
        rw [t01]; exact Metric.ball_mem_nhds _ (zpow_pos (by exact_mod_cast hp.out.pos) _))
    obtain ⟨N1, hN1, hs⟩ := LocalLiftingRing.nhds_Gal h1
    have hc := AutomorphyLiftingStatement.fd_cyc (pow_pos hp.out.pos M)
    refine ⟨N1 ⊔ AutomorphyLiftingStatement.cyc (p ^ M), AutomorphyLiftingStatement.fd_sup hN1 hc, fun u hu => ?_⟩
    have a1 : t0 u ∈ Ideal.span {(p : ℤ_[p]) ^ M} := by
      have := hs (CharactersWithLocalConditions.Gal_anti le_sup_left hu)
      simp only [Set.mem_preimage, Metric.mem_ball, dist_zero_right] at this
      exact span_of_norm this
    have a2 : ε u - 1 ∈ Ideal.span {(p : ℤ_[p]) ^ M} := by
      rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, map_one, eps_cyc (CharactersWithLocalConditions.Gal_anti le_sup_right hu),
        sub_self]
    exact ⟨a1, Ideal.sub_mem _ (Ideal.mul_mem_left _ _ a1) (Ideal.mul_mem_left _ _ a2)⟩
  have tdiv : ∀ M : ℕ, ∀ σ ∈ Ine P ⊓ Gal F, ∃ z : ℤ, t0 σ - z * t0 τ ∈ Ideal.span {(p : ℤ_[p]) ^ M} := by
    intro M σ hσ
    obtain ⟨N, hN, hdeep⟩ := deep M
    let f : G → Multiplicative (ZMod (p ^ M)) := fun g => Multiplicative.ofAdd (PadicInt.toZModPow M (t0 g))
    have hf : IsHom (Ine P ⊓ Gal F) f := fun a ha b hb => by
      simp only [f, coc, εI a ha, one_mul, map_add, ofAdd_add]
    have f0 : ∀ u ∈ Gal N, f u = 1 := fun u hu => by
      have := (hdeep u hu).1
      rw [← PadicInt.ker_toZModPow, RingHom.mem_ker] at this
      simp only [f, this, ofAdd_zero]
    have sf : ArtinGalois.Newton.IsLocallyConstantOnSubgroup (Ine P ⊓ Gal F) f := ⟨N, hN, fun g hg u hu => by
      rw [hf g hg u hu.1, f0 u hu.2, mul_one]⟩
    have tf : ∀ g ∈ Ine P ⊓ Gal F, ∃ a : ℕ, f g ^ p ^ a = 1 := fun g _ => ⟨M, by
      simp only [f, ← ofAdd_nsmul, nsmul_eq_mul, Nat.cast_pow, ← Nat.cast_pow, ZMod.natCast_self, zero_mul,
        ofAdd_zero]⟩
    obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.1 (hτ.2 _ f hf sf tf σ hσ)
    refine ⟨z, ?_⟩
    rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, map_mul, map_intCast]
    have := congrArg Multiplicative.toAdd hz
    simp only [f, toAdd_zpow, toAdd_ofAdd, zsmul_eq_mul] at this
    rw [this, sub_self]
  have hτI := hτ.1
  have wv : κ τ = ((q : ℤ_[p]) - 1) * t0 τ := κI τ hτI
  have q1 : ((q : ℤ_[p]) - 1) ≠ 0 := by
    have : ((q - 1 : ℕ) : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rwa [Nat.cast_sub (by omega), Nat.cast_one] at this
  have w0 : κ τ ≠ 0 := by
    obtain ⟨σ0, hσ0, hne⟩ := ht0.ne F hF
    obtain ⟨z, hz⟩ := tdiv ((t0 σ0).valuation + 1) σ0 hσ0
    intro h0
    rw [wv, mul_eq_zero, or_iff_right q1] at h0
    rw [h0, mul_zero, sub_zero, PadicInt.mem_span_pow_iff_le_valuation _ hne] at hz
    omega
  have wdvd : ∀ g ∈ loc F P, ∃ c, κ g = κ τ * c := by
    intro g hg
    obtain ⟨N, hN, hdeep⟩ := deep (κ τ).valuation
    obtain ⟨a, σ, u, hσ, hu, huN, rfl⟩ := LocalLiftingRing.B.exists_eq_inertia_mul_pow_mul hF hP hφ N hN g hg
    obtain ⟨z, hz⟩ := tdiv (κ τ).valuation σ hσ
    have e : κ (σ * φ ^ a * u) =
        z * κ τ + (((q : ℤ_[p]) - 1) * (t0 σ - z * t0 τ) + ε (σ * φ ^ a) * κ u) := by
      rw [κcoc, κcoc, κpow, κI σ hσ, wv]; ring
    rw [e]
    exact dvd_add (dvd_mul_left _ _) (dvd_of_span w0 le_rfl
      (Ideal.add_mem _ (Ideal.mul_mem_left _ _ hz) (Ideal.mul_mem_left _ _ (hdeep u huN).2)))
  choose! s hs using wdvd
  have s_coc : ∀ a ∈ loc F P, ∀ b ∈ loc F P, s (a * b) = s a + ε a * s b := by
    intro a ha b hb
    apply mul_left_cancel₀ w0
    rw [← hs _ (mul_mem ha hb), κcoc, hs a ha, hs b hb]; ring
  refine ⟨fun g => PadicInt.toZModPow n (s g), fun a ha b hb => ?_, ?_, ?_, ?_⟩
  · simp only
    rw [s_coc a ha b hb, map_add, map_mul, eps_loc hF hP hpP hφ hq ha, one_mul]
  · have : s τ = 1 := mul_left_cancel₀ w0 (by rw [← hs τ (LocalLiftingRing.B.mem_loc_of_mem_inertia hτI), mul_one])
    simp [this]
  · have : s φ = 0 := mul_left_cancel₀ w0 (by rw [← hs φ (LocalLiftingRing.B.frob_loc hF hP hφ), κφ, mul_zero])
    simp [this]
  · obtain ⟨N, hN, hdeep⟩ := deep (n + (κ τ).valuation)
    refine ⟨N, hN, fun g hg hgN => ?_⟩
    have h1 := (hdeep g hgN).2
    rw [hs g hg] at h1
    have := mem_of_mul w0 h1
    rw [← PadicInt.ker_toZModPow, RingHom.mem_ker] at this; exact this

end ArtinGaloisProofs.LocalAuxiliaryPrimes
