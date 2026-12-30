import Gln.ArtinConjecture.GaloisFields.Statements.SlopesAndWeights.SlopesAndUnitCriterion
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section
namespace ArtinGaloisProofs.UnramifiedQuotientOnComponent
open IsLocalRing LocalLiftingRing

variable {p : ℕ} [Fact p.Prime]

theorem krull {E : LocalLiftingRing.Cf p} (E' : LocalLiftingRing.Cf p) (hEE' : E ≤ E') [FiniteDimensional ℚ_[p] E']
    (D : Type) [CommRing D] [Algebra (OE E) D] [IsNoetherianRing D] (x : D →ₐ[OE E] AutomorphyLiftingStatement.Ql p)
    (hx : ∀ d, x d ∈ E') (Δ : D)
    (hA : ∀ (A : Type) [CommRing A] [Algebra E A] [FiniteDimensional E A] [IsLocalRing A] (f : D →+* A)
      (π : A →ₐ[E] AutomorphyLiftingStatement.Ql p), (∀ o : OE E, f (algebraMap _ D o) = algebraMap E A ⟨o, o.2.1⟩) →
      (∀ d, π (f d) = x d) → f Δ = 0) :
    ∃ s, x s ≠ 0 ∧ s * Δ = 0 := by
  classical
  let ι : OE E →+* E :=
    { toFun := fun o => ⟨o, o.2.1⟩, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl,
      map_add' := fun _ _ => rfl }
  letI : Algebra (OE E) E := ι.toAlgebra
  have hp0 : ((p : AutomorphyLiftingStatement.Ql p)) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  haveI hloc : IsLocalization (Submonoid.powers (p : OE E)) E :=
    { map_units := by
        rintro ⟨_, k, rfl⟩
        refine isUnit_iff_ne_zero.2 fun h => ?_
        have := congrArg (fun e : E => (e : AutomorphyLiftingStatement.Ql p)) h
        simp only at this
        exact pow_ne_zero k hp0 (by simpa [ι, RingHom.algebraMap_toAlgebra] using this)
      surj := fun e => by
        by_cases he : (e : AutomorphyLiftingStatement.Ql p) = 0
        · exact ⟨(0, 1), by
            apply Subtype.ext; simp [ι, RingHom.algebraMap_toAlgebra, he]⟩
        · obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (one_div_pos.2 (norm_pos_iff.2 he)) (LocalLiftingRing.norm_l (l := p))
          have hle : ‖(p : AutomorphyLiftingStatement.Ql p) ^ k * e‖ ≤ 1 := by
            rw [norm_mul, norm_pow]
            have h2 := mul_lt_mul_of_pos_right hk (norm_pos_iff.2 he)
            rw [one_div, inv_mul_cancel₀ (norm_ne_zero_iff.2 he)] at h2
            exact h2.le
          have hmem : (p : AutomorphyLiftingStatement.Ql p) ^ k * e ∈ OE E :=
            LocalLiftingRing.mem_coefficientRing_iff.2 ⟨E.mul_mem (pow_mem (E.natCast_mem p) k) e.2, hle⟩
          exact ⟨(⟨_, hmem⟩, ⟨(p : OE E) ^ k, k, rfl⟩), by
            apply Subtype.ext; simp [ι, RingHom.algebraMap_toAlgebra, mul_comm]⟩
      exists_of_eq := fun {a b} h => ⟨1, by
        have := congrArg (fun e : E => (e : AutomorphyLiftingStatement.Ql p)) h
        simp only [OneMemClass.coe_one, one_mul]
        exact Subtype.ext this⟩ }
  set 𝔮 := RingHom.ker (x : D →+* AutomorphyLiftingStatement.Ql p) with h𝔮
  haveI : 𝔮.IsPrime := RingHom.ker_isPrime _
  set Dq := Localization.AtPrime 𝔮
  have hpc : ∀ s : D, s ∈ 𝔮.primeCompl ↔ x s ≠ 0 := fun s => by
    simp [Ideal.primeCompl, h𝔮, RingHom.mem_ker]
  let g : OE E →+* Dq := (algebraMap D Dq).comp (algebraMap (OE E) D)
  have hg : ∀ y : Submonoid.powers (p : OE E), IsUnit (g y) := by
    rintro ⟨_, k, rfl⟩
    have : algebraMap (OE E) D ((p : OE E) ^ k) ∈ 𝔮.primeCompl := by
      rw [hpc, x.commutes]
      simpa using pow_ne_zero k hp0
    exact IsLocalization.map_units Dq ⟨_, this⟩
  let φ : E →+* Dq := IsLocalization.lift (M := Submonoid.powers (p : OE E)) hg
  letI : Algebra E Dq := φ.toAlgebra
  haveI : IsNoetherianRing Dq := IsLocalization.isNoetherianRing 𝔮.primeCompl Dq inferInstance
  have hxu : ∀ s : 𝔮.primeCompl, IsUnit ((x : D →+* AutomorphyLiftingStatement.Ql p) s) := fun s =>
    isUnit_iff_ne_zero.2 ((hpc s).1 s.2)
  let xt : Dq →+* AutomorphyLiftingStatement.Ql p := IsLocalization.lift (M := 𝔮.primeCompl) hxu
  have hxt : ∀ d, xt (algebraMap D Dq d) = x d := fun d => IsLocalization.lift_eq _ _
  have hφ : ∀ o : OE E, φ (ι o) = algebraMap D Dq (algebraMap (OE E) D o) := fun o =>
    IsLocalization.lift_eq (M := Submonoid.powers (p : OE E)) (S := E) hg o
  have hxtφ : ∀ e : E, xt (φ e) = algebraMap E (AutomorphyLiftingStatement.Ql p) e := by
    have : xt.comp φ = algebraMap E (AutomorphyLiftingStatement.Ql p) :=
      IsLocalization.ringHom_ext (Submonoid.powers (p : OE E)) (RingHom.ext fun o => by
        simp only [RingHom.comp_apply]
        erw [hφ o, hxt, x.commutes]
        rfl)
    exact fun e => congrArg (fun h : E →+* AutomorphyLiftingStatement.Ql p => h e) this
  let xA : Dq →ₐ[E] AutomorphyLiftingStatement.Ql p := { xt with commutes' := hxtφ }
  set 𝔫 := maximalIdeal Dq with h𝔫
  have hmax : Ideal.map (algebraMap D Dq) 𝔮 = 𝔫 := Localization.AtPrime.map_eq_maximalIdeal
  have hker𝔫 : ∀ b ∈ 𝔫, xt b = 0 := by
    intro b hb
    rw [← hmax] at hb
    have : Ideal.map (algebraMap D Dq) 𝔮 ≤ RingHom.ker xt := by
      rw [Ideal.map_le_iff_le_comap]
      intro d hd
      simp only [Ideal.mem_comap, RingHom.mem_ker, hxt]
      exact hd
    exact this hb
  have hnil : ∀ b, xt b = 0 → b ∈ 𝔫 := by
    intro b hb
    by_contra h
    have hu : IsUnit b := by
      by_contra h'; exact h ((IsLocalRing.mem_maximalIdeal _).2 h')
    exact (hu.map xt).ne_zero hb
  have hrange : ∀ b, xt b ∈ E' := by
    intro b
    obtain ⟨⟨d, s⟩, rfl⟩ := IsLocalization.mk'_surjective 𝔮.primeCompl b
    have e1 := congrArg xt (IsLocalization.mk'_spec Dq d s)
    rw [map_mul, hxt, hxt] at e1
    have hs : x s ≠ 0 := (hpc s).1 s.2
    rw [← eq_div_iff hs] at e1
    rw [e1]
    exact E'.div_mem (hx d) (hx s)
  have hall : ∀ N : ℕ, algebraMap D Dq Δ ∈ 𝔫 ^ (N + 1) := by
    intro N
    set J := 𝔫 ^ (N + 1) with hJ
    have hJle : J ≤ 𝔫 := Ideal.pow_le_self (Nat.succ_ne_zero N)
    haveI : Nontrivial (Dq ⧸ J) := Ideal.Quotient.nontrivial_iff.2 fun h =>
      (IsLocalRing.maximalIdeal.isMaximal Dq).ne_top (top_le_iff.1 (h ▸ hJle))
    haveI : IsLocalRing (Dq ⧸ J) := IsLocalRing.of_surjective' (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
    let π : (Dq ⧸ J) →ₐ[E] AutomorphyLiftingStatement.Ql p := Ideal.Quotient.liftₐ J xA fun a ha => hker𝔫 a (hJle ha)
    have hπ : ∀ b, π (Ideal.Quotient.mk J b) = xt b := fun b => rfl
    let f : D →+* (Dq ⧸ J) := (Ideal.Quotient.mk J).comp (algebraMap D Dq)
    let S1 : Submodule ℚ_[p] (AutomorphyLiftingStatement.Ql p) := Subalgebra.toSubmodule (π.range.restrictScalars ℚ_[p])
    have hS1 : S1 ≤ Subalgebra.toSubmodule E'.toSubalgebra := by
      rintro _ ⟨a, rfl⟩
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
      exact hrange b
    haveI : FiniteDimensional ℚ_[p] (Subalgebra.toSubmodule E'.toSubalgebra) :=
      (inferInstance : FiniteDimensional ℚ_[p] E')
    haveI h1 : FiniteDimensional ℚ_[p] S1 := Submodule.finiteDimensional_of_le hS1
    haveI h2 : Module.Finite ℚ_[p] π.range := h1
    haveI h3 : Module.Finite E π.range := Module.Finite.of_restrictScalars_finite ℚ_[p] E π.range
    haveI : IsNoetherianRing (Dq ⧸ J) := inferInstance
    haveI : FiniteDimensional E (Dq ⧸ J) := by
      refine Module.finite_of_surjective_of_ker_le_nilradical π.rangeRestrict π.rangeRestrict_surjective ?_
        (Ideal.fg_of_isNoetherianRing _)
      intro a ha
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
      have h0 : xt b = 0 := by
        have := congrArg Subtype.val ((RingHom.mem_ker).1 ha)
        simpa [hπ] using this
      have hb := hnil b h0
      refine ⟨N + 1, ?_⟩
      rw [← map_pow]
      exact Ideal.mem_bot.2 (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.pow_mem_pow hb _))
    have hf0 := hA (Dq ⧸ J) f π (fun o => by
        show _ = Ideal.Quotient.mk J (φ (ι o))
        exact congrArg _ (hφ o).symm)
      (fun d => by simp only [f, RingHom.comp_apply, hπ, hxt])
    exact Ideal.Quotient.eq_zero_iff_mem.1 hf0
  have hbot : algebraMap D Dq Δ ∈ (⨅ i, 𝔫 ^ i) := by
    refine Ideal.mem_iInf.2 fun i => ?_
    rcases i with _ | N
    · simp
    · exact hall N
  rw [Ideal.iInf_pow_eq_bot_of_isLocalRing 𝔫 (IsLocalRing.maximalIdeal.isMaximal Dq).ne_top,
    Ideal.mem_bot] at hbot
  obtain ⟨m, hm⟩ := (IsLocalization.map_eq_zero_iff 𝔮.primeCompl Dq Δ).1 hbot
  exact ⟨m, (hpc m).1 m.2, hm⟩

end ArtinGaloisProofs.UnramifiedQuotientOnComponent
