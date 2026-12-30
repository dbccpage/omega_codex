import Gln.ArtinConjecture.GaloisFields.PadicGroups.EllipticRepresentations.ConductorSteps
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Filter
open scoped Classical Topology
noncomputable section
namespace ArtinGaloisProofs.a5_e2c
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal
variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem valuation_norm_eq_one_transfer {a : x.K} (h : ‖a‖ = 1) : Valued.v a = 1 := by
  apply le_antisymm
  · exact (Valued.toNormedField.norm_le_one_iff).1 h.le
  · exact (Valued.toNormedField.one_le_norm_iff).1 h.ge

def unitValuationHom (x : LocalCorrespondence.LF) : x.Kˣ →* Multiplicative ℤ :=
  (WithZero.unitsWithZeroEquiv).toMonoidHom.comp (Units.map (Valued.v (R := x.K)).toMonoidWithZeroHom.toMonoidHom)

theorem coe_unitValuationHom (a : x.Kˣ) : ((unitValuationHom x a : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) = Valued.v (a : x.K) := by
  simp [unitValuationHom, WithZero.unitsWithZeroEquiv]

theorem exists_chi {ϖ : x.Kˣ} (hϖ : RamanujanSelberg.Unif x.v ϖ) (hn : 1 ≤ n) :
    ∃ χ : x.Kˣ →* ℂˣ, IsUnramifiedLocalCharacter χ ∧ IsPrimitiveRoot (χ ϖ : ℂ) n ∧ ∀ a, χ a ^ n = 1 := by
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ n := ⟨_, Complex.isPrimitiveRoot_exp n (by omega)⟩
  obtain ⟨z, hz⟩ : IsUnit ζ := hζ.isUnit (by omega)
  subst hz
  refine ⟨(zpowersHom ℂˣ z).comp (unitValuationHom x), ?_, ?_, ?_⟩
  · intro a ha
    have h : unitValuationHom x a = 1 := by
      apply WithZero.coe_injective
      rw [coe_unitValuationHom, valuation_norm_eq_one_transfer ha]; rfl
    simp [h]
  · have h : unitValuationHom x ϖ = Multiplicative.ofAdd (-1 : ℤ) := by
      apply WithZero.coe_injective
      rw [coe_unitValuationHom]; exact hϖ
    simpa [h] using hζ.inv
  · intro a
    have h : z ^ n = 1 := Units.ext (by simpa using hζ.pow_eq_one)
    simp only [MonoidHom.comp_apply, zpowersHom_apply]
    rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast, h, _root_.one_zpow]

theorem norm_det_of_mem_maximalCompact₅ {k : x.G n} (hk : k ∈ IntegralPointsGL x n) : ‖((GeneralLinearGroup.det k : x.Kˣ) : x.K)‖ = 1 := hk.1.2

theorem det_scalarMatrix (z : x.Kˣ) : GeneralLinearGroup.det (RamanujanSelberg.blockScalarDiagonal n z : x.G n) = z ^ n := by
  apply Units.ext
  simp [RamanujanSelberg.blockScalarDiagonal]

theorem unramified_char_det_eq_one_of_mem_centreCompact {χ : x.Kˣ →* ℂˣ} (hu : IsUnramifiedLocalCharacter χ) (hp : ∀ a, χ a ^ n = 1) {g : x.G n} (hg : g ∈ CenterMulIntegralPoints x n) :
    χ (GeneralLinearGroup.det g) = 1 := by
  obtain ⟨z, k, hk, rfl⟩ := hg
  rw [map_mul, map_mul, hu _ (norm_det_of_mem_maximalCompact₅ hk), det_scalarMatrix, map_pow, hp, mul_one]

theorem unif_lt {ϖ : x.Kˣ} (hϖ : RamanujanSelberg.Unif x.v ϖ) : Valued.v (ϖ : x.K) < 1 := by
  rw [hϖ, ← WithZero.exp_zero]; exact WithZero.exp_lt_exp.2 (by norm_num)

def piI {ϖ : x.Kˣ} (hϖ : RamanujanSelberg.Unif x.v ϖ) : x.v.adicCompletionIntegers x.F := ⟨(ϖ : x.K), (unif_lt hϖ).le⟩

theorem norm_det_of_levelCongruence {ϖ : x.Kˣ} (hϖ : RamanujanSelberg.Unif x.v ϖ) {m : ℕ} {X : IntegralLocalMatrix x n} {g : x.G n} (hg : InCongruenceSubgroup₂ ϖ (m + 1) X g) :
    ‖((GeneralLinearGroup.det g : x.Kˣ) : x.K)‖ = 1 := by
  set φ := (x.v.adicCompletionIntegers x.F).subtype with hφ
  set M : IntegralLocalMatrix x n := 1 + piI hϖ ^ (m + 1) • X with hM
  have hval : g.val = φ.mapMatrix M := by
    rw [hg]
    ext i j
    simp [hM, hφ, piI, Matrix.one_apply]
    split_ifs <;> simp
  have hmem : piI hϖ ∈ IsLocalRing.maximalIdeal _ := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    obtain ⟨u, hu'⟩ := hu
    have h1 : Valued.v (ϖ : x.K) * Valued.v ((↑u⁻¹ : x.v.adicCompletionIntegers x.F) : x.K) = 1 := by
      have h := congrArg (fun y : x.v.adicCompletionIntegers x.F => Valued.v (y : x.K)) u.mul_inv
      rw [hu'] at h
      simpa [piI] using h
    have h2 : Valued.v (ϖ : x.K) * Valued.v ((↑u⁻¹ : x.v.adicCompletionIntegers x.F) : x.K) ≤ Valued.v (ϖ : x.K) :=
      mul_le_of_le_one_right' (↑u⁻¹ : x.v.adicCompletionIntegers x.F).2
    exact absurd (h1 ▸ h2) (not_le.2 (unif_lt hϖ))
  have hres : IsLocalRing.residue _ M.det = 1 := by
    rw [RingHom.map_det]
    have : (IsLocalRing.residue _).mapMatrix M = 1 := by
      ext i j
      simp [hM, (IsLocalRing.residue_eq_zero_iff _).2 hmem, Matrix.one_apply]
    rw [this, Matrix.det_one]
  have hunit : IsUnit M.det := by
    rw [← IsLocalRing.notMem_maximalIdeal, ← IsLocalRing.residue_eq_zero_iff, hres]
    exact one_ne_zero
  obtain ⟨u, hu⟩ := hunit
  show ‖g.val.det‖ = 1
  rw [hval, ← RingHom.map_det, ← hu]
  apply le_antisymm
  · exact (Valued.toNormedField.norm_le_one_iff).2 (u : x.v.adicCompletionIntegers x.F).2
  · apply (Valued.toNormedField.one_le_norm_iff).2
    have h1 : Valued.v (φ (u : x.v.adicCompletionIntegers x.F)) * Valued.v (φ (↑u⁻¹)) = 1 := by
      rw [← map_mul, ← map_mul, u.mul_inv, map_one, map_one]
    calc (1 : WithZero (Multiplicative ℤ)) = _ := h1.symm
      _ ≤ _ := mul_le_of_le_one_right' (↑u⁻¹ : x.v.adicCompletionIntegers x.F).2

theorem mul_mem {χ : x.Kˣ →* ℂˣ} (hu : IsUnramifiedLocalCharacter χ) (hp : ∀ a, χ a ^ n = 1) {L : Lam x n} {f : x.G n → L.V}
    (hf : f ∈ cIndSet L) : (fun g => (χ (GeneralLinearGroup.det g) : ℂ) • f g) ∈ cIndSet L := by
  obtain ⟨hl, ⟨C, hC⟩, ϖ, m, hϖ, hm⟩ := hf
  refine ⟨?_, ⟨C, ?_⟩, ϖ, m + 1, hϖ, ?_⟩
  · intro k hk g
    simp only [map_mul, unramified_char_det_eq_one_of_mem_centreCompact hu hp hk, one_mul, hl k hk g, map_smul]
  · intro g hg
    exact hC g (fun h => hg (by simp [h]))
  · intro X h g hX
    have h1 : InCongruenceSubgroup₂ ϖ m (piI hϖ • X) h := by
      rw [InCongruenceSubgroup₂, hX, pow_succ]
      ext i j
      simp [piI, mul_assoc]
    simp only [map_mul, hu _ (norm_det_of_levelCongruence hϖ hX), mul_one, hm _ h g h1]

end ArtinGaloisProofs.a5_e2c

namespace ArtinGalois.EllipticWhittakerLocal
open LocalCorrespondence LocalCorrespondence.LF ArtinGaloisProofs.a5_e2c

theorem e2c_holds : ArtinGalois.EllipticWhittakerLocal.E2c := by
  unfold ArtinGalois.EllipticWhittakerLocal.E2c
  intro h1c x n e σ ϖ hn hσ hϖ
  obtain ⟨he, ϖ₀, ψ₀, β, a₀, hϖ₀, hψ, hβ, ha, hiso⟩ := hσ
  obtain ⟨L, -, T, hTi, hTr, hTπ⟩ := h1c x n e ϖ₀ ψ₀ β σ a₀ hn he hϖ₀ hψ hβ ha hiso
  obtain ⟨χ, hu, hprim, hp⟩ := exists_chi hϖ hn
  refine ⟨χ, hu, hprim, ?_⟩
  have hex : ∀ a : σ.V, ∃ b : σ.V, T b = fun g => (χ (GeneralLinearGroup.det g) : ℂ) • T a g := by
    intro a
    have h : T a ∈ cIndSet L := hTr ▸ Set.mem_range_self a
    have h2 := mul_mem hu hp h
    rw [← hTr] at h2
    exact h2
  choose E hE using hex
  let El : σ.V →ₗ[ℂ] σ.V :=
    { toFun := E
      map_add' := fun a b => hTi (by funext g; simp [hE, smul_add])
      map_smul' := fun c a => hTi (by funext g; simp [hE, smul_comm c]) }
  have hbij : Function.Bijective El := by
    constructor
    · intro a b hab
      apply hTi
      funext g
      have h := congrFun (congrArg T (show E a = E b from hab)) g
      rw [hE, hE] at h
      exact smul_right_injective _ (Units.ne_zero _) h
    · intro b
      have hu' : IsUnramifiedLocalCharacter χ⁻¹ := fun a ha => by simp [hu a ha]
      have hp' : ∀ a, χ⁻¹ a ^ n = 1 := fun a => by simp [hp a]
      have h2 := mul_mem hu' hp' (L := L) (f := T b) (hTr ▸ Set.mem_range_self b)
      rw [← hTr] at h2
      obtain ⟨a, ha'⟩ := h2
      refine ⟨a, hTi ?_⟩
      show T (E a) = T b
      rw [hE, ha']
      funext g
      simp [smul_smul]
  refine ⟨LinearEquiv.ofBijective El hbij, fun g a => hTi ?_⟩
  funext h
  show T (σ.π g (E a)) h = T ((χ (GeneralLinearGroup.det g) : ℂ) • E (σ.π g a)) h
  rw [hTπ, map_smul, Pi.smul_apply, hE, hE]
  simp only [hTπ, smul_smul, map_mul, Units.val_mul]
  rw [mul_comm]

end ArtinGalois.EllipticWhittakerLocal
