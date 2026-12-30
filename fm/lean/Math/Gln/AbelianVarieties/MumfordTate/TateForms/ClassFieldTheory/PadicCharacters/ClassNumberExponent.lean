import Gln.AbelianVarieties.MumfordTate.TateForms.ClassFieldTheory.PadicCharacters.CyclicUnitKernel
import Gln.AbelianVarieties.MumfordTate.TateForms.ClassFieldTheory.HilbertTheorem94.ClassNumberBound

open Complex
open scoped NumberField

namespace MumfordTateTateForms

theorem toZModPow_char_pow_classNumber_factorial_eq_one {F : IntermediateField ℚ ℂ} [FiniteDimensional ℚ F] {p : ℕ} [Fact p.Prime]
    (c : (ℂ ≃ₐ[F] ℂ) →* ℤ_[p]ˣ) (hc : Cont c)
    (F₁ : IntermediateField ℚ ℂ) [FiniteDimensional ℚ F₁] [NumberField F₁]
    [NumberField.IsTotallyComplex F₁] (hFF₁ : F ≤ F₁)
    (h2p : ∀ γ : ℂ ≃ₐ[F] ℂ, (∀ z ∈ F₁, γ z = z) → PadicInt.toZModPow 2 (c γ : ℤ_[p]) = 1)
    (inert : ∀ (q : ℕ) [Fact q.Prime] (ι : Qb →+* PadicAlgCl q) (γ : ℂ ≃ₐ[F] ℂ),
      (∀ z ∈ F₁, γ z = z) → Inert ι γ.toRingEquiv → c γ = 1)
    (n : ℕ) (γ : ℂ ≃ₐ[F] ℂ) (hγ : ∀ z ∈ F₁, γ z = z) :
    PadicInt.toZModPow (n + 2) ((c γ : ℤ_[p]) ^ (NumberField.classNumber F₁).factorial) = 1 := by
  classical
  let e₁ : (ℂ ≃ₐ[F] ℂ) →* (ZMod (p ^ (n + 2)))ˣ :=
    (Units.map (PadicInt.toZModPow (n + 2) : ℤ_[p] →+* ZMod (p ^ (n + 2))).toMonoidHom).comp c
  have he₁ : ∀ γ, ((e₁ γ : (ZMod (p ^ (n + 2)))ˣ) : ZMod (p ^ (n + 2))) =
      PadicInt.toZModPow (n + 2) (c γ : ℤ_[p]) := fun γ => rfl
  obtain ⟨Fν, hFν, hcν⟩ := hc (n + 2)
  have he₁open : ∃ F₂ : IntermediateField ℚ ℂ, FiniteDimensional ℚ F₂ ∧
      ∀ γ : ℂ ≃ₐ[F] ℂ, (∀ z ∈ F₂, γ z = z) → e₁ γ = 1 :=
    ⟨Fν, hFν, fun γ hγ => Units.ext (by rw [he₁]; exact hcν γ hγ)⟩
  obtain ⟨L, hL, hIsLocallyFiniteVector, mem, closed, st⟩ := fixedField_kernel_fixes_and_stable hFF₁ e₁ he₁open
  haveI := hIsLocallyFiniteVector
  haveI : Fact (F₁ ≤ L) := ⟨hL⟩
  haveI : NumberField L := ⟨⟩
  haveI : IsGalois F₁ L := isGalois_of_forall_exists_restrict hFF₁ (exists_algEquiv_restrict_of_stable st)
  haveI : FiniteDimensional F₁ L := FiniteDimensional.right ℚ F₁ L
  obtain ⟨φ, hφinj, hφ⟩ := exists_injective_hom_galois_eq_on_restrict hFF₁ e₁ mem closed
  have hK : ∀ τ : L ≃ₐ[F₁] L,
      φ τ ∈ (ZMod.unitsMap (pow_dvd_pow p (by omega : 2 ≤ n + 2))).ker := by
    intro τ
    obtain ⟨γ', hγ'1, hγ'τ⟩ := exists_complex_algEquiv_extending hFF₁ τ
    rw [hφ γ' hγ'1 τ (fun x => (hγ'τ x).symm), MonoidHom.mem_ker]
    apply Units.ext
    show ZMod.castHom (pow_dvd_pow p (by omega : 2 ≤ n + 2)) (ZMod (p ^ 2))
      (PadicInt.toZModPow (n + 2) (c γ' : ℤ_[p])) = 1
    rw [← RingHom.comp_apply, PadicInt.zmod_cast_comp_toZModPow 2 (n + 2) (by omega),
      h2p γ' hγ'1]
  haveI := isCyclic_ker_unitsMap_prime_sq p n
  haveI : IsCyclic (L ≃ₐ[F₁] L) :=
    isCyclic_of_injective (φ.codRestrict _ hK) (fun a b hab => hφinj (congrArg Subtype.val hab))
  have unr : ∀ (P : Ideal (𝓞 L)), P.IsMaximal → ∀ τ : L ≃ₐ[F₁] L,
      (∀ x y : 𝓞 L, (y : L) = τ x → y - x ∈ P) → τ = 1 := by
    intro P hP τ hτ
    obtain ⟨q, hq, ι, _, hplace⟩ := exists_place P
    haveI := hq
    have hlift : ∀ (x : 𝓞 L) (y y' : Qb), (y : ℂ) = (x : L) → (y' : ℂ) = τ.toRingEquiv x →
        ‖ι y' - ι y‖ < 1 := by
      intro x y y' hy hy'
      let x' : 𝓞 L := NumberField.RingOfIntegers.mapRingEquiv τ.toRingEquiv x
      have hx' : (x' : L) = τ x := rfl
      have hmem : x' - x ∈ P := hτ x x' hx'
      have h2 : ((y' - y : Qb) : ℂ) = ((x' - x : 𝓞 L) : L) := by
        have e1 : ((y' - y : Qb) : ℂ) = (y' : ℂ) - (y : ℂ) := rfl
        have e2 : (((x' - x : 𝓞 L) : L) : ℂ) = ((x' : L) : ℂ) - ((x : L) : ℂ) := by
          rw [show ((x' - x : 𝓞 L) : L) = (x' : L) - (x : L) from map_sub _ _ _]
          rfl
        rw [e1, e2, hy, hy', hx']
        rfl
      have := (hplace (x' - x) (y' - y) h2).1 hmem
      rwa [map_sub] at this
    obtain ⟨σ, hσin, hστ⟩ := exists_inert_lift ι τ.toRingEquiv hlift
    have hσ1 : ∀ z ∈ F₁, σ z = z := fun z hz => by
      have h3 := hστ (algebraMap F₁ L ⟨z, hz⟩)
      calc σ z = σ ((algebraMap F₁ L ⟨z, hz⟩ : L) : ℂ) := rfl
        _ = ((τ.toRingEquiv (algebraMap F₁ L ⟨z, hz⟩) : L) : ℂ) := h3
        _ = z := by
          show ((τ (algebraMap F₁ L ⟨z, hz⟩) : L) : ℂ) = z
          rw [τ.commutes]
          rfl
    let γ := algEquivOfFixingRingEquiv σ (fun z hz => hσ1 z (hFF₁ hz))
    have hγ1 : ∀ z ∈ F₁, γ z = z := hσ1
    have hγin : Inert ι γ.toRingEquiv := hσin
    have hdγ : e₁ γ = 1 := by
      show Units.map _ (c γ) = 1
      rw [inert q ι γ hγ1 hγin, map_one]
    refine AlgEquiv.ext fun x => Subtype.ext ?_
    calc ((τ x : L) : ℂ) = σ (x : ℂ) := (hστ x).symm
      _ = γ (x : ℂ) := rfl
      _ = (x : ℂ) := mem γ hγ1 hdγ x x.2
  have hdeg : Module.finrank F₁ L ≤ NumberField.classNumber F₁ := finrank_le_classNumber unr
  obtain ⟨τ, hτ⟩ := exists_algEquiv_restrict_of_stable st γ hγ
  have hφτ : φ τ = e₁ γ := hφ γ hγ τ hτ
  have hτpow : τ ^ (NumberField.classNumber F₁).factorial = 1 := by
    obtain ⟨m, hm⟩ : Nat.card (L ≃ₐ[F₁] L) ∣ (NumberField.classNumber F₁).factorial :=
      Nat.dvd_factorial Nat.card_pos (by rw [IsGalois.card_aut_eq_finrank]; exact hdeg)
    rw [hm, pow_mul, pow_card_eq_one', one_pow]
  have hfin : e₁ γ ^ (NumberField.classNumber F₁).factorial = 1 := by
    rw [← hφτ, ← map_pow, hτpow, map_one]
  have := congrArg (fun u : (ZMod (p ^ (n + 2)))ˣ => (u : ZMod (p ^ (n + 2)))) hfin
  simp only [Units.val_pow_eq_pow_val, Units.val_one, he₁] at this
  rw [map_pow]
  exact this

end MumfordTateTateForms
