import Gln.AnabelianGeometry.ProPReciprocityLaw.Index.Large.Fibres
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.TateModule.Specialisation

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Tate
open Filter Topology Matrix Polynomial ProP.Family.Varieties ProP.Count ProP.Index ProP.Index.Large
open ProP.Family hiding Frame

variable {g r l : ℕ} [Fact l.Prime] {B : Mat g ℂ} (R : Summand B r) (κ : ℂ ≃+* ℂ_[l]) {σ σ' τ : ℂ ≃+* ℂ}

theorem commute_idempotent (hB : IsPeriodMatrix B) (k : IsConjugate σ B B) :
    Commute (extend (tate l B σ)) ((R.incl * R.proj).map κ) := by
  refine Submodule.span_induction (p := fun x _ => Commute (extend (tate l B σ)) (Matrix.map x κ)) ?_ (by simp)
    (fun x y _ _ hx hy => Matrix.map_add κ κ.map_add x y ▸ hx.add_right hy)
    (fun c x _ hx => Matrix.map_smul' κ c x κ.map_mul ▸ hx.smul_right _) R.mem_span
  rintro _ ⟨φ, hφ, rfl⟩
  simpa [extend_intCast, Function.comp_def] using Commute.map (tate_mul_hom (l := l) hB hB k k hφ) extend

theorem rep_mul (hB : IsPeriodMatrix B) (k : IsConjugate σ B B) (k' : IsConjugate σ' B B) :
    R.rep κ (σ * σ') = R.rep κ σ * R.rep κ σ' := by
  change (frame R κ).block (extend (tate l B (σ * σ'))) = _
  rw [tate_mul hB k k', map_mul]
  exact (frame R κ).block_mul (commute_idempotent R κ hB k) _

theorem rep_one (hB : IsPeriodMatrix B) : R.rep κ 1 = 1 := by
  rw [Summand.rep, tate_eq hB (isTateMatrix_one hB), Summand.block_one]

variable {G : Finset ℂ} {ψ : ℂ → ℂ} (hB : IsPeriodMatrix B)
  (roots : ∀ ζ : ℂ, ζ ^ 32 = 1 → τ ζ = ζ) (subset : τ '' moduli B ⊆ G)
  (fixes : ∀ σ : ℂ ≃+* ℂ, (∀ c ∈ G, σ c = c) → IsConjugate (τ⁻¹ * σ * τ) B B) (hψ : IsSpecialisation G ψ)

variable (τ G ψ) in
structure IsFibre (Ω : Mat g ℂ) (ε : Mat (g + g) ℂ) : Prop where
  isPeriodMatrix : IsPeriodMatrix Ω
  moduli_eq : moduli Ω = ψ '' (τ '' moduli B)
  isHom : ∀ (γ : Mat (g + g) ℤ) (c : ℂ), γ.map Int.cast * ε = c • ε → IsHom Ω Ω γ
  exists_frame : ∀ {l : ℕ} [Fact l.Prime] (κ : ℂ ≃+* ℂ_[l]), ∃ Φ : Frame r (ε.map κ), ∀ σ σ', Lifts G ψ σ σ' →
    Commute (extend (tate l Ω σ')) (ε.map κ) ∧ Φ.block (extend (tate l Ω σ')) = R.rep κ (τ⁻¹ * σ * τ)

include hB roots subset fixes hψ

theorem exists_specialisation {φ} (hφ : IsHom B B φ) : ∃ (Ω : Mat g ℂ) (φ' : _), IsPeriodMatrix Ω ∧
    moduli Ω = ψ '' (τ '' moduli B) ∧ IsHom Ω Ω φ' ∧ ∀ (l : ℕ) [Fact l.Prime],
      ∃ w : Mat (g + g) ℤ_[l], IsUnit w ∧ SemiconjBy w (φ.map Int.cast) (φ'.map Int.cast) ∧
        ∀ σ σ', Lifts G ψ σ σ' → SemiconjBy w (tate l B (τ⁻¹ * σ * τ)) (tate l Ω σ') := by
  obtain ⟨B', hB', k⟩ := exists_isConjugate hB roots
  obtain ⟨φ', hφ'⟩ := exists_isConjugateHom hB hB' hB hB' k k hφ
  have image : moduli B' = τ '' moduli B := moduli_eq_image fun β β' => by
    obtain ⟨c, hc⟩ := k.2
    have value (β) : τ (null B β) = c * null B' β := congrFun hc β
    rw [map_div₀, value, value, mul_div_mul_left]
    exact fun zero => null_ne_zero hB (funext fun β => by simpa [zero] using value β)
  obtain ⟨Ω, f, hΩ, ratios, hf, H⟩ := varietiesSpecialise g B' G ψ hB' (image ▸ subset) hψ
  refine ⟨Ω, f φ', hΩ, image ▸ moduli_eq_image ratios, hf _ hφ'.1, fun l _ => ?_⟩
  obtain ⟨γ, unit, endomorphism, galois⟩ := H l
  obtain ⟨δ, hδ⟩ := exists_isTateMatrix l hB hB' k
  refine ⟨γ * δ, unit.mul (isUnit_of_isTateMatrix hB hB' k hδ),
    .mul_left (endomorphism _ hφ'.1) (mul_hom hφ' hB hB' hδ hδ), fun σ σ' h => ?_⟩
  have k' : IsConjugate σ B' B' := by
    simpa [mul_assoc] using isConjugate_mul k (isConjugate_mul (fixes σ h.1) (isConjugate_inv hB k))
  refine .mul_left (galois σ σ' h k'.1) (isTateMatrix_unique hB hB' ?_
    (isTateMatrix_mul (isTateMatrix_tate l hB' k') hδ))
  simpa [mul_assoc] using isTateMatrix_mul hδ (isTateMatrix_tate l hB (fixes σ h.1))

include κ in
theorem exists_isFibre [Nonempty (Fin r)] (cyclotomic : R.IsCyclotomic l) :
    ∃ Ω ε, IsFibre R τ G ψ Ω ε := by
  obtain ⟨φ, P, q, hφ, irreducible, kills, hq⟩ := exists_polynomial cyclotomic
  obtain ⟨Ω, φ', hΩ, image, hφ', H⟩ := exists_specialisation hB roots subset fixes hψ hφ
  have conj {l : ℕ} [Fact l.Prime] (κ : ℂ ≃+* ℂ_[l]) {w : Mat (g + g) ℤ_[l]}
      (h : SemiconjBy w (φ.map Int.cast) (φ'.map Int.cast)) (q : ℂ[X]) : SemiconjBy (extend w)
      (κ.mapMatrix (aeval (φ.map (Int.cast : ℤ → ℂ)) q)) (κ.mapMatrix (aeval (φ'.map (Int.cast : ℤ → ℂ)) q)) := by
    have (x : Mat (g + g) ℂ) : κ.mapMatrix (aeval x q) = aeval (x.map κ) (q.map κ.toRingHom) :=
      map_aeval_eq_aeval_map (φ := κ.toRingHom) (ψ := κ.toRingHom.mapMatrix (m := Fin (g + g)))
        (by ext; simp [algebraMap_matrix_apply, apply_ite κ]) q x
    rw [this, this]
    exact semiconjBy_aeval (by simpa [extend_intCast, Function.comp_def] using h.map extend) _
  have zero (q : ℂ[X]) : aeval (φ'.map (Int.cast : ℤ → ℂ)) q = 0 ↔ aeval (φ.map (Int.cast : ℤ → ℂ)) q = 0 := by
    obtain ⟨w, unit, h, -⟩ := H l
    rw [← κ.mapMatrix.map_eq_zero_iff, ← (unit.map extend).mul_left_eq_zero, ← (conj κ h q).eq,
      (unit.map extend).mul_right_eq_zero, RingEquiv.map_eq_zero_iff]
  refine ⟨Ω, aeval (φ'.map Int.cast) q, hΩ, image, fun γ c => isHom_of_mul_eq_smul hφ' irreducible ?_ ?_,
    fun {l} _ κ => ?_⟩
  · rw [← aeval_map_algebraMap ℂ, zero, aeval_map_algebraMap, kills]
  · rw [Ne, zero, ← hq]
    exact fun e => by simpa [← Matrix.mul_assoc, R.proj_mul_incl] using congrArg (R.proj * · * R.incl) e
  obtain ⟨w, unit, h, galois⟩ := H l
  obtain ⟨Φ, hΦ⟩ := (frame R κ).exists_conj (unit.map extend) (hq ▸ conj κ h q)
  exact ⟨Φ, fun σ σ' k => hΦ _ _ ((galois σ σ' k).map extend) (commute_idempotent R κ hB (fixes σ k.1))⟩

end MainClauses.AnabelianReciprocity.ProP.Two.Tate
