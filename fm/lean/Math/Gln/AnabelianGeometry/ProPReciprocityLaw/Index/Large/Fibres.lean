import Gln.AnabelianGeometry.ProPReciprocityLaw.Index.Large.Frames
import Gln.AnabelianGeometry.ProPReciprocityLaw.Index.Large.Endomorphisms
import Gln.AnabelianGeometry.ProPReciprocityLaw.Index.Data.Groups

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Index.Large
open Filter Topology Matrix Polynomial Family Family.Varieties ProP.Count

variable {N g r l : ℕ} [Fact l.Prime] {B : Mat g ℂ} (R : Summand B r) (κ : ℂ ≃+* ℂ_[l]) {σ σ' τ : ℂ ≃+* ℂ}

def extend : Mat N ℤ_[l] →+* Mat N ℂ_[l] := ((algebraMap ℚ_[l] ℂ_[l]).comp PadicInt.Coe.ringHom).mapMatrix

theorem extend_intCast (φ : Mat N ℤ) : extend (l := l) (φ.map Int.cast) = φ.map Int.cast := by
  ext
  simp [extend]

theorem Frame.continuous_block {ε : Mat N ℂ_[l]} (Φ : Frame r ε) : Continuous fun γ => Φ.block (extend γ) :=
  (continuous_const.matrix_mul (continuous_id.matrix_map
    ((continuous_algebraMap ℚ_[l] ℂ_[l]).comp continuous_subtype_val))).matrix_mul continuous_const

theorem Frame.exists_conj {k : Type} [Field k] {ε ε' w : Mat N k} (Φ : Frame r ε) (unit : IsUnit w)
    (h : SemiconjBy w ε ε') :
    ∃ Φ' : Frame r ε', ∀ γ γ', SemiconjBy w γ γ' → Commute γ ε → Commute γ' ε' ∧ Φ'.block γ' = Φ.block γ := by
  have := unit.invertible
  refine ⟨⟨w * Φ.incl, Φ.proj * w⁻¹, by simp [Matrix.mul_assoc, Φ.proj_mul_incl], ?_⟩, fun γ γ' e commute => ⟨?_, ?_⟩⟩
  · rw [← Matrix.mul_assoc, Matrix.mul_assoc w, Φ.incl_mul_proj, h.eq, mul_inv_cancel_right_of_invertible]
  · exact unit.mul_right_cancel (by rw [← (e.mul_right h).eq, ← (h.mul_right e).eq, commute.eq])
  · obtain rfl := (mul_inv_eq_iff_eq_mul_of_invertible ..).2 e.eq
    simp [Frame.block, Matrix.mul_assoc]

def frame : Frame r ((R.incl * R.proj).map κ) := .map ⟨R.incl, R.proj, R.proj_mul_incl, rfl⟩ κ rfl

theorem continuous_block : Continuous (R.block κ) := (frame R κ).continuous_block

theorem commute_idempotent (hl : l ≠ 2) (hB : IsPeriodMatrix B) (k : IsConjugate σ B B) :
    Commute (extend (tate l B σ)) ((R.incl * R.proj).map κ) := by
  refine Submodule.span_induction (p := fun x _ => Commute (extend (tate l B σ)) (Matrix.map x κ)) ?_ (by simp)
    (fun x y _ _ hx hy => Matrix.map_add κ κ.map_add x y ▸ hx.add_right hy)
    (fun c x _ hx => Matrix.map_smul' κ c x κ.map_mul ▸ hx.smul_right _) R.mem_span
  rintro _ ⟨φ, hφ, rfl⟩
  simpa [extend_intCast, Function.comp_def] using Commute.map (tate_mul_hom hl hB hB k k hφ) extend

theorem rep_mul (hl : l ≠ 2) (hB : IsPeriodMatrix B) (k : IsConjugate σ B B) (k' : IsConjugate σ' B B) :
    R.rep κ (σ * σ') = R.rep κ σ * R.rep κ σ' := by
  change (frame R κ).block (extend (tate l B (σ * σ'))) = _
  rw [tate_mul hl hB k k', map_mul]
  exact (frame R κ).block_mul (commute_idempotent R κ hl hB k) _

theorem rep_one (hl : l ≠ 2) (hB : IsPeriodMatrix B) : R.rep κ 1 = 1 := by
  rw [Summand.rep, tate_eq hl hB (isTateMatrix_one hB), Summand.block_one]

theorem exists_bound (f : Mat r ℂ_[l] → Mat r ℂ_[l]) :
    ∃ M : ℕ, ∀ γ γ', R.block κ γ * R.block κ γ' = 1 → ‖pairing f (adjoint (R.block κ γ))‖ ≤ M := by
  have : CompactSpace (Mat (g + g) ℤ_[l]) := inferInstanceAs (CompactSpace (_ → _))
  have continuous : Continuous fun u : Mat r ℂ_[l] × Mat r ℂ_[l] => pairing f (u.1 * · * u.2) :=
    continuous_finsetSum _ fun _ _ => (((continuous_fst.mul_const _).mul continuous_snd).const_mul _).matrix_trace
  obtain ⟨M, hM⟩ :=
    (isCompact_range (continuous.norm.comp ((continuous_block R κ).prodMap (continuous_block R κ)))).bddAbove
  refine ⟨⌈M⌉₊, fun γ γ' h => (hM ⟨(γ, γ'), ?_⟩).trans (Nat.le_ceil M)⟩
  simp only [Function.comp_apply, Prod.map_apply, pairing, adjoint_apply, inv_eq_right_inv h]

theorem moduli_eq_range (Ω : Mat g ℂ) : moduli Ω = Set.range fun β : _ × _ => null Ω β.1 / null Ω β.2 := by
  ext
  simp [moduli, eq_comm]

theorem moduli_eq_image {Ω : Mat g ℂ} {f : ℂ → ℂ} (h : ∀ β β', null Ω β / null Ω β' = f (null B β / null B β')) :
    moduli Ω = f '' moduli B := by
  simp only [moduli_eq_range, ← Set.range_comp', h]

variable {G : Finset ℂ} {ψ : ℂ → ℂ} (specialise : VarietiesSpecialise) (hB : IsPeriodMatrix B)
  (roots : ∀ ζ : ℂ, ζ ^ 32 = 1 → τ ζ = ζ) (subset : τ '' moduli B ⊆ G)
  (fixes : ∀ σ : ℂ ≃+* ℂ, (∀ c ∈ G, σ c = c) → IsConjugate (τ⁻¹ * σ * τ) B B) (hψ : IsSpecialisation G ψ)

variable (τ G ψ) in
structure IsFibre (Ω : Mat g ℂ) (ε : Mat (g + g) ℂ) : Prop where
  isPeriodMatrix : IsPeriodMatrix Ω
  moduli_eq : moduli Ω = ψ '' (τ '' moduli B)
  isHom : ∀ (γ : Mat (g + g) ℤ) (c : ℂ), γ.map Int.cast * ε = c • ε → IsHom Ω Ω γ
  exists_frame : ∀ {l : ℕ} [Fact l.Prime] (κ : ℂ ≃+* ℂ_[l]), l ≠ 2 → ∃ Φ : Frame r (ε.map κ), ∀ σ σ', Lifts G ψ σ σ' →
    Commute (extend (tate l Ω σ')) (ε.map κ) ∧ Φ.block (extend (tate l Ω σ')) = R.rep κ (τ⁻¹ * σ * τ)

include specialise hB roots subset fixes hψ

theorem exists_specialisation {φ} (hφ : IsHom B B φ) : ∃ (Ω : Mat g ℂ) (φ' : _), IsPeriodMatrix Ω ∧
    moduli Ω = ψ '' (τ '' moduli B) ∧ IsHom Ω Ω φ' ∧ ∀ (l : ℕ) [Fact l.Prime], l ≠ 2 →
      ∃ w : Mat (g + g) ℤ_[l], IsUnit w ∧ SemiconjBy w (φ.map Int.cast) (φ'.map Int.cast) ∧
        ∀ σ σ', Lifts G ψ σ σ' → SemiconjBy w (tate l B (τ⁻¹ * σ * τ)) (tate l Ω σ') := by
  obtain ⟨B', hB', k⟩ := exists_isConjugate hB roots
  obtain ⟨φ', hφ'⟩ := exists_isConjugateHom hB hB' hB hB' k k hφ
  have image : moduli B' = τ '' moduli B := moduli_eq_image fun β β' => by
    obtain ⟨c, hc⟩ := k.2
    have value (β) : τ (null B β) = c * null B' β := congrFun hc β
    rw [map_div₀, value, value, mul_div_mul_left]
    exact fun zero => null_ne_zero hB (funext fun β => by simpa [zero] using value β)
  obtain ⟨Ω, f, hΩ, ratios, hf, H⟩ := specialise g B' G ψ hB' (image ▸ subset) hψ
  refine ⟨Ω, f φ', hΩ, image ▸ moduli_eq_image ratios, hf _ hφ'.1, fun l _ hl => ?_⟩
  obtain ⟨γ, unit, endomorphism, galois⟩ := H l hl
  obtain ⟨δ, hδ⟩ := exists_isTateMatrix l hB hB' k
  refine ⟨γ * δ, unit.mul (isUnit_of_isTateMatrix hl hB hB' hδ),
    .mul_left (endomorphism _ hφ'.1) (hφ'.tate hl hB hB' hδ hδ), fun σ σ' h => ?_⟩
  have k' : IsConjugate σ B' B' := by
    simpa [mul_assoc] using isConjugate_mul k (isConjugate_mul (fixes σ h.1) (isConjugate_inv hB k))
  refine .mul_left (galois σ σ' h k'.1) (isTateMatrix_unique hl hB hB' ?_
    (isTateMatrix_mul (isTateMatrix_tate l hB' k') hδ))
  simpa [mul_assoc] using isTateMatrix_mul hδ (isTateMatrix_tate l hB (fixes σ h.1))

include κ in
theorem exists_isFibre [Nonempty (Fin r)] (hl : l ≠ 2) (cyclotomic : R.IsCyclotomic l) :
    ∃ Ω ε, IsFibre R τ G ψ Ω ε := by
  obtain ⟨φ, P, q, hφ, irreducible, kills, hq⟩ := exists_polynomial cyclotomic
  obtain ⟨Ω, φ', hΩ, image, hφ', H⟩ := exists_specialisation specialise hB roots subset fixes hψ hφ
  have conj {l : ℕ} [Fact l.Prime] (κ : ℂ ≃+* ℂ_[l]) {w : Mat (g + g) ℤ_[l]}
      (h : SemiconjBy w (φ.map Int.cast) (φ'.map Int.cast)) (q : ℂ[X]) : SemiconjBy (extend w)
      (κ.mapMatrix (aeval (φ.map (Int.cast : ℤ → ℂ)) q)) (κ.mapMatrix (aeval (φ'.map (Int.cast : ℤ → ℂ)) q)) := by
    have (x : Mat (g + g) ℂ) : κ.mapMatrix (aeval x q) = aeval (x.map κ) (q.map κ.toRingHom) :=
      map_aeval_eq_aeval_map (φ := κ.toRingHom) (ψ := κ.toRingHom.mapMatrix (m := Fin (g + g)))
        (by ext; simp [algebraMap_matrix_apply, apply_ite κ]) q x
    rw [this, this]
    exact semiconjBy_aeval (by simpa [extend_intCast, Function.comp_def] using h.map extend) _
  have zero (q : ℂ[X]) : aeval (φ'.map (Int.cast : ℤ → ℂ)) q = 0 ↔ aeval (φ.map (Int.cast : ℤ → ℂ)) q = 0 := by
    obtain ⟨w, unit, h, -⟩ := H l hl
    rw [← κ.mapMatrix.map_eq_zero_iff, ← (unit.map extend).mul_left_eq_zero, ← (conj κ h q).eq,
      (unit.map extend).mul_right_eq_zero, RingEquiv.map_eq_zero_iff]
  refine ⟨Ω, aeval (φ'.map Int.cast) q, hΩ, image, fun γ c => isHom_of_mul_eq_smul hφ' irreducible ?_ ?_, fun κ hl => ?_⟩
  · rw [← aeval_map_algebraMap ℂ, zero, aeval_map_algebraMap, kills]
  · rw [Ne, zero, ← hq]
    exact fun e => by simpa [← Matrix.mul_assoc, R.proj_mul_incl] using congrArg (R.proj * · * R.incl) e
  obtain ⟨w, unit, h, galois⟩ := H _ hl
  obtain ⟨Φ, hΦ⟩ := (frame R κ).exists_conj (unit.map extend) (hq ▸ conj κ h q)
  exact ⟨Φ, fun σ σ' k => hΦ _ _ ((galois σ σ' k).map extend) (commute_idempotent R κ hl hB (fixes σ k.1))⟩

end MainClauses.AnabelianReciprocity.ProP.Index.Large
