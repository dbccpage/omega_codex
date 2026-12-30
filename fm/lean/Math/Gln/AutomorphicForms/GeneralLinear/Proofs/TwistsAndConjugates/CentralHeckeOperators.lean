import Gln.AutomorphicForms.GeneralLinear.Proofs.TwistsAndConjugates.CentralRestriction

open RamanujanSelberg Matrix

noncomputable section
namespace GeneralLinearForms.Proofs₂.UniformiserCompatibilityProof
open GeneralLinearForms.Proofs₂.TwistCentralCharacter

variable {k : Type} [Field k] [NumberField k]

theorem unif_exists (v : Pl k) : ∃ ϖ, Unif v ϖ := by
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer k
  have e := v.valuedAdicCompletion_eq_valuation' π
  have hne : (π : v.adicCompletion k) ≠ 0 := by
    intro h; rw [h, map_zero, hπ] at e; exact WithZero.exp_ne_zero e.symm
  exact ⟨Units.mk0 _ hne, by rw [Unif, Units.val_mk0, e, hπ]⟩

theorem dia_zero_eq_one₄ {A : Type} [CommRing A] {n : ℕ} (t : Aˣ) : (blockScalarDiagonal 0 t : GL (Fin n) A) = 1 := by
  apply Units.ext; simp [blockScalarDiagonal]

theorem dia_det_mem_KO (v : Pl k) {m : ℕ} (n i : ℕ) (h : GL (Fin m) (v.adicCompletion k)) (hh : h ∈ KO v m) :
    (blockScalarDiagonal i (GeneralLinearGroup.det h) : GL (Fin n) _) ∈ KO v n := by
  obtain ⟨h', rfl⟩ := hh
  rw [GeneralLinearGroup.map_det, partialScalar_map]; exact ⟨_, rfl⟩

theorem hecke_central (v : Pl k) {n : ℕ} (c : GL (Fin n) (v.adicCompletion k)) (hc : ∀ x, c * x = x * c)
    (φ : G k n → ℂ) (hφ : ∀ h ∈ KO v n, ∀ g, φ (g * finitePlaceEmbedding v h) = φ g) (g : G k n) :
    hecke v c φ g = φ (g * finitePlaceEmbedding v c) := by
  have horb : MulAction.orbit (KO v n) (c : _ ⧸ KO v n) = {(c : _ ⧸ KO v n)} := by
    ext y; simp only [MulAction.mem_orbit_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, rfl⟩
      show ((x : GL (Fin n) (v.adicCompletion k)) • (c : _ ⧸ KO v n)) = _
      rw [MulAction.Quotient.smul_mk, smul_eq_mul, ← hc]
      exact QuotientGroup.mk_mul_of_mem c x.2
    · rintro rfl; exact ⟨1, one_smul _ _⟩
  unfold hecke; rw [horb, finsum_mem_singleton]
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (KO v n) c
  rw [hh, map_mul, ← mul_assoc, hφ _ h.2]

theorem part6 (v : Pl k) {n : ℕ} (φ : G k n → ℂ) (t : (v.adicCompletion k)ˣ)
    (hφ : ∀ h ∈ KO v n, ∀ g, φ (g * finitePlaceEmbedding v h) = φ g) (g : G k n) :
    hecke v (blockScalarDiagonal n t) φ g = φ (g * finitePlaceEmbedding v (blockScalarDiagonal n t)) ∧ hecke v (blockScalarDiagonal 0 t) φ g = φ g := by
  refine ⟨hecke_central v _ (scalarMatrix_comm₃ t) φ hφ g, ?_⟩
  rw [dia_zero_eq_one₄, hecke_central v 1 (fun x => by rw [one_mul, mul_one]) φ hφ g, map_one, mul_one]

end GeneralLinearForms.Proofs₂.UniformiserCompatibilityProof
