import Mathlib
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.SolutionDefs
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.AnnulusArgument.GaloisChartTransport
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.CoefficientLiftEvaluation
open ArtinSoluble ArtinSoluble.L ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy IsLocalRing

theorem y_orbit {p : ℕ} [Fact p.Prime] {D : Setting p} {n j : ℕ} {Z : Set (Place p)} {y : Arc p n}
    (hy : IsFirstOrderSurjectiveSolution D Z j ⊥ y) {u : Place p} (hu : u.IsMoving) (huD : u.D ≤ D.Γ) {τ₀ : 𝔾 p} (hτ : τ₀ ∈ u.I)
    (ht : u.tame τ₀ = 1) (h1 : y τ₀ = 1) :
    ∀ h ∈ D.F, ∀ σ ∈ (h • u).I, σ ∈ D.k → y σ = 1 := by
  have hIΓ : ∀ x ∈ u.I, x ∈ D.Γ := fun x hx => huD (u.I_le_D hx)
  have hIk : ∀ x ∈ u.I, x ∈ D.k := fun x hx => D.L₀_le_k (D.mem_Γ.1 (hIΓ x hx)).1
  have cong : ∀ a b : Matrix (Fin (n + 1)) (Fin (n + 1)) (PowerSeries (ZMod p)), Cong ((⊥ : Ideal (PowerSeries (ZMod p))) • ⊤) a b → a = b := by
    rintro a b ⟨e, he, rfl⟩
    simp only [Submodule.bot_smul, Submodule.mem_bot] at he
    simp [he]
  have hmul : ∀ a ∈ D.k, ∀ b ∈ D.k, y (a * b) = y a * y b := fun a ha b hb => cong _ _ (hy.mul a ha b hb)
  have hent : ∀ a ∈ D.k, EntIn (maximalIdeal (PowerSeries (ZMod p))) (y a - 1) := fun a ha i k => hy.res a ha i k
  have hy1 : y 1 = 1 :=
    one_of_idem ((entIn_max_iff _).1 (hent 1 (one_mem _))) (by rw [← hmul 1 (one_mem _) 1 (one_mem _), one_mul])
  have hI1 : ∀ x ∈ u.I, y x = 1 := fun x hx =>
    y_one_of_tau y hu (fun a ha => (D.mem_Γ.1 (hIΓ a ha)).2) hτ ht
      (fun a ha b hb => hmul a (hIk a ha) b (hIk b hb)) hy1
      (fun a ha => (hent a (hIk a ha)).mono (le_of_eq PowerSeries.maximalIdeal_eq_span_X)) h1 hx
  have conj : ∀ a ∈ D.k, ∀ x ∈ u.I, y (a * x * a⁻¹) = 1 := fun a ha x hx => by
    rw [hmul _ (mul_mem ha (hIk x hx)) _ (inv_mem ha), hmul a ha x (hIk x hx), hI1 x hx, mul_one,
      ← hmul a ha _ (inv_mem ha), mul_inv_cancel, hy1]
  intro h hh σ hσ hσk
  rw [Place.mem_I_smul] at hσ
  by_cases hk : h ∈ D.k
  · simpa [mul_assoc] using conj h hk _ hσ
  · have hcE : complexConjugation p ∉ D.E.E.toSubgroup := by simpa using D.E.complex 1
    have hhE : h ∉ D.E.E.toSubgroup := fun m => hk ⟨hh, m⟩
    have hch : complexConjugation p * h ∈ D.k := ⟨mul_mem D.c_mem hh,
      (Subgroup.mul_mem_iff_of_index_two D.E.index_eq).2 (iff_of_false hcE hhE)⟩
    have hcinv : (complexConjugation p)⁻¹ = complexConjugation p := inv_eq_of_mul_eq_one_left complexConjugation_sq₂
    have h2 : y (complexConjugation p * σ * complexConjugation p) = 1 := by
      have := conj _ hch _ hσ
      simpa [mul_assoc, hcinv] using this
    have h3 := cong _ _ (hy.pol σ hσk)
    rw [h2, one_mul, Matrix.transpose_eq_one] at h3
    exact h3

end ArtinAllFieldsProofs.CoefficientLiftEvaluation
