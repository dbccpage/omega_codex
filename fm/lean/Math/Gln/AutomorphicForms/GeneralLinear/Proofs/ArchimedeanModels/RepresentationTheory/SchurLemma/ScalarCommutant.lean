import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RepresentationTheory.SchurLemma.Eigenspaces

namespace GeneralLinearForms.Proofs₂.SchurLemmaEigenvalue
open Module
open scoped ComplexConjugate

variable {U : Type} [AddCommGroup U] [Module ℂ U] {s : U →ₗ[ℂ] U →ₗ⋆[ℂ] ℂ} {H : Type} [Group H] {P : H → U →ₗ[ℂ] U}
  {ι : Type} {Tj : ι → U →ₗ[ℂ] U} {c : ι → ℂ} {i : ι} {T : U →ₗ[ℂ] U} {c' : ℂ}

theorem pure (h : Hy s P Tj c i T c') [FiniteDimensional ℂ (JointEigenspace₄ Tj c)] {ψ₀ : U} (h0 : ψ₀ ∈ JointEigenspace₄ Tj c) (hne : ψ₀ ≠ 0) :
    ∃ φ ∈ JointEigenspace₄ Tj c, φ ≠ 0 ∧ ∀ Q Q' : U →ₗ[ℂ] U, (∀ a b, s (Q a) b = s a (Q' b)) → (∀ x a, Q (P x a) = P x (Q a)) →
      (∀ a, Q (Tj i a) = Tj i (Q a)) → ∃ l : ℂ, ∀ a ∈ OrbitDoubleOrthogonal s P φ, ∀ b ∈ OrbitDoubleOrthogonal s P φ, s (Q a) b = l * s a b := by
  classical
  have hex : ∃ n, ∃ ψ ∈ JointEigenspace₄ Tj c, ψ ≠ 0 ∧ finrank ℂ (OrbitDoubleOrthogonal s P ψ ⊓ JointEigenspace₄ Tj c : Submodule ℂ U) = n := ⟨_, ψ₀, h0, hne, rfl⟩
  obtain ⟨φ, hφW, hφ0, hφn⟩ := Nat.find_spec hex
  have hmin : ∀ ψ ∈ JointEigenspace₄ Tj c, ψ ≠ 0 → finrank ℂ (OrbitDoubleOrthogonal s P φ ⊓ JointEigenspace₄ Tj c : Submodule ℂ U) ≤ finrank ℂ (OrbitDoubleOrthogonal s P ψ ⊓ JointEigenspace₄ Tj c : Submodule ℂ U) :=
    fun ψ a b => hφn ▸ Nat.find_min' hex ⟨ψ, a, b, rfl⟩
  refine ⟨φ, hφW, hφ0, fun Q Q' hadj hQP hQB => ?_⟩
  have hfd : FiniteDimensional ℂ (OrbitDoubleOrthogonal s P φ ⊓ JointEigenspace₄ Tj c : Submodule ℂ U) := Submodule.finiteDimensional_of_le inf_le_right
  have hφE : φ ∈ OrbitDoubleOrthogonal s P φ ⊓ JointEigenspace₄ Tj c := ⟨self_mem h φ, hφW⟩
  obtain ⟨a₀, ha₀E, ha₀0, l, hl⟩ := eig s h.df (OrbitDoubleOrthogonal s P φ ⊓ JointEigenspace₄ Tj c) (fun hb => hφ0 (by rw [hb] at hφE; simpa using hφE)) Q
  obtain ⟨u, hu⟩ : ∃ u, u = Q a₀ - l • a₀ := ⟨_, rfl⟩
  rw [← hu] at hl
  have hBu : Tj i u = c i • u := by
    rw [hu, map_sub, ← hQB, ha₀E.2 i, map_smul, map_smul, ha₀E.2 i, smul_sub, smul_comm]
  have hTV : ∀ b ∈ OrbitDoubleOrthogonal s P φ, T b = c' • Tj i b := fun b hb =>
    h.hT b (fun j hj => V_T h hj (hφW j) hb) (fun j hj => V_T h hj (hφW j) (V_B h hb))
  have hst : ∀ b ∈ OrbitDoubleOrthogonal s P φ, T b ∈ OrbitDoubleOrthogonal s P φ := fun b hb => by
    rw [hTV b hb]; exact Submodule.smul_mem _ _ (V_B h hb)
  obtain ⟨p, hpV, hp⟩ := h.rz φ hst u
  have key : ∀ b ∈ OrbitDoubleOrthogonal s P φ, s (T b) u = c' * conj (c i) * s b u := by
    intro b hb
    rw [hTV b hb, map_smul, LinearMap.smul_apply, h.ts, hBu, map_smulₛₗ]
    simp only [smul_eq_mul]; ring
  have hBp : Tj i p = c i • p := by
    apply sub_eq_zero.1; apply h.df
    have hd : Tj i p - c i • p ∈ OrbitDoubleOrthogonal s P φ := sub_mem (V_B h hpV) (Submodule.smul_mem _ _ hpV)
    have : ∀ b ∈ OrbitDoubleOrthogonal s P φ, s b (Tj i p - c i • p) = 0 := by
      intro b hb
      rw [map_sub, map_smulₛₗ, ← h.ts i b p, ← hp _ (V_B h hb), ← hp b hb, key _ (V_B h hb), key b hb, h.ts, hBu, map_smulₛₗ]
      simp only [smul_eq_mul]; ring
    exact this _ hd
  have hpW : p ∈ JointEigenspace₄ Tj c := fun j => by
    by_cases hj : j = i
    · rw [hj]; exact hBp
    · exact V_T h hj (hφW j) hpV
  have hp0 : p = 0 := h.df p (by rw [← hp p hpV, key p hpV, h.cs u p, hl p ⟨hpV, hpW⟩]; simp)
  have hperp : ∀ b ∈ OrbitDoubleOrthogonal s P φ, s b u = 0 := by
    intro b hb
    have := key b hb
    rw [hp b hb, hp0, map_zero] at this
    simpa [h.c0, h.ci] using this.symm
  refine ⟨l, fun a ha b hb => ?_⟩
  have hEE : (OrbitDoubleOrthogonal s P a₀ ⊓ JointEigenspace₄ Tj c : Submodule ℂ U) = OrbitDoubleOrthogonal s P φ ⊓ JointEigenspace₄ Tj c :=
    Submodule.eq_of_le_of_finrank_le (inf_le_inf_right _ (V_mono h ha₀E.1)) (hmin a₀ ha₀E.2 ha₀0)
  have hφa : φ ∈ OrbitDoubleOrthogonal s P a₀ := by rw [← hEE] at hφE; exact hφE.1
  have ha' : a ∈ OrbitDoubleOrthogonal s P a₀ := V_mono h hφa ha
  have hw : Q' b - conj l • b ∈ OrbitOrthogonal s P a₀ := by
    intro x
    have h1 : s (P x a₀) (Q' b - conj l • b) = s (P x u) b := by
      simp [hu, map_sub, ← hadj, hQP]
    rw [h1, h.pu, h.cs, hperp _ (V_P h hb _)]; simp
  have := ha' _ hw
  rw [map_sub, map_smulₛₗ, ← hadj] at this
  simpa [sub_eq_zero] using this

end GeneralLinearForms.Proofs₂.SchurLemmaEigenvalue
