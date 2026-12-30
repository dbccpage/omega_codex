import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.FarguesFontaine.MonoidRing.PeriodRing
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces.Far
open C.Rec (Unif)
variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
  [IsUltrametricDist K] {U : Unif p K} {T : Type} [NormedField T] [IsUltrametricDist T] {r : C.Rec.LF.O K →+* T}

variable (U r) in
theorem nonempty_per [CharP T p] [PerfectRing T p] : Nonempty (Per U r) := (GaussMonoidRing.exists_per U r).nonempty

variable (U) in
theorem expand {A I : Type} [CommRing A] (h0 : (p : A) = 0) (hA : ∀ a : A, ∃ b, b ^ p = a) (ρ : C.Rec.LF.O K →+* A) [Fintype I]
    (k : I → K) (a : I → A) {ε : ℝ} (hε : 0 < ε) : ∃ (s : Finset ℤ) (c : ℤ → A),
    ∀ (T : Type) [NormedField T] [IsUltrametricDist T] (r : C.Rec.LF.O K →+* T) (P : Per U r) (f : A →+* T), (∀ x, f (ρ x) = r x) →
      (∀ x, ‖f x‖ ≤ 1) → ∀ t, P.N t (∑ i, k i • P.tm (f (a i)) - ∑ i ∈ s, U.π ^ i • P.tm (f (c i))) ≤ ε := by
  obtain ⟨κ, h⟩ := GaussMonoidRing.digits U ρ h0 hA k a
  obtain ⟨n, hn⟩ := (((GaussMonoidRing.tendsto_π U).const_mul ‖κ‖).eventually_le_const (u := ε) (by simpa)).exists
  obtain ⟨s, c, y, hy, e⟩ := h n
  refine ⟨s, c, fun T _ _ r P f hr f1 t => (congrArg (P.N t) (e P.B (P.tm.toMonoidHom.comp f.toMonoidHom))).trans_le (le_trans ?_ hn)⟩
  have le := fun a => (P.NormTeichmuller t (f a)).trans_le (Real.rpow_le_one (norm_nonneg _) (f1 a) t.exp_pos.le)
  rw [Algebra.smul_def, map_mul, P.N_const]; gcongr
  exact GaussMonoidRing.le_pow ρ _ (P.N_add t) (P.N_const t) _ (by simp) le
    (fun x y => by simpa using (P.teichmullerAdd t (f x) (f y)).trans (mul_le_of_le_one_right (norm_nonneg _) (max_le (le x) (le y))))
    (fun o => by simpa [hr] using P.teichmullerResidue t o) n y hy

end ArtinSoluble.L.BerkovichSpaces.Far
