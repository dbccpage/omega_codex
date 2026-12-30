import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Cocycles.Unipotent

noncomputable section
namespace ProPGrothendieck.IR.J2
open Filter Topology Matrix Multiplicative Module
open ProPGrothendieck.MeasureValuedCocycles (Pf)
section
variable {p : ℕ} [Fact p.Prime] {N E ι : Type} [Group N] [TopologicalSpace N] [Group E] [TopologicalSpace E] [Fintype ι] [DecidableEq ι] (J : Subgroup N) (ρ : N →* Matrix ι ι ℚ_[p])
def CommutesNearIdentity (B : End ℂ_[p] (ι → ℂ_[p])) : Prop := ∀ᶠ x in 𝓝 1, x ∈ J → Commute B (li (ρ x))
def IsRemainderAtPoint (q : N → E) (ξ : (E → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]) (Z s : End ℂ_[p] (ι → ℂ_[p])) : Prop := s.IsSemisimple ∧ Commute s Z ∧ CommutesNearIdentity J ρ s ∧ (∀ B, CommutesNearIdentity J ρ B → Commute B Z → Commute B s) ∧
  ∀ (l : Dual ℂ_[p] _) w h, (∀ᶠ x in 𝓝 1, q x = 1 → li (ρ x) w = w) → (fun x => l (li (ρ x) w)) =ᶠ[𝓝 1] h ∘ q → l (s w) = ξ h
end
def ConjugationByPointStatement : Prop := ForallOpenSubgroupOddPrime fun p _ _ _ X _ => ∀ (N : Type) [Group N] [TopologicalSpace N] [Pf N] (q : N →ₜ* X.E) (c : Multiplicative ℤ_[p] →ₜ* N) (ζ : (N → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]) ξ, X.HasInfiniteOrderExponent → Function.Surjective q →
  (∀ x, (q x = 1 ↔ ∃ s, c s = x) ∧ ∀ s, x * c (ofAdd s) * x⁻¹ = c (ofAdd (X.χ (X.M.π (q x)) * s))) → IsSemisimplePoint ζ → TracesAreFixed (ζ ∘ₗ LinearMap.funLeft _ _ q) → ζ (ch fun x => X.χ (X.M.π (q x))) = 1 → IsInnerPartRemoved (ζ ∘ₗ LinearMap.funLeft _ _ q) ξ →
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (ρ : N →* Matrix ι ι ℚ_[p]), Continuous ρ → ∃ s, IsRemainderAtPoint (X.M.π.comp q).toMonoidHom.ker ρ q ξ (toLin' (mz ζ ρ)) s
def OfN : Prop := (K1 → K2 → ConjugatingPairFirstFacts → InnerPartExistsMultiplicative → InnerMapLifting → ConjugationByPointStatement) ∧ (K1 → K2 → NaturalFamilyIsPoint → X1 → X2 → ConjugationByPointStatement → CyclicExtensionStatement)
section
variable {p : ℕ} [Fact p.Prime] {N ι : Type} [Group N] [TopologicalSpace N] [Pf N] [Fintype ι] [DecidableEq ι] {ζ : (N → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]}
omit [Group N] [TopologicalSpace N] [Pf N] in
theorem xn_ex (r : N → Matrix ι ι ℚ_[p]) (l : Dual ℂ_[p] (End ℂ_[p] (ι → ℂ_[p]))) : (fun x => l (li (r x))) = ∑ i, ∑ k, l (toLin' (single i k 1)) • (fun x => algebraMap ℚ_[p] ℂ_[p] (r x i k)) ∧
    (ζ fun x => l (li (r x))) = l (toLin' (mz ζ r)) := by
  have e : ∀ A : Matrix ι ι ℂ_[p], l (toLin' A) = ∑ i, ∑ k, l (toLin' (single i k 1)) * A i k := fun A => by
    conv_lhs => rw [matrix_eq_sum_single A]
    simp only [map_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by rw [mul_comm, ← smul_eq_mul, ← map_smul, ← map_smul, smul_single, smul_eq_mul, mul_one]
  have a : (fun x => l (li (r x))) = ∑ i, ∑ k, l (toLin' (single i k 1)) • (fun x => algebraMap ℚ_[p] ℂ_[p] (r x i k)) := funext fun x => (e _).trans (by simp)
  exact ⟨a, by rw [a, e (mz ζ r)]; simp [mz]⟩
variable (k1 : K1) (k2 : K2) (z : IsSemisimplePoint ζ) {ρ : N →* Matrix ι ι ℚ_[p]} (c : Continuous ρ)
include c in
omit [Pf N] in
theorem xn_gm : IsOpenSubgroupRepresentation ρ := ⟨⊤, c.continuousOn, map_one ρ, fun a _ b _ => map_mul ρ a b⟩
include k2 z c
theorem xn_co (l : Dual ℂ_[p] (End ℂ_[p] (ι → ℂ_[p]))) : (fun x => l (li (ρ x))) ∈ MatrixCoefficientGerms p N :=
  (xn_ex (ζ := ζ) ρ l).1 ▸ sum_mem fun i _ => sum_mem fun k _ => Submodule.smul_mem _ _ ((k2 p N ζ ι ρ z (xn_gm c)).1 i k)
include k1
theorem xn_ad : ∃ Z : (End ℂ_[p] (ι → ℂ_[p]))ˣ, Z.1 = toLin' (mz ζ ρ) ∧ Z.1.IsSemisimple ∧ ∀ (l : Dual ℂ_[p] _) B, (fun x => l (li (ρ x) * B * li (ρ x⁻¹))) ∈ MatrixCoefficientGerms p N ∧ (ζ fun x => l (li (ρ x) * B * li (ρ x⁻¹))) = l (Z * B * Z.inv) := by
  obtain ⟨-, a, b⟩ := k2 p N ζ ι ρ z (xn_gm c)
  refine ⟨⟨_, toLin' (mz ζ (ρ ·⁻¹)), by rw [End.mul_eq_comp, ← toLin'_mul, a, toLin'_one]; rfl, by rw [End.mul_eq_comp, ← toLin'_mul, mul_eq_one_comm.1 a, toLin'_one]; rfl⟩, rfl, b, fun l B => ?_⟩
  let β := Module.finBasis ℂ_[p] (End ℂ_[p] (ι → ℂ_[p]))
  have e : ∀ S T, l (S * B * T) = ∑ i, β.coord i S * (l ∘ₗ LinearMap.mulLeft _ (β i * B)) T := fun S T => by
    conv_lhs => rw [← β.sum_repr S]
    simp only [Finset.sum_mul, smul_mul_assoc, map_sum, map_smul]; rfl
  have i := fun m => ((k1 p N).1.2 _ (xn_co k2 z c m)).1
  have f : (fun x => l (li (ρ x) * B * li (ρ x⁻¹))) = ∑ i, (fun x => β.coord i (li (ρ x))) * fun x => (l ∘ₗ LinearMap.mulLeft _ (β i * B)) (li (ρ x⁻¹)) := funext fun x => (e _ _).trans (by simp)
  rw [f, e, map_sum]
  exact ⟨sum_mem fun j _ => ((k1 p N).1.2 _ (xn_co k2 z c _)).2.2 _ (i _), Finset.sum_congr rfl fun j _ => by rw [z.2.2.1 _ (xn_co k2 z c _) _ (i _), (xn_ex ρ _).2, (xn_ex (ρ ·⁻¹) _).2]⟩
end
end ProPGrothendieck.IR.J2
