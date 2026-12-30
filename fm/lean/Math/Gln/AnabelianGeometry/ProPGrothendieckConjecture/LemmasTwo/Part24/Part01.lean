import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Statements.Part10
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.LargerConstantsAction.Main

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.X
open ProPGrothendieck.MeasureValuedCocycles (Pf)
def ForallUnramifiedFamilyExtension (T : ℕ → ℕ → Cardinal → (_ _ : Prop) → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (K Ω P E E₀ : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (F : IntermediateField K Ω)
  [Algebra.IsAlgebraic F Ω] (A : Finset Ω) (R : Subalgebra K Ω) [Group P] [TopologicalSpace P] [Pf P] [Group E] [TopologicalSpace E] [Pf E] [Group E₀] [TopologicalSpace E₀] [Pf E₀] (S : CuspidalExtension.ProPSurfaceGroup p g (n + 1) P)
  (j : P →ₜ* E) (π : E →ₜ* (Ω ≃ₐ[F] Ω)) (m : Ideal (integralClosure R Ω)) (k : IntermediateField K (algebraicClosure K Ω)) (j₀ : P →ₜ* E₀) (π₀ : E₀ →ₜ* (algebraicClosure K Ω ≃ₐ[k] algebraicClosure K Ω)),
  p ≠ 2 → 2 ≤ 2 * g + n → F = IntermediateField.adjoin K A → R = Algebra.adjoin K A → Function.Injective j → Function.Surjective π → π.toMonoidHom.ker = j.toMonoidHom.range →
  (∀ n : Ideal (integralClosure R Ω), n.IsMaximal → ∀ s : Ω ≃ₐ[F] Ω, (∀ y z : integralClosure R Ω, z.1 = s y → z - y ∈ n) → ∃ e, π e = s ∧ ∀ q, e * j q = j q * e) →
  (∀ e, ∀ x ∈ ⋃₀ CuspGroups₄ S, e * j x * e⁻¹ ∈ j '' ⋃₀ CuspGroups₄ S) → m.IsMaximal → FiniteDimensional K k → Function.Injective j₀ → Function.Surjective π₀ → (∀ e, π₀ e = 1 ↔ ∃ q, j₀ q = e) →
  (∀ σ (c : P → P), (∃ e, π₀ e = σ ∧ ∀ q, j₀ (c q) = e * j₀ q * e⁻¹) ↔ ∃ e, (∀ y z : integralClosure R Ω, z.1 = π e y → (z ∈ m ↔ y ∈ m)) ∧ (∀ y, (σ y : Ω) = π e y) ∧ ∀ q, j (c q) = e * j q * e⁻¹) →
  T p g (Algebra.trdeg K F) (NormalizerActionClause p (CuspGroups₄ S) j₀.toMonoidHom π₀.toMonoidHom) (SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup p {p} (CuspGroups₄ S) j.toMonoidHom π.toMonoidHom)
def N5 (h : ℕ) : Prop := ForallUnramifiedFamilyExtension fun _ g _ l c => g = h → l → c
def C5 : Prop := ForallUnramifiedFamilyExtension fun _ _ _ l c => c → l
def M5 : Prop := ∀ q h d : ℕ, q.Prime → q ≠ 2 → h ≤ 1 → ¬ ForallUnramifiedFamilyExtension fun p g t l _ => p = q → g = h → t = d → ¬ l
theorem numberField_prime_aux_property (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [NumberField K] : IsSubPadic p K :=
  let ⟨ι, L, _, m⟩ := AbsoluteGenusZero.exists_embedding_padicAlgCl_finite_subextension p K K
  ⟨L, _, inferInstance, IntermediateField.fg_top _ _, ⟨ι.codRestrict L m⟩⟩
theorem n5_cm {p : ℕ} [Fact p.Prime] {g n : ℕ} (n4 : N4 g) {K κ P E₀ : Type} [Field K] [NumberField K] [Field κ] [Algebra K κ] [IsAlgClosed κ] [Algebra.IsAlgebraic K κ] [Group P] [TopologicalSpace P] [Pf P]
    [Group E₀] [TopologicalSpace E₀] [Pf E₀] (S : CuspidalExtension.ProPSurfaceGroup p g (n + 1) P) (k : IntermediateField K κ) [FiniteDimensional K k] (j₀ : P →ₜ* E₀) (π₀ : E₀ →ₜ* (κ ≃ₐ[k] κ)) (p2 : p ≠ 2) (h2 : 2 ≤ 2 * g + n)
    (j0 : Function.Injective j₀) (π0 : Function.Surjective π₀) (ex : ∀ e, π₀ e = 1 ↔ ∃ q, j₀ q = e) {R} (ag : ∀ σ (c : P → P), (∃ e, π₀ e = σ ∧ ∀ q, j₀ (c q) = e * j₀ q * e⁻¹) ↔ R σ c)
    (kp : ∀ σ c, R σ c → ∀ x ∈ ⋃₀ CuspGroups₄ S, c x ∈ ⋃₀ CuspGroups₄ S) (l : NormalizerActionClause p (CuspGroups₄ S) j₀.toMonoidHom π₀.toMonoidHom) : SurfaceActionLimitTower.IsHyperbolicCurveOuterAction p {p} (CuspGroups₄ S) R := by
  have : NumberField k := .of_module_finite K k
  have : IsAlgClosure k κ := ⟨‹_›, inferInstance⟩
  have cj : ∀ e, ∃ c : P → P, ∀ q, j₀ (c q) = e * j₀ q * e⁻¹ := fun e => Classical.axiomOfChoice (r := fun q y => j₀ y = e * j₀ q * e⁻¹) fun q => (ex _).1 (by simp [(ex _).2 ⟨q, rfl⟩])
  obtain ⟨W, _, _, _, M, C, θ, f, i, mc, -, -, ij, iπ⟩ := (n4 p g n k κ P E₀ S j₀ π₀ p2 h2 j0 π0 ex (fun e x u => (cj e).elim fun c hc => ⟨c x, kp _ c ((ag _ c).1 ⟨e, rfl, hc⟩) x u, hc x⟩) rfl).2 l
  refine ⟨W, _, _, ‹_›, M, C, θ, f, mc, fun s σ c o a => ?_⟩
  obtain ⟨e, rfl, b⟩ := (ag σ c).2 a
  obtain ⟨q, hq⟩ := (ex (i s * e⁻¹)).1 (by rw [map_mul, map_inv, show π₀ (i s) = π₀ e from AlgEquiv.ext fun y => θ.injective ((iπ s y).trans (o y).symm), mul_inv_cancel])
  refine ⟨q, fun u v w => j0 ?_⟩
  replace ij : ∀ s, j₀ (f s) = i s.1 := ij
  rw [map_mul, map_mul, map_inv, b, hq, ij, ij, w, map_mul, map_mul, map_inv]
  group
theorem n5_of {h : ℕ} (fy : SurfaceActionLimitTower.SubPadicHyperbolicFibreCriterion) (n4 : N4 h) : N5 h := by
  intro p _ g n K Ω P E E₀ _ _ _ _ _ F _ A R _ _ _ _ _ _ _ _ _ S j π m k j₀ π₀ p2 h2 hF hR ji πs πk un kp mx fd j0 π0 ex ag e l
  have : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  exact fy p {p} K p2 rfl (numberField_prime_aux_property p K) Ω P E F A R _ j.toMonoidHom π.toMonoidHom m k hF hR j.continuous ji π.continuous πs πk un kp mx fd
    (n5_cm (e ▸ n4) S k j₀ π₀ p2 h2 j0 π0 ex ag (fun σ c ⟨e', _, _, b⟩ x u => (kp e' x u).elim fun y v => ji (v.2.trans (b x).symm) ▸ v.1) l)
end ProPGrothendieck.MotivicMarkedExtensions.X
