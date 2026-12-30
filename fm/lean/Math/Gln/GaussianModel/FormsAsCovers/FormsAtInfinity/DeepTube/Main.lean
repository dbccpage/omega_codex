import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.DeepTube.SmallPatchTube
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.DeepTube.EquationAtInfinity
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.DeepTube.PatchDivisor

namespace FormsAsCovers.Infinity.Deep

open Grand Grand.Limit Tests.Flat FormsAsCovers.Tube FormsAsCovers.Near Set Filter Topology Real
open Patch (InPatch Complexify Represents rho)

variable {n k : ℕ} {P Q : Type} [Divisors P] {c : P → Chain n} (K : Complexify n k) (t l : Fin k → Fin n → ℤ)

inductive OnTube (c : Chain n) (ε κ E W : ℝ) (edge : Prop) : Prop
  | sharp {g : Label n} : c.z = 0 → dist g std ≤ ε → Stays (seen c g) → E ≤ duration (seen c g) →
    (∃ i, age (seen c g) (t i) = 0) → (∃ i, age (seen c g).mirror (l i) = 0) →
    (edge → ∀ j, age (seen c g) (t j) + age (seen c g).mirror (l j) < W →
      ∃ i ≠ j, age (seen c g) (t i) + age (seen c g).mirror (l i) ≤ age (seen c g) (t j) + age (seen c g).mirror (l j)) → OnTube c ε κ E W edge
  | blurred {b : BlurredBall n n} {x : Point k} : InPatch c ε b → Represents K b.toBallForms x → E ≤ c.z * -log (rho b) →
    (edge → κ⁻¹ * c.z < W → ‖yAt x‖ ≤ rho b * exp (-((1 + κ) * (W / c.z)))) → OnTube c ε κ E W edge

variable {K t l}

theorem eventually_isTube [NeZero k] (U : IsUnits c) (pair : IsPair K t l) : ∀ᶠ ε in 𝓝[>] 0, ∀ {Q : Type} {S : Tests.Space Q} {φ : Q → P}, φ.Injective →
    (∀ u, u ∈ S.Convex ↔ ∃ v, IsConvex v ∧ u = v ∘ φ) → ∀ κ > 0, ∀ W, ∀ D ∈ S.Div, ∀ e ∈ S.Div, ∀ m ∈ S.Div,
      0 ≤ D → 0 ≤ e → 0 ≤ m → D ≤ W ⊔ 0 → Tests.Below (e ⊓ m) (W ⊔ 0) → (∀ q, 0 < e q → OnTube K t l (c (φ q)) ε κ (max (e q) (W q)) (W q) (0 < m q)) →
      ∃ (g : Q → Label n) (ξ η : Q → ℝ) (a b : Fin k → Q → ℝ), IsTube S (fun q => (c (φ q)).z) W D e m g ξ η a b ∧
        ∀ q, 0 < e q → ∃ A B E, Sits (c (φ q)) ε (g q) A B E := by
  obtain ⟨C₀, least⟩ := pair.exists_least
  obtain ⟨M, m₁, m₂⟩ := exists_ge_ge C₀ (log (2 * k))
  filter_upwards [exists_coords U (fun i => (pair.ne_zero i).1) fun i => (pair.ne_zero i).2, pair.eventually_twice, eventually_fine (n := n)]
    with ε coords twice fine Q S φ inj hS κ hκ W D dD e de m dm D₀ e₀ m₀ le below on
  have key : ∀ p ∈ φ '' {q | 0 < e q}, ∃ g A B E, Sits (c p) ε g A B E ∧ ((∃ i, A (t i) ≤ M * (c p).z) ∧ ∃ i, B (l i) ≤ M * (c p).z) ∧ ∀ q, φ q = p →
      max (e q) (W q) ≤ E ∧ ∀ L j, 0 < m q → max (L + log 2) 1 / κ * (c p).z < W q → A (t j) + B (l j) < W q + L * (c p).z →
        ∃ i ≠ j, A (t i) + B (l i) ≤ A (t j) + B (l j) + M * (c p).z := by
    rintro _ ⟨q, pos, rfl⟩
    simp only [inj.eq_iff, forall_eq]
    obtain ⟨z, d, st, l, a, b, tw⟩ | ⟨h, r, l, y⟩ := on q pos
    · exact ⟨_, _, _, _, .sharp z d st, ⟨a.imp fun _ e => by simp [e, z], b.imp fun _ e => by simp [e, z]⟩, l, fun L j p _ => by simpa [z] using tw p j⟩
    have z := h.1.z_pos
    obtain ⟨a, b⟩ := least h.1 r (fine (dist_labelOf h))
    refine ⟨_, _, _, _, .blurred h, ⟨a.imp fun _ e => by nlinarith, b.imp fun _ e => by nlinarith⟩, l, fun L j p deep lt => ?_⟩
    refine (twice h r _ (fun _ => rfl) j ?_).imp fun i ⟨ne, e⟩ => ⟨ne, by nlinarith⟩
    have := Patch.rho_pos h.1
    grw [y p (lt_of_le_of_lt (by grw [← le_max_right, one_div]) deep), mul_left_comm, ← exp_log two_pos, ← exp_add]
    gcongr
    rw [← lt_div_iff₀ z, div_lt_iff₀ hκ, max_lt_iff] at deep
    rw [← mul_add, ← lt_div_iff₀' z, add_div, mul_div_cancel_right₀ _ z.ne'] at lt
    linarith
  choose! g A B E sits basis spec using key
  obtain ⟨θ, Y, X, C, h⟩ := coords _ g A B E sits
  have mem {q} (p : 0 < e q) : φ q ∈ φ '' {q | 0 < e q} := mem_image_of_mem _ p
  exact ⟨_, _, _, _, _, h.isTube basis (fun p => (c p).z_nonneg) hS dD de dm D₀ e₀ m₀ le below (fun q p => ⟨mem p, max_le_iff.1 (spec _ (mem p) q rfl).1⟩) _
    fun q j p => (spec _ (mem p) q rfl).2 _ j, fun q p => ⟨_, _, _, sits _ (mem p)⟩⟩

theorem exists_isTube [NeZero k] (U : IsUnits c) (pair : IsPair K t l) {S : Tests.Space Q} {φ : Q → P} (inj : φ.Injective)
    (hS : ∀ u, u ∈ S.Convex ↔ ∃ v, IsConvex v ∧ u = v ∘ φ) : ∀ᶠ ε in 𝓝[>] 0, ∀ κ > 0, ∀ W, ∀ D ∈ S.Div, ∀ e ∈ S.Div, ∀ m ∈ S.Div,
      0 ≤ D → 0 ≤ e → 0 ≤ m → D ≤ W ⊔ 0 → Tests.Below (e ⊓ m) (W ⊔ 0) → (∀ q, 0 < e q → OnTube K t l (c (φ q)) ε κ (max (e q) (W q)) (W q) (0 < m q)) →
      ∃ (g : Q → Label n) (ξ η : Q → ℝ) (a b : Fin k → Q → ℝ), IsTube S (fun q => (c (φ q)).z) W D e m g ξ η a b ∧
        ∀ q, 0 < e q → ∃ A B E, Sits (c (φ q)) ε (g q) A B E :=
  (eventually_isTube U pair).mono fun _ h => h inj hS

end FormsAsCovers.Infinity.Deep
