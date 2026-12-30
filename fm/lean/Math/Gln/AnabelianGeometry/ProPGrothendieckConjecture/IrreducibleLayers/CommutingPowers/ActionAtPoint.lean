import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.InducedAction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.TraceFormGram
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.UniversalCharacter

noncomputable section
namespace ProPGrothendieck.IR
open Matrix Module MvPowerSeries
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
theorem coboundary_of_cocycle_pow_eq_zero {V C : Type} [Group V] [Field C] [CharZero C] {ψ : V →* C} {d : V → C} (m : ∀ u v, d (u * v) = d u + ψ u * d v) (h : ∀ y, ∃ n ≠ 0, d (y ^ n) = 0) (u v : V) :
    d u * (ψ v - 1) = d v * (ψ u - 1) := by
  have k y (e : ψ y = 1) : d y = 0 := by
    obtain ⟨n, n0, z⟩ := h y
    have (n : ℕ) : d (y ^ n) = n * d y := by
      induction n with
      | zero => simpa using m 1 1
      | succ n ih => rw [pow_succ', m, ih, e]; push_cast; ring
    exact (mul_eq_zero.1 ((this n).symm.trans z)).resolve_left (Nat.cast_ne_zero.2 n0)
  have e : ψ (u * v * (v * u)⁻¹) = 1 := by rw [map_mul, map_mul, mul_comm (ψ u), ← map_mul, ← map_mul, mul_inv_cancel, map_one]
  have := m (u * v * (v * u)⁻¹) (v * u)
  rw [inv_mul_cancel_right, k _ e, e, m, m] at this
  linear_combination -this
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {O : Subgroup Q} {h : ℕ} {x : Fin h ⊕ Fin h → O} {χ : O →* SurfacePowerSeriesRing p h}
theorem exists_action_at_point_trace_eq {T : Set (O → O)} (kb : ∀ k ∈ T, ∀ k' ∈ T, k ∘ k' ∈ T ∧ ∀ J t δ J' t' δ' J'' t'' δ'', IsSurfaceCohomologyMatrix x χ k J t δ → IsSurfaceCohomologyMatrix x χ k' J' t' δ' → IsSurfaceCohomologyMatrix x χ (k ∘ k') J'' t'' δ'' → J *ᵥ X = X ∧
    ∀ (R : Type) [CommRing R] (ev : SurfacePowerSeriesRing p h →+* R) w, mu (ev ∘ X) w = 0 → J''.map ev *ᵥ w = J'.map ev *ᵥ (J.map ev *ᵥ w)) (jm : ∀ k ∈ T, ∃ J t δ, IsSurfaceCohomologyMatrix x χ k J t δ)
    {N : Type} [Monoid N] {κ : N → O → O} (κ1 : κ 1 = id) (κm : ∀ a b, κ (a * b) = κ b ∘ κ a) (κT : ∀ a, κ a ∈ T) {t : Matrix _ _ (SurfacePowerSeriesRing p h)} {e : Fin ((2 * h - 2) ^ 2) → N}
    (kJ : ∀ i j, ∃ J δ, IsSurfaceCohomologyMatrix x χ (κ (e i) ∘ κ (e j)) J (t i j) δ) {K : Type} [Field K] (ev : SurfacePowerSeriesRing p h →+* K) {i} (n : ev (X i) ≠ 0) (d : ev t.det ≠ 0) :
    FiniteDimensional K (OrthogonalModSpan (ev ∘ X)) ∧ finrank K (OrthogonalModSpan (ev ∘ X)) = 2 * h - 2 ∧ ∃ ρ : N →* End K (OrthogonalModSpan (ev ∘ X)), Submodule.span K (Set.range ρ) = ⊤ ∧
      ∀ a J t δ, IsSurfaceCohomologyMatrix x χ (κ a) J t δ → isInducedOnOrthogonalQuotient (ev ∘ X) (J.map ev) (ρ a) ∧ LinearMap.trace _ _ (ρ a) = ev t := by
  obtain ⟨⟨β⟩, ka⟩ := koszulMiddleHomologyFree_holds K h (ev ∘ X) ⟨i, n.isUnit⟩
  have := Module.Finite.of_basis β
  have r : finrank K (OrthogonalModSpan (ev ∘ X)) = 2 * h - 2 := by rw [finrank_eq_card_basis β, Fintype.card_fin]
  have ac {k} (m : k ∈ T) {J t δ} (j : IsSurfaceCohomologyMatrix x χ k J t δ) : ∃ A, isInducedOnOrthogonalQuotient (ev ∘ X) (J.map ev) A ∧ LinearMap.trace _ _ A = ev t := by
    obtain ⟨_, _, _, j'⟩ := jm _ (kb k m k m).1
    have e := ((kb k m k m).2 _ _ _ _ _ _ _ _ _ j j j').1
    obtain ⟨-, -, μ, -, c, rfl, -⟩ := j
    obtain ⟨A, d, f, -⟩ := ka (J.map ev) (ev μ) (funext fun i => (RingHom.map_mulVec ev J _ i).symm.trans (congrArg ev (congrFun e i))) (mu_map_mulVec ev _ J μ c)
    exact ⟨A, d, by rw [f, map_sub, map_sub, map_one, AddMonoidHom.map_trace]⟩
  choose J t' δ j using fun a => jm _ (κT a)
  choose A c _ using fun a => ac (κT a) (j a)
  have j1 : IsSurfaceCohomologyMatrix x χ id 1 _ 1 := ⟨fun i R _ _ _ _ e _ c _ => by simp [one_apply], Matrix.map_one _ (map_zero _) (map_one _), 1, map_one _, by simp, rfl, by simp⟩
  have u a J t δ (l : IsSurfaceCohomologyMatrix x χ (κ a) J t δ) : isInducedOnOrthogonalQuotient (ev ∘ X) (J.map ev) (A a) := fun w => by
    rw [((kb _ (κT a) id (κ1 ▸ κT 1)).2 _ _ _ _ _ _ _ _ _ (j a) j1 l).2 K ev w ((mem_symplecticOrthogonal_iff _ _).1 w.2), Matrix.map_one _ (map_zero _) (map_one _), one_mulVec]
    exact c a w
  let ρ : N →* End K (OrthogonalModSpan (ev ∘ X)) := ⟨⟨A, isInducedOnOrthogonalQuotient_unique (u 1 _ _ _ (κ1 ▸ j1)) fun w => ⟨w, by simp, rfl⟩⟩, fun a b => isInducedOnOrthogonalQuotient_unique (c _) fun w => by
    rw [((kb _ (κT b) _ (κT a)).2 _ _ _ _ _ _ _ _ _ (j b) (j a) (κm a b ▸ j (a * b))).2 K ev w ((mem_symplecticOrthogonal_iff _ _).1 w.2), mulVec_mulVec]
    exact isInducedOnOrthogonalQuotient_mul (c a) (c b) w⟩
  have tr a J t δ (l : IsSurfaceCohomologyMatrix x χ (κ a) J t δ) : LinearMap.trace _ _ (ρ a) = ev t := by
    obtain ⟨B, f, g⟩ := ac (κT a) l
    rwa [← isInducedOnOrthogonalQuotient_unique (u a _ _ _ l) f] at g
  refine ⟨this, r, ρ, (span_top_iff_trace_gram_det_ne_zero r).2 ⟨fun i => ρ (e i), fun i => ⟨_, rfl⟩, fun z => d (Eq.trans ?_ z)⟩, fun a J t δ l => ⟨u a J t δ l, tr a J t δ l⟩⟩
  rw [RingHom.map_det]
  congr 1
  ext i l
  obtain ⟨_, _, c⟩ := kJ i l
  rw [of_apply, ← map_mul, tr _ _ _ _ (κm _ _ ▸ c)]
  rfl
end ProPGrothendieck.IR
