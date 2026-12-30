import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Towers.Orthogonality.SmallPart
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.Averages

noncomputable section
namespace ProPGrothendieck.SO.A.B
open Module Filter Topology ProPGrothendieck.SO.C
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
theorem inv_sub_one_pow_associated_log_pow {𝕜 𝒜 : Type} [Field 𝕜] [Ring 𝒜] [Algebra 𝕜 𝒜] {E Pi M : 𝒜} {m : ℕ} {c : ℕ → 𝕜} (c0 : c 0 = 1) (hE : E ^ m = 0) (hM : M = ∑ i ∈ Finset.range m, c i • E ^ (i + 1))
    (h1 : (1 + E) * Pi = 1) (h2 : Pi * (1 + E) = 1) (k : ℕ) : (∃ g, (Pi - 1) ^ k = M ^ k * g) ∧ ∃ h, M ^ k = h * (Pi - 1) ^ k := by
  obtain ⟨w, hw⟩ : ∃ w, w = ∑ i ∈ Finset.range m, c i • E ^ i := ⟨_, rfl⟩
  have cs : ∀ (n : ℕ) (f : ℕ → 𝕜), Commute E (∑ i ∈ Finset.range n, f i • E ^ i) := fun n f =>
    Commute.sum_right _ _ _ fun i _ => (Commute.pow_right (Commute.refl E) i).smul_right (f i)
  have cw : Commute E w := hw ▸ cs m c
  have eM : M = E * w := by
    rw [hM, hw, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_smul_comm, ← pow_succ']
  have a1 : E * Pi = 1 - Pi := by rw [add_mul, one_mul] at h1; exact eq_sub_of_add_eq' h1
  have a2 : Pi * E = 1 - Pi := by rw [mul_add, mul_one] at h2; exact eq_sub_of_add_eq' h2
  have cP : Commute E Pi := a1.trans a2.symm
  have uw : IsUnit w := by
    cases m with
    | zero =>
      have : Subsingleton 𝒜 := subsingleton_of_zero_eq_one (by simpa using hE.symm)
      exact isUnit_of_subsingleton w
    | succ m =>
      rw [Finset.sum_range_succ', c0, pow_zero, one_smul] at hw
      have e : ∑ i ∈ Finset.range m, c (i + 1) • E ^ (i + 1) = E * ∑ i ∈ Finset.range m, c (i + 1) • E ^ i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [mul_smul_comm, ← pow_succ']
      rw [hw, e]
      exact ((cs m fun i => c (i + 1)).isNilpotent_mul_right ⟨_, hE⟩).isUnit_add_one
  obtain ⟨wu, rfl⟩ := uw
  have eE : E = M * ↑wu⁻¹ := by rw [eM, Units.mul_inv_cancel_right]
  have cM : Commute M ↑wu⁻¹ := Commute.units_inv_right (eM ▸ cw.mul_left (Commute.refl _))
  constructor
  · refine ⟨(-1) ^ k * (↑wu⁻¹ ^ k * Pi ^ k), ?_⟩
    rw [show Pi - 1 = -1 * (E * Pi) by rw [a1]; noncomm_ring, (Commute.neg_one_left (E * Pi)).mul_pow, cP.mul_pow]
    conv_lhs => rw [eE]
    rw [cM.mul_pow, mul_assoc, ((Commute.neg_one_left (M ^ k)).pow_left k).left_comm]
  · have a3 : E = -1 * ((1 + E) * (Pi - 1)) := by rw [mul_sub, h1]; noncomm_ring
    have c3 : Commute (1 + E) (Pi - 1) := ((Commute.one_left _).add_left cP).sub_right (Commute.one_right _)
    refine ⟨↑wu ^ k * ((-1) ^ k * (1 + E) ^ k), ?_⟩
    rw [eM, cw.eq, cw.symm.mul_pow]
    conv_lhs => rw [a3]
    rw [(Commute.neg_one_left _).mul_pow, c3.mul_pow]
    simp only [mul_assoc]
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {U : Subgroup Y.Q} {I : Subgroup Y.Q → Y.Q → Y.Q → ℤ_[p]}
def laF (U : Subgroup Y.Q) : Submodule ℂ_[p] (Y.Q → ℂ_[p]) := .span _ {l | IsZeroExtendedHom U l}
theorem mem_laF_iff_Ho {l : Y.Q → ℂ_[p]} : l ∈ laF U ↔ IsZeroExtendedHom U l := ⟨Ho_of_mem_span, fun h => Submodule.subset_span h⟩
theorem exists_form_eq_sum_smul_pairing (pa : IsDualityPairingFamily I) (o : IsOpen (U : Set Y.Q)) : ∃ (n : ℕ) (x y : Fin n → Y.Q), (∀ j, y j ∈ U) ∧ ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom U l → l = ∑ j, l (x j) • (zC p ∘ I U (y j)) := by
  obtain ⟨h, x, l, -, b⟩ := exists_surface_generators_dual_basis Y o
  choose y hy e using fun i => ((pa U o).1 (l i)).1 (b.1 i).1
  obtain ⟨n, ⟨φ⟩⟩ := Finite.exists_equiv_fin (Fin h ⊕ Fin h)
  refine ⟨n, fun j => x (φ.symm j), fun j => y (φ.symm j), fun j => hy _, fun m hm => funext fun z => ?_⟩
  rw [b.2 m hm z, Finset.sum_apply, ← φ.symm.sum_comp]
  exact Finset.sum_congr rfl fun j _ => by rw [Pi.smul_apply, Function.comp_apply, e, smul_eq_mul, mul_comm]; rfl
theorem finiteDimensional_forms_of_isOpen (o : IsOpen (U : Set Y.Q)) : FiniteDimensional ℂ_[p] (laF U) := by
  obtain ⟨h, x, l, -, b⟩ := exists_surface_generators_dual_basis Y o
  have := FiniteDimensional.span_of_finite ℂ_[p] (Set.finite_range fun i => zC p ∘ l i)
  refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ_[p] (Set.range fun i => zC p ∘ l i)) fun m hm => ?_
  have e : m = ∑ i, m (x i) • (zC p ∘ l i) := funext fun z => by
    rw [b.2 m (mem_laF_iff_Ho.1 hm) z, Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ => by rw [Pi.smul_apply, Function.comp_apply, smul_eq_mul, mul_comm]; rfl
  rw [e]
  exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
def laW (e : ℂ_[p]) {h : ℕ} (a b : Fin h → Y.Q) : (Y.Q → ℂ_[p]) →ₗ[ℂ_[p]] (Y.Q → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p] :=
  LinearMap.mk₂ ℂ_[p] (fun f g => e * ∑ i, (f (a i) * g (b i) - f (b i) * g (a i)))
    (fun f f' g => by rw [← mul_add, ← Finset.sum_add_distrib]; exact congrArg _ (Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply]; ring))
    (fun c f g => by simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring)
    (fun f g g' => by rw [← mul_add, ← Finset.sum_add_distrib]; exact congrArg _ (Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply]; ring))
    (fun c f g => by simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring)
theorem laW_apply (e : ℂ_[p]) {h : ℕ} (a b : Fin h → Y.Q) (f g : Y.Q → ℂ_[p]) : laW e a b f g = e * ∑ i, (f (a i) * g (b i) - f (b i) * g (a i)) := rfl
theorem exists_evaluation_form (pa : IsDualityPairingFamily I) (o : IsOpen (U : Set Y.Q)) : ∃ W : (Y.Q → ℂ_[p]) →ₗ[ℂ_[p]] (Y.Q → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p], (∀ f g, W f g = -W g f) ∧ (∀ l, IsZeroExtendedHom U l → ∀ z, W l (zC p ∘ I U z) = l z) ∧
    ∀ (f g : ℕ → Y.Q → ℂ_[p]) f' g', (∀ y, Tendsto (f · y) atTop (𝓝 (f' y))) → (∀ y, Tendsto (g · y) atTop (𝓝 (g' y))) → Tendsto (fun j => W (f j) (g j)) atTop (𝓝 (W f' g')) := by
  obtain ⟨h, x, -, sf, -⟩ := exists_surface_generators_dual_basis Y o
  obtain ⟨e, he⟩ := (pa U o).2.2.2.2 h _ _ sf
  obtain ⟨n, x', y, hy, sp⟩ := exists_form_eq_sum_smul_pairing pa o
  refine ⟨laW (zC p e) (fun i => (x (.inl i) : Y.Q)) (fun i => (x (.inr i) : Y.Q)), fun f g => ?_, fun l hl z => ?_, fun f g f' g' a b => ?_⟩
  · rw [laW_apply, laW_apply, ← mul_neg, ← Finset.sum_neg_distrib]
    exact congrArg _ (Finset.sum_congr rfl fun i _ => by ring)
  · have k : ∀ w, laW (zC p e) (fun i => (x (.inl i) : Y.Q)) (fun i => (x (.inr i) : Y.Q)) (zC p ∘ I U w) (zC p ∘ I U z) = zC p (I U w z) := fun w => by
      rw [he w z]
      simp [laW]
    conv_lhs => rw [sp l hl]
    conv_rhs => rw [sp l hl]
    rw [map_sum, LinearMap.sum_apply, Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, LinearMap.smul_apply, k]; rfl
  · exact (tendsto_finsetSum _ fun i _ => ((a _).mul (b _)).sub ((a _).mul (b _))).const_mul _
end ProPGrothendieck.SO.A.B
