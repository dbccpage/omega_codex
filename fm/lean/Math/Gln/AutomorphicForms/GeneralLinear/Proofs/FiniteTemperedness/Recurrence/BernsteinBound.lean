import Gln.AutomorphicForms.GeneralLinear.Proofs.FiniteTemperedness.Recurrence.FixedVectors

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.FiniteTemperedness_rec
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions

section
variable {L : Type} [Group L] {K : Subgroup L} {P : Pts K} {V : Type} [AddCommGroup V] [Module ℂ V] {ρ : L →* Module.End ℂ V} {e : Module.End ℂ V}

def Sp (ρ : L →* Module.End ℂ V) (x : V) : Submodule ℂ V := Submodule.span ℂ (Set.range fun g => ρ g x)

theorem apply_mem_orbitSpan {φ x : V} (hx : x ∈ Sp ρ φ) (g : L) : ρ g x ∈ Sp ρ φ := by
  have : (Sp ρ φ).map (ρ g) ≤ Sp ρ φ := by
    rw [Sp, Submodule.map_span_le]
    rintro _ ⟨g', rfl⟩
    exact Submodule.subset_span ⟨g * g', by simp⟩
  exact this ⟨x, hx, rfl⟩

theorem orbitSpan_le_of_mem {φ x : V} (hx : x ∈ Sp ρ φ) : Sp ρ x ≤ Sp ρ φ := Submodule.span_le.2 (by rintro _ ⟨g, rfl⟩; exact apply_mem_orbitSpan hx g)

def IsFixedVectorProjection₂.T (H : IsFixedVectorProjection₂ P ρ e) (φ : V) (g : L) : Module.End ℂ ↥(Sp ρ φ ⊓ FixedVectorSubmodule K ρ) := (e * ρ g).restrict fun x hx => ⟨by
  rw [Module.End.mul_apply, H.eq g x hx.2]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun c _ => apply_mem_orbitSpan hx.1 _), H.fx g x hx.2⟩

theorem IsFixedVectorProjection₂.T_val (H : IsFixedVectorProjection₂ P ρ e) (φ : V) (g : L) (x) : (H.T φ g x : V) = e (ρ g x) := rfl

theorem IsFixedVectorProjection₂.T_mul (H : IsFixedVectorProjection₂ P ρ e) (φ : V) {g g' : L} (h : ∀ y ∈ K, ∃ a ∈ K, ∃ b ∈ K, g * y * g' = a * (g * g') * b) : H.T φ g * H.T φ g' = H.T φ (g * g') :=
  LinearMap.ext fun x => Subtype.ext (H.mul' h x.2.2)

theorem IsFixedVectorProjection₂.T_one (H : IsFixedVectorProjection₂ P ρ e) (φ : V) : H.T φ 1 = 1 := LinearMap.ext fun x => Subtype.ext (by rw [H.T_val, map_one]; exact H.id _ x.2.2)

theorem IsFixedVectorProjection₂.T_r (H : IsFixedVectorProjection₂ P ρ e) (φ : V) (g : L) {y : L} (hy : y ∈ K) : H.T φ (g * y) = H.T φ g :=
  LinearMap.ext fun x => Subtype.ext (by rw [H.T_val, H.T_val, map_mul, Module.End.mul_apply, x.2.2 y hy])

theorem IsFixedVectorProjection₂.top (H : IsFixedVectorProjection₂ P ρ e) (φ : V) [FiniteDimensional ℂ ↥(Sp ρ φ ⊓ FixedVectorSubmodule K ρ)] (hs : ∀ ψ ∈ Sp ρ φ ⊓ FixedVectorSubmodule K ρ, ψ ≠ 0 → φ ∈ Sp ρ ψ) :
    Submodule.span ℂ (Set.range (H.T φ)) = ⊤ := by
  have m1 : ∀ g g', H.T φ g * H.T φ g' ∈ Submodule.span ℂ (Set.range (H.T φ)) := fun g g' => by
    have : H.T φ g * H.T φ g' = P.mean g' fun y => H.T φ (g * y) := LinearMap.ext fun x => Subtype.ext (by
      refine (H.mul g g' x.2.2).trans ?_
      simp [Pts.mean, LinearMap.sum_apply, H.T_val])
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun c _ => Submodule.subset_span ⟨_, rfl⟩)
  have m2 : ∀ x y, x ∈ Submodule.span ℂ (Set.range (H.T φ)) → y ∈ Submodule.span ℂ (Set.range (H.T φ)) → x * y ∈ Submodule.span ℂ (Set.range (H.T φ)) := fun x y hx hy => by
    have := Submodule.mul_mem_mul hx hy
    rw [Submodule.span_mul_span] at this
    refine Submodule.span_le.2 ?_ this
    rintro _ ⟨_, ⟨g, rfl⟩, _, ⟨g', rfl⟩, rfl⟩
    exact m1 g g'
  refine eq_top_iff.2 fun f _ => burnside (Submodule.toSubalgebra (Submodule.span ℂ (Set.range (H.T φ))) (Submodule.subset_span ⟨1, H.T_one φ⟩) m2) (fun x hx y => ?_) f
  have hy : y.1 ∈ Sp ρ x.1 := orbitSpan_le_of_mem (hs x x.2 fun h => hx (Subtype.ext h)) y.2.1
  have key : ∀ z ∈ Sp ρ x.1, ∃ r ∈ Submodule.span ℂ (Set.range (H.T φ)), (r x : V) = e z := fun z hz => by
    induction hz using Submodule.span_induction with
    | mem _ h => obtain ⟨g, rfl⟩ := h; exact ⟨_, Submodule.subset_span ⟨g, rfl⟩, rfl⟩
    | zero => exact ⟨0, zero_mem _, by simp⟩
    | add _ _ _ _ h h' => obtain ⟨r, hr, e1⟩ := h; obtain ⟨r', hr', e2⟩ := h'; exact ⟨r + r', add_mem hr hr', by simp [e1, e2]⟩
    | smul c _ _ h => obtain ⟨r, hr, e1⟩ := h; exact ⟨c • r, Submodule.smul_mem _ _ hr, by simp [e1]⟩
  obtain ⟨r, hr, e1⟩ := key _ hy
  exact ⟨r, hr, Subtype.ext (e1.trans (H.id _ y.2.2))⟩

theorem bern (ha : FiniteTemperedness.St_alg) (K₀ : Subgroup L) (hn : ∀ x ∈ K₀, ∀ y ∈ K, x⁻¹ * y * x ∈ K) {I r : ℕ} (xs : Fin I → L) (hx : ∀ x ∈ K₀, ∃ a, ∃ y ∈ K, x = xs a * y)
    (U : Fin r → L) (hc : ∀ a b, Commute (U a) (U b))
    (hD : ∀ a ∈ Submonoid.closure (Set.range U), ∀ a' ∈ Submonoid.closure (Set.range U), ∀ y ∈ K, ∃ b ∈ K, ∃ b' ∈ K, a * y * a' = b * (a * a') * b')
    (hcar : ∀ g, ∃ x ∈ K₀, ∃ x' ∈ K₀, ∃ a ∈ Submonoid.closure (Set.range U), g = x * a * x') :
    ∃ d : ℕ, ∀ (P : Pts K) (V : Type) [AddCommGroup V] [Module ℂ V] (ρ : L →* Module.End ℂ V) e, IsFixedVectorProjection₂ P ρ e → ∀ φ, FiniteDimensional ℂ ↥(Sp ρ φ ⊓ FixedVectorSubmodule K ρ) →
      (∀ ψ ∈ Sp ρ φ ⊓ FixedVectorSubmodule K ρ, ψ ≠ 0 → φ ∈ Sp ρ ψ) → ∀ i, ∃ p : ℂ[X], p.Monic ∧ p.natDegree = d ∧
        ∀ ψ ∈ Sp ρ φ ⊓ FixedVectorSubmodule K ρ, ∑ j ∈ Finset.range (d + 1), p.coeff j • e (ρ (U i ^ j) ψ) = 0 := by
  obtain ⟨d, hd⟩ := ha r I
  refine ⟨d, fun P V _ _ ρ e H φ hf hs i => ?_⟩
  have hU : ∀ a, U a ∈ Submonoid.closure (Set.range U) := fun a => Submonoid.subset_closure ⟨a, rfl⟩
  have ad : ∀ a ∈ Submonoid.closure (Set.range U), H.T φ a ∈ Algebra.adjoin ℂ (Set.range fun a => H.T φ (U a)) := fun a h => by
    induction h using Submonoid.closure_induction with
    | mem _ h => obtain ⟨a, rfl⟩ := h; exact Algebra.subset_adjoin ⟨a, rfl⟩
    | one => rw [H.T_one]; exact one_mem _
    | mul a b ha hb h h' => rw [← H.T_mul φ (hD a ha b hb)]; exact mul_mem h h'
  have le := hd _ (fun a => H.T φ (U a)) (fun a => H.T φ (xs a)) (fun a b => by
    show _ * _ = _ * _
    rw [H.T_mul φ (hD _ (hU a) _ (hU b)), H.T_mul φ (hD _ (hU b) _ (hU a)), (hc a b).eq]) (by
    rw [eq_top_iff, ← H.top φ hs]
    refine Submodule.span_mono ?_
    rintro _ ⟨g, rfl⟩
    obtain ⟨x, h1, x', h2, a, h3, rfl⟩ := hcar g
    obtain ⟨b, y, hy, e1⟩ := hx x h1
    obtain ⟨b', y', hy', e2⟩ := hx x' h2
    refine ⟨b, b', _, ad a h3, ?_⟩
    rw [← H.T_r φ (xs b) hy, ← H.T_r φ (xs b') hy', ← e1, ← e2,
      H.T_mul φ (g := x) (g' := a) fun z hz => ⟨_, hn _ (inv_mem h1) z hz, 1, one_mem _, by group⟩,
      H.T_mul φ (g := x * a) (g' := x') fun z hz => ⟨1, one_mem _, _, hn _ h2 z hz, by group⟩])
  obtain ⟨p, h1, h2, h3⟩ := exists_monic_natDegree_eq_aeval_eq_zero₂ (H.T φ (U i)) le
  refine ⟨p, h1, h2, fun ψ hψ => ?_⟩
  have pw : ∀ j, H.T φ (U i) ^ j = H.T φ (U i ^ j) := fun j => by
    induction j with
    | zero => rw [pow_zero, pow_zero, H.T_one]
    | succ j ih => rw [pow_succ, pow_succ, ih, H.T_mul φ (hD _ (pow_mem (hU i) j) _ (hU i))]
  rw [aeval_eq_sum_range, h2] at h3
  have := congrArg Subtype.val (LinearMap.congr_fun h3 ⟨ψ, hψ⟩)
  simpa [pw, LinearMap.sum_apply, H.T_val] using this
end

end GeneralLinearForms.Proofs₂.FiniteTemperedness_rec
