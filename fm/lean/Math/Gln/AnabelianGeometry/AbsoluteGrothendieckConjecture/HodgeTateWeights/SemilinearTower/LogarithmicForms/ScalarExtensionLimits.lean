import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.SemilinearTower.LogarithmicForms.RootsOfUnity

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.R.LogarithmicForms
open AbsoluteGrothendieck.CrossedProductTowers (algClosureRootOfUnity IsPadicPower₃ LogFormPullbackAt)
open Filter Topology
noncomputable section
variable {k L M : Type} [Field k] [NontriviallyNormedField L] [CompleteSpace L] [Algebra k L]
  [AddCommGroup M] [Module k M]

theorem exists_tendsto_coeff_of_tendsto_sum_smul₂ {n : ℕ} {N : Type} [NormedAddCommGroup N] [NormedSpace L N] (y : Fin n → N)
    (hy : ∀ c : Fin n → L, ∑ i, c i • y i = 0 → c = 0) (c : ℕ → Fin n → L) {Λ : N}
    (h : Tendsto (fun j => ∑ i, c j i • y i) atTop (𝓝 Λ)) : ∃ a, Tendsto c atTop (𝓝 a) := by
  let Φ : (Fin n → L) →ₗ[L] N := Fintype.linearCombination L y
  have hk : LinearMap.ker Φ = ⊥ := LinearMap.ker_eq_bot'.2 hy
  obtain ⟨K, -, hK⟩ := Φ.exists_antilipschitzWith hk
  have hu := hK.isUniformInducing Φ.toContinuousLinearMap.uniformContinuous
  refine cauchySeq_tendsto_of_complete (hu.cauchy_map_iff.1 ?_)
  exact h.cauchySeq

theorem tendsto_sum_smul_of_tendsto_coeff₂ {n : ℕ} {N : Type} [NormedAddCommGroup N] [NormedSpace L N] (y : Fin n → N)
    {c : ℕ → Fin n → L} {a : Fin n → L} (h : Tendsto c atTop (𝓝 a)) :
    Tendsto (fun j => ∑ i, c j i • y i) atTop (𝓝 (∑ i, a i • y i)) :=
  tendsto_finsetSum _ fun i _ => (tendsto_pi_nhds.1 h i).smul_const _

variable (k L) in
def isSemilinearOverExtension {N : Type} [AddCommGroup N] [Module L N] (ψ : M →+ N) : Prop :=
  ∀ (c : k) (z : M), ψ (c • z) = algebraMap k L c • ψ z

theorem isSemilinearOverExtension_map_sum_smul {n : ℕ} {N : Type} [AddCommGroup N] [Module L N] {ψ : M →+ N} (h : isSemilinearOverExtension k L ψ)
    (c : Fin n → k) (y : Fin n → M) : ψ (∑ i, c i • y i) = ∑ i, algebraMap k L (c i) • ψ (y i) := by
  rw [map_sum]; exact Finset.sum_congr rfl fun i _ => h _ _

theorem isSemilinearOverExtension_tendsto_zero {N0 : Type} [NormedAddCommGroup N0] [NormedSpace L N0] {ψ0 : M →+ N0} (h0 : isSemilinearOverExtension k L ψ0)
    (hinj : ∀ (n : ℕ) (c : Fin n → L) (y : Fin n → M), LinearIndependent k y → ∑ i, c i • ψ0 (y i) = 0 → c = 0)
    (U : Submodule k M) [FiniteDimensional k U] (u : ℕ → U) (hu : Tendsto (fun j => ψ0 (u j)) atTop (𝓝 0))
    (s : U →ₗ[k] M) {N : Type} [NormedAddCommGroup N] [NormedSpace L N] {ψ : M →+ N} (h : isSemilinearOverExtension k L ψ) :
    Tendsto (fun j => ψ (s (u j))) atTop (𝓝 0) := by
  let b := Module.finBasis k U
  have hb : LinearIndependent k fun i => (b i : M) := b.linearIndependent.map' U.subtype U.ker_subtype
  have e1 : ∀ (s : U →ₗ[k] M) (v : U), s v = ∑ i, b.repr v i • s (b i) := fun s v => by
    conv_lhs => rw [← b.sum_repr v]
    simp only [map_sum, map_smul]
  have e0 : (fun j => ψ0 (u j)) = fun j => ∑ i, algebraMap k L (b.repr (u j) i) • ψ0 (b i) := by
    funext j
    rw [← isSemilinearOverExtension_map_sum_smul h0]; exact congrArg ψ0 (e1 U.subtype (u j))
  rw [e0] at hu
  obtain ⟨a, ha⟩ := exists_tendsto_coeff_of_tendsto_sum_smul₂ _ (fun c => hinj _ c _ hb) _ hu
  have ha0 : a = 0 := hinj _ a _ hb (tendsto_nhds_unique (tendsto_sum_smul_of_tendsto_coeff₂ _ ha) hu)
  have := tendsto_sum_smul_of_tendsto_coeff₂ (fun i => ψ (s (b i))) ha
  simp only [ha0, Pi.zero_apply, zero_smul, Finset.sum_const_zero] at this
  refine this.congr fun j => ?_
  rw [← isSemilinearOverExtension_map_sum_smul h, ← e1]

theorem isSemilinearOverExtension_tendsto_common_limit {N0 : Type} [NormedAddCommGroup N0] [NormedSpace L N0] {ψ0 : M →+ N0} (h0 : isSemilinearOverExtension k L ψ0)
    (hinj : ∀ (n : ℕ) (c : Fin n → L) (y : Fin n → M), LinearIndependent k y → ∑ i, c i • ψ0 (y i) = 0 → c = 0)
    (W1 W2 : Submodule k M) [FiniteDimensional k W1] [FiniteDimensional k W2] {m : ℕ} (g : Fin m → M)
    (hg : LinearIndependent k g) (hW : W1 ⊓ W2 ≤ Submodule.span k (Set.range g)) (ξ1 ξ2 : ℕ → M)
    (m1 : ∀ j, ξ1 j ∈ W1) (m2 : ∀ j, ξ2 j ∈ W2) {Λ : N0} (t1 : Tendsto (fun j => ψ0 (ξ1 j)) atTop (𝓝 Λ))
    (t2 : Tendsto (fun j => ψ0 (ξ2 j)) atTop (𝓝 Λ)) : ∃ a : Fin m → L,
      ∀ (N : Type) [NormedAddCommGroup N] [NormedSpace L N] (ψ : M →+ N), isSemilinearOverExtension k L ψ →
        Tendsto (fun j => ψ (ξ1 j)) atTop (𝓝 (∑ i, a i • ψ (g i))) ∧
        Tendsto (fun j => ψ (ξ2 j)) atTop (𝓝 (∑ i, a i • ψ (g i))) := by
  let U := W1 ⊔ W2
  let σ : (W1 × W2) →ₗ[k] U := (Submodule.inclusion le_sup_left).coprod (Submodule.inclusion le_sup_right)
  have hσ : LinearMap.range σ = ⊤ := by
    rw [LinearMap.range_eq_top]
    rintro ⟨z, hz⟩
    obtain ⟨y, hy, w, hw, rfl⟩ := Submodule.mem_sup.1 hz
    exact ⟨(⟨y, hy⟩, ⟨w, hw⟩), rfl⟩
  obtain ⟨τ, hτ⟩ := σ.exists_rightInverse_of_surjective hσ
  let s1 : U →ₗ[k] M := W1.subtype ∘ₗ LinearMap.fst k W1 W2 ∘ₗ τ
  let s2 : U →ₗ[k] M := W2.subtype ∘ₗ LinearMap.snd k W1 W2 ∘ₗ τ
  have hs : ∀ v : U, s1 v + s2 v = v := fun v => congrArg Subtype.val (LinearMap.congr_fun hτ v)
  let d : ℕ → U := fun j => ⟨ξ1 j - ξ2 j, U.sub_mem (Submodule.mem_sup_left (m1 j)) (Submodule.mem_sup_right (m2 j))⟩
  have hd : Tendsto (fun j => ψ0 (d j)) atTop (𝓝 0) := by
    have := t1.sub t2
    rw [sub_self] at this
    exact this.congr fun j => (map_sub ψ0 _ _).symm
  have e2 : ∀ j, ξ1 j - s1 (d j) = ξ2 j + s2 (d j) := fun j => by
    have : s1 (d j) + s2 (d j) = ξ1 j - ξ2 j := hs (d j)
    rw [sub_eq_iff_eq_add, add_assoc, add_comm (s2 _), this, add_sub_cancel]
  have hη : ∀ j, ∃ c : Fin m → k, ∑ i, c i • g i = ξ1 j - s1 (d j) := fun j =>
    (Submodule.mem_span_range_iff_exists_fun k).1 (hW ⟨W1.sub_mem (m1 j) (τ (d j)).1.2,
      e2 j ▸ W2.add_mem (m2 j) (τ (d j)).2.2⟩)
  choose c hc using hη
  have t3 := t1.sub (isSemilinearOverExtension_tendsto_zero h0 hinj U d hd s1 h0)
  obtain ⟨a, ha⟩ := exists_tendsto_coeff_of_tendsto_sum_smul₂ (fun i => ψ0 (g i)) (fun c => hinj _ c _ hg) (fun j i => algebraMap k L (c j i))
    (t3.congr fun j => by rw [← isSemilinearOverExtension_map_sum_smul h0, hc, map_sub])
  refine ⟨a, fun N _ _ ψ h => ⟨?_, ?_⟩⟩
  · have := (tendsto_sum_smul_of_tendsto_coeff₂ (fun i => ψ (g i)) ha).add (isSemilinearOverExtension_tendsto_zero h0 hinj U d hd s1 h)
    rw [add_zero] at this
    exact this.congr fun j => by rw [← isSemilinearOverExtension_map_sum_smul h, hc, map_sub, sub_add_cancel]
  · have := (tendsto_sum_smul_of_tendsto_coeff₂ (fun i => ψ (g i)) ha).sub (isSemilinearOverExtension_tendsto_zero h0 hinj U d hd s2 h)
    rw [sub_zero] at this
    exact this.congr fun j => by rw [← isSemilinearOverExtension_map_sum_smul h, hc, e2, map_add, add_sub_cancel_right]

end
end AbsoluteGrothendieck.CurveHodgeTateWeights.R.LogarithmicForms
