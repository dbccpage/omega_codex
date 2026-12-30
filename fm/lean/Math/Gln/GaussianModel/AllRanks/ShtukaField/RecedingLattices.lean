import Gln.GaussianModel.AllRanks.TestFunctions.Ideles
import Mathlib.Topology.ContinuousMap.CompactlySupported

noncomputable section
namespace Grand.Far
open Filter Topology 𝔸 Matrix MeasureTheory Function
open scoped CompactlySupported

variable {n : ℕ} {g h : GL (Fin n) 𝔸} {t : Fin n → ℚ} {u v : Fin n → 𝔸} {X : ℝ}

def density (g : GL (Fin n) 𝔸) : ℝ := (absDet g)⁻¹

def address (g : GL (Fin n) 𝔸) : (Fin n → ℚ) →ₗ[ℚ] Fin n → 𝔸 := g.1.mulVecLin.restrictScalars ℚ ∘ₗ rat

theorem density_pos (g : GL (Fin n) 𝔸) : 0 < density g := inv_pos.2 (absDet_pos g)
theorem density_mul (h g : GL (Fin n) 𝔸) : density (h * g) = density h * density g := by simp [density, mul_comm]
@[simp] theorem density_one : density (1 : GL (Fin n) 𝔸) = 1 := by simp [density]
@[simp] theorem density_inv : density g⁻¹ = absDet g := by simp [density]
theorem address_apply : address g t = g.1 *ᵥ rat t := rfl
theorem address_mul : address (h * g) t = h.1 *ᵥ address g t := by simp [address_apply]

variable (n) in
open Classical in
def shrink (X : ℝ) : GL (Fin n) 𝔸 :=
  if h : X = 0 then 1 else GeneralLinearGroup.scalar (Fin n) ⟨(X⁻¹, 1), (X, 1), by simp [h], by simp [h]⟩

theorem shrink_mulVec (h : X ≠ 0) (u : Fin n → 𝔸) (i) : ((shrink n X).1 *ᵥ u) i = ((u i).1 / X, (u i).2) := by
  ext <;> simp [shrink, h, div_eq_inv_mul]

theorem address_shrink (h : X ≠ 0) (t : Fin n → ℚ) (i) : address (shrink n X) t i = (t i / X, algebraMap ℚ 𝔸f (t i)) := by
  simp [address_apply, shrink_mulVec h]

variable (n) in
def recedingFilter : Filter (GL (Fin n) 𝔸) := (𝓝 0).lift' fun U => {g | ∀ v, ∃ t, address g t - v ∈ U}

theorem hasBasis_recedingFilter : (recedingFilter n).HasBasis (· ∈ 𝓝 0) fun U => {g | ∀ v, ∃ t, address g t - v ∈ U} :=
  (basis_sets _).lift' fun _ _ l _ h v => (h v).imp fun _ m => l m

theorem eventually_dense {U : Set (Fin n → 𝔸)} (m : U ∈ 𝓝 0) : ∀ᶠ g in recedingFilter n, ∀ v, ∃ t, address g t - v ∈ U := hasBasis_recedingFilter.mem_of_mem m

theorem tendsto_mul_recedingFilter (h : GL (Fin n) 𝔸) : Tendsto (h * ·) (recedingFilter n) (recedingFilter n) :=
  hasBasis_recedingFilter.tendsto_right_iff.2 fun U m =>
    (eventually_dense ((Continuous.tendsto' (f := (h.1 *ᵥ ·)) (by fun_prop) 0 0 (by simp)) m)).mono fun g k v =>
      (k (h⁻¹.1 *ᵥ v)).imp fun t => by simp [address_mul, mulVec_sub]

variable (n) in
abbrev ContinuousProfile := C_c(Fin n → 𝔸, ℝ)

def ContinuousProfile.shift (v : Fin n → 𝔸) (ψ : ContinuousProfile n) : ContinuousProfile n := ⟨⟨fun u => ψ (u + v), by fun_prop⟩, ψ.hasCompactSupport.comp_homeomorph (.addRight v)⟩

def ContinuousProfile.move (h : GL (Fin n) 𝔸) (ψ : ContinuousProfile n) : ContinuousProfile n := ⟨⟨fun u => ψ (h⁻¹.1 *ᵥ u), by fun_prop⟩,
  ψ.hasCompactSupport.comp_homeomorph ⟨⟨(h⁻¹.1 *ᵥ ·), (h.1 *ᵥ ·), fun _ => by simp, fun _ => by simp⟩, by fun_prop, by fun_prop⟩⟩

@[simp] theorem ContinuousProfile.shift_apply (ψ : ContinuousProfile n) : ContinuousProfile.shift v ψ u = ψ (u + v) := rfl
@[simp] theorem ContinuousProfile.move_apply (ψ : ContinuousProfile n) : ContinuousProfile.move h ψ u = ψ (h⁻¹.1 *ᵥ u) := rfl

@[simp] theorem ContinuousProfile.abs_apply (ψ : ContinuousProfile n) : |ψ| u = |ψ u| := rfl
@[simp] theorem ContinuousProfile.shift_zero (ψ : ContinuousProfile n) : ψ.shift 0 = ψ := by ext; simp

theorem address_mul_rat (γ : GL (Fin n) ℚ) : address (g * ratGL γ) t = address g (γ.1 *ᵥ t) := by rw [address_mul, address_apply, rationalGL_mulVec, address_apply]

theorem finite_address (g : GL (Fin n) 𝔸) {K : Set (Fin n → 𝔸)} (c : IsCompact K) : (address g ⁻¹' K).Finite := by
  replace c := (mulEquiv g).toHomeomorph.isCompact_preimage.2 c
  obtain ⟨N, z, h⟩ := (divisible_ne_zero.and (eventually_subset_lattice (c.image continuous_finite))).exists
  obtain ⟨B, b⟩ := c.exists_bound_of_continuousOn continuous_real.continuousOn
  refine (Set.Finite.pi' fun _ => (Set.finite_Icc (-⌊N * B⌋) ⌊N * B⌋).image fun m : ℤ => (N : ℚ)⁻¹ * m).subset fun t k i => ?_
  obtain ⟨m, e⟩ := ratToFinite_mem_lattice.1 (h _ ⟨rat t, k, finite_rat t⟩) i
  refine ⟨m, abs_le.1 (Int.le_floor.2 ?_), e⟩
  rw [← inv_mul_le_iff₀ (by positivity)]
  simpa [← e] using (PiLp.norm_apply_le _ i).trans (b (rat t) k)

def vectors (g : GL (Fin n) 𝔸) (ψ : ContinuousProfile n) : Finset (Fin n → ℚ) :=
  ((finite_address g ψ.hasCompactSupport).subset (Set.preimage_mono (subset_tsupport ψ))).toFinset

@[simp] theorem mem_vectors {ψ : ContinuousProfile n} : t ∈ vectors g ψ ↔ ψ (address g t) ≠ 0 := by simp [vectors]

def degree (g : GL (Fin n) 𝔸) (ψ : ContinuousProfile n) : ℝ := (∑ t ∈ vectors g ψ, max (ψ (address g t)) 0) / density g

theorem degree_eq {ψ : ContinuousProfile n} {S : Finset (Fin n → ℚ)} (l : ∀ t, ψ (address g t) ≠ 0 → t ∈ S) : degree g ψ = (∑ t ∈ S, max (ψ (address g t)) 0) / density g :=
  congrArg (· / _) (Finset.sum_subset (fun t m => l t (mem_vectors.1 m)) (by simp +contextual))

theorem degree_nonneg (g : GL (Fin n) 𝔸) (ψ : ContinuousProfile n) : 0 ≤ degree g ψ := div_nonneg (by positivity) (density_pos g).le

end Grand.Far
