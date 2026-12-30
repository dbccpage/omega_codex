import Gln.ForMathlib.Compatibility02.Lemmas

open Filter Topology

variable {A κ : Type} {f : A → κ → ℂ} {x x' y y' z : κ → ℂ}

def Proportional (x y : κ → ℂ) : Prop := ∃ s : ℂ, s ≠ 0 ∧ y = s • x

def coneOver (f : A → κ → ℂ) (S : Set A) : Set (κ → ℂ) := {x | ∃ p ∈ S, Proportional (f p) x}

def InChart {K ι : Type*} [Field K] (x : ι → K) (j : ι) (P : Set K) : Prop :=
  x j ≠ 0 ∧ ∀ i, x i / x j ∈ P

def IsOffZeroLocus {K ι : Type*} [Field K] (𝓑 : Finset (Finset ι)) (x : ι → K) (P : Set K) : Prop :=
  ∃ T ∈ 𝓑, ∀ j ∈ T, InChart x j P

protected theorem Proportional.rfl : Proportional x x := ⟨1, one_ne_zero, (one_smul ℂ x).symm⟩

theorem Proportional.symm (h : Proportional x y) : Proportional y x := by
  obtain ⟨s, hs, rfl⟩ := h
  exact ⟨s⁻¹, inv_ne_zero hs, (inv_smul_smul₀ hs x).symm⟩

theorem Proportional.smul {c : ℂ} (h : Proportional x y) (hc : c ≠ 0) : Proportional x (c • y) := by
  obtain ⟨s, hs, rfl⟩ := h
  exact ⟨c * s, mul_ne_zero hc hs, smul_smul c s x⟩

theorem Proportional.trans (hxy : Proportional x y) (hyz : Proportional y z) :
    Proportional x z := by
  obtain ⟨s, hs, rfl⟩ := hyz
  exact hxy.smul hs

theorem Proportional.map (h : Proportional x y) (τ : ℂ ≃+* ℂ) : Proportional (τ ∘ x) (τ ∘ y) := by
  obtain ⟨s, hs, rfl⟩ := h
  exact ⟨τ s, by simpa using hs, funext fun i => by simp⟩

theorem Proportional.ne_zero (h : Proportional x y) (hx : x ≠ 0) : y ≠ 0 := by
  obtain ⟨s, hs, rfl⟩ := h
  exact smul_ne_zero hs hx

theorem proportional_iff_span_eq : Proportional x y ↔ ℂ ∙ x = ℂ ∙ y := by
  rw [Submodule.span_singleton_eq_span_singleton]
  exact ⟨fun ⟨c, ne, eq⟩ => ⟨.mk0 c ne, eq.symm⟩, fun ⟨c, eq⟩ => ⟨c, c.ne_zero, eq.symm⟩⟩

theorem Proportional.of_mem_span (mem : y ∈ ℂ ∙ x) (ne : y ≠ 0) : Proportional x y :=
  have ⟨c, eq⟩ := Submodule.mem_span_singleton.1 mem
  ⟨c, left_ne_zero_of_smul (eq.trans_ne ne), eq.symm⟩

theorem Pi.exists_eq_smul_iff_forall_mul_eq {K : Type*} [Field K] {u v : κ → K} (hv : v ≠ 0) :
    (∃ a : K, u = a • v) ↔ ∀ i j, u i * v j = u j * v i := by
  constructor
  · rintro ⟨a, rfl⟩ i j
    exact mul_right_comm a (v i) (v j)
  · obtain ⟨j, hj : v j ≠ 0⟩ := Function.ne_iff.1 hv
    refine fun minors => ⟨u j / v j, funext fun i => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← minors, mul_div_cancel_right₀ _ hj]

theorem proportional_iff_forall_mul_eq (hx : x ≠ 0) :
    Proportional x y ↔ y ≠ 0 ∧ ∀ i j, x i * y j = x j * y i := by
  have minors : (∃ s : ℂ, y = s • x) ↔ ∀ i j, x i * y j = x j * y i :=
    (Pi.exists_eq_smul_iff_forall_mul_eq hx).trans (by grind)
  rw [← minors]
  exact ⟨fun h => ⟨h.ne_zero hx, h.imp fun _ => And.right⟩,
    fun ⟨hy, s, eq⟩ => ⟨s, left_ne_zero_of_smul (eq ▸ hy), eq⟩⟩

theorem Proportional.of_tendsto {l : Filter A} [l.NeBot] {g : A → κ → ℂ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hf : Tendsto f l (𝓝 x)) (hg : Tendsto g l (𝓝 y)) (h : ∀ᶠ a in l, Proportional (f a) (g a)) :
    Proportional x y := by
  have minors (i j) : ∀ᶠ a in l, f a i * g a j = f a j * g a i :=
    h.mono fun a ⟨s, _, eq⟩ => by simp [eq, mul_comm, mul_left_comm]
  exact (proportional_iff_forall_mul_eq hx).2 ⟨hy, fun i j => tendsto_nhds_unique_of_eventuallyEq
    ((hf.apply_nhds i).mul (hg.apply_nhds j))
      ((hf.apply_nhds j).mul (hg.apply_nhds i)) (minors i j)⟩
