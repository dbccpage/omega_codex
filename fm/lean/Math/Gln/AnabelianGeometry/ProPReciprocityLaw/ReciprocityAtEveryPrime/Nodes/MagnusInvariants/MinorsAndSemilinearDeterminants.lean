import Mathlib

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Dyadic.Nodes.Invariants
open Module Submodule Set

variable {R S k V I J : Type} [CommRing R] [CommRing S] [Field k] [AddCommGroup V] [Module k V] {a : ℕ}

def minor (A : I → J → R) (i : Fin a → I) (j : Fin a → J) : R := (Matrix.of fun m n => A (i m) (j n)).det

def HasMinor (A : I → J → R) (a : ℕ) : Prop := ∃ (i : Fin a → I) (j : Fin a → J), minor A i j ≠ 0

theorem map_minor {F : Type} [FunLike F R S] [RingHomClass F R S] (φ : F) (A : I → J → R) (i : Fin a → I) (j) :
    φ (minor A i j) = minor (fun i j => φ (A i j)) i j := RingHom.map_det (φ : R →+* S) _

theorem hasMinor_zero [Nontrivial R] (A : I → J → R) : HasMinor A 0 := ⟨![], ![], by simp [minor]⟩

theorem hasMinor_swap (A : I → J → R) : HasMinor A a ↔ HasMinor (fun j i => A i j) a :=
  exists_comm.trans (exists₂_congr fun _ _ => by rw [minor, ← Matrix.det_transpose]; rfl)

theorem HasMinor.of_map {F : Type} [FunLike F R S] [RingHomClass F R S] (φ : F) {A : I → J → R}
    (h : HasMinor (fun i j => φ (A i j)) a) : HasMinor A a :=
  let ⟨i, j, h⟩ := h
  ⟨i, j, fun e => h (by rw [← map_minor, e, map_zero])⟩

theorem exists_linearIndependent_iff (v : I → V) [FiniteDimensional k (span k (range v))] :
    (∃ i : Fin a → I, LinearIndependent k (v ∘ i)) ↔ a ≤ finrank k (span k (range v)) := by
  refine ⟨fun ⟨i, h⟩ => ?_, fun le => ?_⟩
  · simpa [finrank_span_eq_card h] using finrank_mono (span_mono (R := k) (range_comp_subset_range i v))
  obtain ⟨f, mem, -, h⟩ := exists_fun_fin_finrank_span_eq k (range v)
  obtain ⟨i, rfl⟩ := range_subset_range_iff_exists_comp.1 (range_subset_iff.2 mem)
  exact ⟨i ∘ Fin.castLE le, h.comp _ (Fin.castLE_injective le)⟩

theorem exists_minor_ne_zero_iff (A : I → J → k) (i : Fin a → I) :
    (∃ j, minor A i j ≠ 0) ↔ LinearIndependent k (A ∘ i) := by
  refine ⟨fun ⟨j, h⟩ => .of_comp (LinearMap.funLeft k k j) (Matrix.linearIndependent_rows_of_det_ne_zero h), fun h => ?_⟩
  obtain ⟨j, h⟩ := (exists_linearIndependent_iff (k := k) (a := a) (flip (A ∘ i))).2 <| by
    rw [span_flip_eq_top_iff_linearIndependent.2 h]
    simp
  exact ⟨j, ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_cols_iff_isUnit.1 h)).ne_zero⟩

theorem hasMinor_iff [FiniteDimensional k V] {v : I → V} (hv : span k (range v) = ⊤) (l : J → Dual k V)
    {A : I → J → k} (hA : ∀ i j, l j (v i) = A i j) {W : Submodule k V} (hW : ∀ x, x ∈ W ↔ ∀ j, l j x = 0) :
    HasMinor A a ↔ a + finrank k W ≤ finrank k V := by
  obtain rfl : W = LinearMap.ker (LinearMap.pi l) := by simp [SetLike.ext_iff, hW, funext_iff]
  have eq : span k (range A) = LinearMap.range (LinearMap.pi l) := by
    rw [← show LinearMap.pi l ∘ v = A from funext₂ hA, range_comp, ← map_span, hv, Submodule.map_top]
  have : FiniteDimensional k (span k (range A)) := eq ▸ inferInstance
  simp only [HasMinor, exists_minor_ne_zero_iff]
  rw [exists_linearIndependent_iff, eq, ← (LinearMap.pi l).finrank_range_add_finrank_ker, add_le_add_iff_right]

variable [IsDomain R] {A : I → J → R}

theorem minor_mul_minor {i : Fin a → I} {j₀} (ne : minor A i j₀ ≠ 0) (h : ¬HasMinor A (a + 1)) (i' j) :
    minor A i' j * minor A i j₀ = minor A i' j₀ * minor A i j := by
  have inj := IsFractionRing.injective R (FractionRing R)
  rw [← map_ne_zero_iff _ inj] at ne
  apply inj
  replace h := mt (HasMinor.of_map (algebraMap R (FractionRing R))) h
  simp only [map_mul, map_minor] at ne ⊢
  generalize (fun i j => algebraMap R (FractionRing R) (A i j)) = B at *
  have mem (x) : B x ∈ span (FractionRing R) (range (B ∘ i)) := by_contra fun out => h ⟨Fin.cons x i, by
    rw [exists_minor_ne_zero_iff, Fin.comp_cons, linearIndependent_finCons]
    exact ⟨(exists_minor_ne_zero_iff B i).1 ⟨j₀, ne⟩, out⟩⟩
  choose N hN using fun m => (mem_span_range_iff_exists_fun _).1 (mem (i' m))
  have eq (j) : minor B i' j = (Matrix.of N).det * minor B i j := by
    rw [minor, minor, ← Matrix.det_mul]
    exact congrArg _ (Matrix.ext fun m n => by simp [← hN, Matrix.mul_apply])
  rw [eq, eq, mul_right_comm]

variable [UniqueFactorizationMonoid R]

theorem exists_primitive {X : Type} (ω : X → R) {x₀ : X} (h : ω x₀ ≠ 0) :
    ∃ η : X → R, ∀ ξ : X → R, (∀ x, ξ x * ω x₀ = ξ x₀ * ω x) → ∃ c, ∀ x, ξ x = c * η x := by
  obtain ⟨η, ⟨ne, hη⟩, min⟩ := (InvImage.wf (fun η : X → R => η x₀) wellFounded_dvdNotUnit).has_min
    {η | η x₀ ≠ 0 ∧ ∀ x, η x * ω x₀ = η x₀ * ω x} ⟨ω, h, fun _ => mul_comm ..⟩
  refine ⟨η, fun ξ hξ => ?_⟩
  obtain ⟨a, b, c, coprime, ha, hb⟩ := UniqueFactorizationMonoid.exists_reduced_factors _ ne (ξ x₀)
  obtain ⟨c0, a0⟩ := mul_ne_zero_iff.1 (ha.trans_ne ne)
  have key (x) : a * ξ x = b * η x := mul_left_cancel₀ (mul_ne_zero c0 h) <| by
    linear_combination ω x₀ * ξ x * ha - ω x₀ * η x * hb + η x₀ * hξ x - ξ x₀ * hη x
  choose ζ hζ using fun x => coprime.dvd_of_dvd_mul_left ⟨_, (key x).symm⟩
  have ζ0 : ζ x₀ ≠ 0 := right_ne_zero_of_mul (hζ x₀ ▸ ne)
  have unit : IsUnit a := by_contra fun out => min ζ
    ⟨ζ0, fun x => mul_left_cancel₀ a0 (by simpa only [hζ, mul_assoc] using hη x)⟩ ⟨ζ0, a, out, (hζ x₀).trans (mul_comm ..)⟩
  obtain ⟨u, hu⟩ := unit.exists_left_inv
  exact ⟨u * b, fun x => by linear_combination u * key x - ξ x * hu⟩

theorem exists_determinant {G : Type} [Group G] [MulSemiringAction G R] [MulAction G J]
    (stable : ∀ (γ : G) i, ∃ i', ∀ j, A i' (γ • j) = γ • A i j) (h : HasMinor A a) (h' : ¬HasMinor A (a + 1)) :
    ∃ c : G → R, (∀ γ δ, c (γ * δ) = c γ * γ • c δ) ∧
      ∀ γ r, (∀ x : R, γ • x = x) → (∀ i j, A i (γ • j) = r * A i j) → c γ * r ^ a = 1 := by
  obtain ⟨i, j₀, ne⟩ := h
  obtain ⟨η, hη⟩ := exists_primitive (minor A i) ne
  obtain ⟨g, hg⟩ := hη (minor A i) fun _ => mul_comm ..
  obtain ⟨g0, η0⟩ := mul_ne_zero_iff.1 (hg j₀ ▸ ne)
  choose s hs using stable
  have move (γ : G) (j) : minor A (s γ ∘ i) j = γ • g * γ • η (γ⁻¹ • j) := by
    rw [← smul_mul', ← hg, ← MulSemiringAction.toRingHom_apply G R, map_minor]
    simp [minor, ← hs]
  choose c hc using fun γ : G => hη (fun j => γ • η (γ⁻¹ • j)) fun j =>
    mul_left_cancel₀ ((smul_ne_zero_iff_ne γ).2 g0) (by simpa only [move, mul_assoc] using minor_mul_minor ne h' (s γ ∘ i) j)
  refine ⟨c, fun γ δ => mul_right_cancel₀ η0 ?_, fun γ r fix scalar => mul_right_cancel₀ ne ?_⟩
  · rw [← hc, mul_inv_rev, mul_smul, mul_smul, hc, smul_mul', hc]
    ring
  have : minor A i (γ • j₀) = r ^ a * minor A i j₀ := by
    simpa [minor, scalar] using Matrix.det_mul_row (fun _ => r) (.of fun m n => A (i m) (j₀ n))
  rw [mul_assoc, ← this, hg, mul_left_comm, ← hc, fix, inv_smul_smul, hg, one_mul]

end MainClauses.AnabelianReciprocity.ProP.Dyadic.Nodes.Invariants
