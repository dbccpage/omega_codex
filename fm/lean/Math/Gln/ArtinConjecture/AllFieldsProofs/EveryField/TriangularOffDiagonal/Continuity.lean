import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Cochains.ContinuousCocycles
set_option autoImplicit false
set_option maxSynthPendingDepth 3
open Topology Filter
namespace ArtinAllFieldsProofs.TriangularFamilyFilling
variable {A : Type} [CommRing A] {T : Type} [TopologicalSpace T]

theorem isCont_iff {h : T → A} :
    ArtinSoluble.IsCont A h ↔ ∀ (n : ℕ) (t : T), ∀ᶠ t' in 𝓝 t, h t' - h t ∈ Ring.jacobson A ^ n := by
  constructor
  · rintro ⟨N, -, -, hc⟩ n t
    filter_upwards [hc n t] with s hs
    have : Ring.jacobson A ^ n • N ≤ Ring.jacobson A ^ n := by
      rw [Ideal.smul_eq_mul]; exact Ideal.mul_le_left (I := Ring.jacobson A ^ n) (J := N)
    exact this hs
  · intro hc
    refine ⟨(⊤ : Submodule A A), Module.Finite.fg_top (R := A) (M := A), fun _ => Submodule.mem_top, fun n t => ?_⟩
    filter_upwards [hc n t] with s hs
    rw [Ideal.smul_eq_mul, Ideal.mul_top]; exact hs

theorem isCont_mul {f g : T → A} (hf : ArtinSoluble.IsCont A f) (hg : ArtinSoluble.IsCont A g) :
    ArtinSoluble.IsCont A (fun t => f t * g t) := by
  rw [isCont_iff] at *
  intro n t
  filter_upwards [hf n t, hg n t] with s a b
  have : f s * g s - f t * g t = f s * (g s - g t) + (f s - f t) * g t := by ring
  rw [this]
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ b) (Ideal.mul_mem_right _ _ a)

theorem isCont_const (c : A) : ArtinSoluble.IsCont A (fun _ : T => c) := ArtinSoluble.IsCont.const c

theorem isCont_add {f g : T → A} (hf : ArtinSoluble.IsCont A f) (hg : ArtinSoluble.IsCont A g) :
    ArtinSoluble.IsCont A (fun t => f t + g t) := hf.add hg

theorem isCont_neg {f : T → A} (hf : ArtinSoluble.IsCont A f) : ArtinSoluble.IsCont A (fun t => - f t) := by
  simpa using isCont_mul (isCont_const (-1)) hf

theorem isCont_sub {f g : T → A} (hf : ArtinSoluble.IsCont A f) (hg : ArtinSoluble.IsCont A g) :
    ArtinSoluble.IsCont A (fun t => f t - g t) := by
  simpa [sub_eq_add_neg] using isCont_add hf (isCont_neg hg)

theorem isCont_const_mul (c : A) {f : T → A} (hf : ArtinSoluble.IsCont A f) : ArtinSoluble.IsCont A (fun t => c * f t) :=
  isCont_mul (isCont_const c) hf

theorem isCont_sum {ι : Type} (s : Finset ι) {f : ι → T → A} (hf : ∀ i ∈ s, ArtinSoluble.IsCont A (f i)) :
    ArtinSoluble.IsCont A (fun t => ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isCont_const (0 : A)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact isCont_add (hf a (Finset.mem_insert_self a s)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem isCont_comp {T' : Type} [TopologicalSpace T'] {h : T → A} (hh : ArtinSoluble.IsCont A h) {f : T' → T}
    (hf : Continuous f) : ArtinSoluble.IsCont A (fun t => h (f t)) := hh.comp hf

theorem isCont_map {B : Type} [CommRing B] (φ : A →+* B)
    (hφ : ∀ a ∈ Ring.jacobson A, φ a ∈ Ring.jacobson B) {h : T → A} (hh : ArtinSoluble.IsCont A h) :
    ArtinSoluble.IsCont B (fun t => φ (h t)) := by
  rw [isCont_iff] at *
  intro n t
  filter_upwards [hh n t] with s a
  rw [← map_sub]
  have h1 : Ideal.map φ (Ring.jacobson A) ≤ Ring.jacobson B := Ideal.map_le_iff_le_comap.2 hφ
  have h2 : Ideal.map φ (Ring.jacobson A ^ n) ≤ Ring.jacobson B ^ n := by
    rw [Ideal.map_pow]; exact Ideal.pow_right_mono h1 n
  exact h2 (Ideal.mem_map_of_mem φ a)

theorem isCont_of_mul_left [IsNoetherianRing A] [IsDomain A] {π : A} (hπ : π ≠ 0) {f q : T → A}
    (hf : ArtinSoluble.IsCont A f) (hq : ∀ t, f t = π * q t) : ArtinSoluble.IsCont A q := by
  obtain ⟨k, hk⟩ := Ideal.exists_pow_inf_eq_pow_smul (Ring.jacobson A) (M := A) (Ideal.span {π})
  rw [isCont_iff] at *
  intro n t
  filter_upwards [hf (n + k) t] with s hs
  have hmem : f s - f t ∈ (Ring.jacobson A ^ (n + k) • (⊤ : Submodule A A)) ⊓ Ideal.span {π} := by
    refine ⟨?_, ?_⟩
    · show f s - f t ∈ Ring.jacobson A ^ (n + k) • (⊤ : Submodule A A)
      rw [Ideal.smul_eq_mul, Ideal.mul_top]; exact hs
    · show f s - f t ∈ Ideal.span {π}
      rw [hq s, hq t, ← mul_sub]; exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self π)
  rw [hk (n + k) (by omega), Nat.add_sub_cancel] at hmem
  have hle : Ring.jacobson A ^ n • ((Ring.jacobson A ^ k • (⊤ : Submodule A A)) ⊓ Ideal.span {π}) ≤
      Ring.jacobson A ^ n * Ideal.span {π} := by
    rw [Ideal.smul_eq_mul]; exact Ideal.mul_mono_right inf_le_right
  obtain ⟨z, hz, hzπ⟩ := Ideal.mem_mul_span_singleton.1 (hle hmem)
  rw [hq s, hq t, ← mul_sub, mul_comm z] at hzπ
  have := mul_left_cancel₀ hπ hzπ
  rw [← this]; exact hz

variable {n : ℕ}

theorem isCont_entry {x : T → Matrix (Fin (n + 1)) (Fin (n + 1)) A} (hx : ArtinSoluble.IsCont A x) (i k : Fin (n + 1)) :
    ArtinSoluble.IsCont A (fun t => x t i k) := by
  simpa using hx.map (Matrix.entryLinearMap A A i k)

theorem isCont_of_entries {x : T → Matrix (Fin (n + 1)) (Fin (n + 1)) A}
    (hx : ∀ i k, ArtinSoluble.IsCont A (fun t => x t i k)) : ArtinSoluble.IsCont A x := by
  refine ⟨(⊤ : Submodule A (Matrix (Fin (n + 1)) (Fin (n + 1)) A)), Module.Finite.fg_top (R := A) (M := Matrix (Fin (n + 1)) (Fin (n + 1)) A), fun _ => Submodule.mem_top, fun m t => ?_⟩
  have h3 : ∀ᶠ s in 𝓝 t, ∀ i k, x s i k - x t i k ∈ Ring.jacobson A ^ m := by
    simp only [Filter.eventually_all]; exact fun i k => isCont_iff.1 (hx i k) m t
  filter_upwards [h3] with s hs
  rw [Matrix.matrix_eq_sum_single (x s - x t)]
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun k _ => ?_
  have : Matrix.single i k ((x s - x t) i k) = ((x s - x t) i k) • Matrix.single i k (1 : A) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [this]
  exact Submodule.smul_mem_smul (by simpa [Matrix.sub_apply] using hs i k) Submodule.mem_top

end ArtinAllFieldsProofs.TriangularFamilyFilling
