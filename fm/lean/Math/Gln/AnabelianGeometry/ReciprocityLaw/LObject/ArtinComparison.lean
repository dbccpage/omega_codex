import Gln.AnabelianGeometry.ReciprocityLaw.LObject.ArtinCochains

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LObject.Artin
open Matrix Function
open scoped RightActions

variable {G A B ι S k : Type} [Group G] [TopologicalSpace G] [Ring A] [Ring B] [Fintype ι] [Fintype S]
  [DecidableEq S] [NormedField k]

section pairing
variable (r : A →+* Matrix S S k) (m : ι → S → k) (u w : ι → A)

def pairing : S → k := ∑ i, m i ᵥ* r (u i)

@[simp] theorem pairing_add : pairing r m (u + w) = pairing r m u + pairing r m w := by
  simp [pairing, vecMul_add, Finset.sum_add_distrib]

@[simp] theorem pairing_sub : pairing r m (u - w) = pairing r m u - pairing r m w := by
  simp [pairing, vecMul_sub]

@[simp] theorem pairing_smul (t : A) : pairing r m (u <• t) = pairing r m u ᵥ* r t := by
  simp [pairing, sum_vecMul]

@[simp] theorem pairing_single [DecidableEq ι] (i : ι) (t : A) :
    pairing r m (Pi.single i t) = m i ᵥ* r t :=
  (Fintype.sum_eq_single i fun j hj => by simp [hj]).trans (by simp)

@[simp] theorem pairing_row (v : S → k) : pairing r (fun i => v ᵥ* r (w i)) u = v ᵥ* r (w ⬝ᵥ u) := by
  simp [pairing, dotProduct, vecMul_sum]

theorem pairing_mulVec (F : Matrix ι ι A) :
    pairing r m (F *ᵥ u) = pairing r (fun j => pairing r m (Fᵀ j)) u := by
  simp only [pairing, mulVec, dotProduct, map_sum, map_mul, vecMul_sum, sum_vecMul, vecMul_vecMul]
  exact Finset.sum_comm

def pairingLinear : (ι → S → k) →ₗ[k] S → k where
  toFun m := pairing r m u
  map_add' _ _ := by simp [pairing, add_vecMul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [pairing, smul_vecMul, Finset.smul_sum]

@[simp] theorem pairingLinear_apply : pairingLinear r u m = pairing r m u := rfl

variable [TopologicalSpace A] {r}

theorem continuous_pairing (hr : Continuous r) : Continuous (pairing r m) := by
  unfold pairing
  fun_prop

structure Comparison.Computes {γ : G → A} {x D : ι → A} (C : Comparison γ x D)
    (r : A →+* Matrix S S k) : Prop where
  injective : ∀ m m', pairing r m D = pairing r m' D →
    (∀ z, pairing r m (C.φ₁ z) = pairing r m' (C.φ₁ z)) → m = m'
  exists_one : ∀ (f : (Fin 2 → G) → S → k) v, IsCochain (r ∘ γ) f →
    (∀ z, cochainDifferential f z = v ᵥ* r (C.φ₂ z)) →
    ∃ m, pairing r m D = v ∧ ∀ z, pairing r m (C.φ₁ z) = f z
  exists_two : ∀ f : (Fin 3 → G) → S → k, IsCochain (r ∘ γ) f → (∀ z, cochainDifferential f z = 0) →
    ∃ (v : S → k) (b : (Fin 2 → G) → S → k), IsCochain (r ∘ γ) b ∧
      ∀ z, cochainDifferential b z = f z - v ᵥ* r (C.φ₂ z)

end pairing

namespace Comparison
variable [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] {ℓ : ℕ} [Fact ℓ.Prime]
  {π : CompletedGroupRing ℓ G →+* B} {x D : ι → CompletedGroupRing ℓ G} {s : ι → G}
  (C : Comparison (CompletedGroupRing.of ℓ) x D)

include C in
theorem exists_retraction (h : IsExact π x D) (hx : ∀ i, x i = CompletedGroupRing.of ℓ (s i) - 1) :
    ∃ τ : (ι → CompletedGroupRing ℓ G) →ₜ+ CompletedGroupRing ℓ G,
      ∀ t : CompletedGroupRing ℓ G, τ (D <• t) = t := by
  classical
  obtain ⟨σ, hσ⟩ : ∃ σ : CompletedGroupRing ℓ G →ₜ+ (ι → CompletedGroupRing ℓ G),
      ∀ g, σ (CompletedGroupRing.of ℓ g) = C.φ₁ ![1, g] := by
    have := nonarchimedean_of_profinite (ι → CompletedGroupRing ℓ G)
    let _ := IsTopologicalAddGroup.rightUniformSpace (ι → CompletedGroupRing ℓ G)
    have := isUniformAddGroup_of_addCommGroup (G := ι → CompletedGroupRing ℓ G)
    exact exists_integral ℓ (f := fun g => C.φ₁ ![1, g]) (C.cochain₁.continuous.comp (by fun_prop))
  have split : ∀ u, x ⬝ᵥ σ (x ⬝ᵥ u) = x ⬝ᵥ u :=
    pi_additive_ext (by fun_prop) (by fun_prop) (by simp) (by simp) fun i g => by
      simp [hx, sub_mul, ← map_mul, hσ, C.comm₁]
  obtain ⟨τ, hc, hτ⟩ := exists_continuous_preimage h (f := fun u => u - σ (x ⬝ᵥ u)) (by fun_prop)
    (by simp [split])
  exact ⟨⟨.mk' τ fun u w => column_injective h (by simp [add_smul, hτ, add_sub_add_comm]), hc⟩,
    fun t => column_injective h ((hτ _).trans (by simp [row_column h]))⟩

variable [IsUltrametricDist k] [CompleteSpace k] [Module ℤ_[ℓ] k] [ContinuousSMul ℤ_[ℓ] k]
  {r : CompletedGroupRing ℓ G →+* Matrix S S k}

omit [DecidableEq S] in
theorem exists_functional {f : (Fin 2 → G) → S → k} (hf : Continuous f)
    (h : ∀ z, cochainDifferential f z = 0) :
    ∃ L : CompletedGroupRing ℓ G →ₜ+ (S → k), ∀ z, L (x ⬝ᵥ C.φ₁ z) = f z := by
  obtain ⟨b, hc, hb⟩ := exists_primitive hf h
  obtain ⟨L, hL⟩ := exists_integral ℓ (f := fun g => b fun _ => g) (by fun_prop)
  refine ⟨L, fun z => ?_⟩
  rw [C.comm₁, map_sub, hL, hL, ← hb, ← differential_apply_zero fun g => b fun _ => g]
  congr! 4 with y j
  rw [Fin.fin_one_eq_zero j]

theorem exists_two (h : IsExact π x D) (hx : ∀ i, x i = CompletedGroupRing.of ℓ (s i) - 1)
    (hr : Continuous r) (f : (Fin 3 → G) → S → k) (hf : IsCochain (r ∘ CompletedGroupRing.of ℓ) f)
    (hd : ∀ z, cochainDifferential f z = 0) :
    ∃ (v : S → k) (b : (Fin 2 → G) → S → k), IsCochain (r ∘ CompletedGroupRing.of ℓ) b ∧
      ∀ z, cochainDifferential b z = f z - v ᵥ* r (C.φ₂ z) := by
  classical
  have := C.cochain₁.continuous
  obtain ⟨b, hc, hb⟩ := exists_primitive hf.continuous hd
  obtain ⟨I, hI⟩ := exists_pi_integral ℓ (fun i g => b fun j => ![1, s i] j * g) (by fun_prop)
  choose L hL using fun g => C.exists_functional
    (f := fun z => b (fun j => z j * g) - b z ᵥ* r (CompletedGroupRing.of ℓ g)) (by fun_prop) fun z => by
      rw [differential_sub, differential_comp (· * g), differential_map (· ᵥ* r _) (add_vecMul _), hb, hb]
      exact sub_eq_zero.2 (hf.equivariant z g)
  have defect (g) : ∀ u, I (u <• CompletedGroupRing.of ℓ g) =
      I u ᵥ* r (CompletedGroupRing.of ℓ g) + L g (x ⬝ᵥ u) := by
    refine pi_additive_ext (by fun_prop) (by fun_prop) (by simp)
      (by simp [add_vecMul, add_add_add_comm]) fun i y => ?_
    have : x ⬝ᵥ Pi.single i (CompletedGroupRing.of ℓ y) = x ⬝ᵥ C.φ₁ fun j => ![1, s i] j * y := by
      simp [C.comm₁, hx, sub_mul]
    rw [this, hL, ← Pi.single_smul', op_smul_eq_mul, ← map_mul, hI, hI]
    simp [mul_assoc]
  have top : ∀ t, I (D <• t) = I D ᵥ* r t :=
    additive_ext (by fun_prop) (by fun_prop) (by simp [add_smul]) (by simp [vecMul_add])
      (by simp [defect, row_column h])
  refine ⟨I D, fun z => b z - I (C.φ₁ z), ⟨by fun_prop, fun z g => ?_⟩, fun z => ?_⟩
  · simp only [C.cochain₁.equivariant, defect, hL, op_smul_eq_vecMul, MulOpposite.unop_op, sub_vecMul,
      Function.comp_apply]
    abel
  · rw [differential_sub, hb, differential_map I (map_add I), C.comm₂, top]

theorem computes (h : IsExact π x D) (hx : ∀ i, x i = CompletedGroupRing.of ℓ (s i) - 1)
    (hr : Continuous r) : C.Computes r := by
  classical
  choose t ht using fun i => (dotProduct_eq_zero_iff h (u := Pi.single i 1 - C.φ₁ ![1, s i])).1
    (by simp [C.comm₁, hx])
  simp only [eq_sub_iff_add_eq] at ht
  refine ⟨fun m m' hD hφ => funext fun i => ?_, fun f v hf hd => ?_, C.exists_two h hx hr⟩
  · have : pairing r m (Pi.single i 1) = pairing r m' (Pi.single i 1) := by
      simp only [← ht, pairing_add, pairing_smul, hD, hφ]
    simpa using this
  have := C.cochain₁.continuous
  have := hf.continuous
  obtain ⟨τ, hτ⟩ := C.exists_retraction h hx
  obtain ⟨L, hL⟩ := C.exists_functional (f := fun z => f z - v ᵥ* r (τ (C.φ₁ z))) (by fun_prop)
    fun z => by
      rw [differential_sub, differential_map (fun u => v ᵥ* r (τ u)) (by simp [vecMul_add]), C.comm₂,
        hτ, hd, sub_self]
  let m (i) := v ᵥ* r (t i) + f ![1, s i]
  have key : ∀ u, pairing r m u = L (x ⬝ᵥ u) + v ᵥ* r (τ u) := by
    refine pi_additive_ext (continuous_pairing m hr) (by fun_prop) (by simp)
      (by simp [vecMul_add, add_add_add_comm]) fun i g => ?_
    have : Pi.single i (CompletedGroupRing.of ℓ g) =
        D <• (t i * CompletedGroupRing.of ℓ g) + C.φ₁ fun j => ![1, s i] j * g := by
      rw [C.cochain₁.equivariant, op_smul_mul, ← smul_add, ht, ← Pi.single_smul', op_smul_eq_mul,
        one_mul]
    rw [pairing_single, this, map_add τ, hτ]
    simp [m, row_column h, hL, hf.equivariant, add_vecMul, vecMul_add, add_comm]
  exact ⟨m, by simpa [row_column h, show τ D = 1 by simpa using hτ 1] using key D, by simp [key, hL]⟩

end Comparison
end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LObject.Artin
