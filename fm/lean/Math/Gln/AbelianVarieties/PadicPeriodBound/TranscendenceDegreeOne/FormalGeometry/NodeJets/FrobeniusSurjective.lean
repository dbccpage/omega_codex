import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.FormalGeometry.NodeJets.PerfectFiniteQuotient

open Matrix Classical
noncomputable section
namespace TranscendenceDegreeOne.E.GO
variable {S R F β I : Type} [CommRing S] [CommRing R] [CommRing F] [Fintype β] [DecidableEq β] [Fintype I] [DecidableEq I]
  {G : Type} [Fintype G] {d : ℕ} (up : R →+* F) (M : S →+* Matrix β β F) (u : β → F) (T : Subring S) (b : G → S) (a : S) (e : β ≃ G × Fin d)
  (hu : ∀ x, M (b (e x).1 * a ^ ((e x).2 : ℕ)) *ᵥ u = Pi.single x 1) (reg : ∀ t ∈ T, ∃ c : Fin d → R, M t = ∑ k, up (c k) • M (a ^ (k : ℕ)))
include hu

theorem col {t} {c : Fin d → R} (h : M t = ∑ k, up (c k) • M (a ^ (k : ℕ))) (σ) : M (t * b σ) *ᵥ u = ∑ k, up (c k) • Pi.single (e.symm (σ, k)) 1 := by
  rw [map_mul, h, Finset.sum_mul, sum_mulVec]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_mul_assoc, smul_mulVec, ← map_mul, ← hu, e.apply_symm_apply, mul_comm]
include reg
theorem intg {f} {t : G → S} (m : ∀ σ, t σ ∈ T) (h : f = ∑ σ, t σ * b σ) : ∃ c : β → R, M f *ᵥ u = up ∘ c := by
  choose c hc using fun σ => reg _ (m σ)
  refine ⟨∑ σ, ∑ k, c σ k • Pi.single (e.symm (σ, k)) 1, funext fun x => ?_⟩
  simp only [h, map_sum, sum_mulVec, col up M u b a e hu (hc _)]
  simp [Finset.sum_apply, Pi.single_apply, apply_ite up]
theorem ext' (ha : a ∈ T) {n : S} (hn : n ∈ T) (un : IsUnit (M n)) (gen : ∀ f, ∃ t : G → S, (∀ σ, t σ ∈ T) ∧ n * f = ∑ σ, t σ * b σ)
    (τ : S →+ S) (l : ∀ t ∈ T, ∀ f, τ (t * f) = t * τ f) : ∃ D : Matrix β β F, ∀ f, D *ᵥ (M f *ᵥ u) = M (τ f) *ᵥ u := by
  let D : Matrix β β F := of fun y x => (M (τ (b (e x).1 * a ^ ((e x).2 : ℕ))) *ᵥ u) y
  have k : ∀ t ∈ T, ∀ σ, D *ᵥ (M (t * b σ) *ᵥ u) = M (τ (t * b σ)) *ᵥ u := fun t m σ => by
    obtain ⟨c, hc⟩ := reg t m
    rw [col up M u b a e hu hc, l t m, map_mul, hc, Finset.sum_mul, sum_mulVec, mulVec_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mulVec_smul, smul_mul_assoc, smul_mulVec, mulVec_single_one, ← map_mul, ← l _ (pow_mem ha _), mul_comm]
    congr 1; ext y; simp [D]
  have c : D * M n = M n * D := Matrix.ext fun y x => by
    have := congrFun (k _ (mul_mem hn (pow_mem ha (e x).2)) (e x).1) y
    rwa [mul_assoc, mul_comm (a ^ _), l n hn, map_mul M n, map_mul M n, ← mulVec_mulVec, ← mulVec_mulVec, hu, mulVec_mulVec, mulVec_single_one] at this
  refine ⟨D, fun f => mulVec_injective_of_isUnit un ?_⟩
  obtain ⟨t, m, h⟩ := gen f
  show M n *ᵥ _ = M n *ᵥ _
  rw [mulVec_mulVec, ← c, mulVec_mulVec, mul_assoc, mulVec_mulVec, ← map_mul, ← map_mul, ← l n hn, h, ← mulVec_mulVec]
  simp only [map_sum, sum_mulVec, mulVec_sum, k _ (m _)]
theorem exists_coordinates_mulVec [Nonempty G] (ha : a ∈ T) {n : S} (hn : n ∈ T) (un : IsUnit (M n)) (gen : ∀ f, ∃ t : G → S, (∀ σ, t σ ∈ T) ∧ n * f = ∑ σ, t σ * b σ)
    (x : I → S) (τ : I → S →+ S) (l : ∀ i, ∀ t ∈ T, ∀ f, τ i (t * f) = t * τ i f) (m : ∀ i f, τ i f ∈ T) 
    (N : ℕ) (w : R) (hw : up w * N = 1) (s : ∀ f, ∑ i, x i * τ i f = N • f) :
    ∃ (g : I × Fin d → S) (C : Matrix (I × Fin d) β F), ∀ f, (∃ c, C *ᵥ (M f *ᵥ u) = up ∘ c) ∧ ∑ i, (C *ᵥ (M f *ᵥ u)) i • M (g i) *ᵥ u = M f *ᵥ u := by
  obtain ⟨σ⟩ := ‹Nonempty G›
  choose D hD using fun i => ext' up M u T b a e hu reg ha hn un gen ((AddMonoidHom.mulRight (b σ)).comp (τ i)) fun t h f => by simp [l i t h, mul_assoc]
  refine ⟨fun i => x i.1 * a ^ (i.2 : ℕ), up w • of fun i => D i.1 (e.symm (σ, i.2)), fun f => ?_⟩
  choose c hc using fun i => reg _ (m i f)
  have k : (of fun i : I × Fin d => D i.1 (e.symm (σ, i.2))) *ᵥ (M f *ᵥ u) = up ∘ fun i => c i.1 i.2 := funext fun i =>
    (congrFun ((hD i.1 f).trans (col up M u b a e hu (hc i.1) σ)) _).trans (by simp [Finset.sum_apply, Pi.single_apply])
  rw [smul_mulVec]
  refine ⟨⟨fun i => w * c i.1 i.2, by rw [k]; exact funext fun _ => (map_mul up _ _).symm⟩, ?_⟩
  have t : M f *ᵥ u = up w • (M (N • f) *ᵥ u) := by rw [map_nsmul, smul_mulVec, ← Nat.cast_smul_eq_nsmul F, smul_smul, hw, one_smul]
  conv_rhs => rw [t, ← s f]
  simp only [Pi.smul_apply, smul_assoc, ← Finset.smul_sum]
  congr 1
  simp only [k, map_sum, map_mul, hc, Finset.mul_sum, sum_mulVec, mul_smul_comm, smul_mulVec, Fintype.sum_prod_type, Function.comp]
omit hu reg

theorem onto {A : Type} [CommRing A] (p : ℕ) [Fact p.Prime] [CharP A p] (π : S →+* A) (Γ : Subgroup (S ≃+* S)) [Fintype Γ] (s : Finset (S × S))
    (w : S) (h : ∀ σ : Γ, π (w * ∑ x ∈ s, x.1 * σ.1 x.2) = if σ = 1 then 1 else 0) (t : ∀ f, π (∑ σ : Γ, σ.1 f) ∈ (frobenius A p).range) (f) : π f ∈ (frobenius A p).range := by
  have k : ∀ σ : Γ, ∑ x ∈ s, (π w * π x.1) ^ p * π (σ.1 x.2) ^ p = if σ = 1 then 1 else 0 := fun σ => by
    have := congrArg (frobenius A p) (h σ)
    rw [apply_ite (frobenius A p), map_one, map_zero, Finset.mul_sum, map_sum, map_sum] at this
    simpa [frobenius_def, mul_pow, mul_assoc] using this
  have : π f = ∑ x ∈ s, (π w * π x.1) ^ p * π (∑ σ : Γ, σ.1 (x.2 ^ p * f)) := by
    simp only [map_sum, map_mul, map_pow, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp [← Finset.sum_mul, k]
  exact this ▸ sum_mem fun x _ => mul_mem ⟨_, rfl⟩ (t _)

end TranscendenceDegreeOne.E.GO
