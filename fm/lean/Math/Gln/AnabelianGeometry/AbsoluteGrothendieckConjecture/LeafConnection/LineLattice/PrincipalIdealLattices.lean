import Mathlib

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.LineLattice
open Module
noncomputable section
variable {O K : Type} [CommRing O] [IsDomain O] [Field K]

theorem linearIndependent_field_of_subring (j : O →+* K) (hj : Function.Injective j) {R : ℕ} {ι : Type}
    (v : ι → Fin R → O) (hv : LinearIndependent O v) : LinearIndependent K (fun i r => j (v i r)) := by
  let _ : Algebra O K := j.toAlgebra
  have : FaithfulSMul O K := (faithfulSMul_iff_algebraMap_injective O K).2 hj
  exact (linearIndependent_algebraMap_comp_iff (R := O) (S := K) (v := v)).2 hv

theorem nn_ker_many {R f : ℕ} (A : Fin f → Fin R → O) :
    ∃ u : Fin (R - f) → Fin R → O, LinearIndependent O u ∧ ∀ i k, ∑ r, u i r * A k r = 0 := by
  classical
  let φ : (Fin R → O) →ₗ[O] (Fin f → O) := (Matrix.of A).mulVecLin
  have h1 := Submodule.finrank_quotient_add_finrank (LinearMap.ker φ)
  have h2 : finrank O (LinearMap.range φ) ≤ f := (Submodule.finrank_le _).trans (by simp)
  rw [φ.quotKerEquivRange.finrank_eq, finrank_fin_fun] at h1
  obtain ⟨u, hu⟩ := exists_linearIndependent_of_le_finrank (R := O) (M := LinearMap.ker φ) (n := R - f) (by omega)
  refine ⟨fun i => u i, hu.map' _ (Submodule.ker_subtype _), fun i k => ?_⟩
  have : ∑ r, A k r * (u i : Fin R → O) r = 0 := congrFun (LinearMap.mem_ker.1 (u i).2) k
  simpa only [mul_comm] using this

def nn_pi {R : ℕ} (d : Fin R → K) (r0 : Fin R) (t : K) : (Fin R → K) →ₗ[K] (Fin R → K) where
  toFun ψ i := d r0 * (t * ψ i) - t * ψ r0 * d i
  map_add' ψ φ := by funext i; simp only [Pi.add_apply]; ring
  map_smul' c ψ := by funext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

theorem nn_pi_ker {R : ℕ} {d : Fin R → K} {r0 : Fin R} {t : K} (hd : d r0 ≠ 0) (ht : t ≠ 0) {ψ : Fin R → K}
    (h : nn_pi d r0 t ψ = 0) : ψ ∈ Submodule.span K {d} := by
  refine Submodule.mem_span_singleton.2 ⟨ψ r0 / d r0, funext fun i => ?_⟩
  have h1 : d r0 * (t * ψ i) - t * ψ r0 * d i = 0 := congrFun h i
  have h2 : d r0 * ψ i - ψ r0 * d i = 0 := (mul_eq_zero.1 (by rw [← h1]; ring : t * _ = 0)).resolve_left ht
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp
  linear_combination -h2

theorem nn_pi_d {R : ℕ} (d : Fin R → K) (r0 : Fin R) (t : K) : nn_pi d r0 t d = 0 := by
  funext i
  change d r0 * (t * d i) - t * d r0 * d i = 0
  ring

theorem nn_basis [IsPrincipalIdealRing O] (j : O →+* K) (hj : Function.Injective j) {R : ℕ} (d : Fin R → O)
    (r0 : Fin R) (hd : d r0 ≠ 0) (t : K) (ht : t ≠ 0) (N : Set (Fin R → K)) (h0 : (0 : Fin R → K) ∈ N)
    (hadd : ∀ ψ ∈ N, ∀ φ ∈ N, ψ + φ ∈ N) (hsm : ∀ g : O, ∀ ψ ∈ N, j g • ψ ∈ N)
    (hO : ∀ ψ ∈ N, ∀ i, ∃ g : O, t * ψ i = j g) :
    ∃ (m : ℕ) (x : Fin m → Fin R → K), (∀ k, x k ∈ N) ∧
      LinearIndependent K (Fin.cons (fun i => j (d i)) x : Fin (m + 1) → Fin R → K) ∧
      ∀ ψ ∈ N, ∃ y : Fin m → O, ψ - ∑ k, j (y k) • x k ∈ Submodule.span K {fun i => j (d i)} := by
  classical
  set π := nn_pi (fun i => j (d i)) r0 t with hπ
  have hd' : (fun i => j (d i)) r0 ≠ 0 := fun h => hd (hj (by simpa using h))
  let P : Submodule O (Fin R → O) :=
    { carrier := {z | ∃ ψ ∈ N, π ψ = fun i => j (z i)}
      zero_mem' := ⟨0, h0, by funext i; simp⟩
      add_mem' := by
        rintro z z' ⟨ψ, hψ, e⟩ ⟨φ, hφ, e'⟩
        exact ⟨ψ + φ, hadd _ hψ _ hφ, by rw [map_add, e, e']; funext i; simp⟩
      smul_mem' := by
        rintro c z ⟨ψ, hψ, e⟩
        exact ⟨j c • ψ, hsm _ _ hψ, by rw [map_smul, e]; funext i; simp⟩ }
  obtain ⟨m, b⟩ := Submodule.basisOfPid (Pi.basisFun O (Fin R)) P
  have hb : ∀ k, ∃ ψ ∈ N, π ψ = fun i => j ((b k : Fin R → O) i) := fun k => (b k).2
  choose x hx ex using hb
  have hli : LinearIndependent K (π ∘ x) := by
    have := linearIndependent_field_of_subring j hj _ (b.linearIndependent.map' _ (Submodule.ker_subtype P))
    have e : (π ∘ x) = fun k i => j ((b k : Fin R → O) i) := funext ex
    rw [e]
    exact this
  refine ⟨m, x, hx, linearIndependent_finCons.2 ⟨hli.of_comp, fun h => ?_⟩, fun ψ hψ => ?_⟩
  · obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 h
    have h1 := congrArg π hc
    rw [hπ, nn_pi_d, ← hπ, map_sum] at h1
    simp only [map_smul] at h1
    have h2 := Fintype.linearIndependent_iff.1 hli c h1
    apply hd'
    rw [← hc]
    simp [h2]
  · choose g hg using hO ψ hψ
    have hz : (fun i => d r0 * g i - g r0 * d i) ∈ P := ⟨ψ, hψ, by
      funext i
      change j (d r0) * (t * ψ i) - t * ψ r0 * j (d i) = _
      rw [hg, hg]; simp⟩
    refine ⟨fun k => b.repr ⟨_, hz⟩ k, nn_pi_ker hd' ht ?_⟩
    rw [← hπ, map_sub, map_sum]
    simp only [map_smul, ex]
    funext i
    have h1 := congrArg (fun z : P => j ((z : Fin R → O) i)) (b.sum_repr ⟨_, hz⟩)
    simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, map_sum,
      map_mul] at h1
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, h1, Pi.zero_apply]
    change j (d r0) * (t * ψ i) - t * ψ r0 * j (d i) - _ = _
    rw [hg, hg]; simp

theorem nn_count (j : O →+* K) (hj : Function.Injective j) {R f n m : ℕ} (hR : R = n + f + 1)
    (ρ : Fin f → Fin R → O) (W : Submodule K (Fin R → K)) (hW : ∀ ψ, ψ ∈ W ↔ ∀ k, ∑ r, ψ r * j (ρ k r) = 0)
    (hrk : finrank K W = n + 1) (x : Fin (m + 1) → Fin R → K) (hx : ∀ k, x k ∈ W) (hli : LinearIndependent K x)
    (hsp : ∀ z : Fin R → O, (fun i => j (z i)) ∈ W → (fun i => j (z i)) ∈ Submodule.span K (Set.range x)) :
    m = n := by
  have h1 : finrank K (Submodule.span K (Set.range x)) = m + 1 := by simpa using finrank_span_eq_card hli
  have h2 := Submodule.finrank_mono (Submodule.span_le.2 (Set.range_subset_iff.2 hx) :
    Submodule.span K (Set.range x) ≤ W)
  obtain ⟨u, hu, hk⟩ := nn_ker_many ρ
  have h3 := finrank_span_eq_card (linearIndependent_field_of_subring j hj u hu)
  have h4 := Submodule.finrank_mono (Submodule.span_le.2 (Set.range_subset_iff.2 fun i => hsp (u i)
    ((hW _).2 fun k => by simpa using congrArg j (hk i k))) :
    Submodule.span K (Set.range fun i r => j (u i r)) ≤ Submodule.span K (Set.range x))
  rw [Fintype.card_fin] at h3
  omega

end
end AbsoluteGrothendieck.LeafAlmostInvariantDescent.LineLattice
