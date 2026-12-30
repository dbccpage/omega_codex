import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.SenOperatorWeights.LeafAutomorphism.SeriesAutomorphism

namespace AbsoluteGrothendieck.TM.OpenSubgroupModule.LeafAutomorphism
open AbsoluteGrothendieck.OpenSubgroupModule
open Matrix
noncomputable section
set_option autoImplicit false
variable {A K : Type} [CommRing A] [Field K] {R : ℕ} (φ : A →+* K) (θ : A → A) (g : K →+* K)
  (hθ : ∀ x, φ (θ x) = g (φ x)) (J J' : Matrix (Fin R) (Fin R) A) (hJ : J * J' = 1)
include hθ hJ

theorem rowMap_differential (d : Fin R → A) (hd : ∀ r, ∑ l, d l * J l r = θ (d r)) (r : Fin R) :
    ∑ l, g (φ (d l)) * φ (J' l r) = φ (d r) := by
  have e : vecMul (vecMul d J) J' r = d r := by rw [vecMul_vecMul, hJ, vecMul_one]
  rw [← e]
  simp only [← hθ, ← hd, ← map_mul, ← map_sum]
  rfl

theorem rowMap_annihilates_relations_iff {f : ℕ} (ρ : Fin f → Fin R → A)
    (hρ : Submodule.span A (Set.range fun k => J.mulVec fun r => θ (ρ k r)) =
      Submodule.span A (Set.range fun k r => ρ k r)) (ψ : Fin R → K) :
    (∀ k, ∑ r, (∑ l, g (ψ l) * φ (J' l r)) * φ (ρ k r) = 0) ↔ ∀ k, ∑ r, ψ r * φ (ρ k r) = 0 := by
  have hJ' : J'.map φ * J.map φ = 1 := by
    rw [← Matrix.map_mul, mul_eq_one_comm.1 hJ, Matrix.map_one _ (map_zero φ) (map_one φ)]
  let S : Submodule A (Fin R → A) :=
    { carrier := {v | ∑ r, (∑ l, g (ψ l) * φ (J' l r)) * φ (v r) = 0}
      add_mem' := fun {u v} hu hv => by
        simp only [Set.mem_setOf_eq, Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib] at hu hv ⊢
        rw [hu, hv, add_zero]
      zero_mem' := by simp
      smul_mem' := fun c v hv => by
        simp only [Set.mem_setOf_eq, Pi.smul_apply, smul_eq_mul, map_mul, mul_left_comm _ (φ c)] at hv ⊢
        rw [← Finset.mul_sum, hv, mul_zero] }
  have e : ∀ v : Fin R → A, ∑ r, (∑ l, g (ψ l) * φ (J' l r)) * φ (J.mulVec (fun r => θ (v r)) r) =
      g (∑ r, ψ r * φ (v r)) := fun v => by
    have e1 : (vecMul (g ∘ ψ) (J'.map φ)) ⬝ᵥ (J.map φ).mulVec (φ ∘ fun r => θ (v r)) =
        (g ∘ ψ) ⬝ᵥ (φ ∘ fun r => θ (v r)) := by
      rw [dotProduct_mulVec, vecMul_vecMul, hJ', vecMul_one]
    simp only [RingHom.map_mulVec, map_sum, map_mul, ← hθ]
    exact e1
  have h1 : (∀ k, (fun r => ρ k r) ∈ S) ↔ ∀ k, (J.mulVec fun r => θ (ρ k r)) ∈ S := by
    rw [← Set.forall_mem_range (f := fun k r => ρ k r) (p := fun v => v ∈ S),
      ← Set.forall_mem_range (f := fun k => J.mulVec fun r => θ (ρ k r)) (p := fun v => v ∈ S)]
    exact (Submodule.span_le (p := S)).symm.trans (hρ ▸ Submodule.span_le)
  refine h1.trans (forall_congr' fun k => ?_)
  change ∑ r, (∑ l, g (ψ l) * φ (J' l r)) * φ (J.mulVec (fun r => θ (ρ k r)) r) = 0 ↔ _
  rw [e, map_eq_zero]

theorem rowMap_connection_defect (d : Fin R → A) (hd : ∀ r, ∑ l, d l * J l r = θ (d r)) (hd0 : (fun r => φ (d r)) ≠ 0)
    (D : A → A) (E : K → K) (hD : ∀ x, φ (D x) = E (φ x))
    (hsum : ∀ f : Fin R → K, E (∑ j, f j) = ∑ j, E (f j)) (h0 : E 0 = 0) (h1 : E 1 = 0)
    (hmul : ∀ x y, E (x * y) = E x * y + x * E y) (hg : ∀ x, E (g x) = g (E x))
    (T : Matrix (Fin R) (Fin R) A) (l : A)
    (hT : ∀ z : Fin R → A, ∑ r, z r * θ (d r) = 0 → (J.map D + T * J - J * T.map θ).mulVec z = l • J.mulVec z)
    (ψ : Fin R → K) : ∃ c : K, c • (fun r => φ (d r)) =
      (fun r => E (∑ k, g (ψ k) * φ (J' k r)) - ∑ j, (∑ k, g (ψ k) * φ (J' k j)) * φ (T j r)) -
      (fun r => ∑ k, g (E (ψ k) - ∑ j, ψ j * φ (T j k)) * φ (J' k r)) -
      (-φ l) • fun r => ∑ k, g (ψ k) * φ (J' k r) := by
  have hJK : J.map φ * J'.map φ = 1 := by
    rw [← Matrix.map_mul, hJ, Matrix.map_one _ (map_zero φ) (map_one φ)]
  have key := key_theta_defect_under_twist E hsum h0 h1 hmul g hg (J.map φ) (J'.map φ) (T.map φ) hJK (-φ l) ψ
  obtain ⟨N, hN⟩ : ∃ N, N = J.map D + T * J - J * T.map θ - l • J := ⟨_, rfl⟩
  have hNK : (J.map φ).map E + T.map φ * J.map φ - J.map φ * (T.map φ).map g + (-φ l) • J.map φ = N.map φ := by
    ext i j
    simp only [hN, Matrix.add_apply, Matrix.sub_apply, Matrix.map_apply, Matrix.mul_apply, Matrix.smul_apply,
      smul_eq_mul, map_add, map_sub, map_sum, map_mul, hD, hθ]
    ring
  have hN1 : ∀ i j k, N k j * θ (d i) = N k i * θ (d j) := fun i j k => by
    have hz : N.mulVec (Pi.single j (θ (d i)) - Pi.single i (θ (d j))) = 0 := by
      rw [hN, sub_mulVec, smul_mulVec, hT, sub_self]
      simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Pi.single_apply, ite_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
      ring
    have := congrFun hz k
    rw [mulVec_sub, mulVec_single, mulVec_single] at this
    simpa [sub_eq_zero, mul_comm] using this
  have hd1 : (fun r => g (φ (d r))) ≠ 0 := fun h => hd0 (funext fun r => (map_eq_zero g).1 (congrFun h r))
  obtain ⟨c, hc⟩ := exists_eq_smul_of_cross_mul_eq (fun r => g (φ (d r))) (vecMul (vecMul (g ∘ ψ) (J'.map φ)) (N.map φ)) hd1 fun i j => by
    simp only [vecMul, dotProduct, Matrix.map_apply, Finset.sum_mul, mul_assoc, ← hθ, ← map_mul, hN1 i j]
  have hm : vecMul (fun r => g (φ (d r))) (J'.map φ) = fun r => φ (d r) :=
    funext fun r => rowMap_differential φ θ g hθ J J' hJ d hd r
  rw [hNK, hc, smul_vecMul, hm, ← neg_smul] at key
  exact ⟨-c, key.symm⟩

end
end AbsoluteGrothendieck.TM.OpenSubgroupModule.LeafAutomorphism
