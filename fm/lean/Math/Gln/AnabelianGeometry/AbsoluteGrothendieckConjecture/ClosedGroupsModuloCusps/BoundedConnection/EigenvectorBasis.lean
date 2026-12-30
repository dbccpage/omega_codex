import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SplittingStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.BoundedConnection.Seminorms

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.BoundedConnection
open Finset Matrix

theorem bounded_connection_eigenbasis_holds : C3_Cut := by
  classical
  intro q la c hc
  obtain ⟨C0, hC0, low⟩ := seminorm_sum_le_mul_seminorm_map (3 * |la|) c (by positivity) hc q
  obtain ⟨C, hC, up⟩ := seminorm_sum_le_mul_seminorm_add (3 * |la|) C0 (by positivity) hC0 q
  refine ⟨C, fun Ψ _ _ k D A ε x S hD hla hA hx _ hε hS hc a => ?_⟩
  rcases S.eq_empty_or_nonempty with rfl | ⟨i0, h0⟩
  · simpa using mul_nonneg hC (norm_nonneg _)
  let N : (Fin k → Ψ) →+ (Fin k → Ψ) :=
    { toFun := fun v i => D (v i) + (A *ᵥ v) i - x i0 * v i
      map_zero' := by funext i; simp
      map_add' := fun v w => by funext i; simp only [Pi.add_apply, map_add, Matrix.mulVec_add]; ring }
  have hN : ∀ j (t : Ψ), N (t • ε j) = (D t + (x j - x i0) * t) • ε j := fun j t => by
    funext i
    have := hε j i
    change D (t * ε j i) + (A *ᵥ (t • ε j)) i - x i0 * (t * ε j i) = _ * ε j i
    rw [hD, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    linear_combination t * this
  have hD1 : D 1 = 0 := by
    have := hD 1 1
    simpa using this
  have H : boundedOperatorSeminorm Ψ N (3 * |la|) fun v => ‖v‖ := by
    refine ⟨fun v => norm_nonneg v, norm_add_le, fun t v => norm_smul_le t v, fun v => ?_⟩
    have hb : 0 ≤ |la| * ‖v‖ := by positivity
    have hv : ∀ (y : Ψ) i, ‖y‖ ≤ la → ‖y * v i‖ ≤ |la| * ‖v‖ := fun y i hy => by
      rw [norm_mul]
      exact mul_le_mul (hy.trans (le_abs_self la)) (norm_le_pi_norm v i) (norm_nonneg _) (abs_nonneg _)
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    have h1 : ‖D (v i)‖ ≤ |la| * ‖v‖ := (hla _).trans
      (mul_le_mul (le_abs_self la) (norm_le_pi_norm v i) (norm_nonneg _) (abs_nonneg _))
    have h2 : ‖(A *ᵥ v) i‖ ≤ |la| * ‖v‖ :=
      IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (s := Finset.univ) hb fun l _ => hv _ l (hA i l)
    have h3 := hv _ i (hx i0)
    have h4 := norm_sub_le (D (v i) + (A *ᵥ v) i) (x i0 * v i)
    have h5 := norm_add_le (D (v i)) ((A *ᵥ v) i)
    change ‖D (v i) + (A *ᵥ v) i - x i0 * v i‖ ≤ _
    linarith
  have := up Ψ _ N _ ε S (∑ j ∈ Sᶜ, a j • ε j) (by simpa using S.card_le_univ)
    (fun j hj => ⟨by simpa [hD1, hS j hj i0 h0] using hN j 1, fun t => ⟨_, hN j t⟩⟩)
    (fun ν Hν t => by
      simp only [Finset.smul_sum, smul_smul]
      exact low Ψ _ N _ ε Sᶜ (by simpa using Sᶜ.card_le_univ)
        (fun j hj s => ⟨_, hN j s, hc i0 h0 j (Finset.mem_compl.1 hj) s⟩) ν Hν _) _ H a
  rwa [Finset.sum_add_sum_compl] at this

end AbsoluteGrothendieck.ClosedSurfaceClasses.BoundedConnection
