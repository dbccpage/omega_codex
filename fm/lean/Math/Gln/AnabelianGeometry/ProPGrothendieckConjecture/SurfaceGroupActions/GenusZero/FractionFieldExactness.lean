import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusZero.ExactnessDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Arcs.KernelRank

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open Matrix Submodule ProPGrothendieck.SurfaceGroupOuterActions.B
theorem exact_iff_exists_minors_det_mul_ne_zero {A b S T : Type} [CommRing A] [IsDomain A] [Fintype b] {U : S → b → A} {F : T → b → A} (h : ∀ s t, F t ⬝ᵥ U s = 0) : IsExactOverFractionField U F ↔ ∃ (a c : ℕ) (u : Fin a → S) (i : Fin a → b)
    (j : Fin c → b) (t : Fin c → T), Fintype.card b = c + a ∧ (of fun k l => U (u l) (i k)).det * (of fun k l => F (t k) (j l)).det ≠ 0 := by
  classical
  let Φ : (b → A) →ₗ[A] T → A := (of F).mulVecLin
  have e : IsExactOverFractionField U F ↔ Φ.ker ≤ gcSat (span A (Set.range U)) := forall_congr' fun x => imp_congr_left funext_iff.symm
  have k : span A (Set.range U) ≤ Φ.ker := span_le.2 (Set.range_subset_iff.2 fun s => funext (h s))
  have r : Module.rank A (b → A) = Fintype.card b := rank_fun'
  have f : ∀ j t, Φ (Pi.single j 1) t = F t j := fun j t => by simp [Φ]
  rw [e]
  refine ⟨fun x => ?_, fun ⟨a, c, u, i, j, t, n, d⟩ => ?_⟩
  · have l := (Submodule.rank_le (span A (Set.range U))).trans_eq r
    obtain ⟨a, p⟩ := Cardinal.lt_aleph0.1 (l.trans_lt Cardinal.natCast_lt_aleph0)
    obtain ⟨c, n⟩ := Nat.exists_eq_add_of_le' (Nat.cast_le.1 (p.ge.trans l))
    obtain ⟨v, m, z⟩ := gc_pick p.ge
    obtain ⟨i, z⟩ := gc_minor_of z
    obtain ⟨w, t, q, y⟩ := (gc_fun (N := c) Φ k (by rw [r, n, Nat.cast_add]) p).1 (Set.range (Pi.basisFun A b)) (fun y _ => ⟨1, one_ne_zero, (Pi.basisFun A b).mem_span _⟩) x
    choose u m using m
    choose j q using q
    exact ⟨a, c, u, i, j, t, n, mul_ne_zero (by simpa only [m] using z) (by simpa only [← q, Pi.basisFun_apply, f] using y)⟩
  · obtain ⟨d, y⟩ := mul_ne_zero_iff.1 d
    refine gc_le_sat k ((Cardinal.add_nat_le_add_nat_iff c).1 ?_) (gc_le_rank (gc_minor.2 ⟨i, d⟩) fun l => subset_span ⟨_, rfl⟩)
    rw [add_comm, add_comm (a : Cardinal), ← Nat.cast_add, ← n, ← r, ← Φ.rank_range_add_rank_ker]
    exact add_le_add_left (gc_le_rank (U := Φ.range) (v := fun l => Φ (Pi.single (j l) 1)) (gc_minor.2 ⟨t, by simpa only [f] using y⟩) fun j => ⟨_, rfl⟩) _
theorem genusZero_XC_holds : ExactnessIsOpenCondition := fun A b S T _ _ _ U F h => by
  have g : ∀ (K : Type) [CommRing K] (φ : A →+* K) s t, (φ ∘ F t) ⬝ᵥ (φ ∘ U s) = 0 := fun K _ φ s t => by rw [← φ.map_dotProduct, h, map_zero]
  refine ⟨fun K _ _ φ x => ?_, fun x => ?_⟩
  · obtain ⟨a, c, u, i, j, t, n, d⟩ := (exact_iff_exists_minors_det_mul_ne_zero (g K φ)).1 x
    refine (exact_iff_exists_minors_det_mul_ne_zero h).2 ⟨a, c, u, i, j, t, n, fun z => d ?_⟩
    have := congrArg φ z
    rwa [map_mul, φ.map_det, φ.map_det, map_zero] at this
  · obtain ⟨a, c, u, i, j, t, n, d⟩ := (exact_iff_exists_minors_det_mul_ne_zero h).1 x
    exact ⟨_, d, fun K _ _ φ z => (exact_iff_exists_minors_det_mul_ne_zero (g K φ)).2 ⟨a, c, u, i, j, t, n, by rwa [map_mul, φ.map_det, φ.map_det] at z⟩⟩
end ProPGrothendieck.SurfaceGroupOuterActions.K
