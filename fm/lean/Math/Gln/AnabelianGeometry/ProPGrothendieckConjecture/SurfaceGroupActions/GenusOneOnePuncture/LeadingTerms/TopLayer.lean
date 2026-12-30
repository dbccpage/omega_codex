import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.Nodes
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ScalarCommutant.IntegralGerms

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K.E
open AbsoluteGrothendieck Matrix MvPowerSeries
open ProPGrothendieck.SurfaceGroupOuterActions.M (s3O s3_X mk_cl)
open scoped Classical
theorem changeOfCentre_holds : ChangeOfCentre := by
  intro p _ Y M o L
  obtain ⟨τ, t⟩ := exists_action_rootOfUnityGermSubalgebra (p := p)
  refine ⟨_, τ, fun R r y w => ?_⟩
  replace t : ∀ {f}, isRootOfUnityGermFamily f → R f := fun h => (r _).2 (t _ h)
  have z : tlN (Y := Y) fun _ _ => 0 := by simpa using tlN.C (Y := Y) (a := 0) (by simp)
  have u : tlN (Y := Y) fun _ _ => 1 := by simpa using tlN.C (Y := Y) (a := 1) (by simp)
  have v : ∀ ζ i, L.ch ζ (Y.z (M.e i)) = _ := fun ζ i => (L.val ζ i).1
  have v' : ∀ ζ k i, L.c ζ k (Y.z (M.e i)) = _ := fun ζ k i => (L.val ζ i).2 k
  have nb : tlN fun ζ => L.ch ζ := ⟨fun ζ I => (L.con ζ I).1, M.e.surjective.forall.2 fun i => by
    simp only [v]
    split_ifs
    exacts [⟨fun ζ => smul_mem_integral_series (by simpa using (IsUltrametricDist.norm_add_le_max (ζ.1 - 1 : ℂ_[p]) 1).trans (max_le (norm_rootOfUnity_sub_one_lt_one ζ).le norm_one.le)) (add_mem (one_mem _) (s3_X _)), isRootOfUnityGermFamily_smul_one_add_X⟩, u.2 (M.e i)]⟩
  have nc : ∀ k, tlN fun ζ => L.c ζ k := fun k => ⟨fun ζ I => (L.con ζ I).2 k, M.e.surjective.forall.2 fun i => by
    simp only [v']
    split_ifs
    exacts [u.2 (M.e i), z.2 (M.e i)]⟩
  have b0 : ∀ ζ i, ‖constantCoeff (L.ch ζ (Y.z i)) - 1‖ < 1 := fun ζ => M.e.surjective.forall.2 fun i => by
    rw [v]; split_ifs <;> simp [norm_rootOfUnity_sub_one_lt_one]
  have K := fun k => isRootOfUnityGermFamily_triangular_entries unipotent_rp_holds (ev_ev unipotent_an_holds w) nb nb z (nc k) z b0 b0 (by simp) (L.cocycleMul · k) (by simp) y
  refine ⟨t (K ⟨.inr o, by simp⟩).1, fun k => t (K k).2.1, fun ε k l d h => ?_⟩
  have e : ∀ ζ x, L.ch (ε * ζ) x = constantCoeff (L.ch ε x) • L.ch ζ x := fun ζ => mem_closed_submonoid_of_generators₂ Y.pro Y.fr ⟨⟨{x | L.ch (ε * ζ) x = constantCoeff (L.ch ε x) • L.ch ζ x}, fun {x y} s t => by
    rw [Set.mem_ofPred_eq, map_mul, map_mul, map_mul, map_mul, s, t, smul_mul_smul_comm]⟩, by simp⟩
    (mk_cl (fun I => (L.con _ I).1) fun I => (L.con ε 0).1.mul (L.con ζ I).1) (M.e.surjective.forall.2 fun i => show _ = _ by simp only [v]; split_ifs <;> simp [mul_smul])
  refine t (isRootOfUnityGermFamily_triangular_entries unipotent_rp_holds (ev_ev unipotent_an_holds w) (a := fun ζ => L.ch (ε * ζ)) (m := fun ζ x => constantCoeff (L.c ε l x) • L.ch ζ x) ⟨fun ζ => nb.1 _, fun i => ⟨fun ζ => (nb.2 i).1 _, (nb.2 i).2.sh ε⟩⟩ nb
    ⟨fun ζ I => ((L.con ε 0).2 l).mul (L.con ζ I).1, fun i => (nb.sm (((nc l).2 i).1 ε 0)).2 i⟩ (nc k) ⟨fun ζ => (h ζ).1, M.e.surjective.forall.2 fun i => ?_⟩ (fun _ => b0 _) b0
    (fun ζ x y => ?_) (L.cocycleMul · k) (fun ζ x y => ?_) y).2.2
  · simp only [show ∀ ζ, d ζ (Y.z (M.e i)) = 0 from fun ζ => (h ζ).2.1 i]; exact z.2 (M.e i)
  · simp only [L.cocycleMul, e, map_add, map_mul, smul_eq_C_mul]; ring
  · rw [(h ζ).2.2, smul_mul_assoc]; rfl
end ProPGrothendieck.SurfaceGroupOuterActions.K.E
