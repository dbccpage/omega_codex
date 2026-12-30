import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part16

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions
open ProPGrothendieck.CuspidalExtension Multiplicative Function
open ProPGrothendieck.MeasureValuedCocycles (Pf)
open scoped Classical
theorem leaf_image_mem_of_marks_mem_closed {p : ℕ} [Fact p.Prime] {r l : ℕ} {P D : Type} [Group P] [TopologicalSpace P] [Group D] [TopologicalSpace D] [Pf D] {S : CuspidalExtension.ProPSurfaceGroup p 0 r P} (Y : LeafData₃ S l D)
    {G : Subgroup P} (c : IsClosed (G : Set P)) (h : ∀ j, Y.i (Y.T.c (Y.z.succAbove j) (ofAdd Y.u.1)) ∈ G) (d : D) : Y.i d ∈ G := by
  have a := Subgroup.topologicalClosure_minimal (Subgroup.closure (Set.range fun j : Fin l => Y.T.c (Y.z.succAbove j) (ofAdd Y.u.1))) (t := G.comap Y.i.toMonoidHom)
    ((Subgroup.closure_le _).2 (by rintro _ ⟨j, rfl⟩; exact h j)) (c.preimage Y.i.continuous_toFun)
  rw [topologicalClosure_marks_succAbove_eq_top] at a
  exact a (Subgroup.mem_top d)
theorem leafPreserved_of_stepOffLeaf (tw : StepOffLeaf) (tr : TowersMeetInSubgroup) : LeafPreserved := by
  intro p _ n P _ _ _ S l D _ _ _ Y O aO β kp nj
  have H : AbsoluteGenusZero.AllLayersGenusZero S := AbsoluteGenusZero.layersGenusZero_holds p n P S
  obtain ⟨q, qO, e0⟩ := kp.2 (Y.a 0)
  obtain ⟨κ, k1, k2⟩ : ∃ κ : AbsoluteGenusZero.CuspidalAut S, (∀ x, κ.1.1 x = q⁻¹ * β.1.1 x * q) ∧ ∀ a, κ.1.2.2 a = q⁻¹ • β.1.2.2 a :=
    ⟨AbsoluteGenusZero.inn S q⁻¹ * β, fun x => show q⁻¹ * β.1.1 x * q⁻¹⁻¹ = _ by rw [inv_inv], fun _ => rfl⟩
  have kκ : AbsoluteGenusZero.CuspidalAut.PreservesLayerAndCuspClasses κ O := by
    refine ⟨Subgroup.ext fun x => ⟨?_, fun m => ?_⟩, fun a => AbsoluteGenusZero.SameCuspClass.trans ⟨q⁻¹, inv_mem qO, k2 a⟩ (kp.2 a)⟩
    · rintro ⟨z, m, rfl⟩
      show κ.1.1 z ∈ O
      rw [k1]
      exact mul_mem (mul_mem (inv_mem qO) (kp.1.le ⟨z, m, rfl⟩)) qO
    · obtain ⟨z, w, e⟩ := kp.1.ge (mul_mem (mul_mem qO m) (inv_mem qO))
      refine ⟨z, w, ?_⟩
      show κ.1.1 z = x
      rw [k1, show β.1.1 z = q * x * q⁻¹ from e]
      group
  obtain ⟨Y', aO', h0, c0, yi, yz⟩ : ∃ Y' : LeafData₃ S (l + 3) D, Y'.LeafInLayer O ∧ Y'.a 0 = Y.a 0 ∧ (∀ j, AbsoluteGenusZero.SameCuspClass O (Y.a j) (Y'.a j)) ∧ (∀ d, Y'.i d = q⁻¹ * β.1.1 (Y.i d) * q) ∧
      Y'.T.c Y'.z (ofAdd 1) = Y.T.c Y.z (ofAdd 1) :=
    ⟨movedLeaf Y κ, movedLeaf_at H aO kκ, show κ.1.2.2 (Y.a 0) = _ by rw [k2, e0, inv_smul_smul], fun j => (kκ.2 _).symm, fun d => k1 _, rfl⟩
  choose g gO ge using c0
  have cD : IsClosed (Y'.i.toMonoidHom.range : Set P) := (isCompact_range Y'.i.continuous_toFun).isClosed
  have cj : IsConj (Y'.i (Y'.T.c Y'.z (ofAdd 1))) (β.1.1 (Y.i (Y.T.c Y.z (ofAdd 1)))) := isConj_iff.2 ⟨q, by rw [yi, yz]; group⟩
  have gD : ∀ j, g j ∈ Y'.i.toMonoidHom.range := fun j => by
    refine tr p P (g j) _ {N | Y.LeafInLayer N ∧ Y'.LeafInLayer N ∧ ∀ j, g j ∈ N} S.pro cD ⟨O, aO, aO', gO⟩ fun N ⟨aN, aN', gN⟩ => ?_
    obtain ⟨⟨op, T0, -, tv0, -⟩, k, -⟩ := H N aN.1
    obtain ⟨T, tv, aT⟩ := exists_transversal_through_classes tv0 Y'.a aN'.2.2.2.1
    obtain ⟨-, o₀, -, -, oo₀⟩ := aN'.2.2.2.2
    obtain ⟨o, ⟨ho, co⟩, -⟩ := tv o₀
    have oo' : Y'.IsLeafCusp N o := fun j x => oo₀ j (co.trans x)
    have inj : ∀ a ∈ T, ∀ b ∈ T, AbsoluteGenusZero.SameCuspClass N a b → a = b := fun a ha b hb c => (tv a).unique ⟨ha, .rfl⟩ ⟨hb, c⟩
    have cl : ∀ j, AbsoluteGenusZero.SameCuspClass N (Y.a j) (Y'.a j) := fun j => ⟨g j, gN j, ge j⟩
    refine ⟨gN j, op, T.erase o, inferInstance, fun b => AbsoluteGenusZero.gn N b.1, k.free T tv o ho, Set.Subset.antisymm ?_ (closure_minimal ((Subgroup.closure_le _).2 Set.inter_subset_right) cD), fun b nb => ?_⟩
    · rintro _ ⟨d, rfl⟩
      refine leaf_image_mem_of_marks_mem_closed Y' (G := (Subgroup.closure ((Set.range fun b : T.erase o => AbsoluteGenusZero.gn N b.1) ∩ Y'.i.toMonoidHom.range)).topologicalClosure) (Subgroup.isClosed_topologicalClosure _) (fun i => Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ⟨?_, _, rfl⟩)) d
      exact ⟨⟨Y'.a i, Finset.mem_erase.2 ⟨fun e => oo' i (by rw [e]; exact .rfl), aT i⟩⟩, aN'.2.2.1 i⟩
    · have bT := Finset.mem_erase.1 b.2
      have ob' : Y'.IsLeafCusp N b.1 := fun i x => nb ⟨_, show Y'.i _ = AbsoluteGenusZero.gn N b.1 by rw [inj _ bT.2 _ (aT i) x]; exact (aN'.2.2.1 i).symm⟩
      have ob : Y.IsLeafCusp N b.1 := fun i x => ob' i (x.trans (cl i))
      have oo : Y.IsLeafCusp N o := fun i x => oo' i (x.trans (cl i))
      have bo : ¬ AbsoluteGenusZero.SameCuspClass N b.1 o := fun x => bT.1 (inj _ bT.2 _ ho x)
      have bN : Y.LeafInLayer (AbsoluteGenusZero.sb N b.1 o 1) := (tw p n P S (l + 1) D Y N aN).1 b.1 o bo ob oo
      have bN' : Y'.LeafInLayer (AbsoluteGenusZero.sb N b.1 o 1) := (tw p n P S (l + 1) D Y' N aN').1 b.1 o bo ob' oo'
      refine ⟨AbsoluteGenusZero.sb N b.1 o 1, ⟨bN, bN', fun i => ?_⟩, AbsoluteGenusZero.coveringSubgroup_le 1, character_eq_one_on_next_layer k tv ho b⟩
      have st := leaf_classes_agree_at_next_layer tw H Y Y' aN aN' h0 cl bo ob oo (nj _ bN _ (bN'.2.1 _) cj) i
      rw [ge i] at st
      exact (k.mem _ _ _ _).2 ⟨gN i, (k.sameCuspClass_smul_iff_pow_dvd ⟨bo, fun x => ob' i x.symm, fun x => oo' i x.symm⟩ 1 (gN i)).1 st⟩
  refine ⟨q, qO, fun d => ?_⟩
  obtain ⟨d', e⟩ := leaf_image_mem_of_marks_mem_closed Y cD (fun j => by
    rw [← aO.2.2.1 j, ge j, AbsoluteGenusZero.cuspGenerator_smul (H O aO.1).1.1 _ (gO j), aO'.2.2.1 j]
    exact mul_mem (mul_mem (gD j) ⟨_, rfl⟩) (inv_mem (gD j))) d
  exact ⟨d', by rw [← show Y'.i d' = Y.i d from e, yi]; group⟩
end ProPGrothendieck.MotivicMarkedExtensions
