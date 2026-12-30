import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.SurfaceNormalForm.SurfaceSystem

namespace AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.SurfaceNormalForm
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP

theorem surfaceSystemNormalForm_holds (p : ℕ) [Fact p.Prime] : SurfaceSystemNormalForm p := by
  intro F _ _ _ _ _ _ U g a b ch hlc hsur hS
  have hS0 := isSurfacePairList_ofFn_of_surfaceSystem p U g a b hS
  have hne : ∃ y ∈ List.ofFn (fun i => (a i, b i)),
      ¬ (zmodCharacterValue ch y.1 = 0 ∧ zmodCharacterValue ch y.2 = 0) := by
    by_contra hcon
    push Not at hcon
    have ha : ∀ i, ch (a i) = 1 := fun i => by
      have := (hcon (a i, b i) (List.mem_ofFn.2 ⟨i, rfl⟩)).1
      simpa [zmodCharacterValue] using this
    have hb : ∀ i, ch (b i) = 1 := fun i => by
      have := (hcon (a i, b i) (List.mem_ofFn.2 ⟨i, rfl⟩)).2
      simpa [zmodCharacterValue] using this
    have hP : IsPGroup p (Multiplicative (ZMod p)) :=
      IsPGroup.of_card (n := 1) (by
        show Nat.card (ZMod p) = p ^ 1
        simp)
    obtain ⟨t, -, hu⟩ := hS.2.2 (Multiplicative (ZMod p)) hP (fun _ => 1) (fun _ => 1)
      (by simp)
    have e1 := hu ch ⟨hlc, ha, hb⟩
    have e2 := hu 1 ⟨(IsLocallyConstant.const (1 : Multiplicative (ZMod p)) :
      IsLocallyConstant fun _ : U => (1 : Multiplicative (ZMod p))), fun _ => rfl, fun _ => rfl⟩
    obtain ⟨x, hx⟩ := hsur (Multiplicative.ofAdd (1 : ZMod p))
    rw [e1.trans e2.symm] at hx
    simp only [MonoidHom.one_apply] at hx
    exact one_ne_zero (ofAdd_eq_one.1 hx.symm)
  obtain ⟨x, r, ⟨M, hM⟩, h1, h2, h3⟩ := exists_pairMoveRelated_normalForm ch _ hne
  have hS1 := isSurfacePairList_move p U M _ hS0
  rw [hM] at hS1
  have hlen : (x :: r).length = g := by rw [← hM, M.lf]; simp
  refine ⟨_, _, to_sys p U g hS.1 (x :: r) hlen hS1, ?_, ?_⟩
  · have hget0 : ∀ i : Fin g, i.val = 0 → (x :: r).get (Fin.cast hlen.symm i) = x := by
      intro i hi
      simp [hi]
    have hget : ∀ i : Fin g, i.val ≠ 0 → (x :: r).get (Fin.cast hlen.symm i) ∈ r := by
      intro i hi
      obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hi
      simp only [List.get_eq_getElem, Fin.val_cast, hj, List.getElem_cons_succ]
      exact List.getElem_mem _
    have z1 : ∀ y : U, zmodCharacterValue ch y = 0 → ch y = 1 := fun y hy => by simpa [zmodCharacterValue] using hy
    refine ⟨fun i hi => ?_, fun i hi => ?_, fun i => ?_⟩
    · show ch ((x :: r).get (Fin.cast hlen.symm i)).1 = _
      rw [hget0 i hi]
      exact (ofAdd_toAdd (ch x.1)).symm.trans (congrArg Multiplicative.ofAdd h1)
    · exact z1 _ (h3 _ (hget i hi)).1
    · show ch ((x :: r).get (Fin.cast hlen.symm i)).2 = 1
      by_cases hi : i.val = 0
      · rw [hget0 i hi]; exact z1 _ h2
      · exact z1 _ (h3 _ (hget i hi)).2
  · intro lam lam' hlam hlam'
    rw [om_eq_pairListForm_ofFn p U a b lam lam' hlam hlam', om_eq_pairListForm_ofFn p U _ _ lam lam' hlam hlam',
      ofFn_pair (x :: r) hlen, ← hM, M.of]

end AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.SurfaceNormalForm
