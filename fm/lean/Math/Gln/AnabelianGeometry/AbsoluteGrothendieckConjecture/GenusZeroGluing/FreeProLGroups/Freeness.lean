import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.IntermediateStatements

namespace AbsoluteGrothendieck.GenusZeroProLGluing
open AbsoluteGrothendieck.SecondMomentDistributions (ProP)
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights (MarkSys rel)
variable (l : ℕ) [Fact l.Prime]

theorem pro_l_freeness : Fr_Cut l := by
  intro F _ _ _ _ _ _ m α β x hP hM
  refine ⟨hP, ?_⟩
  intro P _ _ hPg a
  have hlast : x (Fin.last m) = ((List.ofFn fun i : Fin m => x i.castSucc).prod)⁻¹ := by
    have h := hM.2.2.1
    simp only [rel, List.ofFn_zero, List.prod_nil, one_mul] at h
    rw [List.ofFn_succ', List.prod_concat] at h
    exact eq_inv_of_mul_eq_one_right h
  let ξ : Fin (m + 1) → P := Fin.snoc a ((List.ofFn a).prod)⁻¹
  have hrel : rel (fun i : Fin 0 => i.elim0) (fun i : Fin 0 => i.elim0) ξ = 1 := by
    simp only [rel, List.ofFn_zero, List.prod_nil, one_mul]
    rw [List.ofFn_succ', List.prod_concat]
    simp [ξ]
  obtain ⟨t, ⟨ht, -, -, hξ⟩, huniq⟩ := hM.2.2.2 P hPg (fun i => i.elim0) (fun i => i.elim0) ξ hrel
  refine ⟨t, ⟨ht, fun i => by simpa [ξ] using hξ i.castSucc⟩, ?_⟩
  rintro t' ⟨ht', hi'⟩
  refine huniq t' ⟨ht', fun i => i.elim0, fun i => i.elim0, ?_⟩
  intro c
  refine Fin.lastCases ?_ (fun i => ?_) c
  · rw [hlast, map_inv, map_list_prod, List.map_ofFn]
    simp only [ξ, Fin.snoc_last]
    exact congrArg (fun L => (List.prod L)⁻¹) (congrArg List.ofFn (funext hi'))
  · simp [ξ, hi']

end AbsoluteGrothendieck.GenusZeroProLGluing
