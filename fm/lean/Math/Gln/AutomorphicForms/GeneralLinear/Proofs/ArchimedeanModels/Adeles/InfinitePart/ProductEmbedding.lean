import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.ElementsAtInfinity

open Matrix RamanujanSelberg

namespace GeneralLinearForms.Proofs₂.InfinitePartProductEmbedding
open GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.SatakeSystemBackground

theorem main : GeneralLinearForms.AdelicAnalysis.St_cmp → DistinctPlacesCommute → ElementAtInfinityEqProductOfParts := by
  intro _ _ k _ _ 𝕜 _ ι _ A n x
  classical
  have hz : ∀ (i j : ι), i ≠ j → ∀ a b : 𝕜, A.s i a * A.s j b = 0 := by
    intro i j hij a b
    show A.E.symm (Pi.single i a) * A.E.symm (Pi.single j b) = 0
    rw [← map_mul]
    have : (Pi.single i a : ι → 𝕜) * Pi.single j b = 0 := by
      funext l
      by_cases h : l = i
      · subst h; simp [Pi.single_eq_of_ne hij]
      · simp [Pi.single_eq_of_ne h]
    rw [this, map_zero]
  have hm : ∀ (i j : ι), i ≠ j → ∀ P Q : Matrix (Fin n) (Fin n) 𝕜, P.map (A.s i) * Q.map (A.s j) = 0 := by
    intro i j hij P Q
    refine Matrix.ext fun a b => ?_
    rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun c _ => hz i j hij _ _
  have key : ∀ (z : ι → GL (Fin n) 𝕜) (l : List ι), l.Nodup →
      ((l.map fun i => (A.infinitePlaceEmbedding₃ i (z i) : GL (Fin n) (RankinSelbergDefinitions.EE k))).prod).val = 1 + (l.map fun i => ((z i).val - 1).map (A.s i)).sum := by
    intro z l
    induction l with
    | nil => intro _; simp
    | cons i l ih =>
      intro hl
      have hi : i ∉ l := (List.nodup_cons.1 hl).1
      rw [List.map_cons, List.prod_cons, Units.val_mul, ih (List.nodup_cons.1 hl).2, List.map_cons, List.sum_cons]
      show (1 + ((z i).val - 1).map (A.s i)) * _ = _
      have h0 : ((z i).val - 1).map (A.s i) * (l.map fun i => ((z i).val - 1).map (A.s i)).sum = 0 := by
        rw [← List.sum_map_mul_left]
        refine List.sum_eq_zero fun q hq => ?_
        obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hq
        exact hm i j (fun h => hi (h ▸ hj)) _ _
      rw [add_mul, mul_add, mul_add, h0]
      simp only [one_mul, mul_one, add_zero]
      abel
  have hx : x = ((Finset.univ : Finset ι).toList.map fun i => (A.infinitePlaceEmbedding₃ i (A.gI i x) : GL (Fin n) (RankinSelbergDefinitions.EE k))).prod := by
    apply Units.ext
    rw [key _ _ (Finset.nodup_toList _), Finset.sum_map_toList]
    refine Matrix.ext fun a b => ?_
    rw [Matrix.add_apply, Matrix.sum_apply]
    have h1 : ∀ i : ι, (((A.gI i x).val - 1).map (A.s i)) a b = A.E.symm (Pi.single i ((A.E (x.val a b - (1 : Matrix (Fin n) (Fin n) (RankinSelbergDefinitions.EE k)) a b)) i)) := by
      intro i
      show A.E.symm (Pi.single i ((A.E (x.val a b)) i - (1 : Matrix (Fin n) (Fin n) 𝕜) a b)) = _
      congr 2
      rw [map_sub, Pi.sub_apply]
      congr 1
      by_cases h : a = b
      · subst h; simp
      · simp [Matrix.one_apply_ne h]
    simp only [h1]
    rw [← map_sum, Finset.univ_sum_single, RingEquiv.symm_apply_apply]
    abel
  show jE x = ((Finset.univ : Finset ι).toList.map fun i => jE (A.infinitePlaceEmbedding₃ i (A.gI i x))).prod
  conv_lhs => rw [hx]
  rw [map_list_prod, List.map_map]
  rfl

end GeneralLinearForms.Proofs₂.InfinitePartProductEmbedding
