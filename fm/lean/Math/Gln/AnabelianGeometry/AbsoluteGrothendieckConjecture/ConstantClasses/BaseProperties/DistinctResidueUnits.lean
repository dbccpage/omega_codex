import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.StepStatements
import Gln.ForMathlib.Compatibility.MemLp

namespace AbsoluteGrothendieck.ConstantClassPlane.Bp
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Polynomial
noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MulSemiringAction G Cp]

theorem exists_norm_sub_eq_one_of_finset (S : W4Base p Cp G) (T : Finset S.K') (hT : ∀ t ∈ T, ‖(t : Cp)‖ ≤ 1) (hne : T.Nonempty) :
    ∃ x : S.K', ∀ t ∈ T, ‖(x : Cp) - t‖ = 1 := by
  classical
  let Q : S.K'[X] := ∏ t ∈ T, (X - C t)
  have hQm : Q.Monic := monic_prod_of_monic _ _ fun t _ => monic_X_sub_C t
  have hQd : Q.natDegree = T.card := natDegree_finsetProd_X_sub_C_eq_card T id
  have hpos : 0 < Q.natDegree := hQd ▸ hne.card_pos
  have hdeg : (1 : S.K'[X]).degree < Q.degree := by
    rw [degree_one]
    exact natDegree_pos_iff_degree_pos.mp hpos
  let R : Subring S.K' :=
    { carrier := {a | ‖(a : Cp)‖ ≤ 1}
      mul_mem' := fun {a b} ha hb => by
        show ‖(a : Cp) * b‖ ≤ 1
        rw [norm_mul]
        exact mul_le_one₀ ha (norm_nonneg _) hb
      one_mem' := by simp
      add_mem' := fun {a b} ha hb => (IsUltrametricDist.norm_add_le_max (a : Cp) b).trans (max_le ha hb)
      zero_mem' := by simp
      neg_mem' := fun {a} ha => by simpa using ha }
  have hl : Q - 1 ∈ liftsRing R.subtype := by
    refine sub_mem (prod_mem fun t ht => sub_mem ⟨X, by simp⟩ ⟨C ⟨t, hT t ht⟩, by simp⟩) (one_mem _)
  obtain ⟨Q', hQ'⟩ := hl
  obtain ⟨x, hx, hx1, hx2⟩ := S.K'_res (Q - 1) (hQm.sub_of_left hdeg)
    (by rw [natDegree_sub_eq_left_of_natDegree_lt (by simpa using hpos)]; exact hpos) (fun i => by
      rw [← hQ', coe_mapRingHom, coeff_map]
      exact (Q'.coeff i).2)
  have he : aeval x (Q - 1) = ∏ t ∈ T, (x - t) - 1 := by
    simp only [Q, map_sub, map_prod, aeval_X, aeval_C, map_one]
    rfl
  rw [he] at hx2
  have hle : ∀ t ∈ T, ‖x - t‖ ≤ 1 := fun t ht => by
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx1 (by rw [norm_neg]; exact hT t ht))
  refine ⟨⟨x, hx⟩, fun t ht => le_antisymm (hle t ht) ?_⟩
  by_contra hlt
  have h1 : ‖∏ t ∈ T, (x - (t : Cp))‖ < 1 := by
    rw [norm_prod, ← Finset.mul_prod_erase T _ ht]
    exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) (not_le.mp hlt)
      (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun u hu => hle u (Finset.mem_of_mem_erase hu))
  have h2 : (1 : Cp) = ∏ t ∈ T, (x - (t : Cp)) + -(∏ t ∈ T, (x - (t : Cp)) - 1) := by ring
  have h3 := IsUltrametricDist.norm_add_le_max (∏ t ∈ T, (x - (t : Cp))) (-(∏ t ∈ T, (x - (t : Cp)) - 1))
  rw [← h2, norm_one, norm_neg] at h3
  exact absurd (max_lt h1 hx2) (not_lt.mpr h3)

theorem exists_seq_units_norm_sub_eq_one (S : W4Base p Cp G) : ∃ y : ℕ → Cp, (∀ k, y k ∈ S.K' ∧ ‖y k‖ = 1) ∧
    ∀ k l, k ≠ l → ‖y k - y l‖ = 1 := by
  classical
  obtain ⟨f, h1, h2⟩ := exists_seq_of_forall_finset_exists (fun a : S.K' => ‖(a : Cp)‖ = 1)
    (fun a b => ‖(a : Cp) - b‖ = 1) (fun T hT => by
      obtain ⟨x, hx⟩ := exists_norm_sub_eq_one_of_finset S (insert 0 T) (fun t ht => by
        rcases Finset.mem_insert.mp ht with rfl | ht
        · simp
        · exact (hT t ht).le) (Finset.insert_nonempty _ _)
      refine ⟨x, by simpa using hx 0 (Finset.mem_insert_self _ _), fun t ht => ?_⟩
      rw [norm_sub_rev]
      exact hx t (Finset.mem_insert_of_mem ht))
  refine ⟨fun k => f k, fun k => ⟨(f k).2, h1 k⟩, fun k l h => ?_⟩
  rcases lt_or_gt_of_ne h with h | h
  · exact h2 k l h
  · rw [norm_sub_rev]
    exact h2 l k h

end
end AbsoluteGrothendieck.ConstantClassPlane.Bp
