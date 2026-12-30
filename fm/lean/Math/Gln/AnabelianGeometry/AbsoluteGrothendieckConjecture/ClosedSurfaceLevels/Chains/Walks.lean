import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.Chains.ValidWalks
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.Chains.FlagsOverFlag

namespace AbsoluteGrothendieck.ClosedGroupLevels.Ch
end AbsoluteGrothendieck.ClosedGroupLevels.Ch

namespace AbsoluteGrothendieck.ClosedGroupLevels.Ch
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.ClosedGroupLevels.Ba
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] {π : E →* Γ} {n : ℕ} {x : Fin n → π.ker} {N N' : Subgroup π.ker}

variable {X : Subgroup π.ker} {a b : Subgroup π.ker × Subgroup π.ker}
theorem le_image_of_isVertexFlagOver (c : TwoLevelCombinatorics₂ π x N N') (hX : X ≠ Op p N) (h : isVertexFlagOver₂ π x N N' X a) : X ≤ Im p N a.1 := by
  have := c.d2 _ h.2.1 _ h.1 h.2.2.1 fun i => hX (h.2.2.2 ▸ c.d1 _ i)
  rw [← h.2.2.2]
  exact sup_le_sup_right (le_inf inf_le_left this) _
theorem image_mem_levelVertices_or_eq (c : TwoLevelCombinatorics₂ π x N N') (d : LocalFlagConditions π x N N') (hX : X ∈ LevelFlags₂ π x N) (h : isVertexFlagOver₂ π x N N' X a) :
    Im p N a.1 ∈ LevelVertices₂ π x N ∨ Im p N a.1 = X := by
  have l := (c.lt X (Or.inr hX)).1
  have := le_image_of_isVertexFlagOver c l.ne' h
  rcases d.i1 _ h.1 with q | q | q
  · exact Or.inl q
  · exact Or.inr (c.ff _ hX _ q this).symm
  · exact (l.not_ge (q ▸ this)).elim
theorem exists_flagWalkStep_odd (c : TwoLevelCombinatorics₂ π x N N') (d : LocalFlagConditions π x N N') (hX : X ∈ LevelFlags₂ π x N) (h : isVertexFlagOver₂ π x N N' X a)
    (e : Im p N a.1 = X) {k : ℕ} (hk : k % 2 = 1) : ∃ b : Subgroup π.ker × Subgroup π.ker, flagWalkStep π x N N' X k a b := by
  have q := residualConj_equivalence (p := p) (N := N)
  obtain ⟨X1, X2, v1, v2, ne, -⟩ := exists_two_flag_classes_over₂ c d hX h.1 e
  by_cases s : conjugateUnderResidual p N a (a.1, X1)
  · exact ⟨_, h, v2, by omega, fun _ => ⟨rfl, e, fun t => ne (q.trans (q.symm s) t)⟩⟩
  · exact ⟨_, h, v1, by omega, fun _ => ⟨rfl, e, s⟩⟩
theorem exists_flagWalkStep_even (c : TwoLevelCombinatorics₂ π x N N') (h : isVertexFlagOver₂ π x N N' X a) (e : a.2 ∈ LevelEdges₂ π x N') {k : ℕ} (hk : k % 2 = 0) :
    ∃ b : Subgroup π.ker × Subgroup π.ker, flagWalkStep π x N N' X k a b := by
  obtain ⟨W, en⟩ := exists_other_end c e h.1 h.2.2.1
  exact ⟨(W, a.2), h, ⟨en.2.2.1, h.2.1, en.2.2.2.2.2, h.2.2.2⟩, fun _ => ⟨rfl, en⟩, by omega⟩
theorem related_of_image_vertex_eq (c : TwoLevelCombinatorics₂ π x N N') (d : LocalFlagConditions π x N N') (hX : X ∈ LevelFlags₂ π x N) (h : isVertexFlagOver₂ π x N N' X a)
    (h' : isVertexFlagOver₂ π x N N' X b) (hv : Im p N a.1 ∈ LevelVertices₂ π x N) (e : Im p N b.1 = Im p N a.1) : conjugateUnderResidual p N a b := by
  obtain ⟨o, ho, e1⟩ := (d.i4 _ h.1 hv).1 _ h'.1 e
  obtain ⟨Y, -, -, -, q⟩ := (d.i4 _ h'.1 (e ▸ hv)).2 X hX (le_image_of_isVertexFlagOver c (c.lt X (Or.inr hX)).1.ne' h')
  have t := isVertexFlagOver_conj₂ c (proPResidual_le₂ N ho) h
  rw [conj_flag_eq_of_mem_residual c hX ho, ← e1] at t
  obtain ⟨s, hs, e2⟩ := q _ t.2.1 t.2.2.1 t.2.2.2
  obtain ⟨s', hs', e3⟩ := q _ h'.2.1 h'.2.2.1 h'.2.2.2
  simp only at e2
  refine ⟨s' * s⁻¹ * o, Subgroup.mul_mem _ (Subgroup.mul_mem _ hs'.1 (Subgroup.inv_mem _ hs.1)) ho, ?_, ?_⟩
  · rw [cj_mul_left, ← e1, mem_normaliser_iff_conj_eq.1 (Subgroup.mul_mem _ hs'.2 (Subgroup.inv_mem _ hs.2))]
  · rw [cj_mul_left, e2, cj_mul_left, cj_inv_cj₂, e3]
theorem not_flagWalkStep_odd_of_image_vertex (c : TwoLevelCombinatorics₂ π x N N') (hX : X ∈ LevelFlags₂ π x N) (hv : Im p N a.1 ∈ LevelVertices₂ π x N) {k : ℕ} (hk : k % 2 = 1)
    (b : Subgroup π.ker × Subgroup π.ker) : ¬ flagWalkStep π x N N' X k a b :=
  fun h => c.vf _ hv ((h.2.2.2 hk).2.1 ▸ hX)
theorem exists_residual_conj_eq_of_image_eq₂ (c : TwoLevelCombinatorics₂ π x N N') (hX : X ∈ LevelFlags₂ π x N) {Y : Subgroup π.ker} {s : π.ker} (hs : s ∈ N)
    (e : Im p N Y = X) (e' : Im p N (cj s Y) = X) : ∃ o ∈ Op p N, cj s Y = cj o Y := by
  let S : Subgroup π.ker :=
    { carrier := {t | t ∈ N ∧ ∃ o ∈ Op p N, cj t Y = cj o Y}
      one_mem' := ⟨N.one_mem, 1, Subgroup.one_mem _, rfl⟩
      mul_mem' := fun {t t'} ⟨h, o, ho, f⟩ ⟨h', o', ho', f'⟩ => ⟨N.mul_mem h h', t * o' * t⁻¹ * o,
        Subgroup.mul_mem _ (conj_mem_proPResidual (mem_normaliser_of_mem_level h) ho') ho, by simp only [cj_mul_left, ← f, cj_inv_cj₂, f']⟩
      inv_mem' := fun {t} ⟨h, o, ho, f⟩ => ⟨N.inv_mem h, t⁻¹ * o⁻¹ * t⁻¹⁻¹,
        conj_mem_proPResidual (mem_normaliser_of_mem_level (N.inv_mem h)) (Subgroup.inv_mem _ ho), by simp only [cj_mul_left, inv_inv, f, cj_inv_cj₂]⟩ }
  have le : Im p N Y ≤ S := sup_le (fun t ht => ⟨ht.1, 1, Subgroup.one_mem _, by rw [cj_one_left, mem_normaliser_iff_conj_eq.1 ht.2]⟩)
    fun t ht => ⟨proPResidual_le₂ N ht, t, ht, rfl⟩
  rw [Im_cj_of_mem_nz (mem_normaliser_of_mem_level hs), e] at e'
  have : s ∈ X := by rw [← (c.lt X (Or.inr hX)).2.2]; exact ⟨hs, mem_normaliser_iff_conj_eq.2 e'⟩
  exact (le (e ▸ this)).2
theorem flagWalkStep_conj_or_related (c : TwoLevelCombinatorics₂ π x N N') {a' b' : Subgroup π.ker × Subgroup π.ker} {k k' : ℕ} (hk : k % 2 = 0)
    (hk' : k' % 2 = 0) (h : flagWalkStep π x N N' X k a b) (h' : flagWalkStep π x N N' X k' a' b') {o : π.ker} (ho : o ∈ Op p N)
    (e : a'.2 = cj o a.2) : (a'.1 = cj o a.1 ∧ b'.1 = cj o b.1) ∨ conjugateUnderResidual p N b a' := by
  have t := ends_conj c (proPResidual_le₂ N ho) (h.2.2.1 hk).2
  rw [← e] at t
  exact (ends_unique c (h'.2.2.1 hk').2 t).imp id fun s => ⟨o, ho, s.1, by rw [e, (h.2.2.1 hk).1]⟩
theorem exists_flagWalk (c : TwoLevelCombinatorics₂ π x N N') (d : LocalFlagConditions π x N N') (hX : X ∈ LevelFlags₂ π x N) (hv : Im p N a.1 ∈ LevelVertices₂ π x N) :
    ∃ (M : ℕ) (w : ℕ → Subgroup π.ker × Subgroup π.ker), w 0 = a ∧ isMaximalWalk (flagWalkStep π x N N' X) M w := by
  obtain ⟨K, C, hC⟩ := c.finE
  refine exists_alternatingWalk (flagWalkStep_matching c d hX) (fun a (k : Fin K) => ∃ u ∈ N, a.2 = cj u (C k))
    (fun a b h => hC _ (h.2.2.1 rfl).2.1) ?_ a (not_flagWalkStep_odd_of_image_vertex c hX hv rfl)
  rintro a b a' b' k h h' ⟨u, hu, e⟩ ⟨u', hu', e'⟩
  have e2 : a'.2 = cj (u' * u⁻¹) a.2 := by rw [cj_mul_left, e, cj_inv_cj₂, e']
  obtain ⟨o, ho, f⟩ := exists_residual_conj_eq_of_image_eq₂ c hX (N.mul_mem hu' (N.inv_mem hu)) h.1.2.2.2 (e2 ▸ h'.1.2.2.2)
  exact (flagWalkStep_conj_or_related c rfl rfl h h' ho (e2.trans f)).imp (fun s => ⟨o, ho, s.1, e2.trans f⟩) id
theorem isVertexFlagOver_of_flagWalk {M : ℕ} {w : ℕ → Subgroup π.ker × Subgroup π.ker} (hw : isMaximalWalk (flagWalkStep π x N N' X) M w)
    (h : isVertexFlagOver₂ π x N N' X (w 0)) : ∀ k ≤ M, isVertexFlagOver₂ π x N N' X (w k)
  | 0, _ => h
  | k + 1, hk => (hw.1 k hk).2.1

end
end AbsoluteGrothendieck.ClosedGroupLevels.Ch
