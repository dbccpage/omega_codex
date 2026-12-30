import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.Unramified.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.Chains.CardinalityBound

namespace AbsoluteGrothendieck.ClosedGroupLevels.Un
export _root_.AbsoluteGrothendieck.LevelTreeComparison.Un (cover_and_mul_eq_of_sum_eq conjHomOfLeConj relIndex_le_card_mul_relIndex relIndex_cj_inf_nz Rk_cj_of_mem_nz Rk_unique₂)
end AbsoluteGrothendieck.ClosedGroupLevels.Un

namespace AbsoluteGrothendieck.ClosedGroupLevels.Un
open AbsoluteGrothendieck.ClosedGroupLevels.Ba AbsoluteGrothendieck.ClosedGroupLevels.Ch
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem unramifiedOfTrivialVertexKernels_of_riemannHurwitz₂ (hL : LevelTrees p) (hO : OneCaseStatement p) (hK : LevelKernelGroupsStatement p) (hNe : LevelNodeIffTree p) (hAl : Alv_Cut p) (hD : InvertedEdgeVanishes p) (hI : Id_Cut p)
    (hR : RiemannHurwitzFormula p) : LevelExtensionStatement p := by
  classical
  intro hp Γ E _ _ _ _ _ _ π g n α β x hH N N' _ _ h1 h2 h3 hno
  have c := twoLevelCombinatorics_of_isOpen₂ hL hO hNe hD hAl hp hH h1 h2 h3
  have hN : IsOpen (N : Set π.ker) := Subgroup.isOpen_mono h2 h1
  obtain ⟨-, i2, i3, i4, -⟩ := hI hp Γ E π g n α β x hH N N' h1 h2 h3
  obtain ⟨o1, -, -, -, -, -, -, -, -, -, -, -, -, r', V', de', a1, a2, a3⟩ := hO hp Γ E π g n α β x hH N' h1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, r, V, de, b1, b2, b3⟩ := hO hp Γ E π g n α β x hH N hN
  have hON : ∀ u ∈ N, u ∈ nz (Op p N) := fun u hu => normaliser_le_normaliser_proPResidual N (mem_normaliser_of_mem_level hu)
  have hON' : ∀ u ∈ N, u ∈ nz (Op p N') := fun u hu => normaliser_le_normaliser_proPResidual N' (h3 hu)
  have hrk : ∀ W ∈ LevelVertices₂ π x N', ∃ d : ℕ, HasCharacterRank p (Op p N') W (d + 1) := fun W hW => by
    obtain ⟨i, ⟨u, hu, rfl⟩, -⟩ := a2 W hW
    exact ⟨_, Rk_cj_of_mem_nz u (hON' u (h2 hu)) (a1 i).2.2⟩
  have hk1 : ∀ W ∈ LevelVertices₂ π x N', Im p N W ∈ LevelVertices₂ π x N → (Op p N').relIndex (CentraliserModProPResidual₂ p N' W ⊓ N) = 1 := fun W hW h =>
    Subgroup.relIndex_eq_one.2 fun s hs =>
      hno W hW h s hs.2 ((((hK hp Γ E π g n α β x hH N' h1).2 W hW).2.1 s).1 hs.1)
  choose W hW hWV using fun j => i3 (V j) (b1 j).1
  choose d hd using fun j => hrk (W j) (hW j)
  have hidx : ∀ U : Subgroup π.ker, N'.relIndex U ≠ 0 := fun U => by
    have := c.fin N' h1
    have : N'.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    exact Subgroup.FiniteIndex.index_ne_zero
  have hfin : ∀ j, (W j).relIndex (N ⊓ nz (W j)) ≠ 0 := fun j => by
    have e : W j = N' ⊓ (N ⊓ nz (W j)) := by
      rw [← inf_assoc, inf_eq_left.2 h2, (o1 _ (Or.inl (hW j))).2.2.2]
    have := hidx (N ⊓ nz (W j))
    rwa [← Subgroup.inf_relIndex_right, ← e] at this
  obtain ⟨k1, k2⟩ := cover_and_mul_eq_of_sum_eq (fun j => Finset.univ.filter fun i => ∃ u ∈ N, V' i = cj u (W j)) de' d de
    (fun j => (W j).relIndex (N ⊓ nz (W j))) (N'.relIndex N)
    (fun j j' hj => Finset.disjoint_left.2 fun i hi hi' => by
      obtain ⟨u, hu, e⟩ := (Finset.mem_filter.1 hi).2
      obtain ⟨u', hu', e'⟩ := (Finset.mem_filter.1 hi').2
      have e2 := congrArg (Im p N) (e.symm.trans e')
      rw [Im_cj_of_mem_nz (mem_normaliser_of_mem_level hu), Im_cj_of_mem_nz (mem_normaliser_of_mem_level hu'), hWV, hWV] at e2
      exact hj ((b2 _ (c.tV0 u hu _ (b1 j).1)).unique ⟨u, hu, rfl⟩ ⟨u', hu', e2⟩))
    (fun i => (a1 i).2.1)
    (fun j i hi => by
      obtain ⟨u, hu, e⟩ := (Finset.mem_filter.1 hi).2
      have := Rk_unique₂ (a1 i).2.2 (e ▸ Rk_cj_of_mem_nz u (hON' u hu) (hd j))
      omega)
    (fun j => relIndex_le_card_mul_relIndex h3 (o1 _ (Or.inl (hW j))).2.2.1 (hfin j) _ V' (fun i hi => (Finset.mem_filter.1 hi).2)
      fun u hu => by
        obtain ⟨i, ⟨a, ha, e⟩, -⟩ := a2 _ (c.tV u hu _ (hW j))
        exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, a⁻¹ * u, N.mul_mem (N.inv_mem (h2 ha)) hu,
          by rw [cj_mul_left, e, cj_inv_cj₂]⟩, a, ha, h2 ha, e⟩)
    (fun j => by
      have := (hR hp Γ E π g n α β x hH N N' (W j) h1 h2 h3 (hW j) (hWV j ▸ (b1 j).1) (de j) (d j)
        (hWV j ▸ (b1 j).2.2) (hd j)).1
      rwa [hk1 _ (hW j) (hWV j ▸ (b1 j).1), one_mul] at this)
    (by rw [a3, b3, ← mul_assoc, Subgroup.relIndex_mul_index h2]) (hidx N)
  have main : ∀ Y ∈ LevelVertices₂ π x N', Im p N Y ∈ LevelVertices₂ π x N ∧ ∀ e e' : ℕ, HasCharacterRank p (Op p N) (Im p N Y) (e + 1) →
      HasCharacterRank p (Op p N') Y (e' + 1) → Y.relIndex (N ⊓ nz Y) * e = e' := by
    intro Y hY
    obtain ⟨i, ⟨a, ha, rfl⟩, -⟩ := a2 Y hY
    obtain ⟨j, hj⟩ := k1 i
    obtain ⟨u, hu, e⟩ := (Finset.mem_filter.1 hj).2
    have hau := N.mul_mem (h2 ha) hu
    rw [e, ← cj_mul_left, Im_cj_of_mem_nz (mem_normaliser_of_mem_level hau), hWV, relIndex_cj_inf_nz hau]
    refine ⟨c.tV0 _ hau _ (b1 j).1, fun e e' q1 q2 => ?_⟩
    have q3 := Rk_unique₂ q1 (Rk_cj_of_mem_nz _ (hON _ hau) (b1 j).2.2)
    have q4 := Rk_unique₂ q2 (Rk_cj_of_mem_nz _ (hON' _ hau) (hd j))
    obtain rfl : e = de j := by omega
    obtain rfl : e' = d j := by omega
    exact k2 j
  refine ⟨fun C V1 V2 hE => ?_, main⟩
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hE
  have hal : Im p N C ≠ Op p N := by
    obtain ⟨j, ⟨u, hu, e⟩, -⟩ := b2 _ (main V1 e2).1
    have q1 : HasCharacterRank p (Op p N) (Im p N V1) (de j + 1) := e ▸ Rk_cj_of_mem_nz u (hON u hu) (b1 j).2.2
    obtain ⟨d1, q2⟩ := hrk V1 e2
    exact ((hR hp Γ E π g n α β x hH N N' V1 h1 h2 h3 e2 (main V1 e2).1 _ _ q1 q2).2
      (by rw [hk1 _ e2 (main V1 e2).1, one_mul]; exact (main V1 e2).2 _ _ q1 q2)).1 C (Or.inl e1) e5
  have hni : ¬ Inv π x N N' C := fun h => hal (c.d1 C h)
  have hF := (i2 C (Or.inl e1)).resolve_right hal
  have hle : ∀ Y ∈ LevelVertices₂ π x N', C ≤ Y → Im p N C ≤ Im p N Y := fun Y hY l =>
    sup_le_sup_right (le_inf inf_le_left (c.d2 C (Or.inl e1) Y hY l hni)) _
  have hne : Im p N V1 ≠ Im p N V2 := fun h => by
    obtain ⟨u1, u2⟩ := i4 V1 e2 (main V1 e2).1
    obtain ⟨o, ho, rfl⟩ := u1 V2 e3 h.symm
    have hoN := proPResidual_le₂ N ho
    obtain ⟨X', -, -, -, u3⟩ := u2 _ hF (hle V1 e2 e5)
    obtain ⟨o1, ho1, q1⟩ := u3 C (Or.inl e1) e5 rfl
    obtain ⟨o2, ho2, q2⟩ := u3 (cj o⁻¹ C) (conj_mem_levelFlags c (N.inv_mem hoN) (Or.inl e1))
      (by rw [← cj_inv_cj₂ o V1]; exact cj_le_cj_iff.2 e6)
      (by rw [Im_cj_of_mem_nz (mem_normaliser_of_mem_level (N.inv_mem hoN)), cj_eq_self_of_mem (proPResidual_le_stabiliserImage N C (inv_mem ho))])
    refine hni ⟨o * o2 * o1⁻¹, N.mul_mem (N.mul_mem hoN (proPResidual_le₂ N ho2.1)) (N.inv_mem (proPResidual_le₂ N ho1.1)), V1, _,
      ⟨e1, e2, e3, e4, e5, e6⟩, ?_, ?_⟩
    · rw [cj_mul_left, cj_mul_left]
      conv_lhs => rw [q1, cj_inv_cj₂, ← q2, cj_cj_inv₂]
    · rw [cj_mul_left, cj_mul_left, mem_normaliser_iff_conj_eq.1 (inv_mem ho1.2), mem_normaliser_iff_conj_eq.1 ho2.2]
  refine ⟨hF.resolve_right fun h => hne ?_, (main V1 e2).1, (main V2 e3).1, hne, hle V1 e2 e5, hle V2 e3 e6⟩
  exact c.cuspVertexUnique _ h _ (main V2 e3).1 _ (main V1 e2).1 (hle V2 e3 e6) (hle V1 e2 e5)

end
end AbsoluteGrothendieck.ClosedGroupLevels.Un
