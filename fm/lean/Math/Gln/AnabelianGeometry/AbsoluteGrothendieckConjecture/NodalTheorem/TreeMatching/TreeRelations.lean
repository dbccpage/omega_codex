import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalTheorem.TreeMatching.GraphOfGroupsCharacters
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.IntermediateStatements

namespace AbsoluteGrothendieck.ProfiniteNodalTheorem.TreeMatching
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag flip CuspidalGraphOfGroups ExtensionNormaliser E1 VertexStabiliser₂ inc prj)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll FreeAll InAll IsCompatiblePrimitiveRootSystem₃ NuA IsGaloisTowerRamifiedAtCusps Mal IsOpenNormalInExtension Quo MkAll IsQuotE)
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] {k n : ℕ} {G : CuspidalGraphOfGroups F k n} {x : Fin n → F}

theorem exists_coprime_exponents_of_wk (hE : Exp_Cut) (hW : HasCompatibleGeneratingSystems G x) (P : Type) [Group P] [Finite P] :
    ∃ c : Fin k → ℕ, (∀ e : Fin k, (c e).Coprime (Nat.card P)) ∧ EdgeExponentCondition G P c := by
  have hy := good_cyc (matching_at_vertex_of_wk hW)
  have h : ∀ e : Fin k, Cyc ((G.t e)⁻¹ * (zb G (Sum.inl (e, true)))⁻¹ * G.t e) = Cyc (zb G (Sum.inl (e, false))) := by
    intro e
    have h1 := procyclic_conj_eq_of_eq (G.t e)⁻¹ (((procyclic_inv₂ _).trans (hy (Sum.inl (e, true))).symm).trans (hW.2.1 e).symm)
    rw [inv_inv, show (G.t e)⁻¹ * (G.t e * G.y (Sum.inl (e, false)) * (G.t e)⁻¹) * G.t e =
      G.y (Sum.inl (e, false)) by group] at h1
    exact h1.trans (hy _)
  choose c h1 h2 using fun e : Fin k => hE F _ _ (Nat.card P) Nat.card_pos (h e)
  refine ⟨c, h1, fun ψ hψ e => ?_⟩
  have h3 := map_eq_one_of_mem_procyclic ψ hψ (by rw [map_pow, pow_card_eq_one']) (h2 e)
  have h4 : ∀ T Z W : F, T * Z * T⁻¹ * W = T * (T⁻¹ * W⁻¹ * T * Z⁻¹)⁻¹ * T⁻¹ := fun T Z W => by group
  rw [h4, map_mul, map_mul, map_inv, h3, inv_one, mul_one, map_inv, mul_inv_cancel]
end

variable (p : ℕ) [Fact p.Prime]

theorem treeRelations_give_all_of_count (hC : Count_Cut p) (hE : Exp_Cut) (hF : ProfiniteSurfaceGroupLocal.Fr_Cut) : Exact_Cut p := by
  intro F _ _ _ _ _ _ k n g G α β x j0 b0 ht hP hW hc hn hR hT h0
  classical
  obtain ⟨e0, he0⟩ := hF F g n α β x (Nat.succ_le_of_lt (Fin.pos j0)) hP
  have hy := good_cyc (matching_at_vertex_of_wk hW)
  have key : ∀ i : Fin k ⊕ Fin n, Free G j0 b0 (flagOfEdgeOrLeg i) → ∀ m : ℕ, 0 < m →
      ∃ χ : F →* Multiplicative (ZMod m), IsLocallyConstant χ ∧ χ (zb G (flagOfEdgeOrLeg i)) = Multiplicative.ofAdd 1 ∧
        characterFlagDefect G x χ i = 1 := by
    intro i hi m hm
    have : NeZero m := ⟨hm.ne'⟩
    obtain ⟨c, c1, c2⟩ := exists_coprime_exponents_of_wk hE hW (Multiplicative (ZMod m))
    obtain ⟨hU, hX⟩ := hC F k n g G x e0 j0 b0 ht (Multiplicative (ZMod m)) c he0 hW hc hn hR c1 c2
    obtain ⟨ξ, x1, x2⟩ := hX (fun _ _ => 1) (fun _ _ => 1)
      (fun b => if b = flagOfEdgeOrLeg i then Multiplicative.ofAdd 1 else 1) fun _ => 1
    obtain ⟨⟨χ, q⟩, ⟨u1, -, -, u2, -⟩, -⟩ := hU _ _ _ _ x1
    have u3 : ∀ b : GraphFlag k n, Free G j0 b0 b → χ (zb G b) = if b = flagOfEdgeOrLeg i then Multiplicative.ofAdd 1 else 1 :=
      fun b hb => ((u2 b).trans (mul_inv_cancel_comm _ _)).trans (x2 b hb)
    refine ⟨χ, u1, (u3 _ hi).trans (if_pos rfl), ?_⟩
    exact characterFlagDefect_eq_one_of_other_freeFlags hW χ u1 (prod_character_cusps_eq_one χ hP.1) hT h0 i fun b hb hne => (u3 b hb).trans (if_neg hne)
  refine ⟨fun e => ?_, fun j => ?_⟩
  · by_cases h1 : IsTreeEdge G b0 e
    · exact hT e h1
    have h2 : (G.t e)⁻¹ * G.y (Sum.inl (e, true)) * G.t e ∈ Cyc (G.y (Sum.inl (e, false))) :=
      (mem_procyclic_conj_iff _ _ _).1 (hW.2.1 e ▸ self_mem_procyclic₂ _)
    have h3 : G.y (Sum.inl (e, false)) * ((G.t e)⁻¹ * G.y (Sum.inl (e, true)) * G.t e) = 1 := by
      refine eq_one_of_mem_procyclic_of_characters (z := zb G (Sum.inl (e, false))) (hy _ ▸ mul_mem (self_mem_procyclic₂ _) h2) fun m hm => ?_
      obtain ⟨χ, k1, k2, k3⟩ := key (Sum.inl e) (Or.inr ⟨e, h1, rfl⟩) m hm
      refine ⟨χ, k1, k2, ?_⟩
      rw [map_mul, map_mul, map_mul, map_inv, inv_mul_cancel_comm]
      exact k3
    have h4 : ∀ T Z W : F, T * Z * T⁻¹ * W = T * (Z * (T⁻¹ * W * T)) * T⁻¹ := fun T Z W => by group
    unfold EdgeRelation
    rw [h4, h3, mul_one, mul_inv_cancel]
  · by_cases h1 : j = j0
    · exact h1 ▸ h0
    obtain ⟨s, hs⟩ := hW.2.2 j
    have h3 : G.y (Sum.inr j) * (s * x j * s⁻¹)⁻¹ = 1 := by
      refine eq_one_of_mem_procyclic_of_characters (z := zb G (Sum.inr j)) (hy _ ▸ mul_mem (self_mem_procyclic₂ _) (inv_mem (hs ▸ self_mem_procyclic₂ _))) fun m hm => ?_
      obtain ⟨χ, k1, k2, k3⟩ := key (Sum.inr j) (Or.inl ⟨j, h1, rfl⟩) m hm
      refine ⟨χ, k1, k2, ?_⟩
      rw [map_mul, map_inv, map_mul, map_mul, map_inv, mul_inv_cancel_comm]
      exact k3
    exact (isConj_iff.2 ⟨s, (mul_inv_eq_one.1 h3).symm⟩).symm

end
end AbsoluteGrothendieck.ProfiniteNodalTheorem.TreeMatching
