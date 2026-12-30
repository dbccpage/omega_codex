import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.KummerCharacters.MarkedGaloisAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Main

namespace AbsoluteGrothendieck.PuncturedLineInertia.LineKummerCharacters
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def freeProPFiniteRankFinitelyGenerated : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F], ProP p F → IsFreeProP p (⊤ : Subgroup F) →
    ∃ S : Finset F, (Subgroup.closure (S : Set F)).topologicalClosure = ⊤
def genusZeroMarkedGroupIsFree : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] (n : ℕ) (α β : Fin 0 → F)
    (x : Fin n → F), MarkSys p α β x → IsFreeProP p (⊤ : Subgroup F)

theorem localTheoremConverse_of_marked_of_lang_of_hodgeTate (hPi : PuncturedLineGroupMarked p) (hLa : LangStatement p) (hFG : freeProPFiniteRankFinitelyGenerated p) (hG : PuncturedLineHomologyHodgeTate p) : LocalTheoremConverse p := by
  intro hp G1 H0 F _ _ _ _ _ _ ρ1 ρ n α β x hn hA hL
  obtain ⟨hP, hF, x', h1, h2, h3, h4, -⟩ := hPi G1 H0 F ρ1 ρ n α β x hn hA hL
  have h5 := hG hp G1 H0 F ρ1 ρ n x hn hA hL
  have hM : MarkedGaloisHypotheses p H0 F ρ α β x' := ⟨⟨hp, isOpen_inertia_subgroup_of_act1 p hA, hP, hF, markedAction_of_act1 p hA, h5⟩, h2, h3⟩
  exact ⟨x', h1, hM, h4, hLa G1 H0 F ρ1 ρ hA (hFG F hP hF) h5, AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.Top.genus_zero_weights_zero_one p H0 F ρ 0 n α β x' hM rfl⟩

theorem isLine1_of_ext_of_ns1 (hLa : LangStatement p) (hFG : freeProPFiniteRankFinitelyGenerated p) (h0 : GenusZeroLocalTheoremSplit p) (G1 : Subgroup (padicAbsGaloisGroup p))
    (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (ρ1 : G1 →* MulAut F) (ρ : H0 →* MulAut F) (n : ℕ) (α β : Fin 0 → F)
    (x : Fin n → F) (hM : MarkedGaloisHypotheses p H0 F ρ α β x) (hE : Ext p ρ1 ρ x) (hn : 3 ≤ n) (hN : NoStableNoncuspidalProcyclic p ρ1 x) :
    IsLine1 p ρ1 x :=
  h0 G1 H0 F ρ1 ρ n α β x hM hE
    (hLa G1 H0 F ρ1 ρ (act1_of_ext p hE) (hFG F hM.1.2.2.1 hM.1.2.2.2.1) hM.1.2.2.2.2.2) hn hN

theorem localTheoremEquivalence_of_split_of_hodgeTate (hLa : LangStatement p) (hFG : freeProPFiniteRankFinitelyGenerated p) (hMF : genusZeroMarkedGroupIsFree p) (h0 : GenusZeroLocalTheoremSplit p) (hG : PuncturedLineHomologyHodgeTate p) :
    LocalTheoremEquivalence p := by
  intro hp G1 H0 F _ _ _ _ _ _ ρ1 ρ n α β x hn hP hS hE hN
  have hA := act1_of_ext p hE
  exact ⟨fun h5 => isLine1_of_ext_of_ns1 p hLa hFG h0 G1 H0 F ρ1 ρ n α β x
    ⟨⟨hp, isOpen_inertia_subgroup_of_act1 p hA, hP, hMF F n α β x hS, markedAction_of_act1 p hA, h5⟩, hS, marked_of_ext p hE⟩ hE hn hN,
    hG hp G1 H0 F ρ1 ρ n x hn hA⟩

theorem existsCompleteCurveInstance_of_localTheoremConverse (hNu : Nu_Cut p) (hEx : PuncturedLineGroupExists p) (hZN : StableProcyclicClassMem p) (hC : LocalTheoremConverse p) : ExistsCompleteCurveInstance p := by
  intro hp
  obtain ⟨ε, hε⟩ := hNu.1
  obtain ⟨H0, F, i1, i2, i3, i4, i5, i6, ρ1, ρ, x, π, hA, hW⟩ := hEx hp ⊤ 3 ![some 0, some 1, none] ε
    isOpen_univ le_rfl (by
      intro a b h
      fin_cases a <;> fin_cases b <;> simp_all) (by
      intro σ c a h
      fin_cases c
      · obtain rfl : (0 : Qb p) = a := Option.some.inj h
        exact map_zero _
      · obtain rfl : (1 : Qb p) = a := Option.some.inj h
        exact map_one _
      · exact absurd h (by simp)) hε
  obtain ⟨x', h1, hM, hE, hT, hW1⟩ := hC hp ⊤ H0 F ρ1 ρ 3 Fin.elim0 Fin.elim0 x le_rfl hA
    ((isLine1_iff p ρ1 x).2 ⟨_, π, ε, hW⟩)
  exact ⟨⊤, H0, F, i1, i2, i3, i4, i5, i6, ρ1, ρ, Fin.elim0, Fin.elim0, x', rfl, hM, hE, hT,
    ns1_of_noStableNoncuspidalClass p hA (hZN H0 F ρ 3 x' hM.1.2.1 hM.1.2.2.1 hM.1.2.2.2.2.1
      (AbsoluteGrothendieck.CuspedSurfaceGroupWeights.cuspSupportTripod_holds p H0 F ρ 0 3 _ _ x' hM rfl rfl)), hW1,
    (isLine1_iff p ρ1 x').2 ⟨_, π, ε, isPi_conj p hW.1 h1, hW.2⟩⟩

end
end AbsoluteGrothendieck.PuncturedLineInertia.LineKummerCharacters
