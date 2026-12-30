import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SectionDatum.Pushforward
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.FaithfulAction
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.TorsionFree

namespace PadicSections
namespace G

variable {l : ℕ}

def QuotientTotallyDisconnected (l : ℕ) : Prop := ∀ D : SdDatum l, TotallyDisconnectedSpace (DatumQuotientGroup D)

def QuotientIsProL (l : ℕ) : Prop := ∀ D : SdDatum l, CgProL l (DatumQuotientGroup D)

def CharacterCountPrimePowOfLifting (l : ℕ) : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G], l.Prime → CgProL l G → CgLift l G →
    ∀ H : Subgroup G, IsOpen (H : Set G) → ∀ r : ℕ, CgD l H r → ∀ c : ℕ, 1 ≤ c → HasCharacterRankAtPower l H c r

theorem cgSd_free (D : SdDatum l) (hl : l.Prime) (hfr : freeRankFormulaByCharacters D) (hA1 : FreeOfSchreierCount l) :
    ∃ d : ℕ, 1 ≤ d ∧ ∀ x : Fin d → D.E, (∀ χ₁ χ₂ : CgChar l (⊤ : Subgroup D.E),
      (∀ i, χ₁.1 ⟨x i, Subgroup.mem_top _⟩ = χ₂.1 ⟨x i, Subgroup.mem_top _⟩) → χ₁ = χ₂) →
      CgFreeOn l x := by
  obtain ⟨d, hd1, hd, hH⟩ := hfr
  exact ⟨d, hd1, hA1 D.E d hl D.proL hd1 hd hH⟩

theorem cgSd_G2 (D : SdDatum l) (hl : l.Prime) (hrk : characterLiftRankFormula D) (hTd : QuotientTotallyDisconnected l)
    (hPL : QuotientIsProL l) (hDc : CharacterCountPrimePowOfLifting l) (hO : FiniteOrbitOpenCentralizer) (hS : OpenSubgroupsSeparateOne)
    (hSt : StableOpenNormalSubgroup l) (hT : TransferRankLe l) (hI : OpenSubgroupFiniteIndex) : InfiniteOpenConjugates (DatumQuotientGroup D) := by
  haveI := hTd D
  obtain ⟨hL, ⟨m, hm, hd⟩, -, -⟩ := hrk
  have hR : OpenSubgroupRankFormula l (DatumQuotientGroup D) :=
    ⟨_, m, hm, fun H hH c hc => hDc _ hl (hPL D) hL H hH _ (hd H hH) c hc⟩
  have h0 := hd ⊤ isOpen_univ
  exact infiniteOpenConjugates_of_faithful hO hS (cgFaithful_of hl (hPL D) h0 hSt hT hI hR)

theorem cgSd_conj_continuous {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (ph : G ≃ₜ* G) (ga : G) (s : ℕ) :
    Continuous ⇑((ph.toMulEquiv ^ s).trans (MulAut.conj ga)) := by
  have h : ∀ s : ℕ, Continuous ⇑(ph.toMulEquiv ^ s) := by
    intro s
    induction s with
    | zero => exact continuous_id
    | succ s ih =>
      rw [pow_succ]
      exact ih.comp ph.continuous
  have e : ⇑((ph.toMulEquiv ^ s).trans (MulAut.conj ga)) =
      fun x => ga * (ph.toMulEquiv ^ s) x * ga⁻¹ := by
    funext x; simp [MulAut.conj_apply]
  rw [e]
  exact (continuous_const.mul (h s)).mul continuous_const

theorem datum_twisted_conj_fixed_eq_one (D : SdDatum l) (ph : DatumQuotientGroup D ≃ₜ* DatumQuotientGroup D) (hl : l.Prime) (hrk : characterLiftRankFormula D)
    (heig : sdEigC D ph) (hTd : QuotientTotallyDisconnected l) (hPL : QuotientIsProL l) (hA : NotMemFrattiniOfNotMem l)
    (hS : OpenSubgroupsSeparateOne) (hSt : StableOpenNormalSubgroup l) (ga : DatumQuotientGroup D) (s : ℕ) (hs : 1 ≤ s) :
    ∀ g : DatumQuotientGroup D, ((ph.toMulEquiv ^ s).trans (MulAut.conj ga)) g = g → g = 1 := by
  haveI := hTd D
  obtain ⟨-, ⟨m, -, hd⟩, -, -⟩ := hrk
  exact eq_one_of_fixed_of_eigen hl (hPL D) (hd ⊤ isOpen_univ) hA hS hSt _
    (cgSd_conj_continuous ph ga s) (heig ga s hs)

theorem cgSd_tors (D : SdDatum l) (hl : l.Prime) (hrk : characterLiftRankFormula D) (hTd : QuotientTotallyDisconnected l)
    (hPL : QuotientIsProL l) (hA : NotMemFrattiniOfNotMem l) (hS : OpenSubgroupsSeparateOne) (hSt : StableOpenNormalSubgroup l)
    (hU : UnitResidueNotKilledByPow) : ∀ (g : DatumQuotientGroup D) (a : ℕ), g ^ (l ^ a) = 1 → g = 1 := by
  haveI := hTd D
  obtain ⟨hL, ⟨m, -, hd⟩, -, -⟩ := hrk
  exact cgTorsFree_of hl (hPL D) (hd ⊤ isOpen_univ) hA hS hSt hU hL

end G
end PadicSections
