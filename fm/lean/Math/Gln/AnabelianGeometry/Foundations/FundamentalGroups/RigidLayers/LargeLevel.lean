import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.RigidLayers.Statements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrattiniOpenness.KummerInduction
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerGeneration.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.RigidLayers.ClosedStabiliser
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Descent.FrattiniImage
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrattiniOpenness.OpenOfFiniteFixedField
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CofinalLayers.GenusZeroCase
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CofinalLayers.PicardDivisibility
import Gln.AnabelianGeometry.Foundations.Curves.FundamentalGroups.Specialization.ValuationSubringExtension

noncomputable section

namespace PadicSections
namespace G
namespace MarkedCurveModel

open B UltralimitFunctionField

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

theorem isOpen_frattini_towerGaloisGroup {p : ℕ} (hk : IsAlgClosed k) (hA : IsAlgClosed A) (halg : Algebra.IsAlgebraic L A)
    (hL : B.IsFunField k L) (hp : p.Prime) (hc : CharP k p) (hl : l.Prime) (hlp : l ≠ p)
    (hPic : UltralimitFunctionField.PicAll) (hS : S.Finite) (m : ℕ) :
    IsOpen (FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ k L A l S) l m : Set (towerGaloisGroup₂ k L A l S)) :=
  FrattiniOpenByKummer.frattiniSeriesIsOpen_of_towerKummerTheory TowerGaloisKummerLayer.towerGaloisKummerGenerated_holds hPic towerKummerTheory_holds k L A p l hk hc hp hl hlp hL hA halg S hS m

theorem exists_frattini_le_of_isOpen (hl : l.Prime) [CompactSpace (towerGaloisGroup₂ k L A l S)]
    (H : Subgroup (towerGaloisGroup₂ k L A l S)) (hH : IsOpen (H : Set (towerGaloisGroup₂ k L A l S))) :
    ∃ m, FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ k L A l S) l m ≤ H := by
  by_contra hne
  simp only [not_exists] at hne
  let t : ℕ → Set (towerGaloisGroup₂ k L A l S) := fun m => (FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ k L A l S) l m : Set _) ∩ (H : Set _)ᶜ
  have htd : ∀ i, t (i + 1) ⊆ t i := fun i x hx =>
    ⟨FrattiniSeriesMap.frattiniSeries_succ_le l i hx.1, hx.2⟩
  have htn : ∀ i, (t i).Nonempty := by
    intro i
    obtain ⟨x, hx, hxH⟩ := Set.not_subset.1 (hne i)
    exact ⟨x, hx, hxH⟩
  have htc : ∀ i, IsClosed (t i) := fun i =>
    (FrattiniClosedOpen.isClosed_frattiniSeries _ l i).inter (isClosed_compl_iff.2 hH)
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed t htd htn
    (htc 0).isCompact htc
  rw [Set.mem_iInter] at hx
  have h1 : x = 1 := FrattiniLayerStabilizer.eq_one_of_forall_mem_frattini hl x fun m => (hx m).1
  exact (hx 0).2 (h1 ▸ H.one_mem)

theorem exists_mem_twStab_ne_one (hS0 : S.Nonempty)
    (hcu : ∀ (W : towerPlace k L A l S) (V : HPlace k L), V ∈ S → twOverSet k L {V} _ W.1 → twStab W ≠ ⊥) :
    ∃ (W : towerPlace k L A l S) (δ : towerGaloisGroup₂ k L A l S), δ ∈ twStab W ∧ δ ≠ 1 := by
  obtain ⟨V, hV⟩ := hS0
  obtain ⟨U, hU⟩ := PadicSections.K.S3SpecCut.pointExtensionExists_holds L (twT k L A l S) V.1
  have hne : U ≠ ⊤ := by
    intro h
    apply V.2.2
    refine eq_top_iff.2 fun x _ => ?_
    have hx : algebraMap L (twT k L A l S) x ∈ U := h ▸ ValuationSubring.mem_top _
    rw [← hU]
    exact ValuationSubring.mem_comap.2 hx
  have hkU : ∀ c : k, algebraMap L (twT k L A l S) (algebraMap k L c) ∈ U := by
    intro c
    have h1 : algebraMap k L c ∈ V.1 := V.2.1 c
    rw [← hU] at h1
    exact ValuationSubring.mem_comap.1 h1
  let W : towerPlace k L A l S := ⟨U, hne, hkU⟩
  have hW := hcu W V hV ⟨V, rfl, hU⟩
  obtain ⟨⟨δ, hδ⟩, hδ1⟩ := (Subgroup.ne_bot_iff_exists_ne_one).1 hW
  exact ⟨W, δ, hδ, fun h => hδ1 (Subtype.ext h)⟩

theorem exists_large_frattini_level {p : ℕ} (hk : IsAlgClosed k) (hA : IsAlgClosed A)
    (halg : Algebra.IsAlgebraic L A) (hL : B.IsFunField k L) (hp : p.Prime) (hc : CharP k p)
    (hl : l.Prime) (hlp : l ≠ p) (hPic : UltralimitFunctionField.PicAll) (hS : twHypS (k := k) (L := L) S)
    (hS0 : S.Nonempty)
    (hcu : ∀ (W : towerPlace k L A l S) (V : HPlace k L), V ∈ S → twOverSet k L {V} _ W.1 → twStab W ≠ ⊥) :
    ∃ m₁, (∀ m, m₁ ≤ m → @GenusGeTwo k (towerLayerField (FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ k L A l S) l m)) _ _
        (layerConstantAlgebra (FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ k L A l S) l m))) ∧
      ∃ (W : towerPlace k L A l S) (δ : towerGaloisGroup₂ k L A l S), δ ∈ twStab W ∧
        ∀ m, m₁ ≤ m → δ ∉ FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ k L A l S) l m := by
  have hlk : (l : k) ≠ 0 := by
    intro h
    have hd : p ∣ l := (CharP.cast_eq_zero_iff k p l).1 h
    exact hlp ((Nat.prime_dvd_prime_iff_eq hp hl).1 hd).symm
  have hB : twBase k L A l := ⟨hk, hL, hA, halg, hl, hlk⟩
  have : CompactSpace (towerGaloisGroup₂ k L A l S) := (galois_towerGroup_isProL k L A l S hB).2.1
  have hT : genRigCofHyp k L A l S := ⟨hk, genRigCofPic_of hk hp hc hPic, hL, hA, halg, hl, hlk, hS⟩
  have hop := isOpen_frattini_towerGaloisGroup hk hA halg hL hp hc hl hlp hPic hS.1
  obtain ⟨H₀, -, hH₀o, hG⟩ := genRigCof_top towerKummerTheory_holds hT
  obtain ⟨m₃, hm₃⟩ := exists_frattini_le_of_isOpen hl H₀ hH₀o
  obtain ⟨W, δ, hδ, hδ1⟩ := exists_mem_twStab_ne_one hS0 hcu
  have hex : ∃ m₂, δ ∉ FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ k L A l S) l m₂ := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hδ1 (FrattiniLayerStabilizer.eq_one_of_forall_mem_frattini hl δ h)
  obtain ⟨m₂, hm₂⟩ := hex
  refine ⟨max m₂ m₃, fun m hm => ?_, W, δ, hδ, fun m hm h => hm₂ ?_⟩
  · have hle : FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ k L A l S) l m ≤ H₀ :=
      (FrattiniSeriesMap.frattiniSeries_antitone l (le_of_max_le_right hm)).trans hm₃
    exact genRigCof_genusUp k L A l S hT H₀ _ hH₀o hle (hop m) hG
  · exact FrattiniSeriesMap.frattiniSeries_antitone l (le_of_max_le_left hm) h

end MarkedCurveModel
end G
end PadicSections
