import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.BackAndForthGluing.Defs
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrattiniOpenness.Statement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.StabiliserMatching.ConjugacyFromLevels
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.StabiliserMatching.ConjugatePlaces
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Descent.RestrictionTransitivity
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Descent.FrattiniImage
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Restriction.Stabilisers
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Restriction.Existence
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Restriction.Uniqueness
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Transitivity
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Profinite

noncomputable section

namespace PadicSections
namespace G
namespace LabelMonotonicity

open B FrattiniFrame LabelledGroupData LevelPointProjections InverseLimitStatements CurveSequenceStatements TowerRestriction RestrictionUniqueTrans

variable {p l m b n s : ℕ} {Q : Type} [Group Q]

theorem curve_restrictionHypotheses (c : Curve p l m b n s Q) : TowerRestrictionHypotheses c.k c.L c.A l :=
  ⟨c.hyp.1.1, c.hyp.1.2.1, c.hyp.1.2.2.1, c.hyp.1.2.2.2.1, c.hyp.1.2.2.2.2.1,
    c.hyp.1.2.2.2.2.2.1⟩

theorem l_ne_p (c : Curve p l m b n s Q) : l ≠ p := by
  intro h
  have := c.hyp.2.1
  apply c.hyp.1.2.2.2.2.2.1
  exact (congrArg (fun t : ℕ => (t : c.k)) h).trans (CharP.cast_eq_zero c.k p)

abbrev TT (c : Curve p l m b n s Q) (z : ℕ → HPlace c.k c.L) (N : ℕ) : Set (HPlace c.k c.L) :=
  labelledPlaces c.S (AppendedPlaces c.P z N)

def pr (c : Curve p l m b n s Q) (z : ℕ → HPlace c.k c.L) (N : ℕ) :
    fullTowerGaloisGroup c.k c.L c.A l →* (addedPointsDatum c z N N).Gp :=
  (QuotientGroup.mk' (frattiniSeries₂ (towerGaloisGroup₂ c.k c.L c.A l (TT c z N)) l (max N m))).comp
    (FrattiniFrame.res l (TT c z N) Set.univ)

theorem levelProjection_apply (c : Curve p l m b n s Q) (z : ℕ → HPlace c.k c.L) (N : ℕ)
    (g : fullTowerGaloisGroup c.k c.L c.A l) :
    pr c z N g = (QuotientGroup.mk (FrattiniFrame.res l (TT c z N) Set.univ g) :
      towerGaloisGroup₂ c.k c.L c.A l (TT c z N) ⧸ frattiniSeries₂ (towerGaloisGroup₂ c.k c.L c.A l (TT c z N)) l (max N m)) := rfl

theorem mem_ker_levelProjection (c : Curve p l m b n s Q) (z : ℕ → HPlace c.k c.L) (N : ℕ)
    (g : fullTowerGaloisGroup c.k c.L c.A l) :
    g ∈ (pr c z N).ker ↔
      FrattiniFrame.res l (TT c z N) Set.univ g ∈ frattiniSeries₂ (towerGaloisGroup₂ c.k c.L c.A l (TT c z N)) l (max N m) := by
  rw [MonoidHom.mem_ker, levelProjection_apply]
  exact QuotientGroup.eq_one_iff _

theorem sub_succ (c : Curve p l m b n s Q) (z : ℕ → HPlace c.k c.L) (N : ℕ) :
    TT c z N ⊆ TT c z (N + 1) := by
  rintro x (hx | ⟨j, rfl⟩)
  · exact Or.inl hx
  · refine Or.inr ⟨Fin.castSucc j, ?_⟩
    show Fin.snoc (α := fun _ => HPlace c.k c.L) (AppendedPlaces c.P z N) (z N) (Fin.castSucc j) = AppendedPlaces c.P z N j
    exact Fin.snoc_castSucc (α := fun _ => HPlace c.k c.L) _ _ _

theorem ker_levelProjection_succ_le (c : Curve p l m b n s Q) (z : ℕ → HPlace c.k c.L) (N : ℕ) :
    (pr c z (N + 1)).ker ≤ (pr c z N).ker := by
  intro g hg
  rw [mem_ker_levelProjection] at hg ⊢
  have hR := curve_restrictionHypotheses c
  have htr := RestrictionFrattini.res_trans RestrictionExistence₂.resEx_holds RestrictionUniqueProof.resUniq_holds RestrictionUniqueProof.resTrans_holds l hR
    (sub_succ c z N) (Set.subset_univ _)
  have hfr := RestrictionFrattini.frattiniSeries_map_res_eq RestrictionExistence₂.resEx_holds RestrictionUniqueProof.resUniq_holds l hR (sub_succ c z N)
    (max (N + 1) m)
  have h1 : FrattiniFrame.res l (TT c z N) Set.univ g = FrattiniFrame.res l (TT c z N) (TT c z (N + 1))
      (FrattiniFrame.res l (TT c z (N + 1)) Set.univ g) := by
    rw [← htr]; rfl
  have h2 : FrattiniFrame.res l (TT c z N) Set.univ g ∈
      frattiniSeries₂ (towerGaloisGroup₂ c.k c.L c.A l (TT c z N)) l (max (N + 1) m) := by
    rw [h1, ← hfr]; exact ⟨_, hg, rfl⟩
  exact FrattiniSeriesMap.frattiniSeries_antitone l (max_le_max (Nat.le_succ N) le_rfl) h2

theorem isOpen_ker_pr_fullTowerGaloisGroup (hOp : FrattiniOpenness.FrattiniSeriesIsOpen) (c : Curve p l m b n s Q) (z : ℕ → HPlace c.k c.L) (N : ℕ) :
    IsOpen ((pr c z N).ker : Set (fullTowerGaloisGroup c.k c.L c.A l)) := by
  have hR := curve_restrictionHypotheses c
  have hfin : (TT c z N).Finite := (Set.finite_range _).union (Set.finite_range _)
  have hO := hOp c.k c.L c.A p l c.hyp.1.1 c.hyp.2.1 c.hyp.2.2 c.hyp.1.2.2.2.2.1 (l_ne_p c)
    c.hyp.1.2.1 c.hyp.1.2.2.1 c.hyp.1.2.2.2.1 (TT c z N) hfin (max N m)
  have hc := (RestrictionFrattini.res_cont_surj RestrictionExistence₂.resEx_holds RestrictionUniqueProof.resUniq_holds l hR
    (Set.subset_univ (TT c z N))).1
  have he : ((pr c z N).ker : Set (fullTowerGaloisGroup c.k c.L c.A l)) =
      (FrattiniFrame.res l (TT c z N) Set.univ) ⁻¹'
        (frattiniSeries₂ (towerGaloisGroup₂ c.k c.L c.A l (TT c z N)) l (max N m) : Set _) := by
    ext g; exact mem_ker_levelProjection c z N g
  rw [he]
  exact hO.preimage hc

theorem eq_one_of_forall_levelProjection_eq_one (hU : @TowerExhaustedByLevels p l m b n s Q _) (c : Curve p l m b n s Q) (z : ℕ → HPlace c.k c.L)
    (hN : NewSeq c z) (hC : Covers c z) (σ : fullTowerGaloisGroup c.k c.L c.A l) (h : ∀ N, pr c z N σ = 1) :
    σ = 1 := by
  have hR := curve_restrictionHypotheses c
  apply AlgEquiv.ext
  intro y
  obtain ⟨N, hNy⟩ := hU c z hN hC y
  obtain ⟨y', hy'A, hy'M⟩ := hNy N le_rfl
  have hk : FrattiniFrame.res l (TT c z N) Set.univ σ ∈ frattiniSeries₂ (towerGaloisGroup₂ c.k c.L c.A l (TT c z N)) l (max N m) :=
    (mem_ker_levelProjection c z N σ).1 (h N)
  have hk' : FrattiniFrame.res l (TT c z N) Set.univ σ ∈ frattiniSeries₂ (towerGaloisGroup₂ c.k c.L c.A l (TT c z N)) l N :=
    FrattiniSeriesMap.frattiniSeries_antitone l (le_max_left N m) hk
  have hfix : (FrattiniFrame.res l (TT c z N) Set.univ σ) y' = y' :=
    (IntermediateField.mem_fixedField_iff _ _).1 hy'M _ hk'
  have hres := RestrictionFrattini.res_isRes RestrictionExistence₂.resEx_holds l hR (Set.subset_univ (TT c z N)) σ y' y
    hy'A.symm
  rw [hfix] at hres
  rw [AlgEquiv.one_apply]
  apply Subtype.ext
  rw [← hres, hy'A]

theorem labAt_snoc_of_eq_some {k L : Type} [Field k] [Field L] [Algebra k L] {n s : ℕ} (S : Fin n → HPlace k L)
    (P : Fin s → HPlace k L) (x : HPlace k L) (i : ℕ) (V : HPlace k L) (h : labAt S P i = some V) :
    labAt S (Fin.snoc (α := fun _ => HPlace k L) P x : Fin (s + 1) → HPlace k L) i = some V := by
  unfold labAt at h ⊢
  by_cases hi : i < n
  · rw [dif_pos hi] at h ⊢
    exact h
  · rw [dif_neg hi] at h ⊢
    by_cases hs : i - n < s
    · rw [dif_pos hs] at h
      rw [dif_pos (by omega : i - n < s + 1), ← h]
      have e : (⟨i - n, (by omega : i - n < s + 1)⟩ : Fin (s + 1)) = Fin.castSucc ⟨i - n, hs⟩ := rfl
      rw [e, Fin.snoc_castSucc]
    · rw [dif_neg hs] at h
      exact absurd h (by simp)

theorem sequenceLabelPlace_eq_some_of_le (c : Curve p l m b n s Q) (z : ℕ → HPlace c.k c.L) {N N' i : ℕ} {V : HPlace c.k c.L}
    (h : sequenceLabelPlace c z N i = some V) (hN : N ≤ N') : sequenceLabelPlace c z N' i = some V := by
  induction N', hN using Nat.le_induction with
  | base => exact h
  | succ N' _ ih => exact labAt_snoc_of_eq_some c.S (AppendedPlaces c.P z N') (z N') i V ih

end LabelMonotonicity
end G
end PadicSections
