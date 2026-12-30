import Mathlib
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.BaseChange.PolynomialRing
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.GroupRing

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.ComponentTranslation Finset

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

def expSumsGaussDense (S : W4Base p Cp G) (C1 : Subfield Cp) : Prop :=
  ∀ g ∈ AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.Lift.lieCoordPolySubring S C1, ∀ ε : ℝ, 0 < ε →
    ∃ (u : Finset (padicRationalSpace p S.h)) (d : padicRationalSpace p S.h → Cp), (∀ t ∈ u, t ∈ S.T ∧ d t ∈ C1) ∧
      S.gauss (g - ∑ t ∈ u, MvPowerSeries.C (d t) * S.expLin (S.lin t)) ≤ ε

theorem expDense_of (S : W4Base p Cp G) (C1 : Subfield Cp) (hden : expSumsGaussDense S C1) :
    AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.Lift.liePolyComponentsExpDense S C1 := by
  classical
  intro n hTn s g hg hdist ε hε
  have hex : ∀ a : padicRationalSpace p S.h, ∃ (u : Finset (padicRationalSpace p S.h)) (d : padicRationalSpace p S.h → Cp),
      a ∈ s → (∀ t ∈ u, t ∈ S.T ∧ d t ∈ C1) ∧
        S.gauss (g a - ∑ t ∈ u, MvPowerSeries.C (d t) * S.expLin (S.lin t)) ≤ ε := by
    intro a
    by_cases ha : a ∈ s
    · obtain ⟨u, d, h1, h2⟩ := hden (g a) (hg a ha).2 ε hε
      exact ⟨u, d, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨∅, 0, fun h => absurd h ha⟩
  choose u d hud using hex
  set s' := s ∪ s.biUnion (fun a => (u a).image (a + ·)) with hs'
  set c : padicRationalSpace p S.h → Cp := fun v =>
    ∑ a ∈ s, ∑ t ∈ (u a).filter (fun t => a + t = v), d a t with hc
  have hTcl : ∀ a ∈ s, ∀ t ∈ u a, t ∈ AddSubgroup.closure S.T := fun a ha t ht =>
    AddSubgroup.subset_closure ((hud a ha).1 t ht).1
  have hmap : ∀ a ∈ s, ∀ t ∈ u a, a + t ∈ s' := fun a ha t ht =>
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_image_of_mem _ ht⟩)
  have hcv : ∀ a0 ∈ s, ∀ v, v - a0 ∈ AddSubgroup.closure S.T →
      c v = ∑ t ∈ (u a0).filter (fun t => a0 + t = v), d a0 t := by
    intro a0 ha0 v hv
    rw [hc]
    simp only
    rw [Finset.sum_eq_single a0]
    · intro a ha hne
      apply Finset.sum_eq_zero
      intro t ht
      obtain ⟨htu, hat⟩ := Finset.mem_filter.mp ht
      exfalso; apply hne
      apply hdist a ha a0 ha0
      have e : a - a0 = (v - a0) - t := by rw [← hat]; abel
      rw [e]; exact sub_mem hv (hTcl a ha t htu)
    · intro h; exact absurd ha0 h
  have hG : ∀ a0 ∈ s, expSumComponentAt S s' c a0 =
      ∑ t ∈ u a0, MvPowerSeries.C (d a0 t) * S.expLin (S.lin t) := by
    intro a0 ha0
    unfold expSumComponentAt
    rw [← Finset.sum_fiberwise_of_maps_to (s := u a0)
      (t := s'.filter (fun v => v - a0 ∈ AddSubgroup.closure S.T)) (g := fun t => a0 + t)
      (fun t ht => Finset.mem_filter.mpr ⟨hmap a0 ha0 t ht, by simpa using hTcl a0 ha0 t ht⟩)]
    refine Finset.sum_congr rfl fun v hv => ?_
    obtain ⟨_, hvT⟩ := Finset.mem_filter.mp hv
    rw [hcv a0 ha0 v hvT, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t ht => ?_
    obtain ⟨_, hat⟩ := Finset.mem_filter.mp ht
    rw [← hat]; congr 3; abel
  refine ⟨s', c, Finset.subset_union_left, ?_, ?_, ?_⟩
  · intro v hv
    rcases Finset.mem_union.mp hv with hv | hv
    · refine ⟨(hg v hv).1, ?_⟩
      rw [hc]
      exact Subfield.sum_mem _ fun a ha => Subfield.sum_mem _ fun t ht =>
        ((hud a ha).1 t (Finset.mem_filter.mp ht).1).2
    · obtain ⟨a, ha, hva⟩ := Finset.mem_biUnion.mp hv
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hva
      refine ⟨add_mem (hg a ha).1 (hTn ((hud a ha).1 t ht).1), ?_⟩
      rw [hc]
      exact Subfield.sum_mem _ fun a ha => Subfield.sum_mem _ fun t ht =>
        ((hud a ha).1 t (Finset.mem_filter.mp ht).1).2
  · intro a ha
    rw [hG a ha]
    refine ⟨Subring.sum_mem _ fun t ht => Subring.mul_mem _ (C_mem_OP S _) ?_,
      (hud a ha).2⟩
    exact ⟨isRestricted_expLin_of_small S ((mem_smallExponents_iff S).mp ((hud a ha).1 t ht).1),
      fun _ => Subfield.mem_top _⟩
  ·
    have hL : ∑ a ∈ s, S.mono a (expSumComponentAt S s' c a) =
        ∑ a ∈ s, ∑ t ∈ u a, S.mono (a + t) (MvPowerSeries.C (d a t)) := by
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [hG a ha, groupRingMonomial_sum]
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [groupRingMonomial_add_eq_mul_expLin S ((hud a ha).1 t ht).1]
    have hR : ∑ v ∈ s', S.mono v (MvPowerSeries.C (c v)) =
        ∑ a ∈ s, ∑ t ∈ u a, S.mono (a + t) (MvPowerSeries.C (d a t)) := by
      have e1 : ∀ v, S.mono v (MvPowerSeries.C (c v)) =
          ∑ a ∈ s, ∑ t ∈ (u a).filter (fun t => a + t = v), S.mono v (MvPowerSeries.C (d a t)) := by
        intro v
        rw [hc]; simp only
        rw [map_sum, groupRingMonomial_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [map_sum, groupRingMonomial_sum]
      simp_rw [e1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [← Finset.sum_fiberwise_of_maps_to (s := u a) (t := s') (g := fun t => a + t)
        (fun t ht => hmap a ha t ht)]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun t ht => ?_
      rw [(Finset.mem_filter.mp ht).2]
    rw [hL, hR]

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition
