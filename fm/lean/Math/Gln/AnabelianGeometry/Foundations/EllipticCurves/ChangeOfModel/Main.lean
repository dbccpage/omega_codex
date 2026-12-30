import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ChangeOfModel.SumComparison
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

theorem nearOriginSubgroup_mono {S : Type} [NormedField S] (c : S) {δ δ' : ℝ} (h : δ ≤ δ') : NearOriginSubgroup c δ ≤ NearOriginSubgroup c δ' := by
  apply AddSubgroup.closure_mono
  intro p hp x y hc
  exact ⟨(hp x y hc).1, (hp x y hc).2.trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))⟩

theorem supersingularLift_gamma_sub {l f' : ℕ} [Fact l.Prime] {k' : FinitePadicSubfield l} {ρ' : ℝ} {R' : Type} [NormedCommRing R'] {P' : HeightTwoPeriodRing k' ρ' f' R'}
    {Ω κ : Type} [Field Ω] [Field κ] {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ} (E' : El P' b a ε)
    {g g' : E'.C.toCe.Q} (hg : g ∈ E'.C.toCe.G 1) (hg' : g' ∈ E'.C.toCe.G 1) : E'.γ (g - g') = E'.γ g - E'.γ g' := by
  have hGa : ReadsClassesAsPointsNearZero E'.C E'.la.1 E'.γ := E'.ok.2.2.2.2.2.2
  have h := hGa.2.1 (g - g') (AddSubgroup.sub_mem _ hg hg') g' hg'
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

theorem changeOfModel_of_parts (hN2 : N2) (hN4 : N4) (hG1 : G1) (hE1 : E1) (hM1 : M1) (hM3 : M3) (hL1 : L1) : ChartEnlargementStatement := by
  intro l f r _ k ρ R Ω κ F B _ _ _ _ _ _ _ P b a ε E f' r' k' ρ' R' _ P' E' M M' τ S S' X X' hm
  refine ⟨placeInDisc_le X X' hm, ?_⟩
  obtain ⟨η, hη⟩ := exists_linearEquiv_gamma_at_eq_pointTransport hN4 E E'
  refine ⟨η, fun z n => by rw [hη, tc_pointTransport], ?_⟩
  intro i i' u u' x₀ y₀ j j' hV h0 h0' hj hj' v z z' hz hz'
  obtain ⟨c, p, δ, p', δ', x, y, hx, hN, hN', hcl, hcl'⟩ := exists_small_expansion_lift hE1 hM1 hM3 hL1 E E' X X' hm i i' hV u u' h0 h0'
  obtain ⟨δ₁, hδ₁, hR⟩ := hj c p δ hN
  obtain ⟨δ₂, hδ₂, hR'⟩ := hj' c p' δ' hN'
  have hδ := nonneg_and_lt_one_of_nr hN
  have hδ' := nonneg_and_lt_one_of_nr hN'
  have hD0 : 0 ≤ max (max δ₁ δ₂) (max δ δ') := le_max_of_le_right (le_max_of_le_left hδ.1)
  have hD1 : max (max δ₁ δ₂) (max δ δ') < 1 := max_lt (max_lt hδ₁ hδ₂) (max_lt hδ.2 hδ'.2)
  have hw : ∀ n, E'.toSv.at (η (j z) - j' z') n ∈ E'.C.toCe.G (max (max δ₁ δ₂) (max δ δ')) := by
    intro n
    obtain ⟨h, hzn⟩ := hz n
    obtain ⟨h', hzn'⟩ := hz' n
    obtain ⟨s, s', hs, hs', hio, hio', hnear⟩ := pointComparison_ind hG1 E E' X X' hm hV hN hN' hcl hcl' hx (v n) h
    have r1 := hR z n s hs (by rw [hzn, hio h, sub_self]; exact AddSubgroup.zero_mem _)
    have r2 := hR' z' n s' hs' (by rw [hzn', hio' h', sub_self]; exact AddSubgroup.zero_mem _)
    have r1' := (pointTransport_mem_Eb_iff (supersingularLift_la_eq E E') δ₁ _).2 r1
    rw [map_sub, ← hη] at r1'
    unfold DiscPointSum at hnear
    have hg1 : E'.toSv.at (η (j z)) n ∈ E'.C.toCe.G 1 := ((η (j z)).1 n).2
    have hg2 : E'.toSv.at (j' z') n ∈ E'.C.toCe.G 1 := ((j' z').1 n).2
    have hsub : E'.γ (E'.toSv.at (η (j z) - j' z') n) =
        E'.γ (E'.toSv.at (η (j z)) n) - E'.γ (E'.toSv.at (j' z') n) := supersingularLift_gamma_sub E' hg1 hg2
    have hmem : E'.γ (E'.toSv.at (η (j z) - j' z') n) ∈ NearOriginSubgroup E'.la.1 (max (max δ₁ δ₂) (max δ δ')) := by
      rw [hsub]
      have e : E'.γ (E'.toSv.at (η (j z)) n) - E'.γ (E'.toSv.at (j' z') n) =
          (E'.γ (E'.toSv.at (η (j z)) n) - PointTransport₂ (supersingularLift_la_eq E E') (s.sum fun q m => m • (p q.1 q.2 - p q.1 0))) +
          (PointTransport₂ (supersingularLift_la_eq E E') (s.sum fun q m => m • (p q.1 q.2 - p q.1 0)) -
            (s'.sum fun q m => m • (p' q.1 q.2 - p' q.1 0))) -
          (E'.γ (E'.toSv.at (j' z') n) - (s'.sum fun q m => m • (p' q.1 q.2 - p' q.1 0))) := by abel
      rw [e]
      refine AddSubgroup.sub_mem _ (AddSubgroup.add_mem _ ?_ ?_) ?_
      · exact nearOriginSubgroup_mono _ (le_max_of_le_left (le_max_left _ _)) r1'
      · exact nearOriginSubgroup_mono _ (le_max_right _ _) hnear
      · exact nearOriginSubgroup_mono _ (le_max_of_le_left (le_max_right _ _)) r2
    have hin : E'.toSv.at (η (j z) - j' z') n ∈ E'.C.toCe.G 1 := AddSubgroup.sub_mem _ hg1 hg2
    have := (filtrationClassOfPoint_spec E' hD0 hD1.le hmem).1
    rwa [filtrationClassOfPoint_eq E' hin] at this
  obtain ⟨y0, -, huniq⟩ := hN2 l E'.K E'.C.toCe (max (max δ₁ δ₂) (max δ δ')) (fun _ => 0) Fact.out
    (ck_norm_prime_lt_one E'.C) hD0 hD1 (fun n => ⟨AddSubgroup.zero_mem _, by simp⟩)
  have e1 := huniq (η (j z) - j' z') (fun n => by rw [sub_zero]; exact hw n)
  have e2 := huniq 0 (fun n => by
    rw [sub_zero]
    have : E'.C.toCe.at (0 : E'.C.toCe.Z l) n = 0 := rfl
    rw [this]; exact AddSubgroup.zero_mem _)
  exact sub_eq_zero.1 (e1.trans e2.symm)
end PadicSections.G.LocalCurveModels
