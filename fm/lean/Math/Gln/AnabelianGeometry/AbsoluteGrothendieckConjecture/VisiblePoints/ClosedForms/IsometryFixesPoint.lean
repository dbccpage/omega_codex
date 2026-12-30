import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VisiblePoints.ClosedForms.SubfieldDerivations
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VisiblePoints.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.EigensectionClasses.PointClasses
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.EtaBound.StabiliserIndex

namespace AbsoluteGrothendieck.W80.Clo
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 Filter Topology AbsoluteGrothendieck.W72 AbsoluteGrothendieck.W71.Ch AbsoluteGrothendieck.W72.Eta
noncomputable section

theorem isometryFixesPointReduction_holds (p : ℕ) [Fact p.Prime] : IsometryFixesPointReduction p := by
  intro hC1 hR1 hCLO hII n
  classical
  obtain ⟨la, hla, hIIn⟩ := hII n
  refine ⟨la, hla, fun X M M' z z' s x' j0 hRn hfull hlev hx' hE0 hsmall γ hγn hγφ hγE i => ?_⟩
  obtain ⟨L, x0, F, hL, D, hD, hdeg, hmem, hclo⟩ := (hCLO X M' z').2 x' hx'
  obtain ⟨r, Y, -, hη⟩ := (hR1 X M' z' hfull hlev x' hx').1
  have hEf : ∀ m k, z'.E x' m k = r * z'.G.frm (z'.c m) Y * z'.G.frm (z'.c k) Y := fun m k => by
    show ∑ i, z'.G.io (z'.c m i) * z'.eta x' i k = r * (∑ i, z'.G.io (z'.c m i) * Y i) * z'.G.frm (z'.c k) Y
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [hη]; ring
  have hioL : ∀ a, z'.G.io a ∈ L := fun a => baseField_le_of_genOver hL (gaussField_constant_mem_subfield z'.G a)
  have hEL : ∀ m k, z'.E x' m k ∈ L := fun m k =>
    show ∑ i, z'.G.io (z'.c m i) * z'.eta x' i k ∈ L from L.sum_mem fun i _ => L.mul_mem (hioL _) (hmem i k)
  let o := s.ι j0
  let e := z'.E x' o o
  have e0 : e ≠ 0 := hE0
  let ys : Fin (M'.d + 1) → z'.G.CC := fun l => z'.E x' l o / e
  have hysL : ∀ l, ys l ∈ L := fun l => L.div_mem (hEL l o) (hEL o o)
  have hyso : ys o = 1 := div_self e0
  have hQ : ∀ (a b c : z'.G.CC), a * e = b * c → a = b * (c / e) := fun a b c h => by
    field_simp
    linear_combination h
  have hEm : ∀ m l, z'.E x' m l = z'.E x' m o * ys l := fun m l =>
    hQ _ _ _ (by simp only [e, hEf]; ring)
  have hηm : ∀ l, z'.eta x' i l = z'.eta x' i o * ys l := fun l =>
    hQ _ _ _ (by simp only [e, hEf, hη]; ring)
  let dd : Fin (M'.d + 1) → z'.G.CC → z'.G.CC := fun l a => D l a / z'.G.θ l
  have hadd : ∀ l, ∀ a ∈ L, ∀ b ∈ L, dd l (a + b) = dd l a + dd l b := fun l a ha b hb => by
    simp only [dd]; rw [(hD l).2.1 a ha b hb, add_div]
  have hmul : ∀ l, ∀ a ∈ L, ∀ b ∈ L, dd l (a * b) = a * dd l b + b * dd l a := fun l a ha b hb => by
    simp only [dd]; rw [(hD l).2.2.1 a ha b hb]; ring
  have hc0 : ∀ l a, dd l (z'.G.io a) = 0 := fun l a => by
    simp only [dd]; rw [(hD l).2.2.2.1 _ ((z'.G.memIffMemRangeEmbedding _).mpr ⟨a, rfl⟩), zero_div]
  have hcloE : ∀ m k l, dd l (z'.E x' m k) = dd k (z'.E x' m l) := fun m k l => by
    show dd l (∑ i, z'.G.io (z'.c m i) * z'.eta x' i k) = dd k (∑ i, z'.G.io (z'.c m i) * z'.eta x' i l)
    rw [subfield_derivation_sum_const_mul L (dd l) (hadd l) (hmul l) _ _ (fun _ => hioL _) (fun _ => hc0 _ _) (fun i => hmem i k),
      subfield_derivation_sum_const_mul L (dd k) (hadd k) (hmul k) _ _ (fun _ => hioL _) (fun _ => hc0 _ _) (fun i => hmem i l)]
    exact Finset.sum_congr rfl fun i _ => by rw [show dd l (z'.eta x' i k) = dd k (z'.eta x' i l) from hclo i k l]
  have hE00 : ∀ l, dd l e = dd o (e * ys l) := fun l => by
    rw [← hEm o l, hcloE o o l]
  have hcore : ∀ (w : z'.G.CC), w ∈ L → (∀ l, dd l w = dd o (w * ys l)) → ∀ l,
      dd l (w / e) = ys l * dd o (w / e) := fun w hw h l =>
    deriv_div_eq_mul_of_closed_forms L dd hadd hmul o ys hysL hyso w e hw (hEL o o) e0 h hE00 l
  let S : Finset (Fin (M'.d + 1)) := Finset.univ.filter fun l => l ∉ Set.range s.ι
  have hS : ∀ l, l ∈ S ↔ l ∉ Set.range s.ι := fun l => by simp [S]
  have htot : ∑ l, z'.G.θ l * ys l = 0 := by
    have h1 := ((hC1 X M' z').2.2.2.2.2.2.2.2 x' hx').2.1 o
    simp only [ys, mul_div_assoc']
    rw [← Finset.sum_div, h1, zero_div]
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (fun l => l ∉ Set.range s.ι)
    (fun l => z'.G.θ l * ys l)
  have hfix : γ (∑ l ∈ Finset.univ.filter (fun l => ¬ l ∉ Set.range s.ι), z'.G.θ l * ys l) =
      ∑ l ∈ Finset.univ.filter (fun l => ¬ l ∉ Set.range s.ι), z'.G.θ l * ys l := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    obtain ⟨j, rfl⟩ := not_not.mp (Finset.mem_filter.mp hl).2
    rw [map_mul]
    congr 1
    · rw [← s.φ_θ j, hγφ]
    · exact hγE j
  have hsum : γ (∑ l ∈ S, z'.G.θ l * ys l) = ∑ l ∈ S, z'.G.θ l * ys l := by
    have h2 : ∑ l ∈ S, z'.G.θ l * ys l =
        -∑ l ∈ Finset.univ.filter (fun l => ¬ l ∉ Set.range s.ι), z'.G.θ l * ys l :=
      eq_neg_of_add_eq_zero_left (hsplit.trans htot)
    rw [h2, map_neg, hfix]
  refine hIIn (M.d + 1) (M'.d + 1) z.G z'.G s.ι s.φ s.φ_norm s.mapCompEmbedding s.φ_θ L x0 F hL D hD
    (hdeg.trans hRn) j0 ys S hS (fun l _ => ⟨hysL l, ?_, fun l' _ => ?_⟩) γ hγn hγφ hsum _
    (L.div_mem (hmem i o) (hEL o o)) fun l' _ => ?_
  · show ‖z'.E x' l o / e‖ ≤ la
    rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr e0)]
    exact hsmall l ((hS l).mp ‹_›)
  · exact hcore _ (hEL l o) (fun l2 => by rw [← hEm l l2, hcloE l o l2]) l'
  · exact hcore _ (hmem i o) (fun l2 => by rw [← hηm l2]; exact hclo i o l2) l'

end
end AbsoluteGrothendieck.W80.Clo
