import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.OpenSubgroupCurve.UnramifiedPlaces
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.OpenSubgroupCurve.OneCuspCharacter
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.OpenSubgroupCurve.CoordinateRoots
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.OpenSubgroupCurve.FinitePoints
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.OpenSubgroupCurve.OpenSubgroupRank

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.Lc
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers.CP
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem place_mv_self_iff_mem_cyc_conj {X : R.Ctx p} {A : R.Arith X} (T : R.Pre A) {B O : Place (Qb p) T.KK} {y t : X.F}
    (hB : ∀ f : X.F, T.MapsPlaceTo₄ f B B ↔ f ∈ Cyc y) (ht : T.MapsPlaceTo₄ t B O) (f : X.F) :
    T.MapsPlaceTo₄ f O O ↔ f ∈ Cyc (t * y * t⁻¹) := by
  rw [mem_cyc_conj_iff_conj_mem_cyc, ← hB]
  constructor
  · intro h
    have h1 := place_mv_trans T (place_mv_trans T ht h) (place_mv_symm T ht)
    rwa [← mul_assoc] at h1
  · intro h
    have h1 := place_mv_trans T (place_mv_trans T (place_mv_symm T ht) h) ht
    have e : t * (t⁻¹ * f * t * t⁻¹) = f := by group
    rwa [e] at h1

variable (p) in
theorem lineCover_lc : OpenSubgroupIsCurveGroup p := by
  intro X A n α β x d π ε T j c0 c1 V hn hPi hM hFr hE hj hR h1 h01 hV hx
  obtain ⟨R, b, hb, hRk⟩ := exists_isFreeProPBasis_rank_eq_one_add_index_mul p X hn hM hFr V hV
  obtain ⟨a, ha, ha0, ha1, -⟩ := exists_injective_enumeration_finite_points hn d hPi.1 c0 c1 h1 h01
  obtain ⟨B, hB, hO⟩ := exists_place_stabiliser_cyc_and_transitive T j hE hj hPi ha0
  refine ⟨{ T := T, full := hE, V := V, V_open := hV, R := R, b := b, free := hb, d := n - 2, d1 := by omega,
            a := a, inj := ha, kum := fun i => ?_, unr := fun O h => ?_, chars := fun O0 h0 => ?_ }, rfl, ?_⟩
  · obtain ⟨c, -, hc⟩ := ha1 i
    exact kummer_exists_compatible_roots_x_sub T j π d hPi.2.2.2.1 hR ⟨c1, h1⟩ (a i) ⟨c, hc⟩
  · obtain ⟨t, ht⟩ := hO O h
    exact par_x_sub_algebraMap_of_stabiliser_le T j hE hj V O h fun f hf =>
      MalnormalProcyclic.cyc_le_of_isClosed₂ (V.isClosed_of_isOpen hV) (hx t) ((place_mv_self_iff_mem_cyc_conj T hB ht f).1 hf)
  · obtain ⟨t0, ht0⟩ := hO O0 h0
    obtain ⟨l, hl, hl2⟩ := exists_isHom_ne_zero_iff_double_coset X.p2 X.proP hFr hM V hV h01 t0
    refine ⟨l, hl, fun O ν h hν => ?_⟩
    obtain ⟨t, ht⟩ := hO O h
    rw [hl2 t ν (Subgroup.ext fun f => by rw [hν.1, Subgroup.mem_inf, place_mv_self_iff_mem_cyc_conj T hB ht, and_comm])]
    constructor
    · rintro ⟨w, hw, s, hs, e⟩
      refine ⟨w, hw, ?_⟩
      have h2 := place_mv_trans T (place_mv_trans T (place_mv_symm T ht) (place_mv_symm T ((hB s).2 hs))) ht0
      have e2 : t0 * (s⁻¹ * t⁻¹) = w := by rw [e]; group
      rwa [e2] at h2
    · rintro ⟨w, hw, h2⟩
      have h3 := place_mv_trans T (place_mv_trans T ht0 (place_mv_symm T h2)) (place_mv_symm T ht)
      exact ⟨w, hw, _, (hB _).1 h3, by group⟩
  · show Module.finrank (RatFunc (Qb p)) (T.M V) * (n - 2) + 1 = R
    rw [finrank_fixedField_eq_index p T hE j π hj V hV, hRk, add_comm]

end
end AbsoluteGrothendieck.CurveHodgeTateWeights.Lc
