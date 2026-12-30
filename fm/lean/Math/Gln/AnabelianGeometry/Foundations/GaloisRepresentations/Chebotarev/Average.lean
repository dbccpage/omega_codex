import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Chebotarev.NonprimitivePoints
import Gln.AnabelianGeometry.Foundations.EtaleCohomology.LocalSystems.Induction
import Gln.AnabelianGeometry.Foundations.TraceFormula.SpectralSide.SatakeAtPlace
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.Basic
import Gln.AnabelianGeometry.Foundations.TraceFormula.ConstantFieldExtension.Points
noncomputable section
open Classical Polynomial
namespace PadicSections.G.FunctionFieldLanglands.TraceAveraging
open HE DegreeCharacterDensity ArtinSchreierMonodromy GeometricEquivalenceCharacter ConstantExtensionBaseChange InductionUnramifiedTrace
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {C : CoordinateChart K} {S : ValuationSubringSet K} {l : ℕ} [Fact l.Prime] [Fact C.p.Prime] (h : IsAdmissibleCurveCoordinates C ka S)
include h
theorem pl {n : ℕ} (hn : 1 ≤ n) {z} (hz : z ∈ RationalChartPoints C S n) {s} (hs : ValuationLiesOverPoint C s z) {V : P ka K} (hV : below s = V.1) :
    V.1 ∉ S ∧ V.deg ∣ n ∧ (Prim C n z ↔ V.deg = n) ∧ ∀ z' ∈ RationalChartPoints C S n, ((∃ s, ValuationLiesOverPoint C s z' ∧ below s = V.1) ↔ ¬ Apart C z z') := by
  obtain ⟨T, hT⟩ := exists_finset_places_mem_iff (ka := ka) h.2.2.2.2.1
  obtain ⟨-, p1, p2⟩ := constantExtensionPoints_of_premises constant_extension_holds ka K C S T h hT
  obtain ⟨X, hX, rfl, ⟨ι⟩⟩ := p1 n hn
  obtain ⟨-, p4⟩ := p2 X ι hX
  have cm : ∀ s : ValuationSubring (Cl K), (s.comap (ι : X.L →+* Cl K)).comap (algebraMap K X.L) = below s := fun s => by
    ext a; simp [below]
  have o : ∀ {z W}, IsPlaceOfPoint C X ι W z → ((∃ s, ValuationLiesOverPoint C s z ∧ below s = V.1) ↔ liesOverPlace₄ X V W) := fun ⟨s', a, b⟩ => by
    rw [liesOverPlace₄, ← b, cm]; exact ⟨fun ⟨s, c, d⟩ => (below_eq_of_ov h a c).trans d, fun d => ⟨s', a, d⟩⟩
  obtain ⟨W, hW, -⟩ := (p4 z hz).1
  obtain ⟨-, -, a, -, b, -, c, -⟩ := (p4 z hz).2 W V hW ((o hW).1 ⟨s, hs, hV⟩)
  refine ⟨hV ▸ off h hz hs, a, b, fun z' hz' => ?_⟩
  obtain ⟨W', hW', -⟩ := (p4 z' hz').1
  rw [c z' hz' W' hW', not_not, o hW']
theorem ev (R : Sys C l S) {n : ℕ} (hn : 1 ≤ n) {z} (hz : z ∈ RationalChartPoints C S n) (hd : R.c ∣ n) :
    (R.ev n z).card = R.d ∧ 0 ∉ R.ev n z ∧ R.ev n (th C R.c z) = R.ev n z ∧ ∀ i, 1 ≤ i → R.ev (n * i) z = (R.ev n z).map (· ^ i) := by
  obtain ⟨_, _, -⟩ := chr h
  obtain ⟨s, g, hs, hg⟩ := ex_g h R.hc hn hd hz
  obtain ⟨F, hF⟩ := exF h
  have h1 : HasDegreeOnConstants C (F ^ R.c) R.c := by simpa using hF.pow R.c
  let φ : ConstantExtensionFixingSubgroup C R.c := ⟨_, (mem_constantExtensionGroup_iff_dvd h R.hc h1).2 dvd_rfl⟩
  rw [ev_eq h R hz hs g hg]
  refine ⟨by rw [IsAlgClosed.card_roots_eq_natDegree]; simp, ComplexPowerSumRoots.zero_notMem (Units.mul_inv _), ?_, fun i hi => ?_⟩
  · rw [ev_th h R h1 hz hs hg (φ * g⁻¹ * φ⁻¹).2]
    change (R.ρ (φ * g⁻¹ * φ⁻¹)).val.charpoly.roots = _
    rw [map_mul, map_mul, map_inv _ φ, Units.val_mul, Units.val_mul, Matrix.coe_units_inv, Matrix.charpoly_units_conj]
  · rw [ev_eq h R ⟨hz.1, fun j => fx_of_dvd (Dvd.intro _ rfl) (hz.2 j)⟩ hs (g ^ i) (by rw [← mul_assoc]; exact fr_pow hg hi), ← inv_pow, map_pow,
      Units.val_pow_eq_pow_val, CharpolyRootsOfBlocks.roots_pow _ i hi]
theorem tr (R : Sys C l S) (hc : R.c = 1) {n : ℕ} (hn : 1 ≤ n) {z} (hz : z ∈ RationalChartPoints C S n) : R.tr n z = (R.sat ka).av C n z := by
  obtain ⟨_, _, -⟩ := chr h
  obtain ⟨s, hs, -⟩ := hz.1
  obtain ⟨V, hV⟩ := exists_place_below_eq h hs.1
  obtain ⟨g, hg, e⟩ := exists_frobenius_satake_eq_charpoly_roots h R hc hV
  obtain ⟨i, rfl⟩ := (pl h hn hz hs hV).2.1
  have hi : 1 ≤ i := Nat.pos_of_mul_pos_left hn
  rw [sat_av_eq_psm h _ _ hs hV, e, Nat.mul_div_cancel_left _ (one_le_place_deg₃ h V), psm, Sys.tr, ev_eq h R hz hs (g ^ i) (by rw [← mul_assoc]; exact fr_pow hg hi),
    ← inv_pow, map_pow, Units.val_pow_eq_pow_val, CharpolyRootsOfBlocks.roots_pow _ i hi]
theorem av (hl : l ≠ C.p) : PointsAndPlaces l ka C S := by
  obtain ⟨F, hF⟩ := exF h
  refine ⟨fun n hn => ⟨finite_rationalChartPoints h hn, fun z hz => ⟨frobeniusTwist_mem_rationalChartPoints_of_degree hF hz, fun i => ⟨hz.1, fun j => fx_of_dvd (Dvd.intro _ rfl) (hz.2 j)⟩, ?_⟩⟩, fun V hV => ?_,
    fun A n hn => (finsum_points_eq_finsum_places constant_extension_holds (constantExtensionPoints_of_premises constant_extension_holds) h hn _ _ fun z _ s V a b => sat_av_eq_psm h A n a b).symm,
    AveragingPointCount.np h hl fun n => finite_rationalChartPoints h, fun R => ⟨fun n hn z hz => ⟨ev h R hn hz, fun d => ev0 h R d z⟩, fun c n hn z => tr h R c hn⟩⟩
  · obtain ⟨s, hs, -⟩ := hz.1
    obtain ⟨V, hV⟩ := exists_place_below_eq h hs.1
    exact ⟨V, ⟨⟨s, hs, hV⟩, pl h hn hz hs hV⟩, fun W ⟨⟨s', a, b⟩, _⟩ => Subtype.ext (b.symm.trans ((below_eq_of_ov h a hs).trans hV))⟩
  · obtain ⟨s, -, hs⟩ := FunctionFieldLFunctionRoots₂.exists_valuationSubring_closure_above V.1 V.2.2
    obtain ⟨z, a, b⟩ := exists_rationalChartPoint_over h (one_le_place_deg₃ h V) hs hV dvd_rfl
    exact ⟨z, a, s, b, hs⟩
end PadicSections.G.FunctionFieldLanglands.TraceAveraging
theorem PadicSections.G.FunctionFieldLanglands.hAv_holds : PadicSections.G.FunctionFieldLanglands.HAv := fun _ _ _ _ _ _ _ _ _ _ _ _ h hl _ => TraceAveraging.av h hl
