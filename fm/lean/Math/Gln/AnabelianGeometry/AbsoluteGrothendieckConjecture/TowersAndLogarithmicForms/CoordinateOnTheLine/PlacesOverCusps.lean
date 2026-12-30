import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CoordinateOnTheLine.Preliminaries
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.GaloisTheoryOfTower.Places
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.GaloisTheoryOfTower.FunctionFields

namespace AbsoluteGrothendieck.CrossedProductTowers.CoordinateOnTheLine
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.CrossedProductTowers.LN AbsoluteGrothendieck.CrossedProductTowers.GA
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {A : Arith X} (T : Pre0 A)

theorem mv_self_iff_mv_conj_self (hE : T.E = ⊤) {d : X.F} {O O' : Place (Qb p) T.KK} (h : T.MapsPlaceTo₃ d O O') (g : X.F) :
    T.MapsPlaceTo₃ g O' O' ↔ T.MapsPlaceTo₃ (d⁻¹ * g * d) O O := by
  rw [moves_place_iff_lineAction T hE] at h
  rw [moves_place_iff_lineAction T hE, moves_place_iff_lineAction T hE]
  have hh : ∀ y, lnA T hE d⁻¹ y ∈ O.1 ↔ y ∈ O'.1 := fun y => by rw [h, lineAction_apply_inv]
  simp only [lineAction_mul]
  constructor
  · intro hg z
    rw [hh, ← hg, ← h]
  · intro hd y
    have := hd (lnA T hE d⁻¹ y)
    rw [lineAction_apply_inv, hh, hh] at this
    exact this

theorem existsUnique_place_stabilizer_eq_cyc_cusp (hF : T.Full) (c : Fin X.n) : ∃! O : Place (Qb p) T.KK, ∀ d, T.MapsPlaceTo₃ d O O ↔ d ∈ Cyc (X.x c) := by
  simpa using hF.2.2.1 c 1

def cuspGroupPlace (hF : T.Full) (c : Fin X.n) : Place (Qb p) T.KK := (existsUnique_place_stabilizer_eq_cyc_cusp T hF c).exists.choose

theorem cuspGroupPlace_spec (hF : T.Full) (c : Fin X.n) (d : X.F) : T.MapsPlaceTo₃ d (cuspGroupPlace T hF c) (cuspGroupPlace T hF c) ↔ d ∈ Cyc (X.x c) :=
  (existsUnique_place_stabilizer_eq_cyc_cusp T hF c).exists.choose_spec d

theorem mv_cuspGroupPlace_of_stabilizer_eq_cyc_conj (hF : T.Full) (O : Place (Qb p) T.KK) (c : Fin X.n) (t : X.F)
    (h : ∀ d, T.MapsPlaceTo₃ d O O ↔ d ∈ Cyc (t * X.x c * t⁻¹)) : T.MapsPlaceTo₃ t (cuspGroupPlace T hF c) O := by
  have hE := hF.1
  have hP : ∀ d, T.MapsPlaceTo₃ d (lnP T hE t (cuspGroupPlace T hF c)) (lnP T hE t (cuspGroupPlace T hF c)) ↔ d ∈ Cyc (t * X.x c * t⁻¹) := by
    intro d
    rw [stabilizes_translatedPlace_iff, cuspGroupPlace_spec, mem_cyc_conj_iff₃]
  have he : O = lnP T hE t (cuspGroupPlace T hF c) := (hF.2.2.1 c t).unique h hP
  rw [he, moves_place_iff_lineAction T hE]
  intro z
  rw [mem_translatedPlace, line_action_inv_apply_apply]

theorem exists_stabilizer_eq_cyc_conj_of_gen_ne_one (hF : T.Full) {V : Subgroup X.F} (O : Place (Qb p) T.KK) {ν : X.F} (hg : T.Gen V O ν)
    (hν : ν ≠ 1) : ∃ (c : Fin X.n) (t : X.F), ∀ d, T.MapsPlaceTo₃ d O O ↔ d ∈ Cyc (t * X.x c * t⁻¹) := by
  rcases hF.2.2.2 O with h | h
  · exact absurd (h ν ((hg.1 ν).1 (self_mem_cyc₅ ν)).2) hν
  · exact h

theorem fixedFieldPlace_top_eq_of_mv (hE : T.E = ⊤) {d : X.F} {O O' : Place (Qb p) T.KK} (h : T.MapsPlaceTo₃ d O O') :
    fixedFieldPlace T ⊤ O = fixedFieldPlace T ⊤ O' := by
  rw [moves_place_iff_lineAction T hE] at h
  apply Subtype.ext
  ext z
  show (z : T.KK) ∈ O.1 ↔ (z : T.KK) ∈ O'.1
  rw [h, (mem_fixedField_iff_lineAction T hE ⊤ z).1 z.2 d (Subgroup.mem_top d)]

def cuspBasePlace (hF : T.Full) (c : Fin X.n) : Place (Qb p) (T.M ⊤) := fixedFieldPlace T ⊤ (cuspGroupPlace T hF c)

theorem exists_fixedFieldPlace_eq_cuspBasePlace (hF : T.Full) (O : Place (Qb p) T.KK) {ν : X.F} (hg : T.Gen ⊤ O ν) (hν : ν ≠ 1) :
    ∃ c, fixedFieldPlace T ⊤ O = cuspBasePlace T hF c := by
  obtain ⟨c, t, h⟩ := exists_stabilizer_eq_cyc_conj_of_gen_ne_one T hF O hg hν
  exact ⟨c, (fixedFieldPlace_top_eq_of_mv T hF.1 (mv_cuspGroupPlace_of_stabilizer_eq_cyc_conj T hF O c t h)).symm⟩

theorem exists_fixedFieldPlace_top_eq (b : Place (Qb p) (T.M ⊤)) : ∃ O : Place (Qb p) T.KK, fixedFieldPlace T ⊤ O = b := by
  obtain ⟨O', hO'⟩ := exists_valuationSubring_comap_eq₁₇ (algebraMap (T.M ⊤) T.KK) b.1
  have hc : ∀ c : Qb p, algebraMap (Qb p) T.KK c ∈ O' := by
    intro c
    rw [IsScalarTower.algebraMap_apply (Qb p) (T.M ⊤) T.KK, ← ValuationSubring.mem_comap, hO']
    exact b.2.1 c
  have ht : O' ≠ ⊤ := by
    rintro rfl
    apply b.2.2
    rw [← hO']
    ext z; simp
  exact ⟨⟨O', hc, ht⟩, Subtype.ext hO'⟩

theorem cuspBasePlace_injective (hF : T.Full) (hx : ∀ c, X.x c ≠ 1)
    (hcl : ∀ (c c' : Fin X.n) (t t' d : X.F), d ≠ 1 → d ∈ Cyc (t * X.x c * t⁻¹) → d ∈ Cyc (t' * X.x c' * t'⁻¹) →
      c = c' ∧ t⁻¹ * t' ∈ Cyc (X.x c)) : Function.Injective (cuspBasePlace T hF) := by
  intro c c' hcc
  have h1 : ∀ z ∈ T.M ⊤, z ∈ (cuspGroupPlace T hF c).1 ↔ z ∈ (cuspGroupPlace T hF c').1 := by
    intro z hz
    have := congrArg (fun b : Place (Qb p) (T.M ⊤) => (⟨z, hz⟩ : T.M ⊤) ∈ b.1) hcc
    simpa [cuspBasePlace, fixedFieldPlace_val] using this
  obtain ⟨d, -, hd⟩ := (places_agree_on_fixedField_iff_exists_mv T ⊤ isOpen_coe_top_subgroup _ _).1 h1
  have h2 : X.x c' ∈ Cyc (d * X.x c * d⁻¹) := by
    rw [mem_cyc_conj_iff₃, ← cuspGroupPlace_spec T hF c, ← mv_self_iff_mv_conj_self T hF.1 hd, cuspGroupPlace_spec]
    exact self_mem_cyc₅ _
  have h3 : X.x c' ∈ Cyc (1 * X.x c' * 1⁻¹) := by simpa using self_mem_cyc₅ (X.x c')
  exact (hcl c c' d 1 (X.x c') (hx c') h2 h3).1

end
end AbsoluteGrothendieck.CrossedProductTowers.CoordinateOnTheLine
