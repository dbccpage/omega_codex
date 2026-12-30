import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.PeriodMatrix
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.RegularPart.LogarithmicDerivativePoles
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Inertia.Generators
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Charts.Derivation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Inertia.ClassCount
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.PlaceConjugacy
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.LimitTower.LevelFormDegrees
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.LimitTower.DerivationExtension
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.Evaluation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.Main

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.J
open IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.C AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res Classical
open scoped Pointwise Matrix
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {W : X.ValuationRings} (v : IsPlaceTrivialOnConstants ℚ_[p] W)
include v
theorem isUniformizerOn_of_stabilizer_fixes (hp : p ≠ 2) {L : IntermediateField (Qb p) X.Ω} {u : X.Ω} (m : u ∈ L) (u0 : u ≠ 0) (l : W.valuation u < 1)
    (h : ∀ s ∈ X.PointwiseFixingSubgroup (insert u X.ConstantField₃), s • W = W → ∀ x ∈ L, s x = x) : isUniformizerOn L W u := by
  refine ⟨m, u0, l, fun x hx lx => ?_⟩
  have g := isRationalPlace_of_place v
  have mu : u ∈ adjoin (Qb p) {u, x} := subset_adjoin _ _ (by simp)
  obtain ⟨π, hπ⟩ := exists_isUniformizerOn_adjoin_of_finite g u0 l (Set.toFinite {u, x}) mu
  have le : adjoin (Qb p) {u, x} ≤ L := adjoin_le_iff.2 (by rintro _ (rfl | rfl) <;> assumption)
  obtain ⟨n, hn⟩ := exists_valuation_pow_le_of_isRationalPlace g hπ.2.1 hπ.2.2.1 u0
  obtain ⟨e, he⟩ := exists_valuation_eq_pow_of_pow_le hπ n u mu ((W.valuation_le_one_iff _).1 l.le) hn
  have e0 : e ≠ 0 := by rintro rfl; simp [he] at l
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq u (Nat.pos_of_ne_zero e0)
  have vr : W.valuation r = W.valuation π := (pow_left_inj₀ zero_le zero_le e0).1 (by rw [← map_pow, hr, he])
  have r0 : r ≠ 0 := by rintro rfl; exact u0 (by simp [← hr, e0])
  have : NeZero e := ⟨e0⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Qb p) e
  obtain ⟨s, s1, s2, s3⟩ := exists_inertia_scaling_by_constant ev_holds₂ hp v r0 (vr ▸ hπ.2.2.1) (hζ.ne_zero e0)
  have su : s u = u := by rw [← hr, map_pow, s3, mul_pow, ← map_pow, hζ.pow_eq_one, map_one, one_mul]
  have sπ := h s (mem_Fx_insert_Cs_iff.2 ⟨su, s1⟩) s2 π (le hπ.1)
  have := (ab_one (k := 1) v hπ.2.1 (by simpa using vr) (mem_Fx_insert_Cs_iff.2 ⟨sπ, s1⟩) s2).2
  rw [s3, mul_div_cancel_right₀ _ r0, placeValue_const v] at this
  have e1 : e = 1 := by rw [hζ.eq_orderOf, this, orderOf_one]
  rw [he, e1, pow_one]
  exact hπ.2.2.2 x (subset_adjoin _ _ (by simp)) lx
theorem valuation_le_derivation_iff_mul_lt_one {L : IntermediateField (Qb p) X.Ω} {u w : X.Ω} (h : isUniformizerOn L W u) (D : Derivation (Qb p) X.Ω X.Ω) (o : w ∈ L) (d : D w = 1) (l : W.valuation w ≠ 1) :
    D u ≠ 0 ∧ ∀ x ∈ L, W.valuation x ≤ W.valuation (D u) ↔ W.valuation (w * x) < 1 := by
  have : CharZero X.Ω := charZero_of_injective_algebraMap (algebraMap (Qb p) _).injective
  obtain ⟨a, b⟩ := logDeriv_simple_pole (isRationalPlace_of_place v) D h o (d ▸ one_ne_zero) l
  rw [d, map_one, mul_one] at b
  have wp : 0 < W.valuation w := (Valuation.pos_iff _).2 (by rintro rfl; simp at d)
  refine ⟨a, fun x hx => ⟨fun c => ?_, fun c => ?_⟩⟩
  · rw [map_mul]
    exact (mul_le_mul_right c _).trans_lt (b ▸ h.2.2.1)
  · have := h.2.2.2 _ (mul_mem o hx) c
    rwa [← b, map_mul, mul_le_mul_iff_right₀ wp] at this
theorem valuation_sum_lt_one_iff_dotProduct_eq_zero {n : ℕ} (x : Fin n → X.Ω) (y a : Fin n → Qb p) (h : ∀ i, W.valuation (x i - X.c (y i)) < 1) : W.valuation (∑ i, a i • x i) < 1 ↔ a ⬝ᵥ y = 0 := by
  have m := fun i => mem_of_valuation_sub_c_lt_one v (h i)
  have m' : ∀ i, a i • x i ∈ W := fun i => by rw [Algebra.smul_def]; exact mul_mem (c_mem_valuationSubring v _) (m i)
  rw [← ev_eq_zero_iff_valuation_lt_one v (sum_mem fun i _ => m' i), place_ev_sum v _ _ fun i _ => m' i]
  refine Eq.congr_left (Finset.sum_congr rfl fun i _ => ?_)
  rw [Algebra.smul_def, ← c_eq_algebraMap₂, place_ev_c_mul v _ (m i), ev_eq_of_valuation_sub_c_lt_one v (h i)]
theorem exists_valuation_sub_const_ne_one (t : X.Ω) : ∃ a, W.valuation (t - X.c a) ≠ 1 := by
  by_cases h : t ∈ W
  · exact ⟨_, (valuation_sub_placeValue_lt_one v h).ne⟩
  · exact ⟨0, fun e => h ((W.valuation_le_one_iff _).1 (by simpa using e.le))⟩
end
section
variable {k Q : Type} [Field k] [CharZero k] [IsAlgClosed k] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
  (T : BranchedGaloisCover k Q) {Ω : Type} [Field Ω] [Algebra k Ω] (j : T.KK →ₐ[k] Ω) {t : T.KK} (ht : t ∈ fx k T.af ⊤) (D : Derivation k Ω Ω) (hD : D (j t) = 1)
include ht hD
theorem map_derivation_eq_mul_derivation (D' : Derivation k T.KK T.KK) (z : T.KK) : j (D' z) = j (D' t) * D (j z) := by
  let N : Subgroup Q := (MulAction.stabilizer (RingAut T.KK) z).comap T.af
  obtain ⟨n, _, _, _, -⟩ := ((ga_holds₂ k Q T).2.1 N (T.lin.2 z)).1
  let _ : Algebra (fx k T.af N) Ω := (j.comp (fx k T.af N).val).toRingHom.toAlgebra
  have : IsScalarTower k (fx k T.af N) Ω := .of_algebraMap_eq fun c => (j.commutes c).symm
  let t' : fx k T.af N := ⟨t, tower_fixedField_top_le T N ht⟩
  let z' : fx k T.af N := ⟨z, (tower_mem_fixedField_iff T N z).2 fun _ h => h⟩
  obtain ⟨h0, h1⟩ := derivation_eq_differential_div_of_apply_eq_one D (t := t') hD z'
  obtain ⟨c, hc⟩ := exists_derivation_algebraMap_eq_dx_mul (F := fx k T.af N) D'
  have h2 : j (dx k _ t').1 ≠ 0 := by simpa using h0
  erw [hc z', hc t', h1, map_div₀, map_mul, map_mul]
  show j (dx k _ z').1 * j c = j (dx k _ t').1 * j c * (j (dx k _ z').1 / j (dx k _ t').1)
  field_simp
theorem exists_derivation_apply_eq_one : ∃ D' : Derivation k T.KK T.KK, D' t = 1 := by
  obtain ⟨n, hn⟩ := T.curveCondition
  obtain ⟨x, -, h1, h2⟩ := (finiteOrbitsTranscendenceOne_holds k Q T.KK T.af T.lin).2.2 n hn
  obtain ⟨D0, h0⟩ := exists_derivation_apply_eq_one₂ h1 h2
  have : D0 t ≠ 0 := fun e => by simpa [e, h0] using map_derivation_eq_mul_derivation T j ht D hD D0 x
  exact ⟨(D0 t)⁻¹ • D0, by simp [this]⟩
end
end ProPGrothendieck.SurfaceActionLimitTower.J
