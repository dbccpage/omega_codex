import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.TwistClasses.Merging
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.TraceDivisibility.DegreeGenerator
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.SlopeDecomposition.UnitPowers
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.TameInertia.TopologicallyUnipotent
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands
open HE DegreeCharacterDensity ArtinSchreierMonodromy GeometricEquivalenceCharacter SystemDescentIntertwiner
namespace DualAndTwist
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {C : CoordinateChart K} {S : ValuationSubringSet K} {l : ℕ} [Fact l.Prime]
def du (R : Sys C l S) : Sys C l S where
  c := R.c
  d := R.d
  hc := R.hc
  ρ := MonoidHom.toHomUnits ⟨⟨fun g => (R.ρ g⁻¹).valᵀ, by simp⟩, fun g g' => by dsimp only; rw [_root_.mul_inv_rev, map_mul, Units.val_mul, transpose_mul]⟩
  cont i j := (R.cont j i).comp continuous_inv
  fin := R.fin.imp fun E h => ⟨h.1, fun g i j => h.2 _ j i⟩
  unr s hs hb g hg := Units.ext (by
    show (R.ρ g⁻¹).valᵀ = 1
    rw [map_inv, R.unr s hs hb g hg]; simp)
theorem dual_system_simple (R : Sys C l S) (h : R.Simple) : (du R).Simple := by
  refine ⟨h.1, ?_⟩
  show Submodule.span (PadicAlgCl l) ((fun g => (R.ρ g⁻¹).valᵀ) '' R.geo) = ⊤
  have := congrArg (Submodule.map (transposeLinearEquiv _ _ (PadicAlgCl l) _).toLinearMap) h.2
  rw [Submodule.map_span, Submodule.map_top, LinearEquiv.range] at this
  refine eq_top_iff.2 (this.ge.trans (Submodule.span_mono ?_))
  rintro _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
  exact ⟨g⁻¹, mem_N.1 (inv_mem (mem_N.2 hg)), by simp⟩
theorem dual_system_ev_eq_map_inv (R : Sys C l S) (n z) : (du R).ev n z = (R.ev n z).map (·⁻¹) := by
  unfold Sys.ev
  by_cases u : ∃ g : ConstantExtensionFixingSubgroup C R.c, ∃ s, ValuationLiesOverPoint C s z ∧ Fr C.p (g : GK K) s (C.f * n)
  · rw [dif_pos u, dif_pos (show ∃ g : ConstantExtensionFixingSubgroup C (du R).c, _ from u), ← TopologicallyUnipotent.roots_inv _ (Units.isUnit _), ← coe_units_inv, ← map_inv, ← charpoly_transpose (R.ρ _).val]; rfl
  · rw [dif_neg u, dif_neg (show ¬ ∃ g : ConstantExtensionFixingSubgroup C (du R).c, _ from u)]; rfl
variable [Fact C.p.Prime] (h : IsAdmissibleCurveCoordinates C ka S)
include h
theorem twistAux₂ (hl : l ≠ C.p) (R : Sys C l S) (u : PadicAlgCl l) (hu : ‖u‖ = 1) : ∃ R' : Sys C l S, R'.c = R.c ∧ R'.d = R.d ∧ (R.Simple → R'.Simple) ∧ R.GeoEq R' ∧
    ∀ n z, R'.ev n z = (R.ev n z).map (u ^ n * ·) := by
  choose dg d1 d2 d3 using deg h R.hc
  have hv : ‖u ^ R.c‖ = 1 := by simp [hu]
  obtain ⟨χ, ⟨c1, ⟨E', _, c2⟩, -⟩, c3, -⟩ := TraceDivisibilityCharacters.KOfC.exists_character_eq_pow_profiniteDegree dg d2 (((Homeomorph.inv _).surjective.denseRange.dense_image continuous_inv (dense h R.hc)).mono (by
      rintro _ ⟨g, ⟨k, z, s, a, b, c, d⟩, rfl⟩; exact ⟨k, fun n => d3 n g k (hasDegreeOnConstants_of_frobenius h d)⟩)) _ hv
    (KrasnerApproximation.exists_norm_pow_sub_one_le_of_isCompact _ hv _ (TraceDivisibilityCharacters.KOfC.cpt _ (TraceDivisibilityCharacters.KOfC.fd1 (u ^ R.c))) fun n => ⟨pow_mem (IntermediateField.mem_adjoin_simple_self _ _) n, by simp [hu]⟩)
  have c4 : ∀ g : ConstantExtensionFixingSubgroup C R.c, g.1 ∈ N C → (χ g).val = 1 := fun g m => by
    simpa using c3 g⁻¹⁻¹ 0 fun n => d3 n g⁻¹ 0 fun x hx => by simpa using (mem_N.1 (inv_mem m)).2 x hx
  let T : Sys C l S := ⟨R.c, R.d, R.hc, MonoidHom.toHomUnits ⟨⟨fun g => (χ g).val • (R.ρ g).val, by simp⟩, fun g g' => by simp [smul_smul, mul_comm]⟩,
    fun i j => c1.mul (R.cont i j), by
      obtain ⟨E, _, hE⟩ := R.fin
      exact ⟨E' ⊔ E, inferInstance, fun g i j => mul_mem (le_sup_left (b := E) (c2 g)) (le_sup_right (b := E) (hE _ i j))⟩,
    fun s hs hb g hg => Units.ext (by
      show (χ g).val • (R.ρ g).val = 1
      rw [c4 g (mem_N.2 (inert_bar h hl hs hg)), R.unr s hs hb _ hg]; simp)⟩
  have t2 : pi h T = pi h R := MonoidHom.ext fun w => Units.ext (by
    show (χ _).val • (pi h R w).val = _
    rw [c4 _ w.2, one_smul])
  refine ⟨T, rfl, rfl, fun hR => (simple_iff h T).2 (by rw [t2]; exact (simple_iff h R).1 hR), (geoEq_iff_character_eq h _ _).2 (funext fun w => by rw [chi, chi, t2]), fun n z => ?_⟩
  unfold Sys.ev
  by_cases v : ∃ g : ConstantExtensionFixingSubgroup C R.c, ∃ s, ValuationLiesOverPoint C s z ∧ Fr C.p (g : GK K) s (C.f * n)
  · rw [dif_pos v, dif_pos v]
    obtain ⟨s, -, hg⟩ := v.choose_spec
    obtain ⟨k, rfl⟩ := (mem_constantExtensionGroup_iff_dvd h R.hc (hasDegreeOnConstants_of_frobenius h hg)).1 v.choose.2
    rw [pow_mul, ← c3 _ _ fun n => d3 n _ k (hasDegreeOnConstants_of_frobenius h hg)]
    exact roots_smul _ (Units.ne_zero _)
  · rw [dif_neg v, dif_neg v]; rfl
end DualAndTwist
open DualAndTwist
theorem mergeForAll_holds : MergeForAll := by
  intro l _ ka K _ _ _ C _ S _ _ h hl _
  refine ⟨Merging₂.one h hl, Merging₂.two h, fun R u S' hu hS ε => ?_⟩
  rcases Int.units_eq_one_or ε with rfl | rfl
  · obtain ⟨T, a, b, c, d, e⟩ := twistAux₂ h hl R u hu
    exact ⟨rs T hS, a, b, c, fun g hg g' q => (d g hg g' q).symm.trans (by simp), fun n _ z _ => (e n z).trans (by simp)⟩
  · obtain ⟨T, a, b, c, d, e⟩ := twistAux₂ h hl (du R) u hu
    exact ⟨rs T hS, a, b, fun q => c (dual_system_simple R q), fun g hg g' q => (d g hg g' q).symm.trans ((trace_transpose (R.ρ g⁻¹).val).trans (by simp)),
      fun n _ z _ => (e n z).trans (by simp [dual_system_ev_eq_map_inv])⟩
end PadicSections.G.FunctionFieldLanglands
