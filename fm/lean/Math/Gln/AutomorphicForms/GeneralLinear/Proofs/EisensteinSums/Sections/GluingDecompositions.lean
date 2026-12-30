import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.Sections.LatticeTranslates
import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.Sections.ParabolicEquivariance

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.SectionWhittakerFactorisation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet GeneralLinearForms.EisensteinSums
open GeneralLinearForms.Proofs₂.EisensteinSums_Lib_blk
open GeneralLinearForms.Proofs₂.EisensteinSectionWellDefined (map_decomposition_element_eq)
open GeneralLinearForms.Proofs₂.SectionParabolicEquivariance (blockDiag_one₃)

variable {k : Type} [Field k] [NumberField k] {i l : ℕ}

theorem archComponent_decomposition_element (D : BigCellDecomposition₂ k i l) : glInfiniteComponent D.el = uni (pinf ∘ D.u) * bl (glInfiniteComponent D.a) (glInfiniteComponent D.d) * wb i l * uni (pinf ∘ D.x) * glInfiniteComponent D.κ := map_decomposition_element_eq pinf D
theorem localComponent_decomposition_element (v : Pl k) (D : BigCellDecomposition₂ k i l) : gv v D.el = uni (pv v ∘ D.u) * bl (gv v D.a) (gv v D.d) * wb i l * uni (pv v ∘ D.x) * gv v D.κ := map_decomposition_element_eq (pv v) D
theorem archComponent_wb_mul_uni_mul_jE (hc : St_cmp) (Z : Blk (i + l) l → Ad k) (t : GL (Fin (i + l)) (EE k)) : glInfiniteComponent (wb i l * uni Z * jE t : G k (i + l)) = wb i l * uni (pinf ∘ Z) * t := by
  rw [map_mul, map_mul, archComponent_blockUnipotent, ((hc k _).jE t).1]; congr 2; exact map_blockWeyl pinf
theorem localComponent_wb_mul_uni_mul_jE (hc : St_cmp) (v : Pl k) (Z : Blk (i + l) l → Ad k) (t : GL (Fin (i + l)) (EE k)) : gv v (wb i l * uni Z * jE t : G k (i + l)) = wb i l * uni (pv v ∘ Z) := by
  rw [map_mul, map_mul, localComponent_blockUnipotent, ((hc k _).jE t).2 v, mul_one]; congr 1; exact map_blockWeyl (pv v)
theorem L1 (hU : BigCellFactorsUnique) {R : Type} [CommRing R] (u : Blk (i + l) i → R) (a : GL (Fin i) R) (d : GL (Fin l) R) (x y : Blk (i + l) l → R)
    (h : uni u * bl a d * wb i l * uni x = wb i l * uni y) : u = 0 ∧ a = 1 ∧ d = 1 ∧ x = y := by
  have e : (wb i l * uni y : GL (Fin (i + l)) R) = uni (0 : Blk (i + l) i → R) * bl 1 1 * wb i l * uni y := by rw [unipotentBlock_zero, blockDiag_one₃, one_mul, one_mul]
  rw [e] at h
  exact hU R i l _ _ _ _ _ _ _ _ h

theorem decomposition_trivial_of_weyl_at_infinity (hU : BigCellFactorsUnique) (S : Finset (Pl k)) (D : BigCellDecomposition₂ k i l) (o : D.IsAdaptedToPlaces S) (Z : Blk (i + l) l → Ad k) (g1 : glInfiniteComponent D.el = wb i l) (g2 : ∀ v, gv v D.el = wb i l * uni (pv v ∘ Z)) :
    pinf ∘ D.u = 0 ∧ glInfiniteComponent D.a = 1 ∧ glInfiniteComponent D.d = 1 ∧ pinf ∘ D.x = 0 ∧ ∀ v ∈ S, gv v D.a = 1 ∧ gv v D.d = 1 := by
  have h1 : uni (pinf ∘ D.u) * bl (glInfiniteComponent D.a) (glInfiniteComponent D.d) * wb i l * uni (pinf ∘ D.x) = wb i l * uni (0 : Blk (i + l) l → EE k) := by
    have := archComponent_decomposition_element D
    rw [o.2.1, mul_one, g1] at this
    rw [← this, unipotentBlock_zero, mul_one]
  obtain ⟨x1, x2, x3, x4⟩ := L1 hU _ _ _ _ _ h1
  refine ⟨x1, x2, x3, x4, fun v hv => ?_⟩
  have h2 := localComponent_decomposition_element v D
  rw [o.2.2.1 v hv, mul_one, g2 v] at h2
  obtain ⟨_, y2, y3, _⟩ := L1 hU _ _ _ _ _ h2.symm
  exact ⟨y2, y3⟩
theorem decomposition_trivial_of_weyl_at_finite_places (hc : St_cmp) (hU : BigCellFactorsUnique) (S : Finset (Pl k)) (D : BigCellDecomposition₂ k i l) (o : D.IsAdaptedToPlaces S) (g2 : ∀ v, gv v D.el = wb i l) :
    (∀ v ∈ S, gv v D.a = 1 ∧ gv v D.d = 1 ∧ pv v ∘ D.x = 0) ∧ ∀ v, gv v D.a ∈ KO v i ∧ gv v D.d ∈ KO v l := by
  have s1 : ∀ v ∈ S, gv v D.a = 1 ∧ gv v D.d = 1 ∧ pv v ∘ D.x = 0 := by
    intro v hv
    have h2 := localComponent_decomposition_element v D
    rw [o.2.2.1 v hv, mul_one, g2 v] at h2
    have h3 : uni (pv v ∘ D.u) * bl (gv v D.a) (gv v D.d) * wb i l * uni (pv v ∘ D.x) = wb i l * uni (0 : Blk (i + l) l → v.adicCompletion k) := by
      rw [← h2, unipotentBlock_zero, mul_one]
    obtain ⟨_, y2, y3, y4⟩ := L1 hU _ _ _ _ _ h3
    exact ⟨y2, y3, y4⟩
  refine ⟨s1, fun v => ?_⟩
  by_cases hv : v ∈ S
  · rw [(s1 v hv).1, (s1 v hv).2.1]; exact ⟨one_mem _, one_mem _⟩
  · have h2 := localComponent_decomposition_element v D
    have q : pv v ∘ D.x = 0 := funext fun p => o.1 v hv p
    rw [q, unipotentBlock_zero, mul_one, g2 v] at h2
    have q3 : uni (0 : Blk (i + l) i → v.adicCompletion k) * bl 1 1 * wb i l * 1 = uni (pv v ∘ D.u) * bl (gv v D.a) (gv v D.d) * wb i l * gv v D.κ := by
      rw [← h2, unipotentBlock_zero, blockDiag_one₃]; simp
    have := blocks_eq_mod_maximalCompact hc v _ _ _ _ _ _ _ _ (one_mem _) (o.2.2.2 v) q3
    simpa using this
theorem finitePart_mem_maximalCompact₂ (hc : St_cmp) (S : Finset (Pl k)) {n : ℕ} (a : G k n) (h1 : ∀ v, gv v a ∈ KO v n) (h2 : ∀ v ∈ S, gv v a = 1) :
    glInfiniteComponent ((jE (glInfiniteComponent a))⁻¹ * a) = 1 ∧ (∀ v, gv v ((jE (glInfiniteComponent a))⁻¹ * a) ∈ KO v n) ∧ ∀ v ∈ S, gv v ((jE (glInfiniteComponent a))⁻¹ * a) = 1 :=
  ⟨by rw [map_mul, map_inv, ((hc k n).jE _).1]; simp, fun v => by rw [map_mul, map_inv, ((hc k n).jE _).2 v]; simpa using h1 v,
    fun v hv => by rw [map_mul, map_inv, ((hc k n).jE _).2 v]; simpa using h2 v hv⟩
theorem val_inf (hb : St_bas) (hc : St_cmp) (hl : AllIdeleLogNormProperties) (S : Finset (Pl k)) (M : (Ad k)ˣ) (hM : IsModulus₂ S M) {n : ℕ} (W : G k n → ℂ) (hW : Lev Set.univ M W) (a : G k n) (h1 : ∀ v, gv v a ∈ KO v n) (h2 : ∀ v ∈ S, gv v a = 1) :
    lnd a = lnd (jE (glInfiniteComponent a) : G k n) ∧ W a = W (jE (glInfiniteComponent a)) := by
  obtain ⟨r1, r2, r3⟩ := finitePart_mem_maximalCompact₂ hc S a h1 h2
  have ea : a = jE (glInfiniteComponent a) * ((jE (glInfiniteComponent a))⁻¹ * a) := by group
  constructor
  · have := logNormDet_mul₄ hl (jE (glInfiniteComponent a)) ((jE (glInfiniteComponent a))⁻¹ * a); rw [← ea, logDet_eq_zero_of_integral_everywhere hb hl _ r1 r2, add_zero] at this; exact this
  · have := hW _ (jE (glInfiniteComponent a)) (near_k hb hc S M hM _ r1 r2 r3); rwa [← ea] at this

def glue (D₁ D₂ : BigCellDecomposition₂ k i l) : BigCellDecomposition₂ k i l := ⟨fun p => infiniteInclusion (pinf (D₁.u p)) + D₂.u p, jE (glInfiniteComponent D₁.a) * D₂.a, jE (glInfiniteComponent D₁.d) * D₂.d, fun p => infiniteInclusion (pinf (D₁.x p)) + D₂.x p, D₂.κ⟩
theorem glue_admissible (hb : St_bas) (S : Finset (Pl k)) (D₁ D₂ : BigCellDecomposition₂ k i l) (o2 : D₂.IsAdaptedToPlaces S) : (glue D₁ D₂).IsAdaptedToPlaces S :=
  ⟨fun v hv p => by
    show pv v (infiniteInclusion (pinf (D₁.x p)) + D₂.x p) = 0
    rw [map_add, ((hb k).infiniteEmbeddingComponents _).2 v, o2.1 v hv p, add_zero], o2.2.1, o2.2.2.1, o2.2.2.2⟩
theorem glue_inf (hb : St_bas) (hc : St_cmp) (S : Finset (Pl k)) (D₁ D₂ : BigCellDecomposition₂ k i l) (o1 : D₁.IsAdaptedToPlaces S) (o2 : D₂.IsAdaptedToPlaces S) (u2 : pinf ∘ D₂.u = 0) (a2 : glInfiniteComponent D₂.a = 1) (d2 : glInfiniteComponent D₂.d = 1) (x2 : pinf ∘ D₂.x = 0) :
    glInfiniteComponent (glue D₁ D₂).el = glInfiniteComponent D₁.el := by
  have x1 : pinf ∘ (glue D₁ D₂).u = pinf ∘ D₁.u := by funext p; show pinf (infiniteInclusion (pinf (D₁.u p)) + D₂.u p) = _; rw [map_add, ((hb k).infiniteEmbeddingComponents _).1, show pinf (D₂.u p) = 0 from congrFun u2 p, add_zero]; rfl
  have x2' : pinf ∘ (glue D₁ D₂).x = pinf ∘ D₁.x := by funext p; show pinf (infiniteInclusion (pinf (D₁.x p)) + D₂.x p) = _; rw [map_add, ((hb k).infiniteEmbeddingComponents _).1, show pinf (D₂.x p) = 0 from congrFun x2 p, add_zero]; rfl
  have x3 : glInfiniteComponent (glue D₁ D₂).a = glInfiniteComponent D₁.a := by show glInfiniteComponent (jE (glInfiniteComponent D₁.a) * D₂.a) = _; rw [map_mul, ((hc k i).jE _).1, a2, mul_one]
  have x4 : glInfiniteComponent (glue D₁ D₂).d = glInfiniteComponent D₁.d := by show glInfiniteComponent (jE (glInfiniteComponent D₁.d) * D₂.d) = _; rw [map_mul, ((hc k l).jE _).1, d2, mul_one]
  have x5 : glInfiniteComponent (glue D₁ D₂).κ = glInfiniteComponent D₁.κ := o2.2.1.trans o1.2.1.symm
  rw [archComponent_decomposition_element, archComponent_decomposition_element, x1, x2', x3, x4, x5]
theorem glue_v (hb : St_bas) (hc : St_cmp) (v : Pl k) (D₁ D₂ : BigCellDecomposition₂ k i l) : gv v (glue D₁ D₂).el = gv v D₂.el := by
  have x1 : pv v ∘ (glue D₁ D₂).u = pv v ∘ D₂.u := by funext p; show pv v (infiniteInclusion (pinf (D₁.u p)) + D₂.u p) = _; rw [map_add, ((hb k).infiniteEmbeddingComponents _).2 v, zero_add]; rfl
  have x2 : pv v ∘ (glue D₁ D₂).x = pv v ∘ D₂.x := by funext p; show pv v (infiniteInclusion (pinf (D₁.x p)) + D₂.x p) = _; rw [map_add, ((hb k).infiniteEmbeddingComponents _).2 v, zero_add]; rfl
  have x3 : gv v (glue D₁ D₂).a = gv v D₂.a := by show gv v (jE (glInfiniteComponent D₁.a) * D₂.a) = _; rw [map_mul, ((hc k i).jE _).2 v, one_mul]
  have x4 : gv v (glue D₁ D₂).d = gv v D₂.d := by show gv v (jE (glInfiniteComponent D₁.d) * D₂.d) = _; rw [map_mul, ((hc k l).jE _).2 v, one_mul]
  have x5 : gv v (glue D₁ D₂).κ = gv v D₂.κ := rfl
  rw [localComponent_decomposition_element, localComponent_decomposition_element, x1, x2, x3, x4, x5]
def infinitePartDecomposition (D : BigCellDecomposition₂ k i l) : BigCellDecomposition₂ k i l := ⟨fun p => infiniteInclusion (pinf (D.u p)), jE (glInfiniteComponent D.a), jE (glInfiniteComponent D.d), fun p => infiniteInclusion (pinf (D.x p)), 1⟩
def finitePartDecomposition (D : BigCellDecomposition₂ k i l) : BigCellDecomposition₂ k i l := ⟨fun p => D.u p - infiniteInclusion (pinf (D.u p)), (jE (glInfiniteComponent D.a))⁻¹ * D.a, (jE (glInfiniteComponent D.d))⁻¹ * D.d, fun p => D.x p - infiniteInclusion (pinf (D.x p)), D.κ⟩
theorem infinitePartDecomposition_admissible (hb : St_bas) (S : Finset (Pl k)) (D : BigCellDecomposition₂ k i l) : (infinitePartDecomposition D).IsAdaptedToPlaces S :=
  ⟨fun v _ p => ((hb k).infiniteEmbeddingComponents _).2 v, map_one _, fun v _ => map_one _, fun v => by show gv v 1 ∈ _; rw [map_one]; exact one_mem _⟩
theorem finitePartDecomposition_admissible (hb : St_bas) (S : Finset (Pl k)) (D : BigCellDecomposition₂ k i l) (o : D.IsAdaptedToPlaces S) : (finitePartDecomposition D).IsAdaptedToPlaces S :=
  ⟨fun v hv p => by
    show pv v (D.x p - infiniteInclusion (pinf (D.x p))) = 0
    rw [map_sub, o.1 v hv p, ((hb k).infiniteEmbeddingComponents _).2 v, sub_zero], o.2.1, o.2.2.1, o.2.2.2⟩
theorem infinitePartDecomposition_inf (hb : St_bas) (hc : St_cmp) (S : Finset (Pl k)) (D : BigCellDecomposition₂ k i l) (o : D.IsAdaptedToPlaces S) : glInfiniteComponent (infinitePartDecomposition D).el = glInfiniteComponent D.el := by
  have x1 : pinf ∘ (infinitePartDecomposition D).u = pinf ∘ D.u := by funext p; exact ((hb k).infiniteEmbeddingComponents _).1
  have x2 : pinf ∘ (infinitePartDecomposition D).x = pinf ∘ D.x := by funext p; exact ((hb k).infiniteEmbeddingComponents _).1
  have x3 : glInfiniteComponent (infinitePartDecomposition D).a = glInfiniteComponent D.a := ((hc k i).jE _).1
  have x4 : glInfiniteComponent (infinitePartDecomposition D).d = glInfiniteComponent D.d := ((hc k l).jE _).1
  have x5 : glInfiniteComponent (infinitePartDecomposition D).κ = glInfiniteComponent D.κ := (map_one _).trans o.2.1.symm
  rw [archComponent_decomposition_element, archComponent_decomposition_element, x1, x2, x3, x4, x5]
theorem infinitePartDecomposition_v (hb : St_bas) (hc : St_cmp) (v : Pl k) (D : BigCellDecomposition₂ k i l) : gv v (infinitePartDecomposition D).el = wb i l := by
  have x1 : pv v ∘ (infinitePartDecomposition D).u = 0 := by funext p; exact ((hb k).infiniteEmbeddingComponents _).2 v
  have x2 : pv v ∘ (infinitePartDecomposition D).x = 0 := by funext p; exact ((hb k).infiniteEmbeddingComponents _).2 v
  have x3 : gv v (infinitePartDecomposition D).a = 1 := ((hc k i).jE _).2 v
  have x4 : gv v (infinitePartDecomposition D).d = 1 := ((hc k l).jE _).2 v
  have x5 : gv v (infinitePartDecomposition D).κ = 1 := map_one _
  rw [localComponent_decomposition_element, x1, x2, x3, x4, x5, unipotentBlock_zero, unipotentBlock_zero, blockDiag_one₃]; simp
theorem finitePartDecomposition_inf (hb : St_bas) (hc : St_cmp) (S : Finset (Pl k)) (D : BigCellDecomposition₂ k i l) (o : D.IsAdaptedToPlaces S) : glInfiniteComponent (finitePartDecomposition D).el = wb i l := by
  have x1 : pinf ∘ (finitePartDecomposition D).u = 0 := by funext p; show pinf (D.u p - infiniteInclusion (pinf (D.u p))) = 0; rw [map_sub, ((hb k).infiniteEmbeddingComponents _).1, sub_self]
  have x2 : pinf ∘ (finitePartDecomposition D).x = 0 := by funext p; show pinf (D.x p - infiniteInclusion (pinf (D.x p))) = 0; rw [map_sub, ((hb k).infiniteEmbeddingComponents _).1, sub_self]
  have x3 : glInfiniteComponent (finitePartDecomposition D).a = 1 := by show glInfiniteComponent ((jE (glInfiniteComponent D.a))⁻¹ * D.a) = 1; rw [map_mul, map_inv, ((hc k i).jE _).1]; simp
  have x4 : glInfiniteComponent (finitePartDecomposition D).d = 1 := by show glInfiniteComponent ((jE (glInfiniteComponent D.d))⁻¹ * D.d) = 1; rw [map_mul, map_inv, ((hc k l).jE _).1]; simp
  have x5 : glInfiniteComponent (finitePartDecomposition D).κ = 1 := o.2.1
  rw [archComponent_decomposition_element, x1, x2, x3, x4, x5, unipotentBlock_zero, unipotentBlock_zero, blockDiag_one₃]; simp
theorem finitePartDecomposition_v (hb : St_bas) (hc : St_cmp) (v : Pl k) (D : BigCellDecomposition₂ k i l) : gv v (finitePartDecomposition D).el = gv v D.el := by
  have x1 : pv v ∘ (finitePartDecomposition D).u = pv v ∘ D.u := by funext p; show pv v (D.u p - infiniteInclusion (pinf (D.u p))) = _; rw [map_sub, ((hb k).infiniteEmbeddingComponents _).2 v, sub_zero]; rfl
  have x2 : pv v ∘ (finitePartDecomposition D).x = pv v ∘ D.x := by funext p; show pv v (D.x p - infiniteInclusion (pinf (D.x p))) = _; rw [map_sub, ((hb k).infiniteEmbeddingComponents _).2 v, sub_zero]; rfl
  have x3 : gv v (finitePartDecomposition D).a = gv v D.a := by show gv v ((jE (glInfiniteComponent D.a))⁻¹ * D.a) = _; rw [map_mul, map_inv, ((hc k i).jE _).2 v]; simp
  have x4 : gv v (finitePartDecomposition D).d = gv v D.d := by show gv v ((jE (glInfiniteComponent D.d))⁻¹ * D.d) = _; rw [map_mul, map_inv, ((hc k l).jE _).2 v]; simp
  have x5 : gv v (finitePartDecomposition D).κ = gv v D.κ := rfl
  rw [localComponent_decomposition_element, localComponent_decomposition_element, x1, x2, x3, x4, x5]

end GeneralLinearForms.Proofs₂.SectionWhittakerFactorisation
