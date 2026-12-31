import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.NoNode.ClosedGroupLattice
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.NoNode.Forms

namespace AbsoluteGrothendieck.ClosedSurfaceTowers.N.K
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound Filter Topology
open AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers (ArithSemidirectProduct Pre0 SurfaceWeightOneHoms GaloisTheoryStatement closedSurfaceTowers_Gal closedSurfaceTowers_Pnt)
open AbsoluteGrothendieck.ClosedSurfaceTowers.TowerFormsPoints (IsEmbeddingOverConstants IsPt Gens GeneratorsOpenStabiliser closedSurfaceTowers_Gens)
open AbsoluteGrothendieck.ClosedSurfaceTowers.TowerFormsPoints.KY (deckAction_def_of_mem)
open AbsoluteGrothendieck.L0 (Qb form chi GaussField₂ Eqv)
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (Ctx Mod Pt ClosedGroupDataExist)
open AbsoluteGrothendieck.TowerFormsPoints (OrbitCountBound HyperplanePointSet)
open AbsoluteGrothendieck.TowerFormsPoints.KY (gaussFieldAlgebraOverPadicAlgCl algebraicIndependent_theta_over_constants algebraicIndependent_theta_over_algClosure mem_iff_eq_zero_or_not_valuation_inv_lt_one mem_iff_map_mem_of_valuation_inv_lt_one_iff norm_theta_eq_one₂ valuation_lt_one_iff_eq_zero_or_inv_notMem₅ valuation_lt_one_iff_map_of_inv_mem_iff)
open AbsoluteGrothendieck.TowerFormsPoints.PT (fixedConstantsThetaField pt_H0_le pt_alg_trans pt_finOpen pt_fix_H0 pt_fix_closure pt_mem_of_alg isAlgebraicOverSubfield_fixedConstantsThetaField pt_rat pt_res_eq pt_θ_H0)
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {A : Arith X.toBase}
def OmZ (T : Pre0 A) {M : Mod X} (z : Pt M) (g : Fin (M.d + 1) → T.KK) : Prop :=
  ∀ j, T.IsDifferentialFormOf M.V (fun v => form (z.c j) (M.ab v)) (g j)
end AbsoluteGrothendieck.ClosedSurfaceTowers.N.K

section
namespace AbsoluteGrothendieck.ClosedSurfaceTowers.N.K
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound Filter Topology
open AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers (ArithSemidirectProduct Pre0 SurfaceWeightOneHoms GaloisTheoryStatement closedSurfaceTowers_Gal closedSurfaceTowers_Pnt)
open AbsoluteGrothendieck.ClosedSurfaceTowers.TowerFormsPoints (IsEmbeddingOverConstants IsPt Gens GeneratorsOpenStabiliser closedSurfaceTowers_Gens)
open AbsoluteGrothendieck.ClosedSurfaceTowers.TowerFormsPoints.KY (deckAction_def_of_mem)
open AbsoluteGrothendieck.L0 (Qb form chi GaussField₂ Eqv)
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (Ctx Mod Pt ClosedGroupDataExist)
open AbsoluteGrothendieck.TowerFormsPoints (OrbitCountBound HyperplanePointSet)
open AbsoluteGrothendieck.TowerFormsPoints.KY (gaussFieldAlgebraOverPadicAlgCl algebraicIndependent_theta_over_constants algebraicIndependent_theta_over_algClosure mem_iff_eq_zero_or_not_valuation_inv_lt_one mem_iff_map_mem_of_valuation_inv_lt_one_iff norm_theta_eq_one₂ valuation_lt_one_iff_eq_zero_or_inv_notMem₅ valuation_lt_one_iff_map_of_inv_mem_iff)
open AbsoluteGrothendieck.TowerFormsPoints.PT (fixedConstantsThetaField pt_H0_le pt_alg_trans pt_finOpen pt_fix_H0 pt_fix_closure pt_mem_of_alg isAlgebraicOverSubfield_fixedConstantsThetaField pt_rat pt_res_eq pt_θ_H0)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

variable {X : Ctx p} {A : Arith X.toBase}

theorem mem_WK_of_eqOn {V : Subgroup X.F} {w w' : X.F → ℂ_[p]} (hw : w ∈ SurfaceWeightOneHoms A V) (h : ∀ v ∈ V, w v = w' v) :
    w' ∈ SurfaceWeightOneHoms A V := by
  obtain ⟨h1, h2, U, hU, h3⟩ := hw
  refine ⟨h1.congr fun v hv => (h v hv).symm, fun v hv v' hv' => ?_, U, hU, fun u hu v hv => ⟨(h3 u hu v hv).1, ?_⟩⟩
  · rw [← h v hv, ← h v' hv', ← h _ (V.mul_mem hv hv'), h2 v hv v' hv']
  · rw [← h v hv, ← h _ (h3 u hu v hv).1, (h3 u hu v hv).2]

theorem om_of_eqOn (T : Pre0 A) {V : Subgroup X.F} {w w' : X.F → ℂ_[p]} {g : T.KK} (hw : T.IsDifferentialFormOf V w g)
    (h : ∀ v ∈ V, w v = w' v) : T.IsDifferentialFormOf V w' g := by
  obtain ⟨n, c, P, h1, h2, h3⟩ := hw
  exact ⟨n, c, P, h1, fun v hv => (h v hv).symm.trans (h2 v hv), h3⟩

section
variable (hg : GaloisTheoryStatement p) (ho : DifferentialOfCharacter p) (T : FinitelyRamifiedPretower A) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F))
include hg ho hV

theorem mem_M_of_om_of_mem_WK {w : X.F → ℂ_[p]} (hw : w ∈ SurfaceWeightOneHoms A V) {g : T.KK} (h : T.IsDifferentialFormOf V w g) : g ∈ T.M V := by
  haveI := (hg X A T.toPre0 V hV).1
  obtain ⟨g0, h0, -⟩ := (((ho X A T V hV).1 w hw).2 g h).2.1
  exact h0 ▸ g0.2

theorem om_add_smul_of_mem_WK {w w' : X.F → ℂ_[p]} (hw : w ∈ SurfaceWeightOneHoms A V) (hw' : w' ∈ SurfaceWeightOneHoms A V) {g g' : T.KK} (h : T.IsDifferentialFormOf V w g)
    (h' : T.IsDifferentialFormOf V w' g') (s : Qb p) : (fun v => w v + algebraMap (Qb p) ℂ_[p] s * w' v) ∈ SurfaceWeightOneHoms A V ∧
      T.IsDifferentialFormOf V (fun v => w v + algebraMap (Qb p) ℂ_[p] s * w' v) (g + algebraMap (Qb p) T.KK s * g') := by
  haveI := (hg X A T.toPre0 V hV).1
  exact (((ho X A T V hV).1 w hw).2 g h).2.2.2.1 w' hw' g' h' s

theorem om_smul₃ {w : X.F → ℂ_[p]} (hw : w ∈ SurfaceWeightOneHoms A V) {g : T.KK} (h : T.IsDifferentialFormOf V w g) (s : Qb p) :
    (fun v => algebraMap (Qb p) ℂ_[p] s * w v) ∈ SurfaceWeightOneHoms A V ∧
      T.IsDifferentialFormOf V (fun v => algebraMap (Qb p) ℂ_[p] s * w v) (algebraMap (Qb p) T.KK s * g) := by
  obtain ⟨h1, h2⟩ := om_add_smul_of_mem_WK hg ho T hV hw hw h h (s - 1)
  have e : ∀ v ∈ V, w v + algebraMap (Qb p) ℂ_[p] (s - 1) * w v = algebraMap (Qb p) ℂ_[p] s * w v := fun v _ => by
    rw [map_sub, map_one]; ring
  have e2 : g + algebraMap (Qb p) T.KK (s - 1) * g = algebraMap (Qb p) T.KK s * g := by rw [map_sub, map_one]; ring
  exact ⟨mem_WK_of_eqOn h1 e, e2 ▸ om_of_eqOn _ h2 e⟩

theorem om_finset_sum₂ {n : ℕ} {w : Fin (n + 1) → X.F → ℂ_[p]} {g : Fin (n + 1) → T.KK} (hw : ∀ j, w j ∈ SurfaceWeightOneHoms A V)
    (h : ∀ j, T.IsDifferentialFormOf V (w j) (g j)) (a : Fin (n + 1) → Qb p) (S : Finset (Fin (n + 1))) :
    (fun v => ∑ j ∈ S, algebraMap (Qb p) ℂ_[p] (a j) * w j v) ∈ SurfaceWeightOneHoms A V ∧
      T.IsDifferentialFormOf V (fun v => ∑ j ∈ S, algebraMap (Qb p) ℂ_[p] (a j) * w j v)
        (∑ j ∈ S, algebraMap (Qb p) T.KK (a j) * g j) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using om_smul₃ hg ho T hV (hw 0) (h 0) 0
  | insert j S hj ih =>
    simp only [Finset.sum_insert hj]
    obtain ⟨h1, h2⟩ := om_add_smul_of_mem_WK hg ho T hV ih.1 (hw j) ih.2 (h j) (a j)
    exact ⟨mem_WK_of_eqOn h1 fun v _ => add_comm _ _, add_comm (∑ j ∈ S, algebraMap (Qb p) T.KK (a j) * g j) _ ▸
      om_of_eqOn _ h2 fun v _ => add_comm _ _⟩

end

end
end AbsoluteGrothendieck.ClosedSurfaceTowers.N.K
end

section
namespace AbsoluteGrothendieck.ClosedSurfaceTowers.N.K
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound Filter Topology
open AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers (ArithSemidirectProduct Pre0 SurfaceWeightOneHoms GaloisTheoryStatement closedSurfaceTowers_Gal closedSurfaceTowers_Pnt)
open AbsoluteGrothendieck.ClosedSurfaceTowers.TowerFormsPoints (IsEmbeddingOverConstants IsPt Gens GeneratorsOpenStabiliser closedSurfaceTowers_Gens)
open AbsoluteGrothendieck.ClosedSurfaceTowers.TowerFormsPoints.KY (deckAction_def_of_mem)
open AbsoluteGrothendieck.L0 (Qb form chi GaussField₂ Eqv)
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (Ctx Mod Pt ClosedGroupDataExist)
open AbsoluteGrothendieck.TowerFormsPoints (OrbitCountBound HyperplanePointSet)
open AbsoluteGrothendieck.TowerFormsPoints.KY (gaussFieldAlgebraOverPadicAlgCl algebraicIndependent_theta_over_constants algebraicIndependent_theta_over_algClosure mem_iff_eq_zero_or_not_valuation_inv_lt_one mem_iff_map_mem_of_valuation_inv_lt_one_iff norm_theta_eq_one₂ valuation_lt_one_iff_eq_zero_or_inv_notMem₅ valuation_lt_one_iff_map_of_inv_mem_iff)
open AbsoluteGrothendieck.TowerFormsPoints.PT (fixedConstantsThetaField pt_H0_le pt_alg_trans pt_finOpen pt_fix_H0 pt_fix_closure pt_mem_of_alg isAlgebraicOverSubfield_fixedConstantsThetaField pt_rat pt_res_eq pt_θ_H0)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

variable {X : Ctx p} {A : Arith X.toBase} {M : Mod X}

theorem frm_eta_mul_theta_eq (T : FinitelyRamifiedPretower A) (z : Pt M) (hw : ∀ l, (fun v => form (z.c l) (M.ab v)) ∈ SurfaceWeightOneHoms A M.V)
    {g : Fin (M.d + 1) → T.KK} (hg : OmZ T.toPre0 z g) {n : ℕ} (G : GaussField₂ p n) {io : T.KK →+* G.CC} {q : G.De → X.F}
    (hq : IsPt T.toPre0 M.V G io q) {L : Subfield G.CC} {x0 : G.CC} {F : Polynomial G.CC}
    (hL : GaussFieldAbelConverse.GenOver G.FF L x0 F) {D : Fin n → G.CC → G.CC} (hD : isLogDerivations (G.ext hL) D) (hx : io T.x ∈ L)
    (j : Fin (M.d + 1)) (k : Fin n) :
    G.frm (z.c j) (fun i => G.hy (fun δ => M.ab (q δ)) i k) * G.θ k = io (g j) * D k (io T.x) := by
  haveI := (closedSurfaceTowers_Gal p X A T.toPre0 M.V (isOpen_moduleSubgroup M)).1
  obtain ⟨act, c, up, U, hP, -⟩ := (exists_closed_pair_foxDerivationMatrix M).2.2
  have h1 := ((((closedSurfaceTowers_Om1 p X A T M.V (isOpen_moduleSubgroup M)).1 _ (hw j)).2 _ (hg j)).1 _ (z.c j) M.ab hP.2.2.1
    (fun _ _ => rfl) n G io q L x0 F hL D hq.1 hq.2.1 hx hD hq.2.2.2).2 k
  simpa using h1

end
end AbsoluteGrothendieck.ClosedSurfaceTowers.N.K
end


section

namespace AbsoluteGrothendieck.ClosedSurfaceTowers.N.K
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound Filter Topology
open AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers (ArithSemidirectProduct Pre0 SurfaceWeightOneHoms GaloisTheoryStatement closedSurfaceTowers_Gal closedSurfaceTowers_Pnt)
open AbsoluteGrothendieck.ClosedSurfaceTowers.TowerFormsPoints (IsEmbeddingOverConstants IsPt Gens GeneratorsOpenStabiliser closedSurfaceTowers_Gens)
open AbsoluteGrothendieck.ClosedSurfaceTowers.TowerFormsPoints.KY (deckAction_def_of_mem)
open AbsoluteGrothendieck.L0 (Qb form chi GaussField₂ Eqv)
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (Ctx Mod Pt ClosedGroupDataExist)
open AbsoluteGrothendieck.TowerFormsPoints (OrbitCountBound HyperplanePointSet)
open AbsoluteGrothendieck.TowerFormsPoints.KY (gaussFieldAlgebraOverPadicAlgCl algebraicIndependent_theta_over_constants algebraicIndependent_theta_over_algClosure mem_iff_eq_zero_or_not_valuation_inv_lt_one mem_iff_map_mem_of_valuation_inv_lt_one_iff norm_theta_eq_one₂ valuation_lt_one_iff_eq_zero_or_inv_notMem₅ valuation_lt_one_iff_map_of_inv_mem_iff)
open AbsoluteGrothendieck.TowerFormsPoints.PT (fixedConstantsThetaField pt_H0_le pt_alg_trans pt_finOpen pt_fix_H0 pt_fix_closure pt_mem_of_alg isAlgebraicOverSubfield_fixedConstantsThetaField pt_rat pt_res_eq pt_θ_H0)
noncomputable section

variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {A : Arith X.toBase} {M : Mod X}

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem pt_cntAlg (hg : GaloisTheoryStatement p) (ho : DifferentialOfCharacter p) (T : FinitelyRamifiedPretower A) (z : Pt M)
    [FiniteDimensional (RatFunc (Qb p)) (T.M M.V)] (hc : OrbitCountBound (Qb p) (T.M M.V))
    (hw : ∀ l, (fun v => form (z.c l) (M.ab v)) ∈ SurfaceWeightOneHoms A M.V) {g : Fin (M.d + 1) → T.KK}
    (h : OmZ T.toPre0 z g) (hne : g ≠ 0) (io : T.KK →+* z.G.CC) (hio : IsEmbeddingOverConstants T.toPre0 z.G io)
    (h0 : ∑ j, z.G.θ j * io (g j) = 0) (L : Subfield z.G.CC)
    (hL : ∀ c : Qb p, z.G.io (algebraMap (Qb p) ℂ_[p] c) ∈ L) (hθ : ∀ j, z.G.θ j ∈ L) :
    ∀ a ∈ T.M M.V, isAlgebraicOverSubfield L (io a) := by
  classical
  letI := gaussFieldAlgebraOverPadicAlgCl z.G
  have hV : IsOpen (M.V : Set X.F) := isOpen_moduleSubgroup M
  let g0 : Fin (M.d + 1) → T.M M.V := fun l => ⟨g l, mem_M_of_om_of_mem_WK hg ho T hV (hw l) (h l)⟩
  obtain ⟨m, f, hf, hsp⟩ : ∃ (m : ℕ) (f : Fin m → T.M M.V), LinearIndependent (Qb p) f ∧
      Submodule.span (Qb p) (Set.range f) = Submodule.span (Qb p) (Set.range g0) := by
    haveI : FiniteDimensional (Qb p) (Submodule.span (Qb p) (Set.range g0)) :=
      FiniteDimensional.span_of_finite _ (Set.finite_range g0)
    let b := Module.finBasis (Qb p) (Submodule.span (Qb p) (Set.range g0))
    refine ⟨_, (Submodule.subtype _) ∘ b, b.linearIndependent.map' _ (Submodule.ker_subtype _), ?_⟩
    rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_subtype_top]
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · refine (hne (funext fun l => ?_)).elim
      have : g0 l ∈ Submodule.span (Qb p) (Set.range f) := hsp ▸ Submodule.subset_span ⟨l, rfl⟩
      have h1 : g0 l = 0 := by simpa using this
      have h2 := congrArg (fun y : T.M M.V => (y : T.KK)) h1
      simpa [g0] using h2
    · exact hpos
  let φ : T.M M.V →ₐ[Qb p] z.G.CC := { io.comp (algebraMap (T.M M.V) T.KK) with commutes' := hio }
  obtain ⟨-, -, halg⟩ := hc z.G.CC (M.d + 1) m g0 z.G.θ f (algebraicIndependent_theta_over_algClosure z.G) hf hm hsp
  have hφ : φ ∈ HyperplanePointSet (Qb p) g0 z.G.θ := h0
  intro a ha
  exact halg φ hφ L hL hθ ⟨a, ha⟩

theorem hyperplane_point_not_mem_constants (hg : GaloisTheoryStatement p) (ho : DifferentialOfCharacter p) (T : FinitelyRamifiedPretower A) (z : Pt M)
    [FiniteDimensional (RatFunc (Qb p)) (T.M M.V)]
    (hw : ∀ l, (fun v => form (z.c l) (M.ab v)) ∈ SurfaceWeightOneHoms A M.V) {g : Fin (M.d + 1) → T.KK}
    (h : OmZ T.toPre0 z g) (hne : g ≠ 0) (io : T.KK →+* z.G.CC) (hio : IsEmbeddingOverConstants T.toPre0 z.G io)
    (h0 : ∑ j, z.G.θ j * io (g j) = 0) : io T.toPre0.x ∉ z.G.C' := by
  classical
  intro hx
  have hV : IsOpen (M.V : Set X.F) := isOpen_moduleSubgroup M
  let E : IntermediateField (Qb p) T.KK := (z.G.C'.comap io).toIntermediateField fun s => by
    rw [Subfield.mem_comap, hio]
    exact (z.G.memIffMemRangeEmbedding _).mpr ⟨_, rfl⟩
  have hle : IntermediateField.adjoin (Qb p) {algebraMap (RatFunc (Qb p)) T.KK RatFunc.X} ≤ E :=
    IntermediateField.adjoin_simple_le_iff.mpr hx
  have hr : ∀ r : RatFunc (Qb p), io (algebraMap (RatFunc (Qb p)) T.KK r) ∈ z.G.C' := fun r =>
    hle (pt_rat r)
  have hmem : ∀ j, io (g j) ∈ z.G.C' := by
    intro j
    refine pt_mem_of_alg _ z.G.C'_alg ?_
    let g0 : T.M M.V := ⟨g j, mem_M_of_om_of_mem_WK hg ho T hV (hw j) (h j)⟩
    obtain ⟨Q, hQm, hQ⟩ := Algebra.IsIntegral.isIntegral (R := RatFunc (Qb p)) g0
    let ψ : T.M M.V →+* z.G.CC := io.comp (algebraMap (T.M M.V) T.KK)
    refine ⟨Q.map (ψ.comp (algebraMap (RatFunc (Qb p)) (T.M M.V))), (hQm.map _).ne_zero, fun n => ?_, ?_⟩
    · rw [Polynomial.coeff_map]
      exact hr _
    · rw [Polynomial.eval_map, show io (g j) = ψ g0 from rfl, ← Polynomial.hom_eval₂, hQ, map_zero]
  have hli := (algebraicIndependent_theta_over_constants z.G (k := z.G.C') fun c => c.2).linearIndependent
  have hz := Fintype.linearIndependent_iff.mp hli (fun j => ⟨io (g j), hmem j⟩) (by
    rw [← h0]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def, mul_comm]
    rfl)
  refine hne (funext fun j => ?_)
  have := congrArg Subtype.val (hz j)
  exact io.injective (by simpa using this)

end
end AbsoluteGrothendieck.ClosedSurfaceTowers.N.K
end

section

namespace AbsoluteGrothendieck.ClosedSurfaceTowers.N.K
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound Filter Topology
open AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers (ArithSemidirectProduct Pre0 SurfaceWeightOneHoms GaloisTheoryStatement closedSurfaceTowers_Gal closedSurfaceTowers_Pnt)
open AbsoluteGrothendieck.ClosedSurfaceTowers.TowerFormsPoints (IsEmbeddingOverConstants IsPt Gens GeneratorsOpenStabiliser closedSurfaceTowers_Gens)
open AbsoluteGrothendieck.ClosedSurfaceTowers.TowerFormsPoints.KY (deckAction_def_of_mem)
open AbsoluteGrothendieck.L0 (Qb form chi GaussField₂ Eqv)
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (Ctx Mod Pt ClosedGroupDataExist)
open AbsoluteGrothendieck.TowerFormsPoints (OrbitCountBound HyperplanePointSet)
open AbsoluteGrothendieck.TowerFormsPoints.KY (gaussFieldAlgebraOverPadicAlgCl algebraicIndependent_theta_over_constants algebraicIndependent_theta_over_algClosure mem_iff_eq_zero_or_not_valuation_inv_lt_one mem_iff_map_mem_of_valuation_inv_lt_one_iff norm_theta_eq_one₂ valuation_lt_one_iff_eq_zero_or_inv_notMem₅ valuation_lt_one_iff_map_of_inv_mem_iff)
open AbsoluteGrothendieck.TowerFormsPoints.PT (fixedConstantsThetaField pt_H0_le pt_alg_trans pt_finOpen pt_fix_H0 pt_fix_closure pt_mem_of_alg isAlgebraicOverSubfield_fixedConstantsThetaField pt_rat pt_res_eq pt_θ_H0)
noncomputable section

variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {A : Arith X.toBase}

theorem pt_agree (T : Pre0 A) {V : Subgroup X.F} {B : Finset T.KK} {U : Subgroup (padicInertiaSubgroup p)}
    (hB : Gens T V B U) {L : Type} [Field L] (f f' : T.KK →+* L)
    (hq : ∀ s : Qb p, f (algebraMap (Qb p) T.KK s) = f' (algebraMap (Qb p) T.KK s))
    (hb : ∀ b ∈ B, f b = f' b) : ∀ a ∈ T.M V, f a = f' a := by
  intro a ha
  let E : IntermediateField (Qb p) T.KK := (f.eqLocusField f').toIntermediateField hq
  have hle : IntermediateField.adjoin (Qb p) (B : Set T.KK) ≤ E :=
    IntermediateField.adjoin_le_iff.mpr fun b hb' => hb b hb'
  exact hle (hB.2.2.1 a ha)

theorem pt_lift (hg : GaloisTheoryStatement p) (T : Pre0 A) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F))
    {B : Finset T.KK} {U : Subgroup (padicInertiaSubgroup p)} (hB : Gens T V B U) {n : ℕ} (G : GaussField₂ p n)
    (io : T.KK →+* G.CC) (hio : IsEmbeddingOverConstants T G io) (σ : RingAut G.CC) (u : padicInertiaSubgroup p) (hu : u ∈ U)
    (hσ : ∀ a, σ (G.io a) = G.io ((u : padicAbsGaloisGroup p) • a)) (hσB : ∀ b ∈ B, σ (io b) = io b) :
    ∃ e : T.E, (e : ArithSemidirectProduct A).left ∈ V ∧ (((e : ArithSemidirectProduct A).right : A.G1) : padicAbsGaloisGroup p) = (u : padicAbsGaloisGroup p) ∧
      ∀ a, σ (io a) = io (T.act e a) := by
  classical
  obtain ⟨hfd, hgal, hγ, -⟩ := hg X A T V hV
  obtain ⟨e0, he0V, he0u, he0B⟩ := hB.2.2.2 u hu
  have hinv : ∀ b ∈ B, T.act e0⁻¹ b = b := fun b hb => by
    conv_lhs => rw [← he0B b hb]
    rw [← RingAut.mul_apply, ← map_mul, inv_mul_cancel, map_one]
    rfl
  let ψ : T.KK →+* G.CC := (σ.toRingHom.comp (io.comp (T.act e0⁻¹ : T.KK ≃+* T.KK).toRingHom))
  have hψq : ∀ s : Qb p, ψ (algebraMap (Qb p) T.KK s) = io (algebraMap (Qb p) T.KK s) := fun s => by
    show σ (io (T.act e0⁻¹ (algebraMap (Qb p) T.KK s))) = _
    rw [T.semi, hio, hσ, hio]
    congr 1
    refine (padicAbsGalois_smul_coe _ _).trans ?_
    have : (((e0⁻¹ : T.E) : ArithSemidirectProduct A).right : padicAbsGaloisGroup p) = (u : padicAbsGaloisGroup p)⁻¹ := by rw [← he0u]; simp
    rw [this]
    exact congrArg (algebraMap (Qb p) ℂ_[p]) ((u : padicAbsGaloisGroup p).apply_symm_apply s)
  have hψB : ∀ b ∈ B, ψ b = io b := fun b hb => by
    show σ (io (T.act e0⁻¹ b)) = _
    rw [hinv b hb, hσB b hb]
  have hMV := pt_agree T hB ψ io hψq hψB
  let _ : Algebra T.KK G.CC := io.toAlgebra
  have : Normal (T.M V) T.KK := IsGalois.to_normal
  let ι : T.KK →ₐ[T.M V] G.CC := { ψ with commutes' := fun r => hMV r r.2 }
  let γ0 : T.KK →ₐ[T.M V] T.KK := ι.restrictNormal T.KK
  have hγ0 : ∀ a, io (γ0 a) = ψ a := fun a => ι.restrictNormal_commutes T.KK a
  let γ : T.KK ≃ₐ[T.M V] T.KK := AlgEquiv.ofBijective γ0 (γ0.normal_bijective (T.M V) T.KK T.KK)
  obtain ⟨d, ⟨hdD, hdV⟩, hd⟩ := (hγ γ).exists
  let e : T.E := ⟨SemidirectProduct.inl d, hdD⟩ * e0
  refine ⟨e, ?_, ?_, fun a => ?_⟩
  · show (SemidirectProduct.inl d * (e0 : ArithSemidirectProduct A)).left ∈ V
    simpa using V.mul_mem hdV he0V
  · show (((SemidirectProduct.inl d * (e0 : ArithSemidirectProduct A)).right : A.G1) : padicAbsGaloisGroup p) = _
    simpa using he0u
  · have h1 : σ (io a) = ψ (T.act e0 a) := by
      show σ (io a) = σ (io (T.act e0⁻¹ (T.act e0 a)))
      rw [← RingAut.mul_apply, ← map_mul, inv_mul_cancel, map_one]
      rfl
    rw [h1, ← hγ0, show γ0 (T.act e0 a) = γ (T.act e0 a) from rfl, hd, deckAction_def_of_mem T hdD]
    show io (T.act ⟨SemidirectProduct.inl d, hdD⟩ (T.act e0 a)) = io (T.act (⟨SemidirectProduct.inl d, hdD⟩ * e0) a)
    rw [map_mul]
    rfl

theorem pt_lift_uniq (T : Pre0 A) {n : ℕ} (G : GaussField₂ p n) (io : T.KK →+* G.CC) (σ : RingAut G.CC)
    (e e' : T.E) (h : ∀ a, σ (io a) = io (T.act e a)) (h' : ∀ a, σ (io a) = io (T.act e' a)) : e = e' :=
  T.faith (RingEquiv.ext fun a => io.injective ((h a).symm.trans (h' a)))

end
end AbsoluteGrothendieck.ClosedSurfaceTowers.N.K
end

section

namespace AbsoluteGrothendieck.ClosedSurfaceTowers.N.K
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound Filter Topology
open AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers (ArithSemidirectProduct Pre0 SurfaceWeightOneHoms GaloisTheoryStatement closedSurfaceTowers_Gal closedSurfaceTowers_Pnt)
open AbsoluteGrothendieck.ClosedSurfaceTowers.TowerFormsPoints (IsEmbeddingOverConstants IsPt Gens GeneratorsOpenStabiliser closedSurfaceTowers_Gens)
open AbsoluteGrothendieck.ClosedSurfaceTowers.TowerFormsPoints.KY (deckAction_def_of_mem)
open AbsoluteGrothendieck.L0 (Qb form chi GaussField₂ Eqv)
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (Ctx Mod Pt ClosedGroupDataExist)
open AbsoluteGrothendieck.TowerFormsPoints (OrbitCountBound HyperplanePointSet)
open AbsoluteGrothendieck.TowerFormsPoints.KY (gaussFieldAlgebraOverPadicAlgCl algebraicIndependent_theta_over_constants algebraicIndependent_theta_over_algClosure mem_iff_eq_zero_or_not_valuation_inv_lt_one mem_iff_map_mem_of_valuation_inv_lt_one_iff norm_theta_eq_one₂ valuation_lt_one_iff_eq_zero_or_inv_notMem₅ valuation_lt_one_iff_map_of_inv_mem_iff)
open AbsoluteGrothendieck.TowerFormsPoints.PT (fixedConstantsThetaField pt_H0_le pt_alg_trans pt_finOpen pt_fix_H0 pt_fix_closure pt_mem_of_alg isAlgebraicOverSubfield_fixedConstantsThetaField pt_rat pt_res_eq pt_θ_H0)
noncomputable section

variable {p : ℕ} [Fact p.Prime]

variable {X : Ctx p} {A : Arith X.toBase}

theorem isAlgebraicOverSubfield_of_mem_M₂ (hg : GaloisTheoryStatement p) (T : Pre0 A) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F))
    {n : ℕ} (G : GaussField₂ p n) (io : T.KK →+* G.CC) (hio : IsEmbeddingOverConstants T G io) (K : Subfield G.CC)
    (hx : isAlgebraicOverSubfield K (io T.x)) (hq : ∀ c : Qb p, isAlgebraicOverSubfield K (G.io (algebraMap (Qb p) ℂ_[p] c))) :
    ∀ b ∈ T.M V, isAlgebraicOverSubfield K (io b) := by
  classical
  intro b hb
  have := (hg X A T V hV).1
  let S : Set G.CC := insert (io T.x) (Set.range fun c : Qb p => G.io (algebraMap (Qb p) ℂ_[p] c))
  let L1 : Subfield G.CC := Subfield.closure ((K : Set G.CC) ∪ S)
  let E : IntermediateField (Qb p) T.KK := (L1.comap io).toIntermediateField fun s => by
    rw [Subfield.mem_comap, hio]
    exact Subfield.subset_closure (Set.mem_union_right _ (Set.mem_insert_of_mem _ ⟨s, rfl⟩))
  have hle : IntermediateField.adjoin (Qb p) {algebraMap (RatFunc (Qb p)) T.KK RatFunc.X} ≤ E :=
    IntermediateField.adjoin_simple_le_iff.mpr
      (Subfield.subset_closure (Set.mem_union_right _ (Set.mem_insert _ _)))
  have hr : ∀ r : RatFunc (Qb p), io (algebraMap (RatFunc (Qb p)) T.KK r) ∈ L1 := fun r => hle (pt_rat r)
  refine pt_alg_trans K S ?_ ?_
  · rintro t (rfl | ⟨c, rfl⟩)
    · exact hx
    · exact hq c
  · let g0 : T.M V := ⟨b, hb⟩
    obtain ⟨Q, hQm, hQ⟩ := Algebra.IsIntegral.isIntegral (R := RatFunc (Qb p)) g0
    let ψ : T.M V →+* G.CC := io.comp (algebraMap (T.M V) T.KK)
    refine ⟨Q.map (ψ.comp (algebraMap (RatFunc (Qb p)) (T.M V))), (hQm.map _).ne_zero, fun k => ?_, ?_⟩
    · rw [Polynomial.coeff_map]
      exact hr _
    · rw [Polynomial.eval_map, show io b = ψ g0 from rfl, ← Polynomial.hom_eval₂, hQ, map_zero]

end
end AbsoluteGrothendieck.ClosedSurfaceTowers.N.K
end

section

namespace AbsoluteGrothendieck.ClosedSurfaceTowers.N.K
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound Filter Topology
open AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers (ArithSemidirectProduct Pre0 SurfaceWeightOneHoms GaloisTheoryStatement closedSurfaceTowers_Gal closedSurfaceTowers_Pnt)
open AbsoluteGrothendieck.ClosedSurfaceTowers.TowerFormsPoints (IsEmbeddingOverConstants IsPt Gens GeneratorsOpenStabiliser closedSurfaceTowers_Gens)
open AbsoluteGrothendieck.ClosedSurfaceTowers.TowerFormsPoints.KY (deckAction_def_of_mem)
open AbsoluteGrothendieck.L0 (Qb form chi GaussField₂ Eqv)
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (Ctx Mod Pt ClosedGroupDataExist)
open AbsoluteGrothendieck.TowerFormsPoints (OrbitCountBound HyperplanePointSet)
open AbsoluteGrothendieck.TowerFormsPoints.KY (gaussFieldAlgebraOverPadicAlgCl algebraicIndependent_theta_over_constants algebraicIndependent_theta_over_algClosure mem_iff_eq_zero_or_not_valuation_inv_lt_one mem_iff_map_mem_of_valuation_inv_lt_one_iff norm_theta_eq_one₂ valuation_lt_one_iff_eq_zero_or_inv_notMem₅ valuation_lt_one_iff_map_of_inv_mem_iff)
open AbsoluteGrothendieck.TowerFormsPoints.PT (fixedConstantsThetaField pt_H0_le pt_alg_trans pt_finOpen pt_fix_H0 pt_fix_closure pt_mem_of_alg isAlgebraicOverSubfield_fixedConstantsThetaField pt_rat pt_res_eq pt_θ_H0)
noncomputable section

variable {p : ℕ} [Fact p.Prime] {X : Ctx p}

theorem pt_unif (A : Arith X.toBase) (U : Subgroup (padicInertiaSubgroup p)) (hUo : IsOpen (U : Set (padicInertiaSubgroup p)))
    (hle : U ≤ X.H0) (W : Subgroup X.F) (hW : IsOpen (W : Set X.F)) :
    ∃ W' : Subgroup X.F, IsOpen (W' : Set X.F) ∧
      ∀ u : X.H0, (u : padicInertiaSubgroup p) ∈ U → ∀ f ∈ W', X.ρ u f ∈ W := by
  have hUc : IsCompact (U : Set (padicInertiaSubgroup p)) := (U.isClosed_of_isOpen hUo).isCompact
  haveI : CompactSpace U := isCompact_iff_compactSpace.mp hUc
  let j : U → A.G1 := fun u => ⟨((u : padicInertiaSubgroup p) : padicAbsGaloisGroup p), (A.mem _).mp (hle u.2)⟩
  have hj : Continuous j := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have hK : IsCompact (Set.range j) := isCompact_range hj
  let f : A.G1 × X.F → X.F := fun q => A.ρ1 q.1 q.2
  have hn : IsOpen (f ⁻¹' (W : Set X.F)) := hW.preimage A.cont
  have hsub : Set.range j ×ˢ ({1} : Set X.F) ⊆ f ⁻¹' (W : Set X.F) := by
    rintro ⟨g, y⟩ ⟨-, hy⟩
    have hy1 : y = 1 := hy
    subst hy1
    show A.ρ1 g 1 ∈ W
    rw [map_one]
    exact W.one_mem
  obtain ⟨u0, v, -, hv, hKu, h1v, huv⟩ := generalized_tube_lemma hK isCompact_singleton hn hsub
  obtain ⟨c, hc, h1c, hcv⟩ := isTopologicalBasis_isClopen.exists_subset_of_mem_open
    (h1v (Set.mem_singleton 1)) hv
  obtain ⟨H, hH⟩ := IsTopologicalGroup.exist_openSubgroup_sub_clopen_nhds_of_one hc h1c
  refine ⟨H.toSubgroup, H.isOpen, fun u hu y hy => ?_⟩
  let g : A.G1 := ⟨((u : padicInertiaSubgroup p) : padicAbsGaloisGroup p), (A.mem _).mp u.2⟩
  have hg : g ∈ Set.range j := ⟨⟨_, hu⟩, rfl⟩
  have h := huv (Set.mk_mem_prod (hKu hg) (hcv (hH hy)))
  rw [← A.res u g rfl]
  exact h

end
end AbsoluteGrothendieck.ClosedSurfaceTowers.N.K
end

section

namespace AbsoluteGrothendieck.ClosedSurfaceTowers.N.K
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound Filter Topology
open AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers (ArithSemidirectProduct Pre0 SurfaceWeightOneHoms GaloisTheoryStatement closedSurfaceTowers_Gal closedSurfaceTowers_Pnt)
open AbsoluteGrothendieck.ClosedSurfaceTowers.TowerFormsPoints (IsEmbeddingOverConstants IsPt Gens GeneratorsOpenStabiliser closedSurfaceTowers_Gens)
open AbsoluteGrothendieck.ClosedSurfaceTowers.TowerFormsPoints.KY (deckAction_def_of_mem)
open AbsoluteGrothendieck.L0 (Qb form chi GaussField₂ Eqv)
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (Ctx Mod Pt ClosedGroupDataExist)
open AbsoluteGrothendieck.TowerFormsPoints (OrbitCountBound HyperplanePointSet)
open AbsoluteGrothendieck.TowerFormsPoints.KY (gaussFieldAlgebraOverPadicAlgCl algebraicIndependent_theta_over_constants algebraicIndependent_theta_over_algClosure mem_iff_eq_zero_or_not_valuation_inv_lt_one mem_iff_map_mem_of_valuation_inv_lt_one_iff norm_theta_eq_one₂ valuation_lt_one_iff_eq_zero_or_inv_notMem₅ valuation_lt_one_iff_map_of_inv_mem_iff)
open AbsoluteGrothendieck.TowerFormsPoints.PT (fixedConstantsThetaField pt_H0_le pt_alg_trans pt_finOpen pt_fix_H0 pt_fix_closure pt_mem_of_alg isAlgebraicOverSubfield_fixedConstantsThetaField pt_rat pt_res_eq pt_θ_H0)
noncomputable section

variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {A : Arith X.toBase}

theorem pt_fact (hg : GaloisTheoryStatement p) (hGs : GeneratorsOpenStabiliser p) (T : Pre0 A) {n : ℕ} (G : GaussField₂ p n)
    (io : T.KK →+* G.CC) (hio : IsEmbeddingOverConstants T G io) (S : gaussFieldSetting p G.CC) (Ar : GaussFieldAbelConverse.GaussFieldArithmeticForm S)
    (hAio : Ar.io = G.io) (res : isometricAutFixing Ar.H →* Ar.U) (hres : GaussFieldAbelConverse.IsRes Ar res)
    (h5 : ∀ V : Subgroup (padicInertiaSubgroup p), IsOpen (V : Set (padicInertiaSubgroup p)) → ∃ T1 : Finset G.CC,
      finsetAlgebraicOver Ar.H T1 ∧ ∀ σ : isometricAutFixing Ar.H, (∀ s ∈ T1, σ.1 s = s) → (res σ : padicInertiaSubgroup p) ∈ V)
    (hUle : Ar.U ≤ X.H0)
    (hMalg : ∀ V : Subgroup X.F, IsOpen (V : Set X.F) → ∀ b ∈ T.M V, isAlgebraicOverSubfield Ar.H (io b))
    (E : isometricAutFixing Ar.H → T.E)
    (hEu : ∀ σ, ((((E σ : T.E) : ArithSemidirectProduct A).right : A.G1) : padicAbsGaloisGroup p) =
      (((res σ : Ar.U) : padicInertiaSubgroup p) : padicAbsGaloisGroup p))
    (hEa : ∀ σ a, σ.1 (io a) = io (T.act (E σ) a)) (W : Subgroup X.F) (hW : IsOpen (W : Set X.F)) :
    factorsThroughFiniteQuotient Ar.H fun σ => (QuotientGroup.mk ((E σ : ArithSemidirectProduct A).left) : X.F ⧸ W) := by
  classical
  obtain ⟨W', hW'o, hW'⟩ := pt_unif A Ar.U Ar.U_open hUle W hW
  obtain ⟨B2, U2, -, hB2⟩ := hGs X A T W' ∅ hW'o (by simp)
  obtain ⟨T1, hT1a, hT1⟩ := h5 U2 hB2.1
  refine ⟨T1 ∪ B2.image io, fun s hs => ?_, fun σ τ hστ => ?_⟩
  · rcases Finset.mem_union.mp hs with hs | hs
    · exact hT1a s hs
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hs
      exact hMalg W' hW'o b (hB2.2.1 b hb)
  · let ε : isometricAutFixing Ar.H := σ⁻¹ * τ
    have hε : ∀ s ∈ T1 ∪ B2.image io, ε.1 s = s := by
      intro s hs
      change σ.1.symm (τ.1 s) = s
      rw [← hστ s hs]
      exact σ.1.symm_apply_apply s
    have hεU : (res ε : padicInertiaSubgroup p) ∈ U2 := hT1 ε fun s hs => hε s (Finset.mem_union_left _ hs)
    have hεres : ∀ a, ε.1 (G.io a) = G.io ((((res ε : Ar.U) : padicInertiaSubgroup p) : padicAbsGaloisGroup p) • a) := by
      intro a
      have := hres ε a
      rw [hAio] at this
      exact this
    obtain ⟨e2, he2W, -, he2a⟩ := pt_lift hg T hW'o hB2 G io hio ε.1 (res ε) hεU hεres
      (fun b hb => hε _ (Finset.mem_union_right _ (Finset.mem_image_of_mem io hb)))
    have hEε : E ε = e2 := pt_lift_uniq T G io ε.1 _ _ (hEa ε) he2a
    have hEτ : E τ = E σ * E ε := by
      refine pt_lift_uniq T G io τ.1 _ _ (hEa τ) fun a => ?_
      have hτ : σ * ε = τ := mul_inv_cancel_left σ τ
      rw [← hτ]
      show σ.1 (ε.1 (io a)) = _
      rw [hEa ε, hEa σ, map_mul]
      rfl
    show (QuotientGroup.mk _ : X.F ⧸ W) = QuotientGroup.mk _
    rw [QuotientGroup.eq, hEτ]
    show ((E σ : ArithSemidirectProduct A).left)⁻¹ * ((E σ : ArithSemidirectProduct A) * (E ε : ArithSemidirectProduct A)).left ∈ W
    rw [SemidirectProduct.mul_left, inv_mul_cancel_left]
    let u : X.H0 := ⟨(res σ : padicInertiaSubgroup p), hUle (res σ).2⟩
    rw [A.res u _ (hEu σ), hEε]
    exact hW' u (res σ).2 _ he2W

end
end AbsoluteGrothendieck.ClosedSurfaceTowers.N.K
end


section
namespace AbsoluteGrothendieck.ClosedSurfaceTowers.N.K
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound Filter Topology
open AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers (ArithSemidirectProduct Pre0 SurfaceWeightOneHoms GaloisTheoryStatement closedSurfaceTowers_Gal closedSurfaceTowers_Pnt)
open AbsoluteGrothendieck.ClosedSurfaceTowers.TowerFormsPoints (IsEmbeddingOverConstants IsPt Gens GeneratorsOpenStabiliser closedSurfaceTowers_Gens)
open AbsoluteGrothendieck.ClosedSurfaceTowers.TowerFormsPoints.KY (deckAction_def_of_mem)
open AbsoluteGrothendieck.L0 (Qb form chi GaussField₂ Eqv)
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (Ctx Mod Pt ClosedGroupDataExist)
open AbsoluteGrothendieck.TowerFormsPoints (OrbitCountBound HyperplanePointSet)
open AbsoluteGrothendieck.TowerFormsPoints.KY (gaussFieldAlgebraOverPadicAlgCl algebraicIndependent_theta_over_constants algebraicIndependent_theta_over_algClosure mem_iff_eq_zero_or_not_valuation_inv_lt_one mem_iff_map_mem_of_valuation_inv_lt_one_iff norm_theta_eq_one₂ valuation_lt_one_iff_eq_zero_or_inv_notMem₅ valuation_lt_one_iff_map_of_inv_mem_iff)
open AbsoluteGrothendieck.TowerFormsPoints.PT (fixedConstantsThetaField pt_H0_le pt_alg_trans pt_finOpen pt_fix_H0 pt_fix_closure pt_mem_of_alg isAlgebraicOverSubfield_fixedConstantsThetaField pt_rat pt_res_eq pt_θ_H0)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem hyperplanePointGivesClass_of_cocycle (h : HyperplaneCocycleGivesClass p) : HyperplanePointGivesBlock p := by
  classical
  have hge := closedSurfaceTowers_Gens p
  intro X A T M z g B U io hAlg hOm hg0 hThetaQuotientGenerators hGrp hOvK hθ
  have hV : IsOpen (M.V : Set X.F) := isOpen_moduleSubgroup M
  have := (closedSurfaceTowers_Gal p X A T.toPre0 M.V hV).1
  have hw := form_abelianization_mem_weightOneHoms A M z hAlg
  have hyp169 := pt_H0_le z.G U
  have hCFF : ∀ c ∈ z.G.C', c ∈ z.G.FF := fun c hc => by
    rw [← SetLike.mem_coe, z.G.FF_eq]
    exact subset_closure (Subfield.subset_closure (Set.mem_union_left _ hc))
  have hx0 : isAlgebraicOverSubfield (fixedConstantsThetaField z.G U) (io T.x) := by
    have h1 := pt_cntAlg (closedSurfaceTowers_Gal p) (closedSurfaceTowers_Om1 p) T z (AbsoluteGrothendieck.TowerFormsPoints.FunctionFieldLemmas.orbitCountBound_of_functionField _ _) hw hOm hg0 io hOvK hθ
      (Subfield.closure ((fixedConstantsThetaField z.G U : Set z.G.CC) ∪
        Set.range fun c : Qb p => z.G.io (algebraMap (Qb p) ℂ_[p] c)))
      (fun c => Subfield.subset_closure (Set.mem_union_right _ ⟨c, rfl⟩))
      (fun j => Subfield.subset_closure (Set.mem_union_left _ (pt_θ_H0 z.G U j)))
      T.x ((T.M M.V).algebraMap_mem RatFunc.X)
    exact pt_alg_trans _ _ (by rintro _ ⟨c, rfl⟩; exact isAlgebraicOverSubfield_fixedConstantsThetaField z.G U c) h1
  have hMH0 : ∀ V' : Subgroup X.F, IsOpen (V' : Set X.F) → ∀ b ∈ T.M V', isAlgebraicOverSubfield (fixedConstantsThetaField z.G U) (io b) :=
    fun V' hV' => isAlgebraicOverSubfield_of_mem_M₂ (closedSurfaceTowers_Gal p) T.toPre0 hV' z.G io hOvK _ hx0 (isAlgebraicOverSubfield_fixedConstantsThetaField z.G U)
  have hnotC := hyperplane_point_not_mem_constants (closedSurfaceTowers_Gal p) (closedSurfaceTowers_Om1 p) T z hw hOm hg0 io hOvK hθ
  obtain ⟨x0, F, hL, hx0a, hSin, hyp515⟩ := AbsoluteGrothendieck.TowerFormsPoints.DerivationsRegularForms.exists_primitive_element_gaussField z.G (fixedConstantsThetaField z.G U) hyp169 (B.image io) (by
    intro s hs
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hs
    exact hMH0 M.V hV b (hThetaQuotientGenerators.2.1 b hb))
  let Ar : GaussFieldAbelConverse.GaussFieldArithmeticForm (z.G.ext hL) :=
    { io := z.G.io
      io_norm := z.G.io_norm
      memIffMemRangeEmbedding := z.G.memIffMemRangeEmbedding
      U := U
      U_open := hGrp.1
      H0 := fixedConstantsThetaField z.G U
      H0_eq := rfl
      x_alg := hx0a
      H := Subfield.closure ((fixedConstantsThetaField z.G U : Set z.G.CC) ∪ {x0})
      H_eq := rfl
      H_le := Subfield.closure_mono (Set.union_subset_union_left _ fun a ha => hyp169 ha) }
  have hBH : ∀ b ∈ B, io b ∈ Ar.H := fun b hb => hSin _ (Finset.mem_image_of_mem io hb)
  have hHalg : ∀ V' : Subgroup X.F, IsOpen (V' : Set X.F) → ∀ b ∈ T.M V', isAlgebraicOverSubfield Ar.H (io b) := by
    intro V' hV' b hb
    obtain ⟨q, hq0, hq, hqs⟩ := hMH0 V' hV' b hb
    exact ⟨q, hq0, fun k => Subfield.subset_closure (Set.mem_union_left _ (hq k)), hqs⟩
  have hxL : io T.x ∈ Subfield.closure ((z.G.FF : Set z.G.CC) ∪ {x0}) := by
    let E' : IntermediateField (Qb p) T.KK :=
      ((Subfield.closure ((z.G.FF : Set z.G.CC) ∪ {x0})).comap io).toIntermediateField fun s => by
        rw [Subfield.mem_comap, hOvK]
        exact Subfield.subset_closure (Set.mem_union_left _ (hCFF _ ((z.G.memIffMemRangeEmbedding _).mpr ⟨_, rfl⟩)))
    have hle : IntermediateField.adjoin (Qb p) (B : Set T.KK) ≤ E' :=
      IntermediateField.adjoin_le_iff.mpr fun b hb => Ar.H_le (hBH b hb)
    exact hle (hThetaQuotientGenerators.2.2.1 _ ((T.M M.V).algebraMap_mem RatFunc.X))
  obtain ⟨⟨res, hres⟩, -, -, -, hR⟩ := GaussFieldAbelConverse.restrictionToOpenSubgroup_holds₂ p z.G.CC (z.G.ext hL) Ar
  obtain ⟨-, hR1, -, -, hR5, -⟩ := hR res hres
  choose E hE1 hE2 hE3 using fun σ : isometricAutFixing Ar.H => pt_lift (closedSurfaceTowers_Gal p) T.toPre0 hV hThetaQuotientGenerators z.G io hOvK σ.1 (res σ) (res σ).2
    (fun a => hres σ a) fun b hb => σ.2.2 _ (hBH b hb)
  let cc : RingAut z.G.CC → X.F := fun σ => if hσ : σ ∈ isometricAutFixing Ar.H then (E ⟨σ, hσ⟩ : ArithSemidirectProduct A).left else 1
  have hcc : ∀ σ : isometricAutFixing Ar.H, cc σ.1 = (E σ : ArithSemidirectProduct A).left := fun σ => dif_pos σ.2
  have hmul : ∀ σ τ, E (σ * τ) = E σ * E τ := fun σ τ => pt_lift_uniq T.toPre0 z.G io (σ * τ).1 _ _ (hE3 _) fun a => by
    rw [map_mul, RingAut.mul_apply, ← hE3, ← hE3]
    rfl
  obtain ⟨-, hP⟩ := h X M z _ x0 F hL Ar res cc rfl hres hGrp (fun σ => hcc σ ▸ hE1 σ)
    (fun σ τ u hu => by
      rw [hcc, hcc, hcc, hmul, Subgroup.coe_mul, SemidirectProduct.mul_left, A.res u _ ((hE2 σ).trans (by rw [hu]))])
    fun W hW => by
      simp only [hcc]
      exact pt_fact (closedSurfaceTowers_Gal p) hge T.toPre0 z.G io hOvK _ Ar rfl res hres hR5 hGrp.2.1 hHalg E hE2 hE3 W hW
  have hmem : ∀ σ : RingAut z.G.CC, (∀ a, ‖σ a‖ = ‖a‖) → (∀ a ∈ fixedConstantsThetaField z.G U, σ a = a) → (∀ b ∈ B, σ (io b) = io b) →
      σ ∈ isometricAutFixing Ar.H := fun σ h1 h2 h3 => ⟨h1, pt_fix_closure σ _ (by
    rintro a (ha | ha)
    · exact h2 a ha
    · rw [Set.mem_singleton_iff.mp ha]
      refine pt_fix_closure σ _ ?_ x0 hyp515
      rintro s (hs | hs)
      · exact h2 s hs
      · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hs
        exact h3 b hb)⟩
  have hup : ∀ s, isAlgebraicOverSubfield (fixedConstantsThetaField z.G U) s → isAlgebraicOverSubfield z.G.FF s := fun s ⟨q, a1, a2, a3⟩ =>
    ⟨q, a1, fun k => hyp169 (a2 k), a3⟩
  have hpt : IsPt T.toPre0 M.V z.G io fun δ => cc δ.1 := by
    refine ⟨hOvK, hnotC, hup _ hx0, B.image io, fun s hs => ?_, fun σ hσ => ?_⟩
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hs
      exact hup _ (hMH0 M.V hV b (hThetaQuotientGenerators.2.1 b hb))
    · have h1 := hmem σ.1 σ.2.1 (fun a ha => σ.2.2 a (hyp169 ha)) fun b hb => hσ _ (Finset.mem_image_of_mem io hb)
      have h2 := pt_res_eq Ar res hres ⟨σ.1, h1⟩ 1 fun a => by
        refine (σ.2.2 _ (hCFF _ ((z.G.memIffMemRangeEmbedding _).mpr ⟨_, rfl⟩))).trans ?_
        exact congrArg z.G.io (one_smul (padicAbsGaloisGroup p) a).symm
      have h3 : (E ⟨σ.1, h1⟩ : ArithSemidirectProduct A).right = 1 := Subtype.ext ((hE2 _).trans (by rw [h2]; rfl))
      have h4 : (SemidirectProduct.inl (E ⟨σ.1, h1⟩ : ArithSemidirectProduct A).left : ArithSemidirectProduct A) = E ⟨σ.1, h1⟩ := by
        ext
        · rfl
        · rw [h3]; rfl
      have h5 : (E ⟨σ.1, h1⟩ : ArithSemidirectProduct A).left ∈ T.D := by
        change SemidirectProduct.inl _ ∈ T.E
        rw [h4]
        exact (E _).2
      have h6 : cc σ.1 = (E ⟨σ.1, h1⟩ : ArithSemidirectProduct A).left := hcc ⟨σ.1, h1⟩
      beta_reduce
      rw [h6]
      refine ⟨⟨h5, hE1 _⟩, fun a => ?_⟩
      rw [deckAction_def_of_mem T.toPre0 h5, show (⟨_, h5⟩ : T.E) = E ⟨σ.1, h1⟩ from Subtype.ext h4]
      exact hE3 ⟨σ.1, h1⟩ a
  obtain ⟨D, hD⟩ := ((AbsoluteGrothendieck.W71.etaExistsUnique_holds₂ p _ M.h z.G).2.2 _ x0 F hL).1
  have hpull := frm_eta_mul_theta_eq T z hw hOm z.G hpt hL hD hxL
  have hθ0 : ∀ k, z.G.θ k ≠ 0 := fun k h0 => by simpa [h0] using norm_theta_eq_one₂ z.G k
  obtain ⟨x, a1, a2, a3⟩ := hP (fun h0 => by
      obtain ⟨k, hk⟩ := (((closedSurfaceTowers_Pnt p X A T.toPre0).2 _ z.G io hOvK hnotC).2 _ x0 F hL D hxL hD).1
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hg0
      have h1 := hpull j k
      rw [h0] at h1
      exact mul_ne_zero ((map_ne_zero io).mpr hj) hk (by simpa [GaussField₂.frm] using h1.symm))
    fun k => by
      refine mul_right_cancel₀ (hθ0 k) ?_
      rw [Finset.sum_mul, zero_mul]
      simp only [mul_assoc, hpull]
      simp only [← mul_assoc, ← Finset.sum_mul, hθ, zero_mul]
  exact ⟨x, _, a1, hpt, a2⟩

end
end AbsoluteGrothendieck.ClosedSurfaceTowers.N.K
end
