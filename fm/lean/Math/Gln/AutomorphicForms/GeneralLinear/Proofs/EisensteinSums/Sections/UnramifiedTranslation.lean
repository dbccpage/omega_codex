import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.Sections.BlockTriangularOrbits
import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.Periods.HeckeOrbits
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.Translates.SlabLemmas

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.SectionSatakeParameters
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet GeneralLinearForms.EisensteinSums
open GeneralLinearForms.Proofs₂.EisensteinSums_Lib_blk
open GeneralLinearForms.Proofs₂.SectionParabolicEquivariance (mu um_mu_cancel blockDiag_mul₄ blockDiag_one₃ exists_blockDiag_mul_unipotent_eq)

variable {k : Type} [Field k] [NumberField k] {i l : ℕ}

theorem logNormDet_heckeOrbit_out {m : ℕ} (hC : AdelicGLComponentProperties k m) (hL : IdeleLogNormProperties k) (hb : AdeleComponentProperties k) {v : Pl k} {p : ℕ} (hp : p ≤ m)
    {ϖ : (v.adicCompletion k)ˣ} (hϖ : Unif v ϖ) (h : GL (Fin m) (v.adicCompletion k) ⧸ KO v m)
    (hh : h ∈ MulAction.orbit (KO v m) ((blockScalarDiagonal p ϖ : GL (Fin m) (v.adicCompletion k)) : _ ⧸ KO v m)) :
    lnd (finitePlaceEmbedding v h.out : G k m) = -(p : ℝ) * Real.log (q v) := by
  obtain ⟨κ, hκ, κ', hκ', he⟩ := orb_rep _ _ _ hh
  rw [GeneralLinearForms.Proofs₂.VanishingFromTranslateRelation.logNormDet_finEmbed hC hL, he]
  have hv : Valued.v (GeneralLinearGroup.det (κ * blockScalarDiagonal p ϖ * κ')).val = WithZero.exp (-(p : ℤ)) := by
    rw [map_mul, map_mul, Units.val_mul, Units.val_mul, map_mul, map_mul, GeneralLinearForms.Proofs₂.AsaiPeriod.valuation_det_of_mem_integralGL _ hκ,
      GeneralLinearForms.Proofs₂.AsaiPeriod.valuation_det_of_mem_integralGL _ hκ', GeneralLinearForms.Proofs₂.AsaiPeriod.valuation_det_dia_uniformizer hp hϖ]
    simp
  rw [((hb.nrm v _).2.1 p).1 hv, Real.log_zpow]
  push_cast; ring

theorem localComponent_unipotentBlock {n j : ℕ} (v : Pl k) (x : Blk n j → Ad k) : gv v (uni x : G k n) = uni (pv v ∘ x) := map_uni _ _
theorem infiniteComponent_unipotentBlock {n j : ℕ} (x : Blk n j → Ad k) : glInfiniteComponent (uni x : G k n) = uni (pinf ∘ x) := map_uni _ _
theorem localComponent_blockDiag (v : Pl k) (a : G k i) (d : G k l) : gv v (bl a d) = bl (gv v a) (gv v d) := map_blockDiag₂ _ _ _
theorem archComponent_blockDiagonal (a : G k i) (d : G k l) : glInfiniteComponent (bl a d) = bl (glInfiniteComponent a) (glInfiniteComponent d) := map_blockDiag₂ _ _ _
theorem localComponent_blockWeyl (v : Pl k) : gv v (wb i l : G k (i + l)) = wb i l := map_blockWeyl _

theorem localEmbedding_unipotentBlock (hb : St_bas) (hc : St_cmp) {n j : ℕ} (u : Pl k) (y : Blk n j → u.adicCompletion k) :
    (finitePlaceEmbedding u (uni y) : G k n) = uni fun p => ev u (y p) := by
  obtain ⟨h1, h2, h3⟩ := (hc k n).jF u (uni y)
  apply (hc k n).ext
  · rw [h1, infiniteComponent_unipotentBlock]
    have : pinf ∘ (fun p => ev u (y p)) = 0 := funext fun p => ((hb k).ev u (y p)).1
    rw [this, unipotentBlock_zero]
  · intro v
    rw [localComponent_unipotentBlock]
    by_cases hv : v = u
    · subst hv
      rw [h2]
      congr 1
      exact funext fun p => (((hb k).ev v (y p)).2.1).symm
    · rw [h3 v hv]
      have : pv v ∘ (fun p => ev u (y p)) = 0 := funext fun p => ((hb k).ev u (y p)).2.2 v hv
      rw [this, unipotentBlock_zero]

theorem jFin_blockDiagonal (hc : St_cmp) (u : Pl k) (a : GL (Fin i) (u.adicCompletion k)) (d : GL (Fin l) (u.adicCompletion k)) :
    (finitePlaceEmbedding u (bl a d) : G k (i + l)) = bl (finitePlaceEmbedding u a) (finitePlaceEmbedding u d) := by
  obtain ⟨h1, h2, h3⟩ := (hc k (i + l)).jF u (bl a d)
  obtain ⟨a1, a2, a3⟩ := (hc k i).jF u a
  obtain ⟨d1, d2, d3⟩ := (hc k l).jF u d
  apply (hc k (i + l)).ext
  · rw [h1, archComponent_blockDiagonal, a1, d1, blockDiag_one₃]
  · intro v
    rw [localComponent_blockDiag]
    by_cases hv : v = u
    · subst hv; rw [h2, a2, d2]
    · rw [h3 v hv, a3 v hv, d3 v hv, blockDiag_one₃]

theorem decomposition_mul_localEmbedding_conj (hc : St_cmp) (u : Pl k) (D : BigCellDecomposition₂ k i l) (hx : ∀ p, pv u (D.x p) = 0) (p : GL (Fin (i + l)) (u.adicCompletion k)) :
    D.el * finitePlaceEmbedding u ((wb i l * gv u D.κ)⁻¹ * p * (wb i l * gv u D.κ)) = uni D.u * bl D.a D.d * finitePlaceEmbedding u p * wb i l * uni D.x * D.κ := by
  have hX : gv u (uni D.x : G k (i + l)) = 1 := by
    rw [localComponent_unipotentBlock]
    have : pv u ∘ D.x = 0 := funext hx
    rw [this, unipotentBlock_zero]
  apply (hc k (i + l)).ext
  · simp only [BigCellDecomposition₂.el, map_mul, ((hc k (i + l)).jF u _).1, mul_one]
  · intro v
    by_cases hv : v = u
    · subst hv
      simp only [BigCellDecomposition₂.el, map_mul, ((hc k (i + l)).jF v _).2.1, hX, localComponent_blockWeyl, mul_one]
      group
    · simp only [BigCellDecomposition₂.el, map_mul, ((hc k (i + l)).jF u _).2.2 v hv, mul_one]

theorem okK (hc : St_cmp) (S : Finset (Pl k)) (u : Pl k) (hu : u ∉ S) (D : BigCellDecomposition₂ k i l) (hD : D.IsAdaptedToPlaces S) (x : GL (Fin (i + l)) (u.adicCompletion k)) (hx : x ∈ KO u (i + l)) :
    BigCellDecomposition₂.IsAdaptedToPlaces S (⟨D.u, D.a, D.d, D.x, D.κ * finitePlaceEmbedding u x⟩ : BigCellDecomposition₂ k i l) ∧ (⟨D.u, D.a, D.d, D.x, D.κ * finitePlaceEmbedding u x⟩ : BigCellDecomposition₂ k i l).el = D.el * finitePlaceEmbedding u x := by
  obtain ⟨h1, h2, h3⟩ := (hc k (i + l)).jF u x
  refine ⟨⟨hD.1, ?_, fun v hv => ?_, fun v => ?_⟩, ?_⟩
  · show glInfiniteComponent (D.κ * finitePlaceEmbedding u x) = 1
    rw [map_mul, hD.2.1, h1, mul_one]
  · show gv v (D.κ * finitePlaceEmbedding u x) = 1
    rw [map_mul, hD.2.2.1 v hv, h3 v (fun e => hu (e ▸ hv)), mul_one]
  · show gv v (D.κ * finitePlaceEmbedding u x) ∈ KO v (i + l)
    rw [map_mul]
    by_cases hv : v = u
    · subst hv; rw [h2]; exact mul_mem (hD.2.2.2 v) hx
    · rw [h3 v hv, mul_one]; exact hD.2.2.2 v
  · simp only [BigCellDecomposition₂.el, mul_assoc]

theorem okP (hb : St_bas) (hc : St_cmp) (u : Pl k) (D : BigCellDecomposition₂ k i l) (y : Blk (i + l) i → u.adicCompletion k) (a : GL (Fin i) (u.adicCompletion k)) (d : GL (Fin l) (u.adicCompletion k)) :
    ∃ u₁, uni D.u * bl D.a D.d * finitePlaceEmbedding u (uni y * bl a d) * wb i l * uni D.x * D.κ = (⟨u₁, D.a * finitePlaceEmbedding u a, D.d * finitePlaceEmbedding u d, D.x, D.κ⟩ : BigCellDecomposition₂ k i l).el := by
  obtain ⟨u₁, e⟩ := par_mul D.u (fun p => ev u (y p)) D.a (finitePlaceEmbedding u a) D.d (finitePlaceEmbedding u d)
  refine ⟨u₁, ?_⟩
  rw [map_mul, localEmbedding_unipotentBlock hb hc, jFin_blockDiagonal hc, e]
  rfl

theorem elS (hb : St_bas) (hc : St_cmp) (hi : LocalIwasawaDecomposition₃) (S : Finset (Pl k)) (u : Pl k) (hu : u ∉ S) ϖ (hϖ : Unif u ϖ) (g : G k (i + l)) (h : GL (Fin (i + l)) (u.adicCompletion k))
    (hg : ∃ D : BigCellDecomposition₂ k i l, D.IsAdaptedToPlaces S ∧ D.el = g) : ∃ D : BigCellDecomposition₂ k i l, D.IsAdaptedToPlaces S ∧ D.el = g * finitePlaceEmbedding u h := by
  obtain ⟨D, hD, rfl⟩ := hg
  set c := wb i l * gv u D.κ with hcd
  have hcK : c ∈ KO u (i + l) := mul_mem (wb_mem_KO hc u) (hD.2.2.2 u)
  obtain ⟨e, ⟨y, x, hy, hx, E⟩, -⟩ := hi k u (i + l) ϖ hϖ (c * h)
  obtain ⟨y', a, d, E'⟩ := par_tri y hy (fun j => ϖ ^ e j)
  obtain ⟨u₁, E1⟩ := okP hb hc u D y' a d
  have E2 := decomposition_mul_localEmbedding_conj hc u D (hD.1 u hu) (uni y' * bl a d)
  rw [E1] at E2
  have hD1 : BigCellDecomposition₂.IsAdaptedToPlaces S (⟨u₁, D.a * finitePlaceEmbedding u a, D.d * finitePlaceEmbedding u d, D.x, D.κ⟩ : BigCellDecomposition₂ k i l) := hD
  obtain ⟨o1, o2⟩ := okK hc S u hu _ hD1 (c⁻¹ * x) (mul_mem (inv_mem hcK) hx)
  refine ⟨_, o1, ?_⟩
  rw [o2, ← E2, mul_assoc, ← map_mul]
  congr 2
  rw [← E', ← hcd]
  calc c⁻¹ * (y * dg fun j => ϖ ^ e j) * c * (c⁻¹ * x) = c⁻¹ * (y * (dg fun j => ϖ ^ e j) * x) := by group
    _ = h := by rw [← E]; group

end GeneralLinearForms.Proofs₂.SectionSatakeParameters
