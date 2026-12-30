import Gln.Functoriality.Statements.PadicGroups.Segments.GeneralLinearNilpotence
import Gln.Functoriality.Statements.Statements.AdmissibleFields.UnramifiedLines
import Gln.Functoriality.SmallRank.PadicGroups.SquareIntegrable.InvariantInnerProduct
import Gln.Functoriality.SmallRank.PadicGroups.ZelevinskyClassification.GeometricLemma
import Gln.Functoriality.SmallRank.LFunctions.GammaFactors.ClassScalarProduct
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory
open scoped TensorProduct
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AdmissibleField.JacquetModuleCentralElement
open SymplecticTransfer hiding IndS dualP
open SymplecticTransfer.LB LocalHarmonicAnalysis.Jac AutomorphicRepresentationsGL.Red
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo)
open AutomorphicRepresentationsGL (reidx)
open AutomorphicRepresentationsGL.Lc (rx reindexGL_val₅ reidx_pi good_reidx)
open AdmissibleField.UnramifiedLineDominance (dgU Nil)
open WeilDeligneTheory (Pt)
variable {x : Pt} {n : ℕ} {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] {u : x.Kˣ}
theorem powInt {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] {A : Module.End ℂ V}
    {B : Module.End ℂ W} (T : V →ₗ[ℂ] W) (h : ∀ y, T (A y) = B (T y)) (z : ℂ) (N : ℕ) (y) :
    T (((A - z • 1) ^ N) y) = ((B - z • 1) ^ N) (T y) := by
  induction N generalizing y with
  | zero => simp
  | succ N ih => rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih]; simp [h]
theorem diagUnit_val₃ (μ : ι → ℤ) : (dgU μ u).val = diagonal fun a => ((u ^ μ a : x.Kˣ) : x.K) := rfl
theorem diagUnit_mem_levi (μ l : ι → ℤ) : dgU μ u ∈ weightLeviGL x.v l :=
  mem_weightLeviGL.2 fun a b e => diagonal_apply_ne _ (fun e' => e (by rw [e']))
theorem diagUnit_commute_of_mem_levi {μ : ι → ℤ} {g : GLv ι x.v} (h : g ∈ weightLeviGL x.v μ) : dgU μ u * g = g * dgU μ u := Units.ext (by
  refine Matrix.ext fun a b => ?_
  simp only [Units.val_mul, diagUnit_val₃, diagonal_mul, mul_diagonal]
  by_cases e : μ a = μ b
  · rw [e, mul_comm]
  · rw [mem_weightLeviGL.1 h a b e]; simp)
theorem norm_det_diagUnit (hu : ‖(u : x.K)‖ = 1) (μ : ι → ℤ) : ‖(dgU μ u).val.det‖ = 1 := by
  rw [diagUnit_val₃, det_diagonal, norm_prod]
  exact Finset.prod_eq_one fun a _ => by simp [hu]
theorem diagUnit_mem_integralGL_of_norm_eq_one (hu : ‖(u : x.K)‖ = 1) (μ : ι → ℤ) : dgU μ u ∈ IntegralGLSubgroup x.v ι := mem_integralGL_iff_norm_det.2 ⟨fun a b => by
  rw [diagUnit_val₃, diagonal_apply]; split_ifs <;> simp [hu], norm_det_diagUnit hu μ⟩
theorem reindex_diagUnit (e : ι' ≃ ι) (μ : ι → ℤ) : rx e (dgU (μ ∘ e) u) = dgU μ u :=
  Units.ext (Matrix.ext fun a b => by simp [reindexGL_val₅, diagUnit_val₃, diagonal_apply])
theorem blocks_levi_diagUnit (β : Blocks n) (κ : Fin n → ℤ) :
    β.levi (fun i => dgU (fun a : β.B i => κ a.1) u) = dgU κ u := Units.ext (Matrix.ext fun a b => by
  by_cases e : β.blk b = β.blk a
  · exact (lev_val β _ _ ⟨a, rfl⟩ ⟨b, e⟩).trans (by simp [diagUnit_val₃, diagonal_apply])
  · rw [mem_weightLeviGL.1 (diagUnit_mem_levi κ (mu β)) a b fun k => e ((blk_eq (hmu β) _ _).1 k).symm]; exact dif_neg e)
theorem nil_quo {β : Blocks n} {π : ∀ i, Rp (GLv (β.B i) x.v)} (g : ∀ i, (π i).Good) (hu : ‖(u : x.K)‖ = 1) (ζ : ℂˣ)
    (h : ∀ i (κ : β.B i → ℤ), (π i).π (dgU κ u) = ((ζ ^ ∑ a, κ a : ℂˣ) : ℂ) • 1) {ρ : Rp (GLv (Fin n) x.v)}
    (q : Quo (ParabolicInducedSpace β π 0) ρ) (μ : Fin n → ℤ) : Nil ρ μ u ((ζ ^ ∑ a, μ a : ℂˣ) : ℂ) := by
  obtain ⟨N, hN⟩ := glNil g (κ := μ) (t := dgU μ u) (z := ((ζ ^ ∑ a, μ a : ℂˣ) : ℂ)) (fun l => diagUnit_mem_levi μ l)
    (diagUnit_mem_integralGL_of_norm_eq_one hu μ) (fun l hl => diagUnit_commute_of_mem_levi hl) (fun s m hm y => by
      have e : β.levi m = dgU (μ ∘ s.symm) u := Units.ext (Matrix.ext fun a b => by
        obtain ⟨a, rfl⟩ := s.surjective a; obtain ⟨b, rfl⟩ := s.surjective b
        rw [hm]; simp [diagUnit_val₃, diagonal_apply])
      have k : m ∈ (BlockJacquetDatum x.v β).K := (lv β).K.1 (e ▸ diagUnit_mem_integralGL_of_norm_eq_one hu _)
      obtain rfl := (lv β).inj (e.trans (blocks_levi_diagUnit β _).symm)
      rw [tw_apply, dl_inv_eq_one_of_mem_G0 ((BlockJacquetDatum x.v β).K_le_G0 k), tensorBlockRep_apply]
      simp only [h]
      rw [AutomorphicRepresentationsGL.Lc.map_smul', ← Units.coe_prod, pz, Fintype.sum_fiberwise β.blk (μ ∘ s.symm)]
      have : ∑ a, (μ ∘ s.symm) a = ∑ a, μ a := Equiv.sum_comp s.symm μ
      rw [this, PiTensorProduct.map_one]; simp)
  obtain ⟨T, t1, t2⟩ := q
  rw [← ind_eq] at t1 t2
  have ev : EqOn (leviInducedRepresentation β.levi ((glD x.v _).U (mu β)) (nT π)) ρ.π ⊤ (T ∘ₗ Submodule.subtype _) :=
    fun g y _ => t2 g y.1 y.2
  refine ⟨N, fun w => ?_⟩
  obtain ⟨f, hf, rfl⟩ := t1.ge (Submodule.mem_top (x := w))
  have := ev.cv _ (hN ⟨f, hf⟩)
  rw [powInt _ (fun y => ev _ y trivial)] at this
  exact this
theorem nil_tr {ρ : Rp (GLv ι x.v)} {σ : Rp (GLv ι' x.v)} (e : ι' ≃ ι) (i : AutomorphicRepresentationsGL.IsIsomorphicRep (reidx e ρ) σ) {μ : ι → ℤ} {z : ℂ}
    (h : Nil ρ μ u z) : Nil σ (μ ∘ e) u z := by
  obtain ⟨N, hN⟩ := h
  obtain ⟨T, t⟩ := i
  refine ⟨N, fun w => ?_⟩
  obtain ⟨w, rfl⟩ := T.surjective w
  have ev : EqOn (reidx e ρ).π σ.π ⊤ T.toLinearMap := fun g y _ => t g y
  have h1 : cv ρ.π (unipotentRadicalGL μ _) ≤ cv (reidx e ρ).π (unipotentRadicalGL (μ ∘ e) _) := coinvariantsKer_le₂ fun a ha y => by
    have := action_sub_mem_coinvariantsKer (π := (reidx e ρ).π) (A := unipotentRadicalGL (μ ∘ e) _) (a := rx e.symm a)
      ((reindexGL_mem_radGL_iff e).1 (by rwa [AutomorphicRepresentationsGL.Lc.rx_rx_symm])) y
    rwa [reidx_pi, AutomorphicRepresentationsGL.Lc.rx_rx_symm] at this
  have := ev.cv _ (h1 (hN w))
  rw [← reindex_diagUnit e μ] at this
  exact (powInt T.toLinearMap (fun y => ev (dgU (μ ∘ e) u) y trivial) z N w).subst (motive := (· ∈ _)) this
theorem diagUnit_eq_scalar_of_card_eq_one (hc : Fintype.card ι = 1) (κ : ι → ℤ) : dgU κ u = GeneralLinearGroup.scalar ι (u ^ ∑ a, κ a) := by
  obtain ⟨a, ha⟩ := Fintype.card_eq_one_iff.1 hc
  refine Units.ext (Matrix.ext fun b c => ?_)
  rw [ha b, ha c, Finset.sum_eq_single a (fun b _ e => absurd (ha b) e) (by simp)]
  rw [diagUnit_val₃, diagonal_apply_eq]
  generalize u ^ κ a = w
  simp [GeneralLinearGroup.scalar]
end AdmissibleField.JacquetModuleCentralElement
namespace AdmissibleField
open JacquetModuleCentralElement
theorem units_act_on_segment_jacquet_modules : AdmissibleField.UnramifiedLineDominance.SegmentJacquetUnitAction := by
  intro x ι _ _ σ c k μ u g ⟨n, m, Δ, τ, ⟨s, gΔ, β, π, r, f, q⟩, e1, e2⟩ hd hu
  subst e2
  obtain ⟨e, i⟩ := LocalHarmonicAnalysis.LinkedSegments.cl_eq.1 e1
  choose b hb using f
  obtain rfl : π = _ := funext hb
  rw [← AutomorphicRepresentationsGL.Lc.induced_twist_zero_eq] at q
  have hm : m = 1 := by simpa [LocalHarmonicAnalysis.LinkedSegments.dm_class_eq_card s.2.1] using hd
  have := nil_tr e i (nil_quo (fun i => AutomorphicRepresentationsGL.Lc.good_tw (AutomorphicRepresentationsGL.Lc.good_reidx _ s.2.1) _) hu (BaseChangeAndInduction.cc (LocalHarmonicAnalysis.LinkedSegments.cl τ) u)
    (fun j κ => by
      have h1 := norm_det_diagUnit hu κ
      have h2 := BaseChangeAndInduction.cc_spec (AutomorphicRepresentationsGL.Lc.good_reidx (b j) s.2.1) (u ^ ∑ a, κ a)
      rw [LocalHarmonicAnalysis.LinkedSegments.class_reindex _ s.2.1, ← diagUnit_eq_scalar_of_card_eq_one ((Fintype.card_congr (b j)).trans (by simp [hm])), map_zpow] at h2
      show (_ : ℂ) • (AutomorphicRepresentationsGL.reidx (b j) τ).π _ = _
      rw [h2, h1]; simp) q (μ ∘ e.symm))
  have h3 : ∑ a, (μ ∘ e.symm) a = ∑ a, μ a := Equiv.sum_comp e.symm μ
  rwa [h3, show (μ ∘ e.symm) ∘ e = μ from funext fun a => by simp] at this
end AdmissibleField
