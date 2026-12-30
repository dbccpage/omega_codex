import Gln.ArtinConjecture.GaloisFields.Statements.SpectralTheory.SpectralComparison
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SatakeIsomorphism.DoubleCosetSum
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SphericalVectors.TransposeInverse
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CuspidalSupport.LocalSatake
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DerivativeStability.TranslationIsometry
noncomputable section
namespace ArtinSoluble.X.Fr.Shift
open MeasureTheory Filter Topology
open ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicAnalyticInputs
open ArtinGalois.Pair (Dat)
open scoped Classical
variable {k : Type} [Field k] [NumberField k] {r : ℕ} {Sg : Finset (RamanujanSelberg.Pl k)} {w : RamanujanSelberg.G k r → ℂ} {v : RamanujanSelberg.Pl k}

theorem orbit_fin (g : GL (Fin r) (v.adicCompletion k)) : (MulAction.orbit (RamanujanSelberg.KO v r) (g : _ ⧸ RamanujanSelberg.KO v r)).Finite := by
  obtain ⟨J, hJ⟩ := ArtinGaloisProofs.a12_satake.ex_reps (v := v) g
  rw [RamanujanSelberg.HeckeCosetSatake.orbit_eq (one_mem _) (one_mem _) (by group : g = 1 * g * 1) (show DefiniteUnitaryGroup.IsReps (RamanujanSelberg.KO v r) g J by rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]; exact hJ)]
  exact Finset.finite_toSet _

theorem hecke_eq (g : GL (Fin r) (v.adicCompletion k)) (f) :
    RamanujanSelberg.hecke v g f = fun x => ∑ h ∈ (orbit_fin g).toFinset, f (x * RamanujanSelberg.finitePlaceEmbedding v h.out) :=
  funext fun _ => finsum_mem_eq_finite_toFinset_sum _ _

theorem continuousAt_heckeEigenvalue (g : GL (Fin r) (v.adicCompletion k)) {t : Fin r → ℂ} (ht : ∀ i, t i ≠ 0) : ContinuousAt (sphericalHeckeEigenvalue₂ v · g) t := by
  simp only [sphericalHeckeEigenvalue₂, finsum_mem_eq_finite_toFinset_sum _ (orbit_fin g)]
  exact tendsto_finset_sum _ fun _ _ => .const_mul _ (tendsto_finset_prod _ fun i _ => (continuousAt_apply i t).zpow₀ _ (.inl (ht i)))

variable (r) in
def roots (x : Dat k) (v : RamanujanSelberg.Pl k) : Fin r → ℂ :=
  if h : ∃ t : Fin r → ℂ, (∀ i, t i ≠ 0) ∧ ∀ m, x v m = ∑ i, t i ^ m then h.choose else 1

theorem roots_ne (x : Dat k) (v i) : roots r x v i ≠ 0 := by
  unfold roots; split_ifs with h
  exacts [h.choose_spec.1 i, one_ne_zero]

variable (Sg w) in
def graph : Submodule ℂ ((Dat k → ℂ) × (RamanujanSelberg.G k r → ℂ)) := .span ℂ {z | ∃ l : LocalElementWord k r, (∀ p ∈ l, p.1 ∉ Sg) ∧ (evW l, hkW l w) = z}

theorem one_mem_graph : (1, w) ∈ graph Sg w := Submodule.subset_span ⟨[], by simp, rfl⟩

theorem hecke_mem (hv : v ∉ Sg) (g) {z} (h : z ∈ graph Sg w) : (fun x => evX x v g⁻¹ * z.1 x, RamanujanSelberg.hecke v g z.2) ∈ graph Sg w := by
  induction h using Submodule.span_induction with
  | mem z h => obtain ⟨l, h, rfl⟩ := h; exact Submodule.subset_span ⟨⟨v, g⟩ :: l, List.forall_mem_cons.2 ⟨hv, h⟩, rfl⟩
  | zero => convert (graph Sg w).zero_mem using 1; ext <;> simp [hecke_eq]
  | add _ _ _ _ a b => convert add_mem a b using 1; ext <;> simp [hecke_eq, mul_add, Finset.sum_add_distrib]
  | smul c _ _ a => convert Submodule.smul_mem _ c a using 1; ext <;> simp [hecke_eq, mul_left_comm, Finset.mul_sum]

theorem foldr_mem (s : ∀ v : RamanujanSelberg.Pl k, Finset (GL (Fin r) (v.adicCompletion k))) (c : ∀ v : RamanujanSelberg.Pl k, GL (Fin r) (v.adicCompletion k) → ℂ)
    (T : List (RamanujanSelberg.Pl k)) (h : ∀ v ∈ T, v ∉ Sg) : (fun x => (T.map fun v => ∑ g ∈ s v, c v g * evX x v g⁻¹).prod,
      T.foldr (fun v f => ∑ g ∈ s v, c v g • RamanujanSelberg.hecke v g f) w) ∈ graph Sg w := by
  induction T with
  | nil => exact one_mem_graph
  | cons v T ih =>
    rw [List.forall_mem_cons] at h
    convert Submodule.sum_mem _ fun g (_ : g ∈ s v) => Submodule.smul_mem _ (c v g) (hecke_mem h.1 g (ih h.2)) using 1
    ext <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_mul, mul_assoc]

variable [NumberField.IsTotallyComplex k] {Z : Fix k r} {ν : Measure (Dat k)} (sp : Z.IsSphericalSpectralMeasure Sg w ν) (hw : Z.L2 Sg w)

include hw in
theorem graph_memLp {z} (h : z ∈ graph Sg w) : MemLp z.2 2 (Z.μ.restrict Z.D) := by
  have (l : LocalElementWord k r) : Continuous (hkW l w) ∧ (∀ (a : RationalGeneralLinear k r) g, hkW l w (a.1 * g) = hkW l w g) ∧ MemLp (hkW l w) 2 (Z.μ.restrict Z.D) := by
    induction l with
    | nil => exact ⟨hw.1, hw.2.1, hw.2.2.2⟩
    | cons p l ih =>
      rw [show hkW (p :: l) w = _ from hecke_eq p.2 (hkW l w)]
      have c (y) : Continuous fun x => hkW l w (x * y) := ih.1.comp (continuous_id.mul continuous_const)
      exact ⟨continuous_finset_sum _ fun _ _ => c _, fun a g => by simp only [mul_assoc, ih.2.1],
        memLp_finset_sum _ fun _ _ => memLp_iff.2 ((ArtinGaloisProofs.DerivativeStability.iso Z _ ih.2.1 _).trans_lt ih.2.2.eLpNorm_lt_top)⟩
  induction h using Submodule.span_induction with
  | mem z h => obtain ⟨l, -, rfl⟩ := h; exact (this l).2.2
  | zero => exact .zero
  | add _ _ _ _ a b => exact a.add b
  | smul c _ _ a => exact a.const_smul c

include sp

theorem ae_roots : ∀ᵐ x ∂ν, ∀ v ∉ Sg, (∀ m, x v m = ∑ i, roots r x v i ^ m) ∧ ∀ g, evX x v g = sphericalHeckeEigenvalue₂ v (roots r x v) g :=
  sp.2.1.mono fun x h v hv => by
    rw [roots, dif_pos (h.2 v hv)]; exact ⟨(h.2 v hv).choose_spec.2, fun g => dif_pos (h.2 v hv)⟩

include hw

theorem graph_inner {z z'} (h : z ∈ graph Sg w) (h' : z' ∈ graph Sg w) : Integrable (fun x => z.1 x * star (z'.1 x)) ν ∧
    ∫ x, z.1 x * star (z'.1 x) ∂ν = ∫ g in Z.D, z.2 g * star (z'.2 g) ∂Z.μ := by
  have int {z z'} (h : z ∈ graph Sg w) (h' : z' ∈ graph Sg w) : Integrable (fun g => z.2 g * star (z'.2 g)) (Z.μ.restrict Z.D) :=
    (graph_memLp hw h).integrable_mul (graph_memLp hw h').star
  induction h, h' using Submodule.span_induction₂ with
  | mem_mem _ _ a b => obtain ⟨l, a, rfl⟩ := a; obtain ⟨l', b, rfl⟩ := b; exact sp.2.2 l l' (List.forall_mem_append.2 ⟨a, b⟩)
  | zero_left => simp
  | zero_right => simp
  | add_left _ _ _ x y z a b =>
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul]
    exact ⟨a.1.add b.1, by rw [integral_add a.1 b.1, integral_add (int x z) (int y z), a.2, b.2]⟩
  | add_right _ _ _ x y z a b =>
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, star_add, mul_add]
    exact ⟨a.1.add b.1, by rw [integral_add a.1 b.1, integral_add (int x y) (int x z), a.2, b.2]⟩
  | smul_left c _ _ _ _ a =>
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul, a.2, and_true]
    exact a.1.const_mul c
  | smul_right c _ _ _ _ a =>
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, star_mul, ← mul_assoc, integral_mul_const, a.2, and_true]
    exact a.1.mul_const _

theorem graph_norm {z} (h : z ∈ graph Sg w) : Integrable (fun x => ‖z.1 x‖ ^ 2) ν ∧
    ∫ x, ‖z.1 x‖ ^ 2 ∂ν = (eLpNorm z.2 2 (Z.μ.restrict Z.D)).toReal ^ 2 := by
  have := graph_inner sp hw h h
  simp only [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, integral_complex_ofReal, Complex.ofReal_inj] at this
  refine ⟨this.1.re, ?_⟩
  rw [this.2, (graph_memLp hw h).eLpNorm_eq_integral_rpow_norm two_ne_zero (by simp), ENNReal.toReal_ofReal (by positivity),
    ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  simp

omit sp hw in
theorem lam_top {k : DworkFamily.St.Fld} [NumberField k] (v : RamanujanSelberg.Pl k) (hr : 0 < r) {t : Fin r → ℂ} (ht : ∀ i, t i ≠ 0) : sphericalHeckeEigenvalue₂ v t (UnitaryTraceFormula.tk v r r) = ∏ i, t i := by
  rw [ArtinGaloisProofs.EigenfunctionCuspidalSupport.satakeEigenvalue_heckeElement_eq_esymm v t ht hr le_rfl, Finset.esymm_map_val,
    show Finset.powersetCard r (.univ : Finset (Fin r)) = {.univ} by simpa using Finset.powersetCard_self (.univ : Finset (Fin r))]
  simp

theorem ae_unit (lam : ∀ {t : Fin r → ℂ}, (∀ i, t i ≠ 0) → sphericalHeckeEigenvalue₂ v t (SymplecticTransfer.tμ r v fun _ => 1) = ∏ i, t i) (hv : v ∉ Sg) : ∀ᵐ x ∂ν, ‖∏ i, roots r x v i‖ = 1 := by
  have key (z : GL (Fin r) (v.adicCompletion k)) (hz : ∀ g, Commute g z) : Integrable (fun x => ‖evX x v z⁻¹‖ ^ 2 - 1) ν ∧
      ∫ x, (‖evX x v z⁻¹‖ ^ 2 - 1) ∂ν = 0 := by
    have o : MulAction.orbit (RamanujanSelberg.KO v r) (z : _ ⧸ RamanujanSelberg.KO v r) = {(z : _ ⧸ RamanujanSelberg.KO v r)} := Set.range_eq_singleton fun g =>
      (congrArg QuotientGroup.mk (hz g.1).eq).trans (QuotientGroup.mk_mul_of_mem z g.2)
    have e : RamanujanSelberg.hecke v z w = fun g => w (g * RamanujanSelberg.finitePlaceEmbedding v (z : _ ⧸ RamanujanSelberg.KO v r).out) := funext fun g => by rw [RamanujanSelberg.hecke, o, finsum_mem_singleton]
    have a := graph_norm sp hw (hecke_mem hv z one_mem_graph)
    have b := graph_norm sp hw one_mem_graph
    simp only [Pi.one_apply, mul_one, norm_one, one_pow, e, ArtinGaloisProofs.DerivativeStability.iso Z w hw.2.1] at a b
    exact ⟨a.1.sub b.1, by rw [integral_sub a.1 b.1, a.2, b.2, sub_self]⟩
  have cen (g : GL (Fin r) (v.adicCompletion k)) : Commute g (SymplecticTransfer.tμ r v fun _ => 1) := by
    exact Units.ext (Matrix.scalar_commute ((SymplecticTransfer.unif v ^ (1 : ℤ)).1) (.all _) g.1).symm
  have a := key _ cen
  have b := key _ fun g => (cen g).inv_right
  have pos (x) : 0 < ‖∏ i, roots r x v i‖ := norm_pos_iff.2 (Finset.prod_ne_zero_iff.2 fun i _ => roots_ne x v i)
  have e : (fun x => (‖evX x v (SymplecticTransfer.tμ r v fun _ => 1)⁻¹‖ ^ 2 - 1) + (‖evX x v (SymplecticTransfer.tμ r v fun _ => 1)⁻¹⁻¹‖ ^ 2 - 1)) =ᵐ[ν]
      fun x => (‖∏ i, roots r x v i‖ - ‖∏ i, roots r x v i‖⁻¹) ^ 2 := (ae_roots sp).mono fun x h => by
    have n i := inv_ne_zero (roots_ne (r := r) x v i)
    have := (ArtinGaloisProofs.SphericalEigenvalueInverseRoots.sphericalEigenvalue_inv_inv v n (SymplecticTransfer.tμ r v fun _ => 1)).trans (lam n)
    simp only [inv_inv, Finset.prod_inv_distrib] at this
    simp only [(h v hv).2, inv_inv, this, lam (roots_ne x v), norm_inv]
    linear_combination 2 * mul_inv_cancel₀ (pos x).ne'
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) ((a.1.add b.1).congr e)).1
    (by rw [← integral_congr_ae e, integral_add a.1 b.1, a.2, b.2, add_zero])] with x h
  have := mul_inv_cancel₀ (pos x).ne'
  rw [← sub_eq_zero.1 (sq_eq_zero_iff.1 h)] at this
  nlinarith [pos x]

end ArtinSoluble.X.Fr.Shift
