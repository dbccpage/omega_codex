import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.StepStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.CharacteristicPolynomial.GaussField.CompletedGaussField

namespace AbsoluteGrothendieck.ConstantClassPlane.AlmostOrthonormalBasisLattice
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial Filter Topology
noncomputable section

variable {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F]

def laE : Unit ≃ Fin 1 := ⟨fun _ => 0, fun _ => (), fun _ => rfl, fun i => Subsingleton.elim _ _⟩

def laΘ (c : F) : PowerSeries F →+* MvPowerSeries (Fin 1) F :=
  (MvPowerSeries.renameEquiv F laE).toAlgHom.toRingHom.comp (PowerSeries.rescale c)

theorem finsupp_fin_one_eq_single₆ (I : Fin 1 →₀ ℕ) : I = Finsupp.single 0 (I 0) :=
  Finsupp.ext fun i => by fin_cases i; simp

theorem coeff_tateRescaling (c : F) (f : PowerSeries F) (I : Fin 1 →₀ ℕ) :
    MvPowerSeries.coeff I (laΘ c f) = c ^ (I 0) * PowerSeries.coeff (I 0) f := by
  have hI : I = Finsupp.embDomain laE.toEmbedding (Finsupp.single () (I 0)) := by
    rw [Finsupp.embDomain_single]
    exact finsupp_fin_one_eq_single₆ I
  conv_lhs => rw [hI]
  have h1 : laΘ c f = MvPowerSeries.rename laE.toEmbedding (PowerSeries.rescale c f) := rfl
  rw [h1, MvPowerSeries.coeff_embDomain_rename]
  exact PowerSeries.coeff_rescale f c (I 0)

def laU : (Fin 1 →₀ ℕ) ≃ ℕ := Finsupp.uniqueEquiv 0

theorem finOneFinsuppEquiv_apply (t : Fin 1 →₀ ℕ) : laU t = t 0 := rfl

theorem finsupp_prod_one_pow_fin_one (t : Fin 1 →₀ ℕ) : t.prod (fun (_ : Fin 1) (e : ℕ) => (1 : ℝ) ^ e) = 1 := by
  simp [Finsupp.prod]

theorem norm_coeff_rescaling_eq_comp (c : F) (f : PowerSeries F) :
    (fun t : Fin 1 →₀ ℕ => ‖MvPowerSeries.coeff t (laΘ c f)‖ * t.prod (fun (_ : Fin 1) (e : ℕ) => (1 : ℝ) ^ e)) =
      (fun n : ℕ => ‖PowerSeries.coeff n f‖ * ‖c‖ ^ n) ∘ laU := by
  funext t
  rw [finsupp_prod_one_pow_fin_one, coeff_tateRescaling, Function.comp_apply, finOneFinsuppEquiv_apply, norm_mul, norm_pow]
  ring

theorem polyradiusGaussNorm_tateRescaling (c : F) (f : PowerSeries F) :
    polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) (laΘ c f) = g1 ‖c‖ f := by
  unfold polyradiusGaussNorm MvPowerSeries.gaussNorm g1
  exact Equiv.iSup_congr laU (fun t => (congrFun (norm_coeff_rescaling_eq_comp c f) t).symm)

theorem isRestricted_rescaling_iff (c : F) (f : PowerSeries F) :
    MvPowerSeries.IsRestricted (fun _ : Fin 1 => (1 : ℝ)) (laΘ c f) ↔ PowerSeries.IsRestricted ‖c‖ f := by
  rw [PowerSeries.isRestricted_iff, MvPowerSeries.IsRestricted, norm_coeff_rescaling_eq_comp]
  exact ⟨fun H => (H.comp laU.symm.injective.tendsto_cofinite).congr fun n => by simp,
    fun H => H.comp laU.injective.tendsto_cofinite⟩

theorem rescaling_mem_tateAlgebra (c : F) (f : TT F ‖c‖) : laΘ c (f : PowerSeries F) ∈ polyradiusTateAlgebra F 1 (fun _ => (1 : ℝ)) :=
  (isRestricted_rescaling_iff c f).2 f.2

def tateRescaleHom (c : F) : TT F ‖c‖ →+* polyradiusTateAlgebra F 1 (fun _ => (1 : ℝ)) :=
  ((laΘ c).comp (TT F ‖c‖).subtype).codRestrict _ (fun f => rescaling_mem_tateAlgebra c f)

theorem tateRescaleHom_val (c : F) (f : TT F ‖c‖) : ((tateRescaleHom c f : polyradiusTateAlgebra F 1 (fun _ => (1 : ℝ))) :
    MvPowerSeries (Fin 1) F) = laΘ c (f : PowerSeries F) := rfl

theorem tateRescaleHom_bij (c : F) (hc : c ≠ 0) : Function.Bijective (tateRescaleHom c) := by
  constructor
  · intro f g hfg
    have h1 : laΘ c (f : PowerSeries F) = laΘ c (g : PowerSeries F) := by
      rw [← tateRescaleHom_val, ← tateRescaleHom_val, hfg]
    apply Subtype.ext
    ext n
    have h2 := congrArg (MvPowerSeries.coeff (Finsupp.single 0 n)) h1
    simp only [coeff_tateRescaling, Finsupp.single_eq_same] at h2
    exact mul_left_cancel₀ (pow_ne_zero _ hc) h2
  · intro g
    set f : PowerSeries F := PowerSeries.mk fun n => c⁻¹ ^ n * MvPowerSeries.coeff (Finsupp.single 0 n) (g : MvPowerSeries (Fin 1) F)
      with hf
    have hfc : ∀ n, PowerSeries.coeff n f = c⁻¹ ^ n * MvPowerSeries.coeff (Finsupp.single 0 n) (g : MvPowerSeries (Fin 1) F) := by
      intro n; rw [hf, PowerSeries.coeff_mk]
    have hΘ : laΘ c f = (g : MvPowerSeries (Fin 1) F) := by
      ext I
      rw [coeff_tateRescaling, hfc, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hc, one_pow, one_mul, ← finsupp_fin_one_eq_single₆]
    have hmem : f ∈ TT F ‖c‖ := by
      have h3 : MvPowerSeries.IsRestricted (fun _ : Fin 1 => (1 : ℝ)) (laΘ c f) := by
        rw [hΘ]; exact g.2
      exact (isRestricted_rescaling_iff c f).1 h3
    refine ⟨⟨f, hmem⟩, Subtype.ext ?_⟩
    rw [tateRescaleHom_val]
    exact hΘ

def laθ (c : F) (hc : c ≠ 0) : TT F ‖c‖ ≃+* polyradiusTateAlgebra F 1 (fun _ => (1 : ℝ)) :=
  RingEquiv.ofBijective (tateRescaleHom c) (tateRescaleHom_bij c hc)

theorem laθ_apply (c : F) (hc : c ≠ 0) (f : TT F ‖c‖) : laθ c hc f = tateRescaleHom c f := rfl

def laι (c : F) (hc : c ≠ 0) : TT F ‖c‖ →+* tateGaussField F 1 (fun _ => (1 : ℝ)) :=
  (algebraMap (polyradiusTateAlgebra F 1 (fun _ => (1 : ℝ))) (tateGaussField F 1 (fun _ => (1 : ℝ)))).comp (laθ c hc).toRingHom

theorem laι_norm (c : F) (hc : c ≠ 0) (f : TT F ‖c‖) : ‖laι c hc f‖ = g1 ‖c‖ (f : PowerSeries F) := by
  rw [laι, RingHom.comp_apply, norm_algebraMap_tateGaussField_eq_gaussNorm]
  exact polyradiusGaussNorm_tateRescaling c f

theorem laι_inj (c : F) (hc : c ≠ 0) : Function.Injective (laι c hc) :=
  (IsFractionRing.injective (polyradiusTateAlgebra F 1 (fun _ => (1 : ℝ))) (tateGaussField F 1 (fun _ => (1 : ℝ)))).comp
    (laθ c hc).injective

end
end AbsoluteGrothendieck.ConstantClassPlane.AlmostOrthonormalBasisLattice
