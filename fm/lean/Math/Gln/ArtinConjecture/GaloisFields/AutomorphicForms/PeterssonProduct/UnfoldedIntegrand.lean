import Gln.ArtinConjecture.GaloisFields.TraceFormula.KernelUnfolding.Assembly
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.Adeles.Unimodularity.GeneralLinear
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.PeterssonProduct.Representatives
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory
open scoped Classical ComplexConjugate Pointwise
noncomputable section
namespace ArtinGaloisProofs.PeriodUnfolding
open ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.SliceCentralCharacter DworkFamily.St ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding Matrix

variable {k : Fld} [NumberField k] [IsCMField k] {N : ℕ}

theorem ab_mul (a b : RamanujanSelberg.G k N) : ab (a * b) = ab a * ab b := by
  simp only [ArtinGaloisProofs.MeanTestUnfolding.absDet_eq_ideleNorm_det, map_mul, ArtinGaloisProofs.IdeleNormCharacters₂.ideleNorm_mul₅]

theorem ab_pos (a : RamanujanSelberg.G k N) : 0 < ab a := by
  rw [ArtinGaloisProofs.MeanTestUnfolding.absDet_eq_ideleNorm_det]; exact ArtinGaloisProofs.IdeleNormCharacters₂.ideleNorm_pos₄ _

theorem ab_cont : Continuous (ab : RamanujanSelberg.G k N → ℝ) := by
  rw [funext (ArtinGaloisProofs.MeanTestUnfolding.absDet_eq_ideleNorm_det (k := k) (N := N))]
  have hd : Continuous fun a : RamanujanSelberg.G k N => Matrix.GeneralLinearGroup.det a := by
    refine Units.continuous_iff.2 ⟨?_, ?_⟩
    · exact Continuous.matrix_det Units.continuous_val
    · show Continuous fun a : RamanujanSelberg.G k N => ((Matrix.GeneralLinearGroup.det a)⁻¹ : (RamanujanSelberg.Ad k)ˣ).val
      simp only [← map_inv]
      exact Continuous.matrix_det Units.continuous_coe_inv
  exact ArtinGaloisProofs.IdeleNormCharacters₂.continuous_ideleNorm₅.comp hd

theorem bar_cont (g : GlobalChoices k) : Continuous (g.bar : RamanujanSelberg.G k N → RamanujanSelberg.G k N) := by
  have hv : Continuous fun x : RamanujanSelberg.G k N => (g.bar x).val :=
    Continuous.matrix_map Units.continuous_val g.hc.1
  refine Units.continuous_iff.2 ⟨hv, ?_⟩
  have : (fun x : RamanujanSelberg.G k N => (((g.bar x)⁻¹ : RamanujanSelberg.G k N) : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k))) = fun x => (g.bar x⁻¹).val := by
    funext x; simp [GlobalChoices.bar]
  show Continuous fun x : RamanujanSelberg.G k N => (((g.bar x)⁻¹ : RamanujanSelberg.G k N) : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k))
  rw [this]; exact hv.comp continuous_inv

theorem bar_mem_rationalPoints (g : GlobalChoices k) {γ : RamanujanSelberg.G k N} (hγ : γ ∈ RationalGeneralLinear k N) : g.bar γ ∈ RationalGeneralLinear k N := by
  obtain ⟨γ0, rfl⟩ := hγ
  refine ⟨GeneralLinearGroup.map (IsCMField.complexConj k : k →+* k) γ0, ?_⟩
  ext i j; simp [GlobalChoices.bar, g.hc.2]

theorem mem_fixedSubgroup_iff (g : GlobalChoices k) {x : RamanujanSelberg.G k N} : x ∈ ConjugationFixedSubgroup g N ↔ g.bar x = x := Iff.rfl

theorem isClosed_fixedSubgroup (g : GlobalChoices k) : IsClosed (ConjugationFixedSubgroup g N : Set (RamanujanSelberg.G k N)) := by
  have : (ConjugationFixedSubgroup g N : Set (RamanujanSelberg.G k N)) = {x | g.bar x = x} := rfl
  rw [this]; exact isClosed_eq (bar_cont g) continuous_id

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem disc (g : GlobalChoices k) (T : Subgroup (RamanujanSelberg.G k N)) (hT : T ≤ RationalGeneralLinear k N) : DiscreteTopology T := by
  have := ArtinGaloisProofs.a12_unimod.lcG (k := k) (r := N)
  exact SymplecticTransfer.disc_of_inter (X := RamanujanSelberg.G k N) (S := (T : Set _)) fun C hC =>
    (ArtinGaloisProofs.MeanTestUnfolding.finite_compact_inter_rationalPoints N hC).subset fun x hx => ⟨hx.1, hT hx.2⟩

theorem cnt (T : Subgroup (RamanujanSelberg.G k N)) (hT : T ≤ RationalGeneralLinear k N) : Countable T :=
  have := ArtinGaloisProofs.MeanTestUnfolding.countable_GQ (k := k) (N := N)
  Function.Injective.countable (f := fun x : T => (⟨x.1, hT x.2⟩ : RationalGeneralLinear k N))
    fun a b h => Subtype.ext (congrArg (fun x : RationalGeneralLinear k N => x.1) h)

theorem scalarMatrix_one₂ : (RamanujanSelberg.blockScalarDiagonal N (1 : (RamanujanSelberg.Ad k)ˣ) : RamanujanSelberg.G k N) = 1 := by
  ext i j; simp [RamanujanSelberg.blockScalarDiagonal, Matrix.diagonal_apply, Matrix.one_apply]

theorem scalarMatrix_mul₃ (u v : (RamanujanSelberg.Ad k)ˣ) : (RamanujanSelberg.blockScalarDiagonal N (u * v) : RamanujanSelberg.G k N) = RamanujanSelberg.blockScalarDiagonal N u * RamanujanSelberg.blockScalarDiagonal N v := by
  ext i j
  simp [RamanujanSelberg.blockScalarDiagonal, Matrix.diagonal_mul, Matrix.diagonal_apply]

theorem dia_of_mem_ZQ {z : RamanujanSelberg.G k N} (hz : z ∈ RationalScalarSubgroup (k := k) N) :
    ∃ u : kˣ, z = RamanujanSelberg.blockScalarDiagonal N (Units.map (algebraMap k (RamanujanSelberg.Ad k)).toMonoidHom u) := by
  induction hz using Subgroup.closure_induction with
  | mem x hx => exact hx
  | one => exact ⟨1, by rw [map_one, scalarMatrix_one₂]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨u, rfl⟩ := hx; obtain ⟨v, rfl⟩ := hy
    exact ⟨u * v, by rw [map_mul, scalarMatrix_mul₃]⟩
  | inv x _ hx =>
    obtain ⟨u, rfl⟩ := hx
    exact ⟨u⁻¹, inv_eq_of_mul_eq_one_right (by rw [← scalarMatrix_mul₃, ← map_mul, mul_inv_cancel, map_one, scalarMatrix_one₂])⟩

theorem bar_scalarMatrix (g : GlobalChoices k) (u : kˣ) :
    g.bar (RamanujanSelberg.blockScalarDiagonal N (Units.map (algebraMap k (RamanujanSelberg.Ad k)).toMonoidHom u) : RamanujanSelberg.G k N) =
      RamanujanSelberg.blockScalarDiagonal N (Units.map (algebraMap k (RamanujanSelberg.Ad k)).toMonoidHom (Units.map (IsCMField.complexConj k : k →* k) u)) := by
  ext i j
  by_cases hij : i = j <;> simp [GlobalChoices.bar, RamanujanSelberg.blockScalarDiagonal, Matrix.diagonal_apply, hij, g.hc.2]

theorem rationalCentre_comm (g : GlobalChoices k) {z : RamanujanSelberg.G k N} (hz : z ∈ RationalScalarSubgroup (k := k) N) (y : RamanujanSelberg.G k N) :
    z * y = y * z ∧ g.bar z * y = y * g.bar z := by
  obtain ⟨u, rfl⟩ := dia_of_mem_ZQ hz
  rw [bar_scalarMatrix]
  exact ⟨ArtinGaloisProofs.MeanTestUnfolding.adelicScalar_comm_centre _ _, ArtinGaloisProofs.MeanTestUnfolding.adelicScalar_comm_centre _ _⟩

def NormOneScalars (g : GlobalChoices k) (N : ℕ) : Subgroup (RamanujanSelberg.G k N) where
  carrier := {t | ∃ z ∈ RationalScalarSubgroup (k := k) N, t = z⁻¹ * g.bar z}
  one_mem' := ⟨1, one_mem _, by simp [GlobalChoices.bar]⟩
  mul_mem' := by
    rintro _ _ ⟨z, hz, rfl⟩ ⟨w, hw, rfl⟩
    refine ⟨w * z, mul_mem hw hz, ?_⟩
    have hb : g.bar (w * z) = g.bar w * g.bar z := map_mul _ w z
    rw [hb]; exact inv_mul_mul_inv_mul_of_central fun y => (rationalCentre_comm g hz y).2
  inv_mem' := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨z⁻¹, inv_mem hz, ?_⟩
    have hb : g.bar z⁻¹ = (g.bar z)⁻¹ := map_inv _ z
    rw [hb, _root_.mul_inv_rev, inv_inv]
    have := (rationalCentre_comm g hz (g.bar z)⁻¹).1
    exact this.symm

theorem TQ_le_GQ (g : GlobalChoices k) : NormOneScalars g N ≤ RationalGeneralLinear k N := by
  rintro _ ⟨z, hz, rfl⟩
  have h := ArtinGaloisProofs.MeanTestUnfolding.rationalCentre_le_rationalPoints (k := k) hz
  exact mul_mem (inv_mem h) (bar_mem_rationalPoints g h)

theorem act_one_fixedSubgroup_mul (g : GlobalChoices k) {h : RamanujanSelberg.G k N} (hh : h ∈ ConjugationFixedSubgroup g N) (x : RamanujanSelberg.G k N) :
    g.act 1 (h * x) = g.act 1 x := by
  have hb : g.bar (h * x) = h * g.bar x :=
    (map_mul _ h x : g.bar (h * x) = g.bar h * g.bar x).trans (congrArg (· * g.bar x) ((mem_fixedSubgroup_iff g).1 hh))
  unfold GlobalChoices.act
  rw [hb]; exact act_fix h x (g.bar x)

theorem act_one_of_mem_rationalCentre (g : GlobalChoices k) {z : RamanujanSelberg.G k N} (hz : z ∈ RationalScalarSubgroup (k := k) N) (x : RamanujanSelberg.G k N) :
    g.act 1 (z * x) = (z⁻¹ * g.bar z) * g.act 1 x := by
  have hb : g.bar (z * x) = g.bar z * g.bar x := map_mul _ z x
  unfold GlobalChoices.act
  rw [hb]; exact act_cen z (g.bar z) x (g.bar x) (rationalCentre_comm g (inv_mem hz) x⁻¹).1 (rationalCentre_comm g hz x⁻¹).2

theorem kernel_of_mem_rationalCenter (g : GlobalChoices k) {z : RamanujanSelberg.G k N} (hz : z ∈ RationalScalarSubgroup (k := k) N) (h : z⁻¹ * g.bar z = 1) :
    z ∈ RationalGeneralLinear k N ⊓ ConjugationFixedSubgroup g N :=
  ⟨ArtinGaloisProofs.MeanTestUnfolding.rationalCentre_le_rationalPoints (k := k) hz, (mem_fixedSubgroup_iff g).2 (inv_mul_eq_one.1 h).symm⟩

theorem normal_ZQ (g : GlobalChoices k) : (RationalScalarSubgroup (k := k) N).Normal :=
  ⟨fun z hz y => by rw [← (rationalCentre_comm g hz y).1, mul_assoc, mul_inv_cancel, mul_one]; exact hz⟩

theorem act_cont (g : GlobalChoices k) : Continuous fun x : RamanujanSelberg.G k N => g.act 1 x := by
  unfold GlobalChoices.act; exact (continuous_inv.mul continuous_const).mul (bar_cont g)

theorem sections (g : GlobalChoices k) (N : ℕ) : ∃ S₀ A : Set (RamanujanSelberg.G k N), MeasurableSet S₀ ∧ MeasurableSet A ∧
    (∀ y, ∃! γ : ↥(RationalGeneralLinear k N ⊓ ConjugationFixedSubgroup g N), γ.1 * y ∈ S₀) ∧
    (∀ h ∈ ConjugationFixedSubgroup g N, ∀ x, h * x ∈ A ↔ x ∈ A) ∧
    ∀ y, ∃! γ : ↥((RationalGeneralLinear k N ⊓ ConjugationFixedSubgroup g N) ⊔ RationalScalarSubgroup N), γ.1 * y ∈ S₀ ∩ A := by
  have := ArtinGaloisProofs.a12_unimod.scG (k := k) (r := N)
  have := cnt (RationalGeneralLinear k N ⊓ ConjugationFixedSubgroup g N) inf_le_left
  have := disc g (RationalGeneralLinear k N ⊓ ConjugationFixedSubgroup g N) inf_le_left
  have := cnt (NormOneScalars g N) (TQ_le_GQ g)
  have := disc g (NormOneScalars g N) (TQ_le_GQ g)
  obtain ⟨S₀, hS₀m, hS₀⟩ := exists_sec (RationalGeneralLinear k N ⊓ ConjugationFixedSubgroup g N)
  obtain ⟨S, hSm, hS⟩ := exists_sec (NormOneScalars g N)
  have := normal_ZQ (N := N) g
  exact ⟨S₀, (fun x => g.act 1 x) ⁻¹' S, hS₀m, (act_cont g).measurable hSm, hS₀,
    fun h hh x => iff_of_eq (congrArg (· ∈ S) (act_one_fixedSubgroup_mul g hh x)),
    sec_sup (RationalGeneralLinear k N ⊓ ConjugationFixedSubgroup g N) (RationalScalarSubgroup N) (NormOneScalars g N) (fun z => z⁻¹ * g.bar z) (fun x => g.act 1 x) S₀ S hS₀ hS
      (fun t => Iff.rfl) (fun h hh x => act_one_fixedSubgroup_mul g hh.2 x) (fun z hz x => act_one_of_mem_rationalCentre g hz x)
      (fun z hz h => kernel_of_mem_rationalCenter g hz h)⟩

theorem integrableOn_unfolded_integrand (g : GlobalChoices k) (hcc : ∀ a, g.c (g.c a) = a) (Φ ψ : RamanujanSelberg.G k N → ℂ)
    (hZ : ∀ s (z : kˣ), z.val * IsCMField.complexConj k z.val = 1 → g.InAdelicSymmetricSpace s →
      Φ (RamanujanSelberg.blockScalarDiagonal N (Units.map (algebraMap k (RamanujanSelberg.Ad k)).toMonoidHom z) * s) = Φ s)
    (hcont : ∀ s : g.RationalSymmetricSpaceModCenter N, Continuous fun y => Φ (g.act s.out.1.1 y))
    (habs : ∫⁻ x in (g.Z N).D ∩ determinantSlab₂, ∑' s : g.RationalSymmetricSpaceModCenter N, ‖Φ (g.act s.out.1.1 x)‖ₑ ∂(g.Z N).μ < ⊤)
    (hψc : Continuous ψ) (hψb : ∃ C, ∀ x, ‖ψ x‖ ≤ C) :
    Continuous (fun x => Φ (g.act 1 x) * conj (ψ x)) ∧
    ∃ E, IsFundamentalDomain ↥((RationalGeneralLinear k N ⊓ ConjugationFixedSubgroup g N) ⊔ RationalScalarSubgroup N) E (g.Z N).μ ∧
      IntegrableOn (determinantSlab₂.indicator fun x => Φ (g.act 1 x) * conj (ψ x)) E (g.Z N).μ := by
  have := (g.Z N).h
  obtain ⟨R, hRGQ, hdec, e, he⟩ := ArtinGaloisProofs.MeanTestUnfolding.exists_orbit_representative k g N
  have := cnt (RationalGeneralLinear k N) le_rfl
  have hRc : Countable R := ((Set.countable_coe_iff.mp ‹_›).mono hRGQ).to_subtype
  have hterm : ∀ s x, Φ (g.act s.out.1.1 x) = Φ (g.act 1 ((e s).1 * x)) := by
    intro s x
    obtain ⟨z, hz, hs⟩ := he s
    rw [hs, ArtinGaloisProofs.MeanTestUnfolding.act_scalar_mul, ArtinGaloisProofs.MeanTestUnfolding.act_act_one]
    exact hZ _ z hz (ArtinGaloisProofs.MeanTestUnfolding.inS_act_one g hcc _)
  obtain ⟨ρ₀, ⟨hρ₀, -⟩, -⟩ := hdec 1 (RationalGeneralLinear k N).one_mem
  have hΦc : Continuous fun y => Φ (g.act 1 y) := by
    have c := hcont (e.symm ⟨ρ₀, hρ₀⟩)
    simp only [hterm, Equiv.apply_symm_apply] at c
    convert c.comp (continuous_const_mul ρ₀⁻¹) using 1
    funext y
    show Φ (g.act 1 y) = Φ (g.act 1 (ρ₀ * (ρ₀⁻¹ * y)))
    rw [mul_inv_cancel_left]
  have hf : Continuous fun x => Φ (g.act 1 x) * conj (ψ x) := hΦc.mul (Complex.continuous_conj.comp hψc)
  refine ⟨hf, _, ArtinGaloisProofs.MeanTestUnfolding.fd_union (g.Z N).μ (RationalGeneralLinear k N) _
    (sup_le inf_le_left (ArtinGaloisProofs.MeanTestUnfolding.rationalCentre_le_rationalPoints (k := k))) R hRGQ hdec _ (g.Z N).fd, ?_⟩
  set f : RamanujanSelberg.G k N → ℂ := fun x => Φ (g.act 1 x) * conj (ψ x) with hfdef
  have hsm : MeasurableSet (determinantSlab₂ : Set (RamanujanSelberg.G k N)) :=
    ((isClosed_Ici.preimage ab_cont).inter (isClosed_Iic.preimage ab_cont)).measurableSet
  refine ⟨(hf.measurable.indicator hsm).aestronglyMeasurable, ?_⟩
  obtain ⟨C, hC⟩ := hψb
  set μ := (g.Z N).μ with hμ
  set D := (g.Z N).D with hD
  set F : RamanujanSelberg.G k N → ENNReal := fun x => ‖determinantSlab₂.indicator f x‖ₑ with hFdef
  have hFm : Measurable F := (hf.measurable.indicator hsm).enorm
  have hρ : ∀ ρ : R, ∫⁻ x in ρ.1 • D, F x ∂μ = ∫⁻ x in D, F (ρ.1 * x) ∂μ := by
    intro ρ
    have h := (measurePreserving_mul_left μ ρ.1).setLIntegral_comp_preimage_emb
      (MeasurableEquiv.mulLeft ρ.1).measurableEmbedding F (ρ.1 • D)
    have hp : (fun x => ρ.1 * x) ⁻¹' (ρ.1 • D) = D := by
      ext x; exact Set.smul_mem_smul_set_iff
    rw [hp] at h
    exact h.symm
  have hpt : ∀ (ρ : R) x, F (ρ.1 * x) ≤ determinantSlab₂.indicator (fun x => ‖Φ (g.act 1 (ρ.1 * x))‖ₑ * ENNReal.ofReal C) x := by
    intro ρ x
    have hiff : ρ.1 * x ∈ (determinantSlab₂ : Set (RamanujanSelberg.G k N)) ↔ x ∈ (determinantSlab₂ : Set (RamanujanSelberg.G k N)) := by
      simp only [determinantSlab₂, Set.mem_ofPred_eq, ArtinGaloisProofs.MeanTestUnfolding.absDet_rational_mul k N ρ.1 (hRGQ ρ.2) x]
    by_cases hx : x ∈ (determinantSlab₂ : Set (RamanujanSelberg.G k N))
    · simp only [hFdef, Set.indicator_of_mem hx, Set.indicator_of_mem (hiff.2 hx), hfdef, enorm_mul]
      gcongr
      rw [← ofReal_norm, Complex.norm_conj]
      exact ENNReal.ofReal_le_ofReal (hC _)
    · simp [hFdef, hx, hiff]
  show ∫⁻ x in ⋃ ρ : R, ρ.1 • D, F x ∂μ < ⊤
  calc ∫⁻ x in ⋃ ρ : R, ρ.1 • D, F x ∂μ ≤ ∑' ρ : R, ∫⁻ x in ρ.1 • D, F x ∂μ := lintegral_iUnion_le _ _
    _ = ∫⁻ x in D, ∑' ρ : R, F (ρ.1 * x) ∂μ := by
      simp_rw [hρ]
      exact (lintegral_tsum fun ρ : R => (hFm.comp (measurable_const_mul ρ.1)).aemeasurable).symm
    _ ≤ ∫⁻ x in D, determinantSlab₂.indicator (fun x => (∑' s : g.RationalSymmetricSpaceModCenter N, ‖Φ (g.act s.out.1.1 x)‖ₑ) * ENNReal.ofReal C) x ∂μ := by
      refine lintegral_mono fun x => (ENNReal.tsum_le_tsum fun ρ => hpt ρ x).trans ?_
      by_cases hx : x ∈ (determinantSlab₂ : Set (RamanujanSelberg.G k N))
      · simp only [Set.indicator_of_mem hx, hterm]
        rw [e.tsum_eq (fun ρ : R => ‖Φ (g.act 1 (ρ.1 * x))‖ₑ), ENNReal.tsum_mul_right]
      · simp [hx]
    _ = (∫⁻ x in D ∩ determinantSlab₂, ∑' s : g.RationalSymmetricSpaceModCenter N, ‖Φ (g.act s.out.1.1 x)‖ₑ ∂μ) * ENNReal.ofReal C := by
      rw [setLIntegral_indicator hsm, Set.inter_comm, lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    _ < ⊤ := ENNReal.mul_lt_top habs ENNReal.ofReal_lt_top

end ArtinGaloisProofs.PeriodUnfolding
