import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Capelli.DifferentiationUnderIntegral
import Gln.GaussianModel.AllRanks.CuspForms.RapidDecay
import Gln.GaussianModel.AllRanks.CuspForms.CentralCharacter
import Gln.GaussianModel.Ramanujan.Automorphic.Spectrum.Main

noncomputable section

namespace FormsAsCovers.Infinity.Capelli

open NumberField MeasureTheory RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Cusp.Spectrum Topology Filter
open mixedEmbedding (mixedSpace)
open Bounded (Grows)
open scoped Classical Pointwise ContDiff

instance instLocallyCompactSpaceMatrixFinComplex {n : ℕ} : LocallyCompactSpace (Matrix (Fin n) (Fin n) ℂ) :=
  inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → ℂ))

lemma isInducing_mat {n : ℕ} : IsInducing (mat (n := n)) :=
  (Units.isEmbedding_val_mk' (M := Matrix (Fin n) (Fin n) ℂ) (f := Inv.inv) (fun A (u : IsUnit A) =>
    (continuousAt_matrix_inv A (by
      rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ (A.isUnit_iff_isUnit_det.1 u).ne_zero)).continuousWithinAt)
    fun u => (Matrix.coe_units_inv u).symm).isInducing

variable {n : ℕ} {E : Type} [Field E] [NumberField E] (ι : GL (Fin n) ℂ ≃ₜ* GL (Fin n) (mixedSpace E))

def IsOrbit (φ : GA n E → ℂ) (x : GA n E) (f : Weights n) : Prop := ∀ g, f.on g = φ (x * archGL (ι g⁻¹))

def Takes (B : Module.End ℂ (Weights n)) (φ ψ : GA n E → ℂ) : Prop :=
  ∀ x, ∃ f, IsOrbit ι φ x f ∧ IsOrbit ι ψ x (B f)

variable {ι} in
lemma Takes.unique {B} {φ : GA n E → ℂ} {ψ ψ' : Fn n E} (a : Takes ι B φ ψ) (b : Takes ι B φ ψ') : ψ = ψ' := by
  ext x
  obtain ⟨f, p, q⟩ := a x
  obtain ⟨f', p', q'⟩ := b x
  obtain rfl : f = f' := Weights.ext_on fun g => (p g).trans (p' g).symm
  simpa using (q 1).symm.trans (q' 1)

def good : Subalgebra ℂ (Fn n E →L[ℂ] Fn n E) where
  carrier := {T | Keeps T ∧ (∀ s (φ : Fn n E), Grows s φ → Grows s (T φ)) ∧
    ∀ e c (φ ψ : Fn n E), Takes ι (capAt (leftFunDerivation e) c) φ ψ → Takes ι (capAt (leftFunDerivation e) c) (T φ) (T ψ)}
  mul_mem' a b := ⟨a.1.mul b.1, fun s φ h => a.2.1 s _ (b.2.1 s φ h), fun e c φ ψ h => a.2.2 e c _ _ (b.2.2 e c φ ψ h)⟩
  add_mem' {S T} a b := by
    obtain ⟨M, -, mem⟩ := exists_cusps n E
    refine ⟨⟨fun h => (mem _).1 (M.add_mem ((mem _).2 (a.1.cusp h)) ((mem _).2 (b.1.cusp h))),
      fun h => (a.1.commute h).add_left (b.1.commute h)⟩, fun s φ h C c => ?_, fun e c φ ψ h x => ?_⟩
    · obtain ⟨A, p⟩ := a.2.1 s φ h C c
      obtain ⟨B, q⟩ := b.2.1 s φ h C c
      exact ⟨A + B, fun t d c m => (norm_add_le_of_le (p t d c m) (q t d c m)).trans (add_mul ..).ge⟩
    obtain ⟨f, p, q⟩ := a.2.2 e c φ ψ h x
    obtain ⟨f', p', q'⟩ := b.2.2 e c φ ψ h x
    exact ⟨f + f', fun g => by rw [map_add, p, p']; rfl, fun g => by rw [map_add, map_add, q, q']; rfl⟩
  algebraMap_mem' z := by
    obtain ⟨M, -, mem⟩ := exists_cusps n E
    refine ⟨⟨fun h => (mem _).1 (M.smul_mem z ((mem _).2 h)), fun _ => Algebra.commutes z _⟩,
      fun s φ h C c => ?_, fun e c φ ψ h x => ?_⟩
    · obtain ⟨A, p⟩ := h C c
      exact ⟨‖z‖ * A, fun t d c m => (norm_mul_le_of_le le_rfl (p t d c m)).trans (mul_assoc ..).ge⟩
    obtain ⟨f, p, q⟩ := h x
    exact ⟨z • f, fun g => by rw [map_smul, p]; rfl, fun g => by rw [map_smul, map_smul, q]; rfl⟩

variable {Ω : Type} [TopologicalSpace Ω] [T2Space Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]

theorem smear_good (μ : Measure Ω) [IsFiniteMeasure μ] {h : Ω → GL (Fin n) (mixedSpace E)} (c : Continuous h)
    {K} (k : IsCompact K) (z : ∀ᵐ a ∂μ, a ∈ K) (m : Measurable fun a => archGL (h a)) : smear μ m ∈ good ι := by
  refine ⟨keeps_smear μ m, fun s φ g C d => ?_, fun e t φ ψ r x => ?_⟩
  · obtain ⟨A, p⟩ := g _ (d.mul (k.image (continuous_archGL.comp c)))
    refine ⟨A * μ.real Set.univ, fun t d x hx => ?_⟩
    rw [smear_apply, mul_right_comm]
    exact norm_integral_le_of_norm_le_const (z.mono fun a i => by
      rw [mul_assoc]; exact p t d _ (Set.mul_mem_mul hx ⟨a, i, rfl⟩))
  obtain ⟨f, p, q⟩ := r x
  let pos : C(Ω, GL (Fin n) ℂ) := ⟨fun a => (ι.symm (h a))⁻¹, (ι.symm.continuous.comp c).inv⟩
  let P (z : Mat n × Mat n) : Mat n := fun i j => ∑ l, z.2 i l * z.1 l j
  have e' (k g) : sandwich k 1 g = P (g, mat k) := mul_one (k.1 * Matrix.of g)
  have i : Integrand μ pos (f ∘ P) := ⟨fun g d k =>
    (f.smooth (e' k g ▸ mt (det_sandwich k 1).1 d)).comp _ (by fun_prop),
    fun g _ => ⟨_, isOpen_univ, trivial, K, k, z.mono fun a m out => (out m).elim⟩⟩
  obtain ⟨u, mean⟩ := i.exists_mean 1 (F := fun k => translate k 1 f) fun k g => congrArg f (e' k g)
  have key {φ : Fn n E} {f u} (p : IsOrbit ι φ x f) (mean : IsMean μ pos 1 u fun k => translate k 1 f) :
      IsOrbit ι (smear μ m φ) x u := fun g => by
    rw [smear_apply]
    refine (mean.2 (mat g) (det_mat g)).trans (integral_congr_ae (.of_forall fun a => (one_mul _).trans ?_))
    exact (p (pos a * g * 1)).trans (by simp [pos, mul_assoc])
  refine ⟨u, key p mean, key q ?_⟩
  simpa only [← Module.End.mul_apply, (capAt_translate _ _ e t).eq] using mean.map (capAt_envelope e t)

omit [T2Space Ω] in
lemma exists_density (ν : Measure Ω) [IsFiniteMeasureOnCompacts ν] {c : Ω → ℝ} (k : Continuous c)
    (s : HasCompactSupport c) (p : 0 ≤ c) : ∃ (μ : Measure Ω) (_ : IsFiniteMeasure μ), (∀ᵐ a ∂μ, c a ≠ 0) ∧
      (∫ a, c a ∂ν ≠ 0 → μ ≠ 0) ∧ ∀ u : Ω → ℂ, ∫ a, u a ∂μ = ∫ a, c a * u a ∂ν := by
  have m := k.measurable.ennreal_ofReal
  have e (u : Ω → ℂ) : ∫ a, u a ∂ν.withDensity (fun a => .ofReal (c a)) = ∫ a, c a * u a ∂ν := by
    rw [integral_withDensity_eq_integral_toReal_smul m (by simp)]
    simp [ENNReal.toReal_ofReal (p _)]
  refine ⟨_, isFiniteMeasure_withDensity_ofReal (k.integrable_of_hasCompactSupport s).2,
    (ae_withDensity_iff m).2 (.of_forall fun a h z => h (by simp [z])), fun ne z => ne ?_, e⟩
  have := e fun _ => 1
  rw [z] at this
  simpa [integral_complex_ofReal] using this.symm

theorem exists_conv (ν : Measure Ω) [IsFiniteMeasureOnCompacts ν] {h : Ω → GL (Fin n) (mixedSpace E)}
    (d : Continuous h) {c : Ω → ℂ} (k : Continuous c) (s : HasCompactSupport c) :
    ∃ T ∈ good ι, ∀ φ x, T φ x = ∫ a, c a * φ (x * archGL (h a)) ∂ν := by
  have m := (continuous_archGL.comp' d).measurable
  have t (z : ℂ) : HasCompactSupport fun a => max (z * c a).re 0 := s.comp_left (g := fun w => max (z * w).re 0) (by simp)
  have (z : ℂ) : ∃ T ∈ good ι, ∀ φ x, T φ x = ∫ a, (max (z * c a).re 0 : ℝ) * φ (x * archGL (h a)) ∂ν := by
    obtain ⟨μ, _, a, -, e⟩ := exists_density ν (by fun_prop) (t z) fun _ => le_max_right _ _
    exact ⟨_, smear_good ι μ d (t z) (a.mono fun _ h => subset_tsupport _ h) m, fun φ x => by rw [smear_apply, e]⟩
  choose T g e using this
  refine ⟨∑ j : Fin 4, (-Complex.I) ^ j.1 • T (.I ^ j.1), sum_mem fun _ _ => Subalgebra.smul_mem _ (g _) _, fun φ x => ?_⟩
  have i (z : ℂ) : Integrable (fun a => (max (z * c a).re 0 : ℝ) * φ (x * archGL (h a))) ν :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) ((t z).comp_left Complex.ofReal_zero).mul_right
  simp only [sum_apply, BoundedContinuousFunction.sum_apply, smul_apply, BoundedContinuousFunction.smul_apply, e,
    smul_eq_mul, ← integral_const_mul]
  rw [← integral_finsetSum _ fun _ _ => (i _).const_mul _]
  refine integral_congr_ae (.of_forall fun a => ?_)
  simp only [← mul_assoc, ← Finset.sum_mul]
  congr 1
  apply Complex.ext <;> simp [Fin.sum_univ_four, pow_succ] <;> grind

variable [MeasurableSpace (GL (Fin n) ℂ)] [BorelSpace (GL (Fin n) ℂ)] (ν : Measure (GL (Fin n) ℂ)) [ν.IsHaarMeasure]

def smoothed (b : Weights n) (φ : GA n E → ℂ) (x : GA n E) : ℂ := ∫ h, b.on h * φ (x * archGL (ι h)) ∂ν

theorem takes_smoothed {B} (m : B ∈ envelope n) {b} (s : b ∈ bumps n) (φ : Fn n E) :
    Takes ι B (smoothed ι ν b φ) (smoothed ι ν (B b) φ) := fun x => by
  let P (z : Mat n × Mat n) : Mat n := fun i j => ∑ l, z.1 i l * z.2 l j
  have e' (k g) : sandwich 1 k g = P (g, mat k) := congrArg (· * k.1) (one_mul (Matrix.of g))
  have i : Integrand ν (.id _) (b ∘ P) := by
    refine ⟨fun g d k => (b.smooth (e' k g ▸ mt (det_sandwich 1 k).1 d)).comp _ (by fun_prop), fun g d => ?_⟩
    obtain ⟨V, c, v⟩ := exists_compact_mem_nhds (Matrix.GeneralLinearGroup.mkOfDetNeZero (.of g) d)
    rw [isInducing_mat.nhds_eq_comap] at v
    obtain ⟨O, ⟨m, o⟩, sub⟩ := ((nhds_basis_opens _).comap _).mem_iff.1 v
    refine ⟨_, o.inter isOpen_det, ⟨m, d⟩, _, c.inv.mul s, .of_forall fun a out y m => ?_⟩
    let u := Matrix.GeneralLinearGroup.mkOfDetNeZero (.of y) m.2
    exact image_eq_zero_of_notMem_tsupport (f := fun g => b.on g) (x := u * a) fun t =>
      out ⟨u⁻¹, Set.inv_mem_inv.2 (sub m.1), _, t, inv_mul_cancel_left u a⟩
  let c : C(GL (Fin n) ℂ, ℂ) := ⟨fun h => φ (x * archGL (ι h)), by fun_prop⟩
  obtain ⟨u, mean⟩ := i.exists_mean c (F := fun k => translate 1 k b) fun k g => congrArg b (e' k g)
  have key {b u} (mean : IsMean ν (.id _) c u fun k => translate 1 k b) : IsOrbit ι (smoothed ι ν b φ) x u := fun g => by
    refine (mean.2 (mat g) (det_mat g)).trans (.trans ?_ (integral_mul_left_eq_self _ g))
    refine integral_congr_ae (.of_forall fun a => (mul_comm _ _).trans (congrArg₂ _ ?_ (by simp [c, mul_assoc])))
    exact (on_translate 1 a g b).trans (by rw [one_mul])
  refine ⟨u, key mean, key ?_⟩
  simpa only [← Module.End.mul_apply, (envelope_translate m _).eq] using mean.map m

end FormsAsCovers.Infinity.Capelli
