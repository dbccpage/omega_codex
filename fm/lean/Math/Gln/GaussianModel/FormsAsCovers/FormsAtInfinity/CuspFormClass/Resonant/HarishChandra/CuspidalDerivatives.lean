import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Resonant.HarishChandra.AdelicConvolution

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Infinity.True.ResonantSeries

open NumberField MeasureTheory Filter Topology GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp
open Spectrum (archGL principal)
open Capelli (Mat mat Weights IsOrbit leftDer envelope)
open Newton (invertibles)
open scoped Classical

variable {n N : ℕ} {E : Type} [Field E] [NumberField E] (ι : GL (Fin n) ℂ ≃ₜ* GL (Fin n) (mixedEmbedding.mixedSpace E)) {F : GA n E → Weights n}

def Orbits (F : GA n E → Weights n) : Prop := ∀ D ∈ envelope n, ∃ ψ, (∀ x, IsOrbit ι ψ x (D (F x))) ∧ ∃ C, ∀ y, ‖ψ y‖ ≤ C

variable {ι}

theorem orbit_apply {ψ x f g} (h : IsOrbit ι ψ x f) (m : g ∈ invertibles n) : f g = ψ (x * (lift ι g)⁻¹) :=
  (congrArg f (mat_toGL m).symm).trans ((h (toGL g)).trans (by simp [lift]))

theorem orbit_one {ψ x f} (h : IsOrbit ι ψ x f) : f one = ψ x := (h 1).trans (by simp)

theorem left_envelope (e a b) : leftDer e a b ∈ envelope n := Algebra.subset_adjoin ⟨e, a, b, rfl⟩

namespace Orbits

variable (h : Orbits ι F)
include h

theorem op {D} (m : D ∈ envelope n) : Orbits ι fun x => D (F x) := fun _ i => h _ (mul_mem i m)

theorem orbit (x) : IsOrbit ι (F · one) x (F x) :=
  let ⟨_, o, _⟩ := h 1 (one_mem _); fun g => (o x g).trans (orbit_one (o _)).symm

theorem bdd : Thom.Bdd (invertibles n) 1 fun x => F x := bdd_of_left (Orbits ι) (fun _ h _ _ _ => h.op (left_envelope _ _ _)) (fun _ h _ _ sub =>
  let ⟨_, o, C, le⟩ := h 1 (one_mem _); ⟨C, (norm_nonneg _).trans (le 1), fun x _ m => (congrArg norm (orbit_apply (o x) (sub m))).trans_le (by simpa using le _)⟩) h

theorem levelled (l : IsCuspFormOfLevel N (F · one)) (ne : N ≠ 0) (e a b) : IsCuspFormOfLevel N fun x => leftDer e a b (F x) one := by
  have left (γ y) : F (global γ * y) = F y := Weights.ext_on fun g => by rw [h.orbit, h.orbit, mul_assoc]; exact l.left ..
  have level {k} (m : k ∈ principal n N E) (y) : F (y * k) = F y := Weights.ext_on fun g => by
    rw [h.orbit, h.orbit, (Spectrum.commute_archGL (Spectrum.mem_principal.1 m).1 _).symm.right_comm]; exact l.level k m _
  have cont (e) : Continuous fun x => leftDer e a b (F x) one := continuous_iff_continuousAt.2 fun y =>
    ((leftDer e a b (F y)).continuous_on.comp' (((map_continuous ι.symm).comp' continuous_compArch).comp' (continuous_const_mul y⁻¹)).fun_inv).continuousAt.congr <|
      (((continuous_const_mul y⁻¹).tendsto' y 1 (by simp)).eventually (Spectrum.eventually_principal ne)).mono fun x m => by
        refine ((h.op (left_envelope e a b)).orbit y _).trans ?_
        dsimp only; rw [← level m, inv_inv, ι.apply_symm_apply]; congr 3; group
  refine ⟨⟨cont e, let ⟨_, o, C, le⟩ := h _ (left_envelope e a b); ⟨C, fun y => orbit_one (o y) ▸ le y⟩, by simp [left], fun k pos lt y => ?_⟩, fun k m y => by simp [level m]⟩
  have path := (continuous_unipotent (k := k)).mul_const y
  have zero (c : ℂ) : let G x := fderiv ℝ (F (unipotent k x * y)) one (c • Capelli.leftField a b one); Integrable G (RamanujanBound.Cusp.box n E) ∧ ∫ x, G x ∂(RamanujanBound.Cusp.box n E) = 0 := by
    have start : Continuous fun x => fderiv ℝ (F x) one (c • Capelli.leftField a b one) := by
      simp only [Newton.fderiv_eq_wirtinger_add, Newton.wirtinger_smul_right, ← Capelli.leftDer_apply one_mem_invertibles]
      exact ((cont false).const_mul (Newton.tw false c)).add ((cont true).const_mul (Newton.tw true c))
    generalize c • Capelli.leftField a b one = v at start
    obtain ⟨S, near, sub, compact⟩ := local_compact_nhds (Capelli.isOpen_det.mem_nhds (one_mem_invertibles (n := n)))
    obtain ⟨C, -, le⟩ := (h.bdd.der v).base.le S compact sub
    replace near : ∀ᶠ s : ℝ in 𝓝 0, one + s • v ∈ S := (show Continuous fun s : ℝ => one + s • v by fun_prop).tendsto' 0 one (by simp) near
    have each {g} (m : g ∈ S) : IsCuspFormOfLevel N (F · g) := by simpa only [orbit_apply (h.orbit _) (sub m)] using l.translate ι g
    obtain ⟨int, der⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := RamanujanBound.Cusp.box n E) (bound := fun _ => C * |1|) (F := fun (s : ℝ) x => F (unipotent k x * y) (one + s • v))
      (F' := fun s x => fderiv ℝ (F (unipotent k x * y)) (one + s • v) v) near (near.mono fun _ m => ((each m).continuous.comp' path).aestronglyMeasurable)
      (Bounded.integrable_box ((each near.self_of_nhds).continuous.comp' path)) (by simpa using (start.comp' path).aestronglyMeasurable) (.of_forall fun _ _ m => le _ _ m)
      (integrable_const _) (.of_forall fun _ s m => ((F _).diff (sub m)).hasFDerivAt.comp_hasDerivAt s ((((hasDerivAt_id s).smul_const v).const_add one).congr_deriv (one_smul ..)))
    simpa using And.intro int (der.unique ((hasDerivAt_const 0 0).congr_of_eventuallyEq (near.mono fun _ m => (each m).cuspidal k pos lt y)))
  obtain ⟨⟨i, p⟩, j, q⟩ := And.intro (zero 1) (zero .I)
  simp only [one_smul] at i p
  simp only [Capelli.leftDer_apply one_mem_invertibles, Newton.wirtingerDeriv]
  rw [integral_smul, integral_sub i (j.fun_smul _), integral_smul, p, q]; simp

end Orbits

end FormsAsCovers.Infinity.True.ResonantSeries
