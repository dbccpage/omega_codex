import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.NewtonPotential.TameFamilies
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Capelli.InfinitesimalCharacter
import Gln.GaussianModel.AllRanks.CuspForms.CuspHeight

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Infinity.Newton

open NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Cusp.Spectrum
open mixedEmbedding (mixedSpace)
open Grand.Cusp (height detNorm one_le_height)
open Capelli (Weights IsOrbit Takes envelope)
open scoped Classical

variable {n : ℕ} {E : Type} [Field E] [NumberField E] (ι : GL (Fin n) ℂ ≃ₜ* GL (Fin n) (mixedSpace E))

def heightOn (x : GA n E) (g : Capelli.Mat n) : ℝ :=
  if h : g ∈ invertibles n then height (x * archGL (ι (Matrix.GeneralLinearGroup.mkOfDetNeZero (.of g) h)⁻¹)) else 1

lemma one_le_heightOn (x : GA n E) (g) : 1 ≤ heightOn ι x g := by
  unfold heightOn; split_ifs; exacts [one_le_height _, le_rfl]

lemma detNorm_archGL (y : GL (Fin n) (mixedSpace E)) : detNorm (archGL y) = mixedEmbedding.norm y.1.det := by
  have a : arch (archGL y).1.det = y.1.det := (RingHom.map_det _ _).trans congr($(compArch_archGL y).1.det)
  have b (v : Place E) : ev v (archGL y).1.det = 1 :=
    ((RingHom.map_det _ _).trans congr($(comp_archGL (v := v) y).1.det)).trans Matrix.det_one
  simp [Grand.Cusp.detNorm_apply, inorm_eq, a, b]

variable {ι}

theorem isModerate_height [NeZero n] [IsTotallyComplex E] (e : ∀ w g i j, (ι g i j).2 w = g i j) (k : ℕ) :
    ∃ N, ∀ x : GA n E, IsModerate N fun g => (heightOn ι x g)⁻¹ ^ k := by
  have : IsEmpty {w : InfinitePlace E // w.IsReal} :=
    ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w.1) w.2⟩
  obtain ⟨K, l⟩ := Grand.Cusp.height_mul_small n E
  let d := Module.finrank ℚ E
  have pos (x g) := zero_lt_one.trans_le (one_le_heightOn ι x g)
  refine ⟨d * K * k, fun x => ⟨fun g => by have := pos x g; positivity, 2 ^ (d * K * k), fun h a g b => ?_⟩⟩
  have c : times h g ∈ invertibles n := (Matrix.det_mul (.of h) (.of g)).trans_ne (mul_ne_zero a b)
  let H := Matrix.GeneralLinearGroup.mkOfDetNeZero (.of h) a
  have n₁ := norm_nonneg h; have n₂ := inv_nonneg.2 (norm_nonneg (Matrix.of h).det)
  rw [← mul_pow]
  obtain ⟨R, r⟩ : ∃ R, R = 2 * (1 + ‖h‖ + ‖(Matrix.of h).det‖⁻¹) := ⟨_, rfl⟩
  have s : R ≤ R ^ d := le_self_pow₀ (by linarith) Module.finrank_pos.ne'
  have t : detNorm (archGL (ι H)) = ‖(Matrix.of h).det‖ ^ d := by
    rw [detNorm_archGL, mixedEmbedding.norm_apply, show d = _ from InfinitePlace.sum_mult_eq.symm, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun w _ => ?_
    rw [mixedEmbedding.normAtPlace_apply_of_isComplex (IsTotallyComplex.isComplex w)]
    congr 2
    let π : mixedSpace E →+* ℂ := (Pi.evalRingHom _ ⟨w, IsTotallyComplex.isComplex w⟩).comp (RingHom.snd _ _)
    exact (π.map_det (ι H).1).trans (congrArg Matrix.det (Matrix.ext fun i j => e _ H i j))
  have u := (l (archGL (ι H)) 1 (R ^ d) one_ne_zero (by linarith) (fun i j => by
    rw [map_one, one_mul, archGL_apply]
    refine ⟨?_, fun v => by split_ifs <;> simp⟩
    refine le_trans (b := ‖h‖) ?_ (by linarith)
    rw [arch_withArch]
    exact max_le (by simp [Subsingleton.elim (ι H i j).1 0]) ((pi_norm_le_iff_of_nonneg n₁).2 fun w =>
      e w H i j ▸ (norm_le_pi_norm (h i) j).trans (norm_le_pi_norm h i)))
    (by rw [t, ← inv_pow]; exact pow_le_pow_left₀ (inv_nonneg.2 (by linarith)) (inv_le_of_inv_le₀ (norm_pos_iff.2 a) (by linarith)) d)
    (x * archGL (ι (Matrix.GeneralLinearGroup.mkOfDetNeZero _ c)⁻¹))).1
  rw [← r, pow_mul, ← mul_pow]
  refine pow_le_pow_left₀ (inv_nonneg.2 (pos _ _).le) ?_ k
  rw [le_mul_inv_iff₀ (pos _ _), inv_mul_le_iff₀' (pos _ _), pow_mul, heightOn, heightOn, dite_eq_left b, dite_eq_left c]
  convert u using 2
  rw [show Matrix.GeneralLinearGroup.mkOfDetNeZero _ c = H * .mkOfDetNeZero _ b from Units.ext rfl]
  simp [mul_assoc]

theorem boundedBy_height {φ : GA n E → ℂ} (d : ∀ D ∈ envelope n, ∃ ψ, Takes ι D φ ψ ∧ Grand.Cusp.Decays ψ) {x f}
    (o : IsOrbit ι φ x f) (k : ℕ) : BoundedBy (fun g => (heightOn ι x g)⁻¹ ^ k) f := fun l => by
  obtain ⟨ψ, t, d⟩ := d (l.map fun a => Capelli.leftDer a.1 a.2.1 a.2.2).prod
    (list_prod_mem (List.forall_mem_map.2 fun a _ => Algebra.subset_adjoin ⟨_, _, _, rfl⟩))
  obtain ⟨f', p, q⟩ := t x; obtain ⟨C, c⟩ := d k
  obtain rfl : f = f' := Weights.ext fun g h => (o (.mkOfDetNeZero _ h)).trans (p _).symm
  refine ⟨C, fun g h => ?_⟩
  beta_reduce
  rw [inv_pow, le_mul_inv_iff₀' (pow_pos (zero_lt_one.trans_le (one_le_heightOn ι x g)) k), heightOn, dite_eq_left h]
  exact le_of_eq_of_le (congrArg (_ * ‖·‖) (q (.mkOfDetNeZero _ h))) (c _)

end FormsAsCovers.Infinity.Newton
