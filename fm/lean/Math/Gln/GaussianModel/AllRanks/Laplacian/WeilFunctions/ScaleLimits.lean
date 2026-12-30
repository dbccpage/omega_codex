import Gln.GaussianModel.AllRanks.Laplacian.WeilFunctions.ExponentTails
import Gln.GaussianModel.AllRanks.Weight.Points.Line

noncomputable section
namespace Grand.Laplace
open GaussianFoundations GaussianFoundations.Laurent GaussianFoundations.Galois Set Filter Topology MeasureTheory FunField
open QuaternionForms hiding ulim
open Maass (HaarGroup PPoint ulim)

variable {E : Type} [VField E] {G : HaarGroup} [NoncompactSpace G] [Divisible G] {F : FunField (lin E) G} [F.Line]

theorem lenQuot_succ {s : ℝ} (p : 0 ≤ s) (X) (a : E) : lenQuot (s + 1) X a - lenQuot s X a ∈ Icc (rksQuot s X a) (rksQuot (s + 1) X a) := by
  have i {s t} := (monotone_rksQuot X a).intervalIntegrable (μ := volume) (a := s) (b := t)
  have l : s ≤ s + 1 := by simp
  rw [lenQuot, lenQuot, ← intervalIntegral.integral_of_le p, ← intervalIntegral.integral_of_le (p.trans l), intervalIntegral.integral_interval_sub_left i i]
  exact ⟨by simpa using intervalIntegral.integral_mono_on l intervalIntegrable_const i fun _ h => monotone_rksQuot X a h.1,
    by simpa using intervalIntegral.integral_mono_on l i intervalIntegrable_const fun _ h => monotone_rksQuot X a h.2⟩

structure Tracks {L : Lin} [Tensor L] (t : ℕ → ℝ) (b : ℕ → F.Rat) (x : ℕ → F.Space) (q p : PPoint F.var.field L) : Prop where
  le {A B r} (C) : (∀ i, r ≤ (x i).rksQuot (C * t i) B (sat ((F.point (b i)).pt A))) → r ≤ exc (q A) (p B)
  ge {A B r} : (∀ i : ℕ, (x i).rksQuot ((i + 1) * t i) B (sat ((F.point (b i)).pt A)) ≤ r) → exc (q A) (p B) ≤ r

theorem exists_tracks {t : ℕ → ℝ} (one : ∀ i, 1 ≤ t i) (b : ℕ → F.Rat) (x : ℕ → F.Space) :
    ∃ (L : Lin) (_ : Tensor L) (σ : PartialFieldEmb F.var.const L) (p q r : PPoint F.var.field L), q.Extends σ ∧ F.var.IsSum p q r ∧
      Tracks t b x q p ∧ Tracks t b (fun i => (F.point (b i)).space) q q ∧ Tracks t b (fun i => F.shift (b i) (x i)) q r := by
  choose K _ y e using fun i => (x i).exists_point
  have (i : ℕ) : ∃ (R : Type) (_ : VField R) (φ : K i →ₒ R), Scales (t i)⁻¹ φ := ⟨_, _, _, Rescale.scales (K i) (inv_pos.2 (one_pos.trans_le (one i)))⟩
  choose R _ φ sc using this
  obtain ⟨L, _, Λ, -⟩ := exists_lim (hyperfilter ℕ) R
  obtain ⟨ψ, -, em⟩ := exists_lim_scales Λ (fun i => (sc i).comp (y i).hom.scales) (.of_forall fun i => by simpa using inv_le_one_of_one_le₀ (one i))
  let up (z : ∀ i, F.VPoint (K i)) (i) := (linEmb (φ i)).toPoint.comp (z i).pt
  let lim (z) : PPoint F.var.field (lin L) := ((limPoint Λ).comp (.ulim _ (up z))).toPPoint _
  have val (z) {ι : Type} [Finite ι] (A : F.K.Sub ι) : lim z A = limPoint Λ (ulim _ fun i => linEmb (φ i) ((z i).pt A)) := rfl
  let q := lim fun i => (F.point (b i)).push (y i).hom
  have tr (z : ∀ i, F.VPoint (K i)) (h : ∀ i, (z i).hom = (y i).hom) : Tracks t b (fun i => (z i).space) q (lim z) := by
    have key (A B : F.K.Sub Unit) : ∃ f : ℝ → ℝ, Monotone f ∧ Tendsto f atTop (𝓝 (exc (q A) (lim z B))) ∧ ∀ s ≥ 0, ∃ g : ℕ → ℝ, ∃ l ∈ Icc (f s) (f (s + 1)),
        Tendsto g (hyperfilter ℕ) (𝓝 l) ∧ ∀ i, g i ∈ Icc ((z i).space.rksQuot (s * t i) B (sat ((F.point (b i)).pt A)))
          ((z i).space.rksQuot ((s + 1) * t i) B (sat ((F.point (b i)).pt A))) := by
      let a (i) := φ i ((y i).hom (sat ((F.point (b i)).pt A)))
      have T : Tight (hyperfilter ℕ) a := .of_v (s := 0) fun i => by simp [a, (sc i).v_nonneg_iff]
      have r : q A = ran (Λ a) := by
        rw [← limPoint_ran Λ T fun i => by simp only [a, ← map_mul, sat_idem], val]
        simp [a, ← linEmb_ran, ← ValuedFieldHom.coe_toOpHom]
      refine ⟨_, monotone_rksQuot (lim z B) (Λ a), r ▸ tendsto_rksQuot .., fun s p => ⟨_, _, lenQuot_succ p ..,
        (tendsto_lenQuot_lim Λ T (fun i => linEmb (φ i) ((z i).pt B)) _).sub (tendsto_lenQuot_lim Λ T (fun i => linEmb (φ i) ((z i).pt B)) _), fun i => ?_⟩⟩
      simpa only [a, rksQuot_scales (sc i), div_inv_eq_mul, VPoint.rksQuot_space, h] using lenQuot_succ p (linEmb (φ i) ((z i).pt B)) (a i)
    have mono (i B a) {s r} (l : s ≤ r) : (z i).space.rksQuot (s * t i) B a ≤ (z i).space.rksQuot (r * t i) B a := by
      simp only [VPoint.rksQuot_space]; gcongr; linarith [one i]
    refine ⟨fun {A B r} C l => ?_, fun {A B r} l => ?_⟩ <;> obtain ⟨f, m, top, H⟩ := key A B
    · obtain ⟨g, _, a, T, k⟩ := H _ (le_max_right C 0)
      exact (ge_of_tendsto' T fun i => (l i).trans ((mono _ _ _ (le_max_left ..)).trans (k i).1)).trans (a.2.trans (m.ge_of_tendsto top _))
    refine le_of_tendsto top ((eventually_ge_atTop 0).mono fun s p => ?_)
    obtain ⟨g, _, a, T, k⟩ := H s p
    exact a.1.trans (le_of_tendsto T (((tendsto_natCast_atTop_atTop.eventually_ge_atTop s).filter_mono Nat.hyperfilter_le_atTop).mono
      fun i j => (k i).2.trans ((mono _ _ _ (by simpa)).trans (l i))))
  refine ⟨_, _, F.constEmb (linEmb ψ), lim y, q, lim fun i => (F.affine 1 (b i)).point (y i), ⟨F.var.const_le, fun c => ?_⟩,
    .isSum_of_ultralimit (limPoint Λ) (a := fun i => (up y i).toPPoint _) (b := fun i => (up (fun i => (F.point (b i)).push (y i).hom) i).toPPoint _)
      (c := fun i => (up (fun i => (F.affine 1 (b i)).point (y i)) i).toPPoint _) (.of_forall fun i ι _ X Y Z c u v w l => ?_) fun _ _ _ _ => ⟨rfl, rfl, rfl⟩,
    by simpa only [e] using tr y fun _ => rfl, by simpa only [VPoint.space_push] using tr (fun i => (F.point (b i)).push (y i).hom) fun _ => rfl,
    by simpa only [Aut.space_point, e] using tr (fun i => (F.affine 1 (b i)).point (y i)) fun _ => rfl⟩
  · rw [val, constEmb_apply, ← em]; simp [VPoint.pt_const _ c, linEmb_comp, ValuedFieldHom.id]
  refine le_trans (le_of_eq ?_) ((y i).isSum (b i) ι X Y Z c u v w l)
  rw [← (linEmb (φ i)).rk_eq, (linEmb (φ i)).map_sup, (linEmb (φ i)).map_sup]; rfl

end Grand.Laplace
