import Gln.AbcConjecture.NumberFields.Torelli.Curve.Corollaries

noncomputable section
namespace AbcNumberFields.Torelli
open Complex MeasureTheory Set Filter Metric
open scoped Manifold ContDiff InnerProductSpace Topology ComplexConjugate Real

namespace SurfaceDirichletIntegral

variable [UptoGreen]

private theorem formNormSq_del {S : Surf} {h : S.C → ℂ} (hc : ∀ P, S.SurfaceContDiffAt 2 0 0 h P) :
    (S.nsq (S.del 0 h) : ℂ) = -S.int fun P => S.lap h P * conj (h P) := by
  have ha : ∀ P, S.SurfaceContDiffAt 1 1 0 (S.del 0 h) P := fun P => (hc P).del
  have hb : ∀ P, S.SurfaceContDiffAt 1 (1 - 1) 0 (fun Q => conj (h Q)) P := fun P => by
    simpa using ((hc P).of_le (by norm_num : 1 ≤ 2)).conj
  have e := Surf.integral_mul_delBar (p := 1) ha hb
  have e' : (fun P => S.del 0 h P * S.delBar₂ (1 - 1) (fun Q => conj (h Q)) P) =
      fun P => S.del 0 h P * conj (S.del 0 h P) := by
    funext P
    rw [sub_self, Surf.delBar_conj]
  rw [e', Surf.int_mul_conj] at e
  rw [e]
  rfl

private theorem const_of_lap {S : Surf} {h : S.C → ℂ} (hc : ∀ P, S.SurfaceContDiffAt 2 0 0 h P)
    (h0 : S.lap h = 0) : ∃ r, h = fun _ => r := by
  have hc' : ∀ P, S.SurfaceContDiffAt 2 0 0 (fun Q => conj (h Q)) P := fun P => by simpa using (hc P).conj
  have hd : S.del 0 h = 0 := by
    refine Surf.eq_zero_of_formNormSq_eq_zero (fun P => ((hc P).of_le (by norm_num : 1 ≤ 2)).del) ?_
    have e := formNormSq_del hc
    rw [h0] at e
    simp only [Pi.zero_apply, zero_mul] at e
    have : S.int (fun _ : S.C => (0 : ℂ)) = 0 := by
      simpa using Surf.int_const_mul (S := S) (h := fun _ => (0 : ℂ)) 0
    have e2 := e.trans (by rw [this, neg_zero])
    exact_mod_cast e2
  have hl : S.lap (fun Q => conj (h Q)) = 0 := by
    funext P
    have e1 : S.del 0 (fun Q => conj (h Q)) = fun Q => conj (S.delBar₂ 0 h Q) := by
      funext Q; exact Surf.del_conj
    have hP : S.delBar₂ 1 (S.del 0 h) P = 0 := congrFun h0 P
    simp only [Surf.lap, e1, Surf.delBar_conj, Surf.del_delBar_eq_laplacian (hc P), Pi.zero_apply]
    rw [hP, map_zero]
  have hd' : S.del 0 (fun Q => conj (h Q)) = 0 := by
    refine Surf.eq_zero_of_formNormSq_eq_zero (fun P => ((hc' P).of_le (by norm_num : 1 ≤ 2)).del) ?_
    have e := formNormSq_del hc'
    rw [hl] at e
    simp only [Pi.zero_apply, zero_mul] at e
    have : S.int (fun _ : S.C => (0 : ℂ)) = 0 := by
      simpa using Surf.int_const_mul (S := S) (h := fun _ => (0 : ℂ)) 0
    have e2 := e.trans (by rw [this, neg_zero])
    exact_mod_cast e2
  have hdb : ∀ Q, S.delBar₂ 0 h Q = 0 := fun Q => by
    have e := congrFun hd' Q
    rw [Surf.del_conj] at e
    simpa using e
  have hhol : ∀ P, S.HolAt 0 h P := fun P =>
    Surf.holAt_of_delBar_eq_zero ((hc P).of_le (by norm_num)) (Eventually.of_forall hdb)
  have hmer : S.IsMeromorphicTensor 0 h := fun P => (hhol P).meromorphicAt
  obtain ⟨r, hr⟩ := Surf.const_of_del hmer (Eventually.of_forall fun Q => congrFun hd Q)
  refine ⟨r, funext fun P => ?_⟩
  have hf : ∃ᶠ Q in 𝓝 P, h Q = r :=
    ((hr.filter_mono (Surf.nhdsNE_le_cofinite P)).frequently).filter_mono nhdsWithin_le_nhds
  exact (hc P).eq_of_frequently (Surf.SurfaceContDiffAt.const r) hf

private theorem energy_lap {S : Surf} {h : S.C → ℂ} (hc : ∀ P, S.SmoothAt 0 0 h P) :
    S.energy (S.lap h) = S.nsq (S.del 0 h) := by
  set d := S.del 0 h with hd
  have hdc : ∀ n P, S.SurfaceContDiffAt n 1 0 d P := fun n P => ((hc P).surfaceContDiffAt_of_smoothAt (n + 1)).del
  have hds : ∀ P, S.SmoothAt 1 0 d P := fun P =>
    Surf.smoothAt_of_surfaceContDiffAt (Eventually.of_forall fun Q n => hdc n Q)
  refine IsLeast.csInf_eq ⟨⟨d, ⟨hds, rfl⟩, rfl⟩, ?_⟩
  rintro _ ⟨a, ⟨ha, hda⟩, rfl⟩
  set b : S.C → ℂ := fun Q => a Q - d Q with hb
  have hbc : ∀ n P, S.SurfaceContDiffAt n 1 0 b P := fun n P => ((ha P).surfaceContDiffAt_of_smoothAt n).sub (hdc n P)
  have hbd : ∀ P, S.delBar₂ 1 b P = 0 := fun P => by
    have e := Surf.delBar_add (hdc 1 P) (hbc 1 P)
    have e2 : (fun Q => d Q + b Q) = a := by funext Q; simp [hb]
    rw [e2, hda] at e
    have : S.lap h P = S.delBar₂ 1 d P := rfl
    rw [this] at e
    linear_combination -e
  have horth : S.int (fun P => d P * conj (b P)) = 0 := by
    have e := Surf.int_mul_del (q := 0) (a := h) (b := fun Q => conj (b Q))
      (fun P => (hc P).surfaceContDiffAt_of_smoothAt 1) (fun P => by simpa using (hbc 1 P).conj)
    have e1 : (fun P => h P * S.del (1 - 0) (fun Q => conj (b Q)) P) = fun _ => 0 := by
      funext P
      rw [sub_zero, Surf.del_conj, hbd, map_zero, mul_zero]
    rw [e1] at e
    have h0 : S.int (fun _ : S.C => (0 : ℂ)) = 0 := by
      simpa using Surf.int_const_mul (S := S) (h := fun _ => (0 : ℂ)) 0
    rw [h0] at e
    have := neg_eq_zero.mp e.symm
    simpa [hd] using this
  have horth' : S.int (fun P => b P * conj (d P)) = 0 := by
    have := congrArg conj horth
    rw [← Surf.int_conj] at this
    simpa [mul_comm] using this
  have ib : ∀ (u v : S.C → ℂ), (∀ P, S.SurfaceContDiffAt 0 1 0 u P) → (∀ P, S.SurfaceContDiffAt 0 1 0 v P) →
      S.AreaIntegrable fun P => u P * conj (v P) := fun u v hu hv =>
    Surf.areaIntegrable_of_surfaceContDiffAt fun P => by simpa using (hu P).mul (hv P).conj
  have hd0 : ∀ P, S.SurfaceContDiffAt 0 1 0 d P := hdc 0
  have hb0 : ∀ P, S.SurfaceContDiffAt 0 1 0 b P := hbc 0
  have hsplit : (fun P => a P * conj (a P)) = fun P =>
      (d P * conj (d P) + d P * conj (b P)) + (b P * conj (d P) + b P * conj (b P)) := by
    funext P
    have : a P = d P + b P := by simp [hb]
    rw [this, map_add]
    ring
  have hna : (S.nsq a : ℂ) = S.nsq d + S.nsq b := by
    rw [← Surf.int_mul_conj, hsplit,
      Surf.int_add ((ib d d hd0 hd0).add (ib d b hd0 hb0)) ((ib b d hb0 hd0).add (ib b b hb0 hb0)),
      Surf.int_add (ib d d hd0 hd0) (ib d b hd0 hb0), Surf.int_add (ib b d hb0 hd0) (ib b b hb0 hb0),
      horth, horth', Surf.int_mul_conj, Surf.int_mul_conj]
    ring
  have hnb : 0 ≤ S.nsq b := by
    have h0 : S.int (fun _ : S.C => (0 : ℂ)) = 0 := by
      simpa using Surf.int_const_mul (S := S) (h := fun _ => (0 : ℂ)) 0
    have := Surf.int_re_mono (h := fun _ => (0 : ℂ)) (k := fun P => b P * conj (b P))
      (Surf.areaIntegrable_of_surfaceContDiffAt fun P => Surf.SurfaceContDiffAt.zero) (ib b b hb0 hb0)
      (Eventually.of_forall fun P => by simp [Complex.mul_conj, Complex.normSq_nonneg])
    rw [h0, Surf.int_mul_conj] at this
    simpa using this
  have : S.nsq a = S.nsq d + S.nsq b := by exact_mod_cast hna
  show S.nsq d ≤ S.nsq a
  linarith

end SurfaceDirichletIntegral

theorem dirichletIntegralLemmas_holds : DirichletIntegralLemmasOf := fun {_} =>
  ⟨SurfaceDirichletIntegral.formNormSq_del, SurfaceDirichletIntegral.const_of_lap, SurfaceDirichletIntegral.energy_lap⟩

end AbcNumberFields.Torelli
