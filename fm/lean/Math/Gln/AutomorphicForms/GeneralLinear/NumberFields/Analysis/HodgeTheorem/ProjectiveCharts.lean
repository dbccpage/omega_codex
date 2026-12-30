import Gln.AutomorphicForms.GeneralLinear.NumberFields.Analysis.HodgeTheorem.ReadingTangentSpaces
import Mathlib.Geometry.Manifold.PartitionOfUnity

open MvPolynomial GaussianVarieties Arakelov.Hodge Arakelov.Statement ComplexConjugate Filter Topology Set GeneralLinearForms.KahlerHodge.ConeTangentSpaces
open Arakelov.Hodge.Ext (ι pair)
open scoped ContDiff

noncomputable section
namespace GeneralLinearForms.KahlerHodge.ProjectiveKahler

section
variable {σ : Type} [Fintype σ] {j : σ} {z : σ → ℂ} {c : ℂ}

def pr (j : σ) (z : σ → ℂ) : σ → ℂ := (z j)⁻¹ • z

theorem dehomogenise_smul (h : c ≠ 0) : pr j (c • z) = pr j z := by
  ext a; simp only [pr, Pi.smul_apply, smul_eq_mul, mul_inv]; field_simp

theorem dehomogenise_of_eq_one (h : z j = 1) : pr j z = z := by simp [pr, h]

theorem dehomogenise_apply_self (h : z j ≠ 0) : pr j z j = 1 := inv_mul_cancel₀ h

def mat (z : σ → ℂ) (a b : σ) : ℂ := z a * star (z b) / (star z ⬝ᵥ z)

theorem mat_smul (h : c ≠ 0) : mat (c • z) = mat z := by
  have : conj c ≠ 0 := (map_ne_zero _).2 h
  ext a b; simp [mat]; field_simp

theorem contDiffAt_comp_dehomogenise {G : (σ → ℂ) → ℂ} {r : ℝ} (s : ContDiff ℝ ∞ G) (o : G 0 = 0) (b : ∀ p, r < ‖p‖ → G p = 0) (h : z ≠ 0) : ContDiffAt ℝ ∞ (G ∘ pr j) z := by
  by_cases e : z j = 0
  · have : ∀ᶠ w in 𝓝 z, ‖w j‖ * r < ‖w‖ := ContinuousAt.eventually_lt ((continuous_apply j).norm.mul continuous_const).continuousAt continuous_norm.continuousAt (by simpa [e])
    refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq (this.mono fun w k => ?_)
    by_cases e : w j = 0
    · simp [pr, e, o]
    · exact b _ (by rw [pr, norm_smul, norm_inv]; exact (lt_inv_mul_iff₀ (norm_pos_iff.2 e)).2 k)
  · exact s.comp_contDiffAt z (.smul (.inv (contDiffAt_apply ℝ ℂ j z) e) contDiffAt_id)
end

variable {P : Factor} {X : Type} [TopologicalSpace X] (R : UnitaryFrameReading P X) (C : Patch P)

theorem mat_rep (x) : mat (R.rep x) = fun a b => R.rep x a * star (R.rep x b) := by ext a b; simp only [mat, (R.unit x).2, div_one]

theorem proj_mem₂ {x} (h : R.rep x C.j ≠ 0) : pr C.j (R.rep x) ∈ cone P := cone_smul (R.unit x).1 (inv_ne_zero h)

theorem exists_y [Nonempty X] : ∃ y : OpenPartialHomeomorph X (E P.d), y.source = {x | R.rep x C.j ≠ 0 ∧ pr C.j (R.rep x) ∈ C.U} ∧ y.target = C.B ∧
    ∀ x, y x = pr C.j (R.rep x) ∘ C.s := by
  choose! g c e using fun t (m : t ∈ C.B) => R.onto _ (C.mem t m).1
  have nz {t} (m : t ∈ C.B) : c t ≠ 0 ∧ R.rep (g t) C.j ≠ 0 := mul_ne_zero_iff.1 (((congrFun (e t m) C.j).symm.trans (C.mem t m).2.2.1).trans_ne one_ne_zero)
  have p {t} (m : t ∈ C.B) : pr C.j (R.rep (g t)) = C.φ t := by rw [← dehomogenise_smul (nz m).1, ← e t m, dehomogenise_of_eq_one (C.mem t m).2.2.1]
  have on {x} (m : R.rep x C.j ≠ 0 ∧ pr C.j (R.rep x) ∈ C.U) := C.onto _ (proj_mem₂ R C m.1) m.2 (dehomogenise_apply_self m.1)
  have entry (a b) : Continuous fun x => R.rep x a * star (R.rep x b) := (continuous_apply_apply a b).comp R.emb.continuous
  have o : IsOpen {x | R.rep x C.j ≠ 0} := by simpa using isOpen_ne_fun (entry C.j C.j) (continuous_const (y := 0))
  have cont : ContinuousOn (fun x => pr C.j (R.rep x)) {x | R.rep x C.j ≠ 0} := continuousOn_pi.2 fun a =>
    ((entry a C.j).continuousOn.div (entry C.j C.j).continuousOn fun x m => by simpa using m).congr fun x m => by
      have : star (R.rep x C.j) ≠ 0 := star_ne_zero.2 m
      simp only [pr, Pi.smul_apply, smul_eq_mul, Pi.div_apply]; field_simp
  refine ⟨{ toFun x := pr C.j (R.rep x) ∘ C.s
            invFun := g
            source := {x | R.rep x C.j ≠ 0 ∧ pr C.j (R.rep x) ∈ C.U}
            target := C.B
            map_source' x m := (on m).1
            map_target' t m := ⟨(nz m).2, p m ▸ (C.mem t m).2.1⟩
            left_inv' x m := R.emb.injective ?_
            right_inv' t m := by rw [p m, (C.mem t m).2.2.2]
            open_source := cont.isOpen_inter_preimage o C.isOpen.2
            open_target := C.isOpen.1
            continuousOn_toFun := continuousOn_pi.2 fun i => (continuousOn_pi.1 cont (C.s i)).mono fun x m => m.1
            continuousOn_invFun := R.emb.isInducing.continuousOn_iff.2 ?_ }, rfl, rfl, fun _ => rfl⟩
  · simp only [← mat_rep]
    rw [← mat_smul (nz (on m).1).1, ← e _ (on m).1, (on m).2, pr, mat_smul (inv_ne_zero m.1)]
  · refine ContinuousOn.congr (f := fun t => mat (C.φ t)) ?_ fun t m => by simp only [Function.comp, ← mat_rep, e t m, mat_smul (nz m).1]
    have := continuousOn_pi.1 C.smooth.continuousOn
    refine continuousOn_pi.2 fun a => continuousOn_pi.2 fun b => .div ((this a).mul (this b).star) (continuousOn_finsetSum _ fun i _ => (this i).star.mul (this i)) fun t m => ?_
    rw [e t m]
    simp [(R.unit _).2, (nz m).1]

theorem exists_T {x t} (m : t ∈ C.B) (h : R.rep x C.j ≠ 0) (e : C.φ t = pr C.j (R.rep x)) :
    ∃ T : E P.d ≃L[ℂ] E P.d, ∀ v, ∃ s : ℂ, fderiv ℂ C.φ t (T v) = (R.rep x C.j)⁻¹ • (R.u x v + s • R.rep x) := by
  let Q : E P.d →ₗ[ℂ] P.Var → ℂ := (R.rep x C.j)⁻¹ • ((R.u x).toLinearMap + ((LinearMap.proj C.j ∘ₗ (R.u x).toLinearMap).smulRight (-(R.rep x C.j)⁻¹)).smulRight (R.rep x))
  have q (v) : Q v = (R.rep x C.j)⁻¹ • (R.u x v + (R.u x v C.j * -(R.rep x C.j)⁻¹) • R.rep x) := rfl
  have r (v) := (R.range x (R.u x v)).1 ⟨v, rfl⟩
  have key (v) : fderiv ℂ C.φ t (Q v ∘ C.s) = Q v := by
    obtain ⟨u, c, k⟩ := (C.tangent t m (Q v)).1 (e ▸ Tan.base (Tan.smul (Tan.add (r v).2 ((Tan.self (R.unit x).1).smul _)) _) _)
    have : c = 0 := by
      have := congrFun k C.j
      simpa [q, dφ_j C m, (C.mem t m).2.2.1, h] using this.symm
    rw [this, zero_smul, add_zero] at k
    rw [k]; congr 1; ext i; exact dφ_s C m u i
  refine ⟨(LinearEquiv.ofInjectiveEndo (LinearMap.funLeft ℂ ℂ C.s ∘ₗ Q) ((injective_iff_map_eq_zero _).2 fun v z => ?_)).toContinuousLinearEquiv, fun v => ⟨_, key v⟩⟩
  have := key v
  rw [show Q v ∘ C.s = 0 from z, map_zero, q, eq_comm, smul_eq_zero_iff_right (inv_ne_zero h)] at this
  have s := congrArg (star (R.rep x) ⬝ᵥ ·) this
  simp only [dotProduct_add, dotProduct_smul, (r v).1, (R.unit x).2, zero_add, dotProduct_zero, smul_eq_mul, mul_one] at s
  rw [s, zero_smul, add_zero] at this
  have := (R.isometry x v v).symm.trans (by rw [this, dotProduct_zero])
  open scoped ComplexOrder in exact dotProduct_star_self_eq_zero.1 this

structure Good (c : Chart P.d X) : Prop where
  source : c.y.source = {x | R.rep x C.j ≠ 0 ∧ pr C.j (R.rep x) ∈ C.U}
  target : c.y.target = C.B
  y (x) : c.y x = pr C.j (R.rep x) ∘ C.s
  φ : ∀ x ∈ c.y.source, C.φ (c.y x) = pr C.j (R.rep x)
  T : ∀ x ∈ c.y.source, ∀ v, ∃ s : ℂ, fderiv ℂ C.φ (c.y x) (c.T x v) = (R.rep x C.j)⁻¹ • (R.u x v + s • R.rep x)

theorem exists_chart (h : Patched P) (x : X) : ∃ C c, Good R C c ∧ x ∈ c.y.source := by
  obtain ⟨C, t, m, c, e⟩ := h _ (R.unit x).1
  have : Nonempty X := ⟨x⟩
  obtain ⟨y, s, b, v⟩ := exists_y R C
  have φ (x) (m : x ∈ y.source) : C.φ (y x) = pr C.j (R.rep x) := by
    rw [s] at m; rw [v]; exact (C.onto _ (proj_mem₂ R C m.1) m.2 (dehomogenise_apply_self m.1)).2
  have : Nonempty (E P.d ≃L[ℂ] E P.d) := ⟨.refl ..⟩
  choose! T k using fun x (m : x ∈ y.source) => exists_T R C (b ▸ y.map_source m) (s.le m).1 (φ x m)
  have nz : c ≠ 0 := fun z => (R.unit x).1.1 (by rw [e, z, zero_smul])
  refine ⟨C, ⟨y, T⟩, ⟨s, b, v, φ, k⟩, s.ge ⟨?_, ?_⟩⟩
  · simp [e, nz, (C.mem t m).2.2.1]
  · rw [e, dehomogenise_smul nz, dehomogenise_of_eq_one (C.mem t m).2.2.1]; exact (C.mem t m).2.1

variable {R C}

theorem Good.extend {c} (g : Good R C c) {f : E P.d → ℂ} (s : ContDiff ℝ ∞ f) (k : HasCompactSupport f) (le : tsupport f ⊆ c.y.target) :
    ∃ F : AmbientAffineSpace P.blocks → ℂ, Smooth F ∧ ∀ x, F (up (R.rep x)) = c.y.source.indicator (f ∘ c.y) x := by
  rw [g.target] at le
  have K : IsCompact (C.φ '' tsupport f) := k.isCompact.image_of_continuousOn (C.smooth.continuousOn.mono le)
  obtain ⟨r, b⟩ := K.isBounded.subset_ball 0
  obtain ⟨θ, sθ, -, s0, s1⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤) (s := (C.U ∩ {0}ᶜ) ∩ Metric.ball 0 r)
    ((C.isOpen.2.inter isOpen_compl_singleton).inter Metric.isOpen_ball) K.isClosed
    (subset_inter (image_subset_iff.2 fun t m => ⟨(C.mem t (le m)).2.1, (C.mem t (le m)).1.1⟩) b)
  have z {p} (h : p ∉ (C.U ∩ {0}ᶜ) ∩ Metric.ball 0 r) : θ p = 0 := Function.notMem_support.1 (s0 ▸ h)
  let G (p : P.Var → ℂ) : ℂ := θ p • f (p ∘ C.s)
  have sG : ContDiff ℝ ∞ G := sθ.smul (s.comp (contDiff_pi.2 fun i => contDiff_apply ℝ ℂ (C.s i)))
  refine ⟨(G ∘ pr C.j) ∘ up.symm, ⟨fun x m => (isOpen_opens.eventually_mem m.1).mono fun y m => ?_, fun {t} n x => congrArg G (dehomogenise_smul (z := up.symm x) (n ()))⟩, fun x => ?_⟩
  · exact (contDiffAt_comp_dehomogenise (r := r) sG (by simp only [G, z fun h => h.1.2 rfl, zero_smul]) (fun p l => by simp only [G, z fun h => l.not_gt (by simpa using h.2), zero_smul])
      ((up_opens (x := up.symm y)).1 m)).comp y up.symm.contDiff.contDiffAt
  change θ (pr C.j (R.rep x)) • f (pr C.j (R.rep x) ∘ C.s) = _
  by_cases m : x ∈ c.y.source
  · rw [indicator_of_mem m, ← g.y, Function.comp]
    by_cases e : f (c.y x) = 0
    · rw [e, smul_zero]
    · rw [(s1 _).1 ⟨_, subset_tsupport f e, g.φ x m⟩, one_smul]
  · rw [indicator_of_notMem m, z fun h => m (g.source.ge ⟨fun e => h.1.2 (by simp [pr, e]), h.1.1⟩), zero_smul]

end GeneralLinearForms.KahlerHodge.ProjectiveKahler
