import Gln.AutomorphicForms.GeneralLinear.NumberFields.Analysis.HodgeTheorem.Statement
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

open MvPolynomial GaussianVarieties Arakelov.Hodge Arakelov.Statement ComplexConjugate Filter Topology
open Arakelov.Hodge.Ext (ι pair)
open scoped ContDiff ComplexOrder

noncomputable section
namespace GeneralLinearForms.KahlerHodge.ConeTangentSpaces
variable {P : Factor} {n : ℕ}

theorem aeval_smul {σ : Type} {f : MvPolynomial σ ℤ} {k : ℕ} (h : f.IsHomogeneous k) (c : ℂ) (x : σ → ℂ) : aeval (c • x) f = c ^ k * aeval x f := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m e => ?_
  rw [← h (mem_support_iff.1 e)]
  simp [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finsupp.weight_apply, Finsupp.sum, mul_left_comm]

def Tan (P : Factor) (x v : P.Var → ℂ) : Prop := ∀ f ∈ P.eqs, along f x v = 0

variable {x v w : P.Var → ℂ} {c : ℂ}

theorem Tan.add (h : Tan P x v) (k : Tan P x w) : Tan P x (v + w) := fun f m => by
  have := congr($(h f m) + $(k f m)); simpa [along, mul_add, Finset.sum_add_distrib] using this

theorem Tan.smul (h : Tan P x v) (c : ℂ) : Tan P x (c • v) := fun f m => by
  have := congr(c * $(h f m)); simpa [along, Finset.mul_sum, mul_left_comm, -mul_eq_zero] using this

theorem Tan.base (h : Tan P x v) (c : ℂ) : Tan P (c • x) v := fun f m => by
  obtain ⟨k, e⟩ := P.homogeneous m
  have := congr(c ^ (k - 1) * $(h f m))
  simpa [along, Finset.mul_sum, mul_assoc, aeval_smul e.pderiv, -mul_eq_zero] using this

theorem cone_smul (h : x ∈ cone P) (n : c ≠ 0) : c • x ∈ cone P :=
  ⟨smul_ne_zero n h.1, fun f m => let ⟨_, e⟩ := P.homogeneous m; by rw [aeval_smul e, h.2 f m, mul_zero]⟩

theorem Tan.self (h : x ∈ cone P) : Tan P x x := fun f m => by
  obtain ⟨k, e⟩ := P.homogeneous m
  have := congr(aeval x $e.sum_X_mul_pderiv)
  simpa [along, h.2 f m, mul_comm] using this

theorem up_tan (h : x ∈ cone P) : up v ∈ tangent _ (up x) ↔ Tan P x v :=
  ⟨fun k f m => ((up_tangent.1 ⟨up_locus.2 h, k⟩).2 f m).2, fun k => (up_tangent.2 ⟨h.1, fun f m => ⟨h.2 f m, k f m⟩⟩).2⟩

abbrev amb (L : E n →L[ℝ] P.Var → ℂ) : E n →L[ℝ] AmbientAffineSpace P.blocks := up.toContinuousLinearMap.comp L

theorem ext' (H : ExteriorInnerProductProperties n) {a b : Ext (E n)} (h : ∀ (r : ℕ) (v : Fin r → E n), pair (.ofFn v) a = pair (.ofFn v) b) : a = b :=
  sub_eq_zero.1 (H.ext _ fun l => by rw [map_sub, ← List.ofFn_get l, h, sub_self])

theorem map_res (H : ExteriorInnerProductProperties n) {α β : Ambient P.blocks} (e : res α = res β) (h : x ∈ cone P) {L : E n →L[ℝ] P.Var → ℂ} (k : ∀ v, Tan P x (L v)) :
    Ext.map (amb L) (α (up x)) = Ext.map (amb L) (β (up x)) :=
  ext' H fun _ _ => by
    rw [Ext.pair_map, Ext.pair_map]
    exact res_eq.1 e _ (up_locus.2 h) _ (List.forall_mem_map.2 fun v _ => (up_tan h).2 (k v))

theorem pair_basic {α : Ambient P.blocks} (b : Basic α) (nz : c ≠ 0) {r} {v v' : Fin r → P.Var → ℂ} (k : ∀ i, ∃ s : ℂ, v' i = c • (v i + s • x)) :
    pair (.ofFn fun i => up (v' i)) (α (up (c • x))) = pair (.ofFn fun i => up (v i)) (α (up x)) := by
  choose s k using k
  rw [← b.invariant (t := fun _ => c) (fun _ => nz) (fun i _ => s i) (x := up x)]
  simp only [k]; rfl

theorem map_basic (H : ExteriorInnerProductProperties n) {α : Ambient P.blocks} (b : Basic α) (nz : c ≠ 0) {L L' : E n →L[ℝ] P.Var → ℂ} (k : ∀ v, ∃ s : ℂ, L' v = c • (L v + s • x)) :
    Ext.map (amb L') (α (up (c • x))) = Ext.map (amb L) (α (up x)) :=
  ext' H fun _ v => by
    rw [Ext.pair_map, Ext.pair_map, List.map_ofFn, List.map_ofFn]
    exact pair_basic b nz fun i => k (v i)

theorem diffAt (C : Patch P) {t} (m : t ∈ C.B) : ContDiffAt ℂ ∞ C.φ t := C.smooth.contDiffAt (C.isOpen.1.mem_nhds m)

theorem dφ_j (C : Patch P) {t} (m : t ∈ C.B) (u) : fderiv ℂ C.φ t u C.j = 0 := by
  have a := hasFDerivAt_pi'.1 ((diffAt C m).differentiableAt (by simp)).hasFDerivAt C.j
  have b : HasFDerivAt (fun t => C.φ t C.j) (0 : E P.d →L[ℂ] ℂ) t :=
    (hasFDerivAt_const 1 t).congr_of_eventuallyEq ((C.isOpen.1.eventually_mem m).mono fun s k => (C.mem s k).2.2.1)
  exact congr($(a.unique b) u)

theorem dφ_s (C : Patch P) {t} (m : t ∈ C.B) (u) (i) : fderiv ℂ C.φ t u (C.s i) = u i := by
  have a := hasFDerivAt_pi'.1 ((diffAt C m).differentiableAt (by simp)).hasFDerivAt (C.s i)
  have b : HasFDerivAt (fun t => C.φ t (C.s i)) (.proj i : E P.d →L[ℂ] ℂ) t :=
    (hasFDerivAt_apply i t).congr_of_eventuallyEq ((C.isOpen.1.eventually_mem m).mono fun s k => congr($((C.mem s k).2.2.2) i))
  exact congr($(a.unique b) u)

theorem exists_isometry {σ : Type} [Fintype σ] (g : E n →ₗ[ℂ] σ → ℂ) (h : Function.Injective g) :
    ∃ u : E n →L[ℂ] σ → ℂ, (∀ v w, star (u v) ⬝ᵥ u w = star v ⬝ᵥ w) ∧ ∀ v, (∃ w, u w = v) ↔ ∃ w, g w = v := by
  let e := WithLp.linearEquiv 2 ℂ (σ → ℂ)
  let W : Submodule ℂ (EuclideanSpace ℂ σ) := LinearMap.range (e.symm.toLinearMap ∘ₗ g)
  have r : Module.finrank ℂ W = n := (LinearMap.finrank_range_of_inj (f := e.symm.toLinearMap ∘ₗ g) (e.symm.injective.comp h)).trans (by simp)
  let b := ((stdOrthonormalBasis ℂ W).reindex (finCongr r)).repr.symm
  refine ⟨LinearMap.toContinuousLinearMap (e.toLinearMap ∘ₗ W.subtype ∘ₗ b.toLinearEquiv.toLinearMap ∘ₗ (WithLp.linearEquiv 2 ℂ (E n)).symm.toLinearMap), fun v w => ?_, fun v => ⟨?_, ?_⟩⟩
  · rw [dotProduct_comm, dotProduct_comm (star v)]
    exact b.inner_map_map (.toLp 2 v) (.toLp 2 w)
  · rintro ⟨w, rfl⟩
    obtain ⟨y, k⟩ := (b (.toLp 2 w)).2
    exact ⟨y, congr(e $k)⟩
  · rintro ⟨w, rfl⟩
    obtain ⟨y, k⟩ := b.surjective ⟨_, w, rfl⟩
    exact ⟨y.ofLp, congr(e ($k).1)⟩

theorem exists_frame (h : Patched P) (m : x ∈ cone P) (one : star x ⬝ᵥ x = 1) :
    ∃ u : E P.d →L[ℂ] P.Var → ℂ, (∀ v w, star (u v) ⬝ᵥ u w = star v ⬝ᵥ w) ∧ ∀ v, (∃ w, u w = v) ↔ star x ⬝ᵥ v = 0 ∧ Tan P x v := by
  obtain ⟨C, t, k, c, e⟩ := h x m
  have nz : c ≠ 0 := by rintro rfl; exact m.1 (by simp [e])
  let g : E P.d →ₗ[ℂ] P.Var → ℂ := ⟨⟨fun u => fderiv ℂ C.φ t u - (star x ⬝ᵥ fderiv ℂ C.φ t u) • x, fun _ _ => by simp [add_smul]; abel⟩, fun _ _ => by simp [smul_sub, mul_smul]⟩
  have ge (u) : g u = fderiv ℂ C.φ t u - (star x ⬝ᵥ fderiv ℂ C.φ t u) • x := rfl
  have xj : x C.j = c := by simp [e, (C.mem t k).2.2.1]
  obtain ⟨u, a, b⟩ := exists_isometry g ((injective_iff_map_eq_zero g).2 fun u z => by
    have z1 := congr($z C.j)
    simp [ge, dφ_j C k, xj, nz] at z1
    ext i; simpa [ge, z1, dφ_s C k] using congr($z (C.s i)))
  refine ⟨u, a, fun v => (b v).trans ⟨?_, fun ⟨o, s⟩ => ?_⟩⟩
  · rintro ⟨w, rfl⟩
    refine ⟨by simp [ge, one], ?_⟩
    rw [ge, sub_eq_add_neg, ← neg_smul]
    refine .add ?_ ((Tan.self m).smul _)
    rw [e]
    exact Tan.base ((C.tangent t k _).2 ⟨w, 0, by simp⟩) c
  · have e' : C.φ t = c⁻¹ • x := by simp [e, nz]
    obtain ⟨w, c', rfl⟩ := (C.tangent t k v).1 (e' ▸ s.base c⁻¹)
    refine ⟨w, ?_⟩
    rw [e'] at o ⊢
    simp only [dotProduct_add, dotProduct_smul, one, smul_eq_mul, mul_one] at o
    rw [ge, eq_neg_of_add_eq_zero_left o, smul_smul]; simp

theorem eq_smul {σ : Type} [Fintype σ] {z w : σ → ℂ} (one : star z ⬝ᵥ z = 1) (e : ∀ a b, z a * star (z b) = w a * star (w b)) : z = (star w ⬝ᵥ z) • w := by
  ext a
  calc z a = z a * (star z ⬝ᵥ z) := by rw [one, mul_one]
    _ = _ := by
      simp only [dotProduct, Finset.mul_sum, ← mul_assoc, Pi.star_apply, e, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring

theorem pair_eq_zero {F : Type} [Plane F] {a : Ext F} {r} (h : Ext.scale 2 a = (2 : ℂ) ^ r • a) {l : List F} (k : l.length ≠ r) : pair l a = 0 := by
  have := Ext.pair_scale a 2 l
  rw [show ((2 : ℝ) : ℂ) = 2 by simp, h, map_smul, smul_eq_mul] at this
  exact (mul_eq_mul_right_iff.1 this).resolve_left fun e => k (Nat.pow_right_injective le_rfl (by exact_mod_cast e.symm))

theorem map_amb_scale_comm (u : E n →L[ℂ] P.Var → ℂ) (z : ℂ) (a) : Ext.map (amb (u.restrictScalars ℝ)) (Ext.scale z a) = Ext.scale z (Ext.map (amb (u.restrictScalars ℝ)) a) :=
  Ext.map_scale _ _ fun v => by simp; rfl

end GeneralLinearForms.KahlerHodge.ConeTangentSpaces
