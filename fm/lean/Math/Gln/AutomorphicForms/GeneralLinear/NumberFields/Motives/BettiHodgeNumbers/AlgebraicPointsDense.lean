import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.BettiHodgeNumbers.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Analysis.HodgeTheorem.ConeLocallyGraph
import Mathlib.RingTheory.Unramified.Field

open MvPolynomial GaussianVarieties Arakelov.Statement Filter Topology
open Arakelov.Hodge (fderiv_eval)

noncomputable section
namespace GeneralLinearForms.Link.BettiHodgeNumbers
open KahlerHodge KahlerHodge.PatchA
namespace Points

theorem deriv_aeval {σ k F : Type} [Fintype σ] [CommRing k] [CommRing F] [Algebra k F] [Algebra ℤ F] (D : Derivation k F F) (y : σ → F) (f : MvPolynomial σ ℤ) :
    D (aeval y f) = ∑ j, aeval y (pderiv j f) * D (y j) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q h k => simp [h, k, add_mul, Finset.sum_add_distrib]
  | mul_X p i h =>
    simp only [map_mul, aeval_X, Derivation.leibniz, h, smul_eq_mul, map_add, pderiv_X, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    · simp [Pi.single_apply, apply_ite]
    · exact Finset.sum_congr rfl fun _ _ => by ring

theorem map_aeval' {σ F K : Type} [CommRing F] [CommRing K] [Algebra ℤ F] [Algebra ℤ K] (e : F →+* K) (y : σ → F) (f : MvPolynomial σ ℤ) : e (aeval y f) = aeval (e ∘ y) f := by
  rw [aeval_def, aeval_def, eval₂_comp_left]
  congr 1
  exact Subsingleton.elim _ _

theorem rigid {σ k : Type} [Fintype σ] [Field k] [IsAlgClosed k] (e : k →+* ℂ) (x : σ → ℂ)
    (h : ∀ v : σ → ℂ, (∀ f : MvPolynomial σ ℤ, aeval x f = 0 → ∑ j, aeval x (pderiv j f) * v j = 0) → (∀ a, x a ∈ e.range → v a = 0) → v = 0) : ∃ y, e ∘ y = x := by
  let := e.toAlgebra
  let F := IntermediateField.adjoin k (Set.range x)
  have : Algebra.EssFiniteType k F := IntermediateField.essFiniteType_iff.2 (IntermediateField.fg_adjoin_of_finite (Set.finite_range x))
  let y (a : σ) : F := ⟨x a, IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩⟩
  have ev (f : MvPolynomial σ ℤ) : algebraMap F ℂ (aeval y f) = aeval x f := map_aeval' _ y f
  have zero (D : Derivation k F F) : D = 0 := by
    have := h (fun a => algebraMap F ℂ (D (y a))) (fun f hf => ?_) ?_
    · have hy (a) : D (y a) = 0 := (map_eq_zero _).1 (congrFun this a)
      ext ⟨z, hz⟩ : 1
      show D ⟨z, hz⟩ = 0
      induction hz using IntermediateField.adjoin_induction with
      | mem z hz => obtain ⟨a, rfl⟩ := hz; exact hy a
      | algebraMap c => exact D.map_algebraMap c
      | add a b ha hb p q => exact (map_add D ⟨a, ha⟩ ⟨b, hb⟩).trans (by rw [p, q, add_zero])
      | inv a ha p => exact (D.leibniz_inv ⟨a, ha⟩).trans (by rw [p, smul_zero])
      | mul a b ha hb p q => exact (D.leibniz ⟨a, ha⟩ ⟨b, hb⟩).trans (by rw [p, q, smul_zero, smul_zero, add_zero])
    · have := congrArg (algebraMap F ℂ) (deriv_aeval D y f)
      rw [← ev, map_eq_zero] at hf
      simpa only [hf, map_zero, map_sum, map_mul, ev] using this.symm
    · rintro a ⟨c, hc⟩
      have : y a = algebraMap k F c := Subtype.ext hc.symm
      simp only [this, D.map_algebraMap, map_zero]
  have : Algebra.FormallyUnramified k F := ⟨subsingleton_of_forall_eq 0 fun ω => (Module.forall_dual_apply_eq_zero_iff F ω).1 fun l => by
    have : l = 0 := (KaehlerDifferential.linearMapEquivDerivation k F).injective (by rw [map_zero]; exact zero _)
    rw [this]; rfl⟩
  have := Algebra.FormallyUnramified.isSeparable k F
  choose z hz using fun a => (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := F)).2 (y a)
  exact ⟨z, funext fun a => congrArg Subtype.val (hz a)⟩

theorem dense {k : Type} [Field k] [IsAlgClosed k] [CharZero k] (e : k →+* ℂ) : DenseRange e := by
  obtain ⟨i, hi⟩ : ∃ i, e i = Complex.I := by
    obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : k) two_pos
    have : e i ^ 2 = Complex.I ^ 2 := by rw [← map_pow, hi]; simp
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 this with h | h
    · exact ⟨i, h⟩
    · exact ⟨-i, by simp [h]⟩
  have := (Complex.equivRealProdCLM.symm.surjective.denseRange).comp (Rat.denseRange_cast.prodMap (Rat.denseRange_cast (𝕜 := ℝ))) Complex.equivRealProdCLM.symm.continuous
  refine this.mono ?_
  rintro _ ⟨⟨a, b⟩, rfl⟩
  exact ⟨a + b * i, by simp [hi, Complex.equivRealProdCLM_symm_apply]⟩

variable {P : Factor}

theorem along_smul {f : MvPolynomial P.Var ℤ} (h : f ∈ P.eqs) (x v : P.Var → ℂ) {c : ℂ} (hc : c ≠ 0) : along f (c • x) v = 0 → along f x v = 0 := by
  obtain ⟨n, hn⟩ := P.homogeneous h
  have : along f (c • x) v = c ^ (n - 1) * along f x v := by
    simp only [along, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [aeval_smul hn.pderiv, mul_assoc]
  rw [this]
  exact fun k => (mul_eq_zero.1 k).resolve_left (pow_ne_zero _ hc)

theorem diff (C : Patch P) {t} (ht : t ∈ C.B) : DifferentiableAt ℂ C.φ t := (C.smooth.contDiffAt (C.isOpen.1.mem_nhds ht)).differentiableAt (by simp)

theorem curve (H : Patched P) {x v : P.Var → ℂ} (hx : x ∈ cone P) (hv : ∀ f ∈ P.eqs, along f x v = 0) :
    ∃ γ : ℝ → P.Var → ℂ, γ 0 = x ∧ HasDerivAt γ v 0 ∧ ∀ᶠ t in 𝓝 0, γ t ∈ cone P := by
  obtain ⟨C, t, ht, c, rfl⟩ := H x hx
  have hc : c ≠ 0 := fun k => hx.1 (by simp [k])
  obtain ⟨u, b, rfl⟩ := (C.tangent t ht v).1 fun f h => along_smul h _ _ hc (hv f h)
  have h1 : HasDerivAt (fun r : ℝ => c + r • b) b 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const b).const_add c
  have h2 : HasDerivAt (fun r : ℝ => t + r • c⁻¹ • u) (c⁻¹ • u) 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (c⁻¹ • u)).const_add t
  have h3 := ((diff C ht).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt_of_eq 0 h2 (by simp)
  refine ⟨fun r => (c + r • b) • C.φ (t + r • c⁻¹ • u), by simp, ?_, ?_⟩
  · exact (h1.smul h3).congr_deriv (by simp [smul_smul, hc])
  · filter_upwards [h1.continuousAt.eventually_ne (y := 0) (by simpa using hc), h2.continuousAt.eventually (C.isOpen.1.eventually_mem (by simpa using ht))] with r a b
    exact smul_mem (C.mem _ b).1 a

theorem velocity {γ : ℝ → P.Var → ℂ} {v} (h : HasDerivAt γ v 0) (k : ∀ᶠ t in 𝓝 0, γ t ∈ cone P) {f} (hf : f ∈ P.eqs) : along f (γ 0) v = 0 := by
  have := (((fderiv_eval f (γ 0)).restrictScalars ℝ).comp_hasDerivAt 0 h).unique
    ((hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq (k.mono fun t m => m.2 f hf))
  simpa [along] using this

theorem algebraic (C : Patch P) (e : Qbar →+* ℂ) {t : Fin P.d → Qbar} (ht : e ∘ t ∈ C.B) : ∃ y, e ∘ y = C.φ (e ∘ t) := by
  refine rigid e _ fun v h k => ?_
  obtain ⟨m, -, hj, hs⟩ := C.mem _ ht
  obtain ⟨u, c, rfl⟩ := (C.tangent _ ht v).1 fun f hf => h f (m.2 f hf)
  have near := C.isOpen.1.eventually_mem ht
  have h1 := along_comp (diff C ht) (X C.j) (hasFDerivAt_const 1 _) (near.mono fun r hr => by simpa using (C.mem r hr).2.2.1) u
  have h2 (i) := along_comp (diff C ht) (X (C.s i)) (hasFDerivAt_apply i _) (near.mono fun r hr => by simpa using congrFun (C.mem r hr).2.2.2 i) u
  simp only [along_X] at h1 h2
  obtain rfl : c = 0 := by simpa [h1, hj] using k C.j ⟨1, by simp [hj]⟩
  obtain rfl : u = 0 := funext fun i => by simpa [h2] using k (C.s i) ⟨t i, (congrFun hs i).symm⟩
  simp
end Points
open Points

theorem s_points : St_points := fun P H => by
  refine ⟨fun n x v => ⟨fun h => ?_, fun h => ⟨h.1.1, fun f hf => ⟨h.1.2 f hf, fun i => ?_⟩⟩⟩, fun e α hα h x v hx => ?_⟩
  · have hx : x ∈ cone P := ⟨h.1, fun f hf => (h.2 f hf).1⟩
    exact ⟨hx, fun i => curve H hx fun f hf => (h.2 f hf).2 i⟩
  · obtain ⟨γ, rfl, a, b⟩ := h.2 i
    exact velocity a b hf
  obtain ⟨C, t, ht, c, rfl⟩ := H x hx.1
  have hc : c ≠ 0 := fun k => hx.1.1 (by simp [k])
  have inv (z) (hz : z ≠ 0) (c : ℂ) (hc : c ≠ 0) (v w) : α (c • z) v = α z w := by
    rw [← hα.2 z hz c hc ![] w]
    congr 1
    exact Subsingleton.elim _ _
  rw [inv _ (C.mem t ht).1.1 c hc v ![]]
  have ct : ContinuousAt (fun r => α (C.φ r) ![]) t :=
    ((hα.1.continuousOn.continuousAt (isOpen_compl_singleton.mem_nhds (C.mem t ht).1.1)).comp (diff C ht).continuousAt).eval_const _
  by_contra ne
  obtain ⟨r, hr, hB⟩ := (DenseRange.piMap fun _ : Fin P.d => dense e).mem_nhds ((ct.eventually_ne ne).and (C.isOpen.1.eventually_mem ht))
  obtain ⟨y, hy⟩ := algebraic C e (t := r) hB
  have m := (C.mem _ hB).1
  change α (C.φ (e ∘ r)) ![] ≠ 0 at hr
  change C.φ (e ∘ r) ∈ _ at m
  rw [← hy] at hr m
  have y0 : y ≠ 0 := fun k => m.1 (by ext; simp [k])
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep Qbar y y0
  have ea : e ∘ (Projectivization.mk Qbar y y0).rep = e a • e ∘ y := by rw [← ha]; ext; simp [Units.smul_def]
  have a0 : e a ≠ 0 := by simp
  have := h ⟨.mk Qbar y y0, fun f hf => e.injective (by rw [map_aeval', ea, map_zero]; exact (smul_mem m a0).2 f hf)⟩
  rw [ea, inv _ m.1 _ a0 _ ![]] at this
  exact hr this

end GeneralLinearForms.Link.BettiHodgeNumbers
