import Gln.AutomorphicForms.GeneralLinear.NumberFields.Analysis.HodgeTheorem.JacobianCriterion
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

open MvPolynomial GaussianVarieties Arakelov.Hodge Arakelov.Statement Filter Topology
open scoped ContDiff

noncomputable section
namespace GeneralLinearForms.KahlerHodge
namespace PatchA

theorem aeval_smul {σ A K : Type} [CommRing A] [CommRing K] [Algebra A K] {f : MvPolynomial σ A} {n} (h : f.IsHomogeneous n) (c : K) (x : σ → K) :
    aeval (c • x) f = c ^ n * aeval x f := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have : ∑ i ∈ m.support, m i = n := by
    have := h (mem_support_iff.1 hm)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, this]
  ring

theorem smul_mem {P : Factor} {x : P.Var → ℂ} (hx : x ∈ cone P) {c : ℂ} (hc : c ≠ 0) : c • x ∈ cone P :=
  ⟨smul_ne_zero hc hx.1, fun f h => let ⟨_, hn⟩ := P.homogeneous h; by rw [aeval_smul hn, hx.2 f h, mul_zero]⟩

theorem contDiff_aeval {σ A : Type} [Fintype σ] [CommRing A] [Algebra A ℂ] (f : MvPolynomial σ A) : ContDiff ℂ ∞ fun x : σ → ℂ => aeval x f := by
  induction f using MvPolynomial.induction_on with
  | C a => simpa using contDiff_const
  | add p q h k => simpa using h.add k
  | mul_X p i h => simpa using h.mul (contDiff_apply ℂ ℂ i)

theorem along_comp {P : Factor} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {φ : V → P.Var → ℂ} {t : V} (h : DifferentiableAt ℂ φ t) (f : MvPolynomial P.Var ℤ)
    {l : V → ℂ} {l' : V →L[ℂ] ℂ} (k : HasFDerivAt l l' t) (e : ∀ᶠ s in 𝓝 t, aeval (φ s) f = l s) (u : V) : along f (φ t) (fderiv ℂ φ t u) = l' u := by
  have := ((fderiv_eval f (φ t)).comp t h.hasFDerivAt).unique (k.congr_of_eventuallyEq e)
  simp [← this, along]

theorem along_self {P : Factor} {x : P.Var → ℂ} (hx : x ∈ cone P) {f} (h : f ∈ P.eqs) : along f x x = 0 :=
  let ⟨_, hn⟩ := P.homogeneous h; by rw [along, euler hn, hx.2 f h, mul_zero]

theorem along_X {P : Factor} (x v : P.Var → ℂ) (j) : along (X j : MvPolynomial P.Var ℤ) x v = v j := by
  simp [along, pderiv_X, Pi.single_apply, apply_ite]

theorem along_add {P : Factor} (f : MvPolynomial P.Var ℤ) (x v w : P.Var → ℂ) (c : ℂ) : along f x (v + c • w) = along f x v + c * along f x w := by
  simp only [along, Finset.mul_sum, ← Finset.sum_add_distrib, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem patch (P : Factor) {x : P.Var → ℂ} (hx : x ∈ cone P) {j} (hj : x j = 1) : ∃ C : Patch P, ∃ t ∈ C.B, x = C.φ t := by
  classical
  let e : P.Var ≃ Option (Fin P.c) ⊕ Fin P.d := Fintype.equivOfCardEq (by simp; omega)
  obtain ⟨f, s, u, hf, hu, H⟩ := jacobian P hx hj e
  let Ψ (z : P.Var → ℂ) : P.Var → ℂ := fun a => aeval z (eqn f j s (e a))
  have cd : ContDiff ℂ ∞ Ψ := contDiff_pi.2 fun a => contDiff_aeval _
  have inj (z) (hz : aeval z u ≠ 0) (v : P.Var → ℂ) (h : ∀ i, along (eqn f j s i) z v = 0) : v = 0 :=
    Matrix.eq_zero_of_mulVec_eq_zero (H z hz).1 (funext fun a => h (e a))
  have der (z) (hz : aeval z u ≠ 0) : ∃ L : (P.Var → ℂ) ≃L[ℂ] P.Var → ℂ, HasFDerivAt Ψ (L : _ →L[ℂ] _) z := by
    have k := hasFDerivAt_pi.2 fun a => fderiv_eval (eqn f j s (e a)) z
    refine ⟨(LinearEquiv.ofInjectiveEndo (ContinuousLinearMap.toLinearMap (.pi fun a => ∑ b, aeval z (pderiv b (eqn f j s (e a))) • .proj b)) ?_).toContinuousLinearEquiv, by exact k⟩
    rw [injective_iff_map_eq_zero]
    intro v hv
    refine inj z hz v fun i => ?_
    simpa [along] using congrFun hv (e.symm i)
  obtain ⟨L, hL⟩ := der x hu
  obtain ⟨h, hh, xs⟩ : ∃ h : OpenPartialHomeomorph (P.Var → ℂ) (P.Var → ℂ), ⇑h = Ψ ∧ x ∈ h.source :=
    ⟨_, rfl, cd.contDiffAt.mem_toOpenPartialHomeomorph_source hL (by simp)⟩
  let ins (t : E P.d) : P.Var → ℂ := fun a => Sum.elim (fun o => o.elim 1 fun _ => 0) t (e a)
  have ci : ContDiff ℂ ∞ ins := contDiff_pi.2 fun a => by
    simp only [ins]
    rcases e a with o | k
    · exact contDiff_const
    · exact contDiff_apply ℂ ℂ k
  have oW : IsOpen {z : P.Var → ℂ | aeval z u ≠ 0} := isOpen_ne_fun (contDiff_aeval u).continuous continuous_const
  let B := ins ⁻¹' (h.target ∩ h.symm ⁻¹' {z | aeval z u ≠ 0})
  have oB : IsOpen B := (h.symm.isOpen_inter_preimage oW).preimage ci.continuous
  have sm (t) (ht : t ∈ B) : ContDiffAt ℂ ∞ (h.symm ∘ ins) t := by
    obtain ⟨L, hL⟩ := der _ ht.2
    exact (h.contDiffAt_symm ht.1 (hh ▸ hL) (hh ▸ cd.contDiffAt)).comp t ci.contDiffAt
  have val (t) (ht : t ∈ B) (i) : aeval (h.symm (ins t)) (eqn f j s i) = Sum.elim (fun o => o.elim 1 fun _ => 0) t i := by
    have := congrFun (h.right_inv ht.1) (e.symm i)
    rw [hh] at this
    simpa [Ψ, ins] using this
  have vj (t) (ht : t ∈ B) : h.symm (ins t) j = 1 := by simpa [eqn] using val t ht (.inl none)
  have vs (t) (ht : t ∈ B) (k) : h.symm (ins t) (s k) = t k := by simpa [eqn] using val t ht (.inr k)
  have vc (t) (ht : t ∈ B) : h.symm (ins t) ∈ cone P :=
    ⟨fun k => by simpa [k] using vj t ht, (H _ ht.2).2 fun i => val t ht (.inl (some i))⟩
  have onto (z) (hz : z ∈ cone P) (m : z ∈ h.source ∩ {z | aeval z u ≠ 0}) (zj : z j = 1) : z ∘ s ∈ B ∧ h.symm (ins (z ∘ s)) = z := by
    have : ins (z ∘ s) = h z := by
      rw [hh]
      ext a
      simp only [ins, Ψ]
      rcases e a with (_ | i) | k <;> simp [eqn, zj, hz.2 _ (hf _)]
    have k : h.symm (ins (z ∘ s)) = z := by rw [this, h.left_inv m.1]
    exact ⟨⟨this ▸ h.map_source m.1, by simpa [k] using m.2⟩, k⟩
  refine ⟨⟨j, s, B, h.source ∩ {z | aeval z u ≠ 0}, h.symm ∘ ins, ⟨oB, h.open_source.inter oW⟩, fun t ht => (sm t ht).contDiffWithinAt,
    fun t ht => ⟨vc t ht, ⟨h.map_target ht.1, ht.2⟩, vj t ht, funext (vs t ht)⟩, onto, fun t ht v => ?_⟩, x ∘ s, (onto x hx ⟨xs, hu⟩ hj).imp_right Eq.symm⟩
  have df := (sm t ht).differentiableAt (by simp)
  have near := oB.eventually_mem ht
  have back (w : E P.d) (c : ℂ) (g : MvPolynomial P.Var ℤ) (hg : g ∈ P.eqs) : along g ((h.symm ∘ ins) t) (fderiv ℂ (h.symm ∘ ins) t w + c • (h.symm ∘ ins) t) = 0 := by
    rw [along_add, along_self (x := (h.symm ∘ ins) t) (vc t ht) hg, along_comp df g (hasFDerivAt_const 0 t) (near.mono fun r hr => (vc r hr).2 g hg)]
    simp
  refine ⟨fun hv => ⟨v ∘ s - v j • t, v j, ?_⟩, by rintro ⟨w, c, rfl⟩; exact back w c⟩
  rw [← sub_eq_zero, sub_eq_add_neg, ← neg_one_smul ℂ]
  refine inj _ ht.2 _ ?_
  rintro ((_ | i) | k) <;> rw [along_add]
  · have := along_comp df (X j) (hasFDerivAt_const 1 t) (near.mono fun r hr => by simpa using vj r hr) (v ∘ s - v j • t)
    rw [along_X] at this
    simp only [eqn, Sum.elim_inl, Option.elim, along_X, Pi.add_apply, this]
    simp [vj t ht]
  · have := back (v ∘ s - v j • t) (v j) _ (hf i)
    have k := hv _ (hf i)
    simp only [Function.comp_apply] at this k
    simp only [eqn, Sum.elim_inl, Option.elim, Function.comp_apply, this, k]
    simp
  · have := along_comp df (X (s k)) (hasFDerivAt_apply k t) (near.mono fun r hr => by simpa using vs r hr k) (v ∘ s - v j • t)
    rw [along_X] at this
    simp only [eqn, Sum.elim_inr, along_X, Pi.add_apply, this]
    simp [vs t ht]
end PatchA

theorem s_patch : St_patch := fun P x hx => by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hx.1
  obtain ⟨C, t, ht, e⟩ := PatchA.patch P (PatchA.smul_mem hx (inv_ne_zero hj)) (j := j) (inv_mul_cancel₀ hj)
  exact ⟨C, t, ht, x j, by rw [← e, smul_inv_smul₀ hj]⟩

end GeneralLinearForms.KahlerHodge
