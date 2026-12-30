import Gln.AnabelianGeometry.TeichmullerForms.Theta.Holomorphic.RealForm
import Gln.AnabelianGeometry.TeichmullerForms.Theta.Holomorphic.OneVariable
import Gln.AnabelianGeometry.TeichmullerForms.Theta.Holomorphic.Fourier

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Theta.Holomorphic
open Filter Topology Nil Siegel Siegel.Theta

variable {p : ℕ} [Fact p.Prime] {U m : Type} [NormedAddCommGroup U] [NormedSpace ℚ_[p] U] [Fintype m]
  {ι : U →ₗ[ℚ_[p]] m ⊕ m → ℚ_[p]} {F : U → ℂ}

theorem IsSection.differentiableAt_weylReal_div (h : IsSection ι F) {L : ℂ →L[ℝ] m ⊕ m → ℝ}
    (hd : ∀ a b x, realForm ι (fun z => F (b + z)) x ≠ 0 → DifferentiableAt ℂ
      (fun t => realForm ι (fun z => F (a + z)) (x + L t) / realForm ι (fun z => F (b + z)) (x + L t)) 0)
    (a b : m ⊕ m → ℝ) (hb : realForm ι F b ≠ 0) :
    DifferentiableAt ℂ (fun t => weylReal a (realForm ι F) (L t) / weylReal b (realForm ι F) (L t)) 0 := by
  have := approach_neBot h.independent
  have hc (a) : Continuous fun t => weylReal a (realForm ι F) (L t) := by
    have := h.continuous_realForm
    unfold weylReal pairing; fun_prop
  have h0 : weylReal b (realForm ι F) (L 0) ≠ 0 := by simpa [weylReal, e_ne_zero]
  have hL (t) := (L.continuous.tendsto t).comp (tendsto_snd (f := approach ι a ×ˢ approach ι b))
  refine differentiableAt_of_tendsto (l := approach ι a ×ˢ approach ι b) (g := fun n t =>
    automorphy ι n.1 * realForm ι (fun z => F (n.1.1 + z)) (L t) /
      (automorphy ι n.2 * realForm ι (fun z => F (n.2.1 + z)) (L t))) ?_ ?_
  · filter_upwards [(h.tendsto_weylReal tendsto_fst.snd (hL 0)).eventually_ne h0] with ⟨n, t⟩ hn
    rw [← add_zero t, ← differentiableAt_comp_add_left]
    simp only [mul_div_mul_comm, map_add]
    exact (hd _ _ _ (right_ne_zero_of_mul hn)).const_mul _
  · filter_upwards [((hc b).tendsto 0).eventually_ne h0] with t ht
    exact ⟨(hc a).continuousAt.div (hc b).continuousAt ht,
      (h.tendsto_weylReal tendsto_fst.fst (hL t)).div (h.tendsto_weylReal tendsto_fst.snd (hL t)) ht⟩

theorem IsSection.isThetaFunction (h : IsSection ι F) (h0 : F ≠ 0) (he : ∀ y, F (-y) = F y)
    (K : Submodule ℂ (m ⊕ m → ℂ)) (hK : Fintype.card m ≤ Module.finrank ℂ K)
    (hd : ∀ n ∈ K, ∀ a b x, realForm ι (fun z => F (b + z)) x ≠ 0 → DifferentiableAt ℂ
      (fun t => realForm ι (fun z => F (a + z)) (x + line n t) / realForm ι (fun z => F (b + z)) (x + line n t)) 0)
    (hp : ∀ a b, ∃ N > (0 : ℕ), ∀ (k : m ⊕ m → ℤ) x,
      realForm ι (fun z => F (a + z)) (x + fun i => (N : ℝ) * k i) * realForm ι (fun z => F (b + z)) x =
        realForm ι (fun z => F (a + z)) x * realForm ι (fun z => F (b + z)) (x + fun i => (N : ℝ) * k i)) :
    IsThetaFunction ι F := by
  classical
  obtain ⟨c, hc, M, t, ht⟩ := h.exists_le_norm_realForm h0
  have key := exists_mem_thetaSpan (f := fun y => realForm ι fun z => F (y + z)) (o := 0) hK
    (fun y => (h.translate y).continuous_realForm)
    (fun y => (h.translate y).isNilsequence.bounded.imp fun _ => (h.translate y).norm_realForm_le)
  simp only [zero_add] at key
  obtain ⟨τ, hτ, hf, N, hN, hl⟩ := key (fun hf => h0 (h.eq_zero (hf ▸ h.hasRealForm))) (h.realForm_neg he)
    h.tendstoUniformly ⟨c, hc, Finset.univ.image t, by simpa using ht⟩
    (fun n hn y => (h.translate y).differentiableAt_weylReal_div fun a b => by
      simpa only [add_assoc] using hd n hn (y + a) (y + b)) hp
  exact ⟨τ, hτ, _, hf, h.hasRealForm, 2 * N, by omega, hl.of_dvd (dvd_mul_left ..), fun _ => h.eq_of_hasLevel hN hl⟩

end MainClauses.AnabelianReciprocity.Forms.Theta.Holomorphic
