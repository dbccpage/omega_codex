import Gln.ArtinConjecture.GaloisFields.LFunctions.AsaiSeriesBounds.Statement
set_option autoImplicit false
open NumberField Complex Filter Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.a12_s3a
open ArtinGalois.AsaiFamilyMasses ArtinGalois.PW ArtinGalois.AW DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW.Places

theorem condGe : ArtinGaloisProofs.a12_s3a.CondGe := by
  intro k _ _ k' L K _ _ hS T π
  show 1 ≤ ArtinGalois.AutomorphicAnalyticInputs.cond π.out.1
  unfold ArtinGalois.AutomorphicAnalyticInputs.cond
  apply one_le_mul_of_one_le_of_one_le
  · apply finprod_induction (fun x : ℝ => 1 ≤ x) le_rfl (fun x y hx hy => one_le_mul_of_one_le_of_one_le hx hy)
    intro v
    apply one_le_pow₀
    show (1 : ℝ) ≤ (Ideal.absNorm v.asIdeal : ℝ)
    have : Ideal.absNorm v.asIdeal ≠ 0 := by
      rw [_root_.Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
  · apply Finset.prod_induction _ (fun x : ℝ => 1 ≤ x) (fun x y hx hy => one_le_mul_of_one_le_of_one_le hx hy) le_rfl
    intro τ _
    apply Multiset.prod_induction (fun x : ℝ => 1 ≤ x) _ (fun x y hx hy => one_le_mul_of_one_le_of_one_le hx hy) le_rfl
    intro x hx
    obtain ⟨z, -, rfl⟩ := Multiset.mem_map.mp hx
    linarith [norm_nonneg z]

section bar
variable {B : Places}
theorem place_conjugate_prime (p : B.P) : pl (bar p) = pl p := by
  unfold pl bar; by_cases h : B.split p.1.1 <;> simp [h]
theorem deg_bar (p : B.P) : deg (bar p) = deg p := by
  unfold deg bar; by_cases h : B.split p.1.1 <;> simp [h]
theorem primeNorm_conjugate_prime (p : B.P) : nm (bar p) = nm p := by
  unfold nm; rw [place_conjugate_prime, deg_bar]
theorem bar_bar (p : B.P) : bar (bar p) = p := by
  rcases p with ⟨⟨v, s, m⟩, hp⟩
  apply Subtype.ext
  by_cases h : B.split v <;> simp [bar, h]
end bar

theorem asaiProduct_mul_asaiProduct_neg {B : Base} (a : B.P → ℂ) : Apm 1 a * Apm (-1) a = exp (pr a a) := by
  unfold Apm; rw [← Complex.exp_add]; congr 1; simp; ring

theorem pairing_shift_off_self {B : Base} (S : Finset B.V) (x : B.P → ℂ) (hq : ∀ p : B.P, (nm p : ℂ) ≠ 0) (u : ℂ) :
    pr (sh (off S x) u) (sh (off S x) u) = pr (sh (off S x) (2 * u)) (st (off S (st x))) := by
  unfold pr
  apply tsum_congr
  intro p
  simp only [sh, st, off, bar_bar, place_conjugate_prime, primeNorm_conjugate_prime]
  have e : (nm p : ℂ) ^ (-u) * (nm p : ℂ) ^ (-u) = (nm p : ℂ) ^ (-(2 * u)) := by
    rw [← Complex.cpow_add _ _ (hq p)]; ring_nf
  by_cases h : pl p ∈ S
  · simp [h]
  · simp only [h, if_false, Complex.conj_conj]
    rw [← e]; ring

set_option maxHeartbeats 800000 in
theorem nz : ArtinGaloisProofs.a12_s3a.AsaiNonvanishingHalfPlane := by
  intro ha r k _ _ k' L K _ _ hS T gc hb Tw n c π hπ w hw
  have hb41 := (ha.b41 k k' L K hS T gc hb).2 π
  obtain ⟨Cd, hCd⟩ := ha.l1 k k' L K hS T gc hb (r + 1)
  obtain ⟨K₁, hK₁⟩ := hCd Tw n 1 le_rfl
  obtain ⟨g, hg, -⟩ := hK₁ π (conjugateDualForm π) (le_of_eq hπ) (by rw [hb41.2.1]; exact le_of_eq hπ)
  have hAsC : ∀ c : ℤˣ, AnalyticOnNhd ℂ (AsC (W0 T Tw n gc) c π)
        {u | -1 / (((base T).rank π : ℝ) ^ 2 + 1) < u.re} ∧
      ∀ u : ℂ, 1 / 2 < u.re → AsC (W0 T Tw n gc) c π u = u * Apm c (sh ((W0 T Tw n gc).dat π) u) := by
    intro c
    have h := (ha.as k k' L K hS T gc hb Tw n c π).1
    have e : AsC (W0 T Tw n gc) c π = h.choose := by unfold AsC; rw [dif_pos h]
    rw [e]; exact h.choose_spec
  have hq : ∀ p : (base T).P, (nm p : ℂ) ≠ 0 := by
    intro p
    have h2 := (ha.pl k).1 (pl p)
    have : nm p ≠ 0 := by
      unfold nm; apply pow_ne_zero; intro h0; change (places k).q (pl p) = 0 at h0; omega
    exact_mod_cast this
  set U : Set ℂ := {u : ℂ | 0 < u.re} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hUc : IsPreconnected U := (convex_halfSpace_re_gt 0).isPreconnected
  have hsub : U ⊆ {u | -1 / (((base T).rank π : ℝ) ^ 2 + 1) < u.re} := by
    intro u hu
    have : -1 / (((base T).rank π : ℝ) ^ 2 + 1) < 0 := div_neg_of_neg_of_pos (by norm_num) (by positivity)
    show _ < u.re
    have hu' : 0 < u.re := hu
    linarith
  set δ : ℂ → ℂ := fun z => @ite ℂ (π = conjugateDualForm π) (Classical.propDecidable _) z 1 with hδ
  have hδ0 : ∀ u ∈ U, δ (2 * u) ≠ 0 := by
    intro u hu
    simp only [hδ]
    split_ifs
    · intro h0; have := congrArg Complex.re h0; simp at this; have hu' : 0 < u.re := hu; linarith
    · exact one_ne_zero
  have hδd : DifferentiableOn ℂ (fun u => δ (2 * u)) U := by
    simp only [hδ]; split_ifs
    · exact (differentiableOn_const 2).mul differentiableOn_id
    · exact differentiableOn_const 1
  set F₁ : ℂ → ℂ := fun u => AsC (W0 T Tw n gc) 1 π u * AsC (W0 T Tw n gc) (-1) π u with hF₁
  set F₂ : ℂ → ℂ := fun u => u ^ 2 * g (2 * u) / δ (2 * u) with hF₂
  have hA₁ : AnalyticOnNhd ℂ F₁ U := ((hAsC 1).1.mono hsub).mul ((hAsC (-1)).1.mono hsub)
  have hA₂ : AnalyticOnNhd ℂ F₂ U := by
    apply DifferentiableOn.analyticOnNhd _ hUo
    apply DifferentiableOn.div _ hδd hδ0
    exact (differentiableOn_id.pow 2).mul (hg.1.comp_differentiableOn ((differentiableOn_const 2).mul differentiableOn_id))
  have hagree : ∀ u : ℂ, 1 / 2 < u.re → F₁ u = F₂ u := by
    intro u hu
    simp only [hF₁, hF₂]
    rw [(hAsC 1).2 u hu, (hAsC (-1)).2 u hu]
    have hu0 : u ∈ U := show 0 < u.re by linarith
    have h2 : 0 < (2 * u).re := by simp; linarith
    rw [hg.2 (2 * u) h2]
    have hd : δ (2 * u) ≠ 0 := hδ0 u hu0
    have e1 : u * Apm 1 (sh ((W0 T Tw n gc).dat π) u) * (u * Apm (-1) (sh ((W0 T Tw n gc).dat π) u)) =
        u ^ 2 * exp (pr (sh ((W0 T Tw n gc).dat π) u) (sh ((W0 T Tw n gc).dat π) u)) := by
      rw [← asaiProduct_mul_asaiProduct_neg]; ring
    rw [e1]
    have e2 : ((W0 T Tw n gc).dat (conjugateDualForm π)) = off (W0 T Tw n gc).S (st ((base T).dat π)) := by
      show off _ ((base T).dat (conjugateDualForm π)) = _
      rw [hb41.2.2.2]
    have e3 : (W0 T Tw n gc).dat π = off (W0 T Tw n gc).S ((base T).dat π) := rfl
    rw [e2, e3, pairing_shift_off_self _ _ hq u]
    change _ = u ^ 2 * (δ (2 * u) * D _ _) / δ (2 * u)
    unfold D
    rw [mul_comm (δ (2 * u)) _, ← mul_assoc, mul_div_assoc, div_self hd, mul_one]
  have hev : F₁ =ᶠ[𝓝 1] F₂ := by
    have : {u : ℂ | 1 / 2 < u.re} ∈ 𝓝 (1 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp; norm_num)
    exact Filter.eventually_of_mem this (fun u hu => hagree u hu)
  have heq := hA₁.eqOn_of_preconnected_of_eventuallyEq hA₂ hUc (show (0 : ℝ) < (1 : ℂ).re by simp) hev
  have hwU : w ∈ U := hw
  have hF₂w : F₂ w ≠ 0 := by
    simp only [hF₂]
    have hw0 : w ≠ 0 := by intro h0; rw [h0] at hw; simp at hw
    have h2 : 0 < (2 * w).re := by simp; linarith
    rw [hg.2 (2 * w) h2]
    apply div_ne_zero _ (hδ0 w hwU)
    exact mul_ne_zero (pow_ne_zero 2 hw0) (mul_ne_zero (show δ (2 * w) ≠ 0 from hδ0 w hwU) (Complex.exp_ne_zero _))
  have hF₁w : F₁ w ≠ 0 := by rw [heq hwU]; exact hF₂w
  simp only [hF₁] at hF₁w
  rcases Int.units_eq_one_or c with hc | hc
  · rw [hc]; exact left_ne_zero_of_mul hF₁w
  · rw [hc]; exact right_ne_zero_of_mul hF₁w

end ArtinGaloisProofs.a12_s3a
