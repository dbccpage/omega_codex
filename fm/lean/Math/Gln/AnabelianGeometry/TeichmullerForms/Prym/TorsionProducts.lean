import Gln.AnabelianGeometry.TeichmullerForms.Prym.Multiplication
import Gln.AnabelianGeometry.TeichmullerForms.Prym.Nonspecial
import Gln.AnabelianGeometry.TeichmullerForms.Prym.RiemannSurface
import Gln.AnabelianGeometry.TeichmullerForms.Prym.ThetaTorsion
import Gln.AbcConjecture.NumberFields.Torelli.Jacobian.Main

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Prym
open Rigidity Module Filter

namespace Jacobian
open Complex Topology AbcNumberFields.Torelli RiemannSurface
open scoped InnerProductSpace Real

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] {Λ : AddSubgroup W} {θ s s' : W → ℂ}
  {m d κ : W}

def thetaPair (θ : W → ℂ) (d y : W) : ℂ := θ (y - d) * θ (y + d)

theorem thetaPair_comm (hθ : Theta Λ θ) (d y : W) : thetaPair θ d y = thetaPair θ y d := by
  rw [thetaPair, thetaPair, ← neg_sub, hθ.2.2.2, add_comm]

theorem hol_thetaPair (θ : W → ℂ) (d : W) :
    hol 2 (thetaPair θ d) = fun y => exp (-(π * ⟪d, d⟫_ℂ)) * (hol 1 θ (y - d) * hol 1 θ (y + d)) := by
  ext y
  rw [hol_apply, hol_apply, hol_apply, mul_mul_mul_comm, ← exp_add, ← mul_assoc, ← exp_add]
  refine congrArg (exp · * _) ?_
  rw [inner_sub_sub_self, inner_add_add_self]
  push_cast
  ring

theorem thetaPair_mem (hθ : Theta Λ θ) (d : W) : thetaPair θ d ∈ secondOrderThetas Λ := by
  obtain ⟨χ, hχ⟩ := hθ.1
  refine ⟨fun l hl => ⟨by simp, fun y => ?_⟩, ?_⟩
  · have : exp (π * I * (1 : ℕ) * sy l (d + y)) =
        exp (π * I * (2 : ℕ) * sy l y) * exp (π * I * (1 : ℕ) * sy l (d - (y + l))) := by
      have : (⟪l, l⟫_ℂ).im = 0 := inner_self_im (𝕜 := ℂ) l
      simp only [← exp_add, sy, inner_add_right, inner_sub_right, add_im, sub_im, this]
      congr 1
      push_cast
      ring
    rw [thetaPair_comm hθ d, thetaPair_comm hθ d, thetaPair, thetaPair, ← add_assoc, (hχ l hl).2,
      show d - y = d - (y + l) + l by abel, (hχ l hl).2, this, Pi.one_apply]
    ring
  · have := hol_iff.1 hθ.2.1
    rw [hol_iff, hol_thetaPair]
    fun_prop

theorem continuous_of_hol {n : ℕ} (hs : Hol n s) : Continuous s :=
  (hs.continuous.div (g := fun z => exp (π * n * (‖z‖ ^ 2 : ℝ) / 2)) (by fun_prop) fun _ => exp_ne_zero _).congr
    fun _ => mul_div_cancel_left₀ _ (exp_ne_zero _)

variable [FiniteDimensional ℂ W]

theorem zeros_thetaPair {c : Curve Λ} (hθ : Theta Λ θ) {Z Z' : Multiset c.C} (hZ : c.Zeros 1 θ (m + d) Z)
    (hZ' : c.Zeros 1 θ (m - d) Z') : c.Zeros 2 (thetaPair θ d) m (Z + Z') := fun P => by
  classical
  have an (e : W) : AnalyticAt ℂ (fun z => hol 1 θ (c.lf P z - e)) (c.pt P) :=
    (hθ.level.analytic _).fun_comp ((c.an P).fun_sub analyticAt_const)
  simp only [hol_thetaPair, sub_sub, sub_add]
  refine (analyticOrderAt_mul analyticAt_const ((an (m + d)).mul (an (m - d)))).trans ?_
  rw [analyticOrderAt_mul (an _) (an _), hZ P, hZ' P, analyticAt_const.analyticOrderAt_eq_zero.2 (exp_ne_zero _)]
  simp

variable [DiscreteTopology Λ]

theorem continuousAt_ratio {c : Curve Λ} (hs : s ∈ secondOrderThetas Λ) (hs' : s' ∈ secondOrderThetas Λ)
    {P : c.C} (h : s' (c.x P - m) ≠ 0) : ContinuousAt (fun Q => s (c.x Q - m) / s' (c.x Q - m)) P := by
  have e := c.curve_chartCoeff_periodic (f := fun y => s (y - m) / s' (y - m)) (fun l hl y => by
    rw [add_sub_right_comm, (hs.1 l hl).2, (hs'.1 l hl).2, mul_div_mul_left _ _ (by simp)]) P
  have lf := (c.an P).continuousAt.tendsto.sub_const m
  rw [Surf.chartCoeff_type_zero_zero] at e
  rw [ContinuousAt, ← Surf.map_loc_nhds, tendsto_map'_iff]
  exact ((((continuous_of_hol hs.2).tendsto _).comp lf).div
    (((continuous_of_hol hs'.2).tendsto _).comp lf) h).congr' e.symm

theorem abelJacobi_sub₂ (c : Curve Λ) (D E : c.C →₀ ℤ) : c.aj (D - E) = c.aj D - c.aj E :=
  (AddMonoidHom.mk' c.aj c.curve_abelJacobi_add).map_sub D E

theorem abelJacobi_nsmul (c : Curve Λ) (n : ℕ) (D : c.C →₀ ℤ) : c.aj (n • D) = n • c.aj D :=
  map_nsmul (AddMonoidHom.mk' c.aj c.curve_abelJacobi_add) n D

theorem exists_abelJacobi (S : Surf) : ∃ (Λ : AddSubgroup (EuclideanSpace ℂ (Fin S.genus))) (j : S.Map Λ),
    Principal Λ ∧ j.curve.Minimal := by
  have := Abel.done.final S
  generalize S.genus = g at this ⊢
  obtain ⟨Λ, c, hΛ, rfl, hc⟩ := this
  exact ⟨Λ, c.toMap, hΛ, hc⟩

variable {F : Type} [Field F] [Algebra ℂ F] [IsFunctionField ℂ F] {j : (surface F).Map Λ}

theorem IsNonspecial.exists_zeros {D : Divisor ℂ F} (hD : IsNonspecial D) (hθ : Theta Λ θ)
    (hc : j.curve.Minimal) (abel : j.curve.Abel) (dim : finrank ℂ W = genus ℂ F) :
    ∃ (Z : Multiset (Place ℂ F)) (e : W), divisorOfMultiset Z = D ∧ j.curve.Zeros 1 θ e Z := by
  classical
  obtain ⟨Z, rfl⟩ := exists_multisetDivisor.2 hD.nonneg
  obtain ⟨κ, hκ⟩ := Curve.exists_riemannConstant hθ.level hc
  have rigid (T : Multiset (Place ℂ F)) (card : T.card = finrank ℂ W)
      (sum : j.curve.sum T - j.curve.sum Z ∈ Λ) : T = Z := by
    obtain ⟨f, hf, e⟩ := exists_isDiv_iff.1 ((abel (divisorOfMultiset T - divisorOfMultiset Z)
      (by rw [map_sub, hD.degree_eq, multisetDivisor_degree, card, dim, sub_self])).2
      (by rwa [abelJacobi_sub₂, j.curve.curve_abelJacobi_divisorOfMultiset, j.curve.curve_abelJacobi_divisorOfMultiset]))
    refine multisetDivisor_injective (sub_eq_zero.1 (e.symm.trans (principalDivisor_eq_zero hD.nonneg hD.finrank_eq.le ?_)))
    rw [mem_sections_iff_nonneg hf, e, sub_add_cancel]
    exact exists_multisetDivisor.1 ⟨T, rfl⟩
  obtain ⟨P, hP⟩ := Z.toFinset.exists_notMem
  obtain ⟨T, hT⟩ := (j.curve.exists_zeros hθ.level (j.curve.sum Z + κ)).2 ⟨P, fun h => by
    obtain ⟨T, card, sum⟩ := (hκ.theta _).1 h
    obtain rfl := rigid (P ::ₘ T) (by simpa) (by
      convert sum using 1
      simp only [Curve.sum, Multiset.map_cons, Multiset.sum_cons]
      abel)
    simp at hP⟩
  exact ⟨T, _, by rw [rigid T (by simpa using card_zeros hc hθ.level hT) (by simpa using hκ.zeros _ _ hT)], hT⟩

theorem exists_moved (hθ : Theta Λ θ) (hs : s ∈ secondOrderThetas Λ) {T : Multiset (Place ℂ F)}
    (hT : j.curve.Zeros 2 s m T) {q : F} (hq : q ≠ 0) (d : W) : ∃ r : F,
      (∀ᶠ v : Place ℂ F in cofinite,
        v.eval r = v.eval q * (thetaPair θ d (j.curve.x v - m) / s (j.curve.x v - m))) ∧
      (r ≠ 0 → ∃ Z Z' : Multiset (Place ℂ F), j.curve.Zeros 1 θ (m + d) Z ∧
        principalDivisor ℂ r = principalDivisor ℂ q + (divisorOfMultiset (Z + Z') - divisorOfMultiset T)) := by
  by_cases! h : ∀ v : Place ℂ F, thetaPair θ d (j.curve.x v - m) = 0
  · exact ⟨0, by simp [h]⟩
  obtain ⟨v, hv⟩ := h
  rw [thetaPair, sub_sub, sub_add, mul_ne_zero_iff] at hv
  obtain ⟨Z, hZ⟩ := (j.curve.exists_zeros hθ.level _).2 ⟨v, hv.1⟩
  obtain ⟨Z', hZ'⟩ := (j.curve.exists_zeros hθ.level _).2 ⟨v, hv.2⟩
  have ratio := (zeros_thetaPair hθ hZ hZ').div (thetaPair_mem hθ d).1 hs.1 (thetaPair_mem hθ d).2 hs.2 hT
  have div := (isDiv_eval hq).mul ratio
  rw [add_zero] at div
  obtain ⟨r, -, e, hr⟩ := exists_eval_eq_of_isDiv div
  exact ⟨r, hr, fun _ => ⟨Z, Z', hZ, e⟩⟩

theorem sections_le_of_roots (hg : 2 ≤ genus ℂ F) {n : ℕ} (hn : 2 * genus ℂ F < n ^ 2) {x : F}
    (hx : Transcendental ℂ x) {D₀ : Divisor ℂ F} (h₀ : D₀.degree = 0) {N : Submodule ℂ F}
    (hN : ∀ D, (∃ f : F, n • D = D₀ + principalDivisor ℂ f) →
      sections (canonicalDivisor ℂ x + D) * sections (canonicalDivisor ℂ x - D) ≤ N) :
    sections (2 • canonicalDivisor ℂ x) ≤ N := by
  by_contra H
  obtain ⟨q, out, E, E', _, _, hE, hE', deg, h₁, h₂, div⟩ := exists_notMem_two_isNonspecial hg hx H
  have degK := degree_canonicalDivisor hx
  generalize canonicalDivisor ℂ x = K at *
  obtain ⟨μ, hq, hμ⟩ := N.exists_le_ker_of_notMem out
  obtain ⟨Λ, j, hΛ, hc⟩ := exists_abelJacobi (surface F)
  have dim := (finrank_euclideanSpace_fin (𝕜 := ℂ)).trans (genus_surface F)
  have := hΛ.1
  have := nontrivial_of_finrank_pos (dim.symm.le.trans_lt' (by omega))
  obtain ⟨θ, hθ⟩ := hasTheta _ Λ hΛ
  obtain ⟨κ, hκ⟩ := Curve.exists_riemannConstant hθ.level hc
  have abel := (hc.theory hθ.level).abel
  obtain ⟨Z₁, e₁, rfl, hZ₁⟩ := h₁.exists_zeros hθ hc abel dim
  obtain ⟨Z₂, e₂, rfl, hZ₂⟩ := h₂.exists_zeros hθ hc abel dim
  obtain ⟨m, d₀, rfl, rfl⟩ : ∃ m d₀, e₁ = m + d₀ ∧ e₂ = m - d₀ :=
    ⟨(2⁻¹ : ℂ) • (e₁ + e₂), (2⁻¹ : ℂ) • (e₁ - e₂), by module, by module⟩
  have ne : ∀ᶠ v : Place ℂ F in cofinite, thetaPair θ d₀ (j.curve.x v - m) ≠ 0 := by
    filter_upwards [Z₁.finite_toSet.eventually_cofinite_notMem, Z₂.finite_toSet.eventually_cofinite_notMem]
      with v h₁ h₂
    rw [thetaPair, sub_sub, sub_add]
    exact mul_ne_zero (mt (hZ₁.mem_iff hθ.level v).2 h₁) (mt (hZ₂.mem_iff hθ.level v).2 h₂)
  choose r val hr using exists_moved hθ (thetaPair_mem hθ d₀) (zeros_thetaPair hθ hZ₁ hZ₂)
    (ne_of_mem_of_not_mem N.zero_mem out).symm
  have mem (d) : r d ∈ sections (2 • K) ∧
      (n • d - (j.curve.aj D₀ - n • (j.curve.aj E - j.curve.aj K + m - κ)) ∈ Λ → r d ∈ N) := by
    by_cases r₀ : r d = 0
    · simp [r₀]
    obtain ⟨Z, Z', hZ, e⟩ := hr d r₀
    have one : 1 ∈ sections (K + (E + divisorOfMultiset Z - K)) :=
      one_mem_sections ((add_nonneg hE (exists_multisetDivisor.1 ⟨Z, rfl⟩)).trans_eq (by abel))
    have two : r d ∈ sections (K - (E + divisorOfMultiset Z - K)) :=
      (mem_sections_iff_nonneg r₀).2 ((add_nonneg hE' (exists_multisetDivisor.1 ⟨Z', rfl⟩)).trans_eq (by
        rw [e, eq_sub_of_add_eq div, multisetDivisor_add, multisetDivisor_add]
        abel))
    refine ⟨by simpa only [add_add_sub_cancel, one_mul, two_nsmul] using mul_mem_sections one two, fun hd => ?_⟩
    have zero : (E + divisorOfMultiset Z - K).degree = 0 := by
      rw [map_sub, map_add, multisetDivisor_degree, card_zeros hc hθ.level hZ, dim]
      omega
    obtain ⟨f, -, hf⟩ := exists_isDiv_iff.1 ((abel (n • (E + divisorOfMultiset Z - K) - D₀)
      (by rw [map_sub, map_nsmul, zero, h₀]; simp)).2 (by
        convert add_mem hd (nsmul_mem (hκ.zeros _ _ hZ) n) using 1
        rw [abelJacobi_sub₂, abelJacobi_nsmul, abelJacobi_sub₂, j.curve.curve_abelJacobi_add, j.curve.curve_abelJacobi_divisorOfMultiset]
        module))
    exact one_mul (r d) ▸ hN _ ⟨f, by rw [hf, add_sub_cancel]⟩ (Submodule.mul_mem_mul one two)
  have theta : (fun d => μ (r d)) ∈ secondOrderThetas Λ := by
    refine comp_mem_of_eventually_eval_mem (fun d => (mem d).1) ?_ μ
    filter_upwards [ne, eventually_cofinite_mem ℂ q] with v hv qm rm
    convert Submodule.smul_mem _ (v.eval q / thetaPair θ d₀ (j.curve.x v - m))
      (thetaPair_mem hθ (j.curve.x v - m)) with d
    rw [Pi.smul_apply, smul_eq_mul, ← thetaPair_comm hθ d, mul_comm_div]
    exact tendsto_nhds_unique_of_frequently_eq (continuousAt_eval (rm d)) ((continuousAt_eval qm).mul
      (continuousAt_ratio (c := j.curve) (thetaPair_mem hθ d) (thetaPair_mem hθ d₀) hv))
      (((val d).filter_mono (nhdsNE_le_cofinite v)).frequently.filter_mono nhdsWithin_le_nhds)
  have : r d₀ = q := eq_of_frequently_eval_eq ((ne.and (val d₀)).mono fun v h => by
    rw [h.2, div_self h.1, mul_one]).frequently
  exact hq (this ▸ congrFun (eq_zero_of_vanishes_on_torsion hΛ hc (dim.symm ▸ hn) theta
    fun d hd => hμ ((mem d).2 hd)) d₀)

end Jacobian

theorem eventually_sections_le_iSup (g : ℕ) (hg : 2 ≤ g) : ∀ᶠ n : ℕ in atTop,
    ∀ (F : Type) [Field F] [Algebra ℂ F] [IsFunctionField ℂ F], genus ℂ F = g →
      ∀ x : F, Transcendental ℂ x → ∀ D₀ : Divisor ℂ F, D₀.degree = 0 →
        sections (2 • canonicalDivisor ℂ x) ≤
          ⨆ (D : Divisor ℂ F) (_ : ∃ f : F, n • D = D₀ + principalDivisor ℂ f),
            sections (canonicalDivisor ℂ x + D) * sections (canonicalDivisor ℂ x - D) := by
  filter_upwards [eventually_gt_atTop g]
  rintro n hn F _ _ _ rfl x hx D₀ h₀
  exact Jacobian.sections_le_of_roots hg (n := n) (by nlinarith) hx h₀ fun D hD => le_iSup₂_of_le D hD le_rfl

end MainClauses.AnabelianReciprocity.Forms.Prym
