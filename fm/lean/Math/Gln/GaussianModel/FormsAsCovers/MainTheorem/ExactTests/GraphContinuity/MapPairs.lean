import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.GraphContinuity.PointPairs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.PointsToVarieties

noncomputable section
namespace FormsAsCovers.Summit.Exact.Steady
open Filter Topology Finset FormsAsCovers.Near FormsAsCovers.Near.Arch FormsAsCovers.Tests FormsAsCovers.Tests.Space FormsAsCovers.Tests.Sheaves
open FormsAsCovers.Infinity.Norm (Setup)
open FormsAsCovers.Near.Copy (whole)
open Grand.Limit (Divisors IsConvex)
open MvPolynomial (X rename)
variable {P Y : Type} [Divisors P] [Divisors Y] {κ : TheoryConstantsCost} {d : ℕ} {a b c R : ℝ} {𝓣 : Filter (Sheaves Y)} {U : Ultrafilter Y} {z S : Y → ℝ} {θ ξ : Tests.Poly Y}

variable (𝓣 z S U θ a) in
def Weak : Prop := ∀ ε > 0, ∃ E ∈ (whole Y).Div, z ≤ᶠ[U] E ∧ ∀ᶠ T in 𝓣, ∀ c χ, T.IsTest (T.LiesOn S) c χ → T.IsTest (T.LiesOn (S ⊓ E)) ((a + ε) * c) (T.op θ χ)

theorem Weak.add (h : Weak a 𝓣 U z S θ) (k : Weak b 𝓣 U z S ξ) (le : a + b ≤ c) : Weak c 𝓣 U z S (θ + ξ) := fun ε p => by
  obtain ⟨⟨E, d, l, h⟩, G, e, m, k⟩ := And.intro (h _ (half_pos p)) (k _ (half_pos p))
  refine ⟨E ⊓ G, inf_div d e, (l.and m).mono fun _ => le_min_iff.2, (h.and k).mono fun T h c χ t => ?_⟩
  rw [map_add]
  exact (((h.1 c χ t).mono fun _ on => on.mono fun _ _ => min_le_min_left _ (min_le_left ..)).add
    ((h.2 c χ t).mono fun _ on => on.mono fun _ _ => min_le_min_left _ (min_le_right ..))).of_le (by nlinarith [t.nonneg])

theorem Weak.mul (h : Weak a 𝓣 U z S θ) (pb : 0 ≤ b) (k : ∀ᶠ T in 𝓣, ∀ c χ, T.IsTest (T.LiesOn S) c χ → T.IsTest (T.LiesOn S) (b * c) (T.op ξ χ)) :
    Weak (b * a) 𝓣 U z S (ξ * θ) := fun ε p => (h (ε / (b + 1)) (by positivity)).imp fun _ => .imp_right <| .imp_right fun h => (h.and k).mono fun T h c χ t => by
  rw [mul_comm ξ, op_mul]
  refine (h.1 _ _ (h.2 c χ t)).of_le (le_of_eq_of_le (b := (b * a + b / (b + 1) * ε) * c) (by ring) ?_)
  have := t.nonneg
  grw [div_le_one_of_le₀ (lt_add_one b).le (by positivity), one_mul]

theorem weak_null {E} (dS : S ∈ (whole Y).Div) (rich : 𝓣 ≤ (whole Y).rich) (d : E ∈ (whole Y).Div) (le : z ≤ᶠ[U] E) (n : θ ∈ (whole Y).null (S ⊓ E)) : Weak 0 𝓣 U z S θ :=
  fun ε p => ⟨E, d, le, ((eventually_null n (inf_div dS d)).filter_mono rich).mono fun T n c χ t => by
    replace t := t.mono (Q' := T.LiesOn (S ⊓ E)) fun _ on => on.mono fun _ _ => min_le_left ..
    have := t.nonneg
    exact ⟨(thick_liesOn _).additive_op t.1 _, by positivity, fun {M} on => by have := T.mass_nonneg M; rw [n t on, abs_zero]; positivity⟩⟩

variable {F : Setup (whole (Inert P))} {ρ σ : Y → P} {Q : P → ℝ}

variable (R ρ) in
def back : Tests.Poly (Inert P) →ₐ[ℝ] Tests.Poly Y := rename fun u => R⁻¹ • u ∘ Inert.of ∘ ρ

variable (dim : F.C = κ.C) (pR : 0 < R) (dQ : Q ∈ (whole P).Div) (low : ∀ p, 0 < Q p → Q p ≤ F.z (.of p)) (rich : 𝓣 ≤ (whole Y).rich)
include dim pR dQ low

include rich in
theorem of_bound (s : Pulls ρ) (above : ∀ᶠ T in 𝓣, Fit κ T ∧ R • T.H - (F.H ∘ Inert.of) ∘ ρ ∈ T.Nef) {θ Ω E} (mem : θ ∈ F.polys) (h : F.Bound Ω θ a) (d : E ∈ (whole _).Div)
    (sub : ∀ p, 0 < F.z p → 0 < E p → p ∈ Ω) :
    ∀ᶠ T in 𝓣, ∀ c χ, T.IsTest (T.LiesOn (Q ∘ ρ)) c χ → T.IsTest (T.LiesOn (Q ∘ ρ ⊓ E ∘ Inert.of ∘ ρ)) (a * c) (T.op (back R ρ θ) χ) := by
  have := h.2 _ (inf_div (Pulls.out.div dQ) d) fun x q =>
    have le := (low _ (lt_min_iff.1 q).1).trans_eq (congrFun (inert_div F.dom.div) x)
    ⟨(min_le_left ..).trans le, sub x ((lt_min_iff.1 q).1.trans_le le) (lt_min_iff.1 q).2⟩
  filter_upwards [above, rich (s.rich ((eventually_inf_principal.1 this).and (eventually_div F.dom.div)))] with T ⟨fit, nef⟩ all c χ t
  let p := Push.inert T ρ (inv_pos.2 pR)
  have map {u : Inert P → ℝ} (d : u ∈ (whole (Inert P)).Div) : p.map u = R⁻¹ • u ∘ Inert.of ∘ ρ := congrArg p.map (inert_div d).symm
  obtain ⟨all, z⟩ := all _ (inv_pos.2 pR)
  have fits : F.Fits p.sheaves := ⟨fit.rules.const.trans dim.symm, by
    change p.map (F.R • p.H - F.H) ∈ T.Nef
    rw [map_sub, map_smul, p.map_H, map (u := F.H) (Space.mem_div (Y := whole (Inert P)) F.convex)]
    convert add_mem (T.Nef.smul_mem (inv_pos.2 pR).le nef) (T.Nef.smul_mem (sub_nonneg.2 F.one_le) T.nef) using 1
    ext y; show F.R * T.H y - R⁻¹ * F.H (.of (ρ y)) = R⁻¹ * (R * T.H y - F.H (.of (ρ y))) + (F.R - 1) * T.H y
    linear_combination -T.H y * inv_mul_cancel₀ pR.ne', ((p.fit_directImage fit).thick ⟨z, F.nonneg⟩).1⟩
  have := Push.isTest.1 (all fits c χ (Push.isTest.2 (t.mono fun _ h => by rw [Push.liesOn_comp] at h; exact h.mono fun _ _ => min_le_left ..)))
  rwa [Push.liesOn_comp, ← inert_div d, Push.op_eq, show rename p.map θ = back R ρ θ from
    MvPolynomial.hom_congr_vars (f₁ := (rename _).toRingHom) (f₂ := (rename _).toRingHom) (by ext1; simp)
      (fun u i _ => by simp [map (Setup.tame_div (MvPolynomial.mem_supported.1 mem i))]) rfl] at this

variable (r : Pulls ρ) (s : Pulls σ) (ez : ∀ y, F.z (.of (σ y)) = F.z (.of (ρ y))) (eQ : Q ∘ σ = Q ∘ ρ)
include r s ez eQ

include rich in
theorem exists_twin (above : ∀ᶠ T in 𝓣, Fit κ T ∧ R • T.H - (F.H ∘ Inert.of) ∘ ρ ∈ T.Nef ∧ R • T.H - (F.H ∘ Inert.of) ∘ σ ∈ T.Nef) (pos : ∀ᶠ y in U, 0 < F.z (.of (ρ y))) :
    ∃ B : Twin F U (Inert.of ∘ ρ) (Inert.of ∘ σ), B.Close = fun θ ξ a => Weak a 𝓣 U (F.z ∘ Inert.of ∘ ρ) (Q ∘ ρ) (back R ρ θ - back R σ ξ) := by
  have one {ρ} (r : Pulls ρ) (above : ∀ᶠ T in 𝓣, Fit κ T ∧ R • T.H - (F.H ∘ Inert.of) ∘ ρ ∈ T.Nef) {θ} (mem : θ ∈ F.polys) :
      Weak ‖F.cls (F.near F.z (U.map (Inert.of ∘ ρ))) θ‖ 𝓣 U (F.z ∘ Inert.of ∘ ρ) (Q ∘ ρ) (back R ρ θ) := fun ε p =>
    let ⟨_, ⟨E, d, le, sub⟩, bound⟩ := Setup.exists_of_norm (l := F.near F.z (U.map (Inert.of ∘ ρ))) mem (lt_add_of_pos_right _ p)
    ⟨_, (Pulls.of.comp r).div d, le, of_bound dim pR dQ low rich r above mem bound d fun p z => sub p z z⟩
  have smul {a z θ} (c : ℝ) (h : Weak a 𝓣 U z (Q ∘ ρ) θ) : Weak (|c| * a) 𝓣 U z (Q ∘ ρ) (c • θ) := smul_one_mul c θ ▸
    h.mul (abs_nonneg c) (.of_forall fun T _ _ t => by simpa using t.smul c)
  refine ⟨⟨ez, pos, _, fun h k le => ?_, fun c h => ?_, fun mem => ?_, fun mem => ?_, fun {θ ξ a c u} p dom e h => ?_, ?_⟩, rfl⟩
  · rw [map_add (back R ρ), map_add (back R σ), add_sub_add_comm]; exact Weak.add h k le
  · rw [map_smul (back R ρ), map_smul (back R σ), ← smul_sub]; exact smul c h
  · rw [map_zero (back R σ), sub_zero]; exact one r (above.mono fun _ h => ⟨h.1, h.2.1⟩) mem
  · have := smul (-1) (eQ ▸ one s (above.mono fun _ h => ⟨h.1, h.2.2⟩) mem)
    rwa [show F.z ∘ Inert.of ∘ σ = F.z ∘ Inert.of ∘ ρ from funext ez, neg_one_smul, abs_neg, abs_one, one_mul, ← zero_sub, ← map_zero (back R ρ)] at this
  · rw [map_mul, map_mul, show back R σ (X u) = back R ρ (X u) by simp only [back, MvPolynomial.rename_X, e], ← mul_sub]
    refine Weak.mul h (mul_pos p F.K_pos).le ((of_bound (Ω := .univ) dim pR dQ low rich r (above.mono fun _ h => ⟨h.1, h.2.1⟩) (Setup.X_mem ⟨c, p.le, dom⟩) (Setup.bound_dom p dom)
      (Pulls.out.div dQ) (by simp)).mono fun T h c χ t => (h c χ t).mono fun _ on => on.mono fun _ _ => le_min le_rfl le_rfl)
  rintro ι _ u v S S' q ⟨E, d, l, x⟩ ⟨G, e, m, y⟩ h
  replace r := Pulls.of.comp r; replace s := Pulls.of.comp s
  refine weak_null (r.div (Pulls.out.div dQ)) rich (inf_div (r.div d) (s.div e)) (((eventually_map.1 l).and m).mono fun y h => le_min h.1 ((ez y).ge.trans h.2)) (toChow_eq.1 ?_)
  induction q using MvPolynomial.induction_on with
  | C => simp [back]
  | add _ _ a b => simp only [map_add, a, b]
  | mul_X q i ih =>
    obtain ⟨du, dv, a, ha, b, hb, eq⟩ := h i
    simp only [map_mul, ih]
    simp only [back, MvPolynomial.rename_X, mk_X]
    replace du := Submodule.smul_mem _ R⁻¹ (r.div du); replace dv := Submodule.smul_mem _ R⁻¹ (s.div dv)
    replace eq p (on : 0 < min (Q (ρ p)) (min (E (.of (ρ p))) (G (.of (σ p))))) : u i _ + a _ = v i _ + b _ :=
      have ⟨f, on⟩ := lt_min_iff.1 on; have z := f.trans_le (low _ f); have z' := z.trans_eq (ez p).symm
      eq p (x _ z z (lt_min_iff.1 on).1) (y _ z' z' (lt_min_iff.1 on).2)
    refine congrArg _ (sub_eq_zero.1 ((cls_sub du dv).symm.trans (Space.cls_flat ⟨⟨_, ((r (.of_unit (neg_mem ha))).add (s (.of_unit hb))).const_mul (inv_pos.2 pR).le, fun p on => ?_⟩,
      _, ((r (.of_unit ha)).add (s (.of_unit (neg_mem hb)))).const_mul (inv_pos.2 pR).le, fun p on => ?_⟩ (sub_mem du dv)))) <;> have := eq p on <;> dsimp at this ⊢
    · linear_combination R⁻¹ * this
    linear_combination -R⁻¹ * this

theorem eventually_normNear {θ} {τ C : Y → ℝ} (deg : θ.IsHomogeneous d) (mem : θ ∈ F.polys) (pa : 0 < a) (dτ : τ ∈ (whole Y).Div) (concavity : IsConvex (-C))
    (sub : ∀ y, 0 < C y → C y ≤ Q (ρ y))
    (h : ∀ (U : Ultrafilter Y) (l : ℕ), (∀ᶠ y in U, 0 < C y ∧ τ y < l * F.z (.of (ρ y))) → ∀ B : Twin F U (Inert.of ∘ ρ) (Inert.of ∘ σ), B.Close θ θ a) :
    ∀ᶠ T in (whole Y).rich, Fit κ T ∧ R • T.H - (F.H ∘ Inert.of) ∘ ρ ∈ T.Nef ∧ R • T.H - (F.H ∘ Inert.of) ∘ σ ∈ T.Nef →
      NormNear T (Q ∘ ρ) C (rename (· ∘ ρ) (rename (· ∘ Inert.of) θ) - rename (· ∘ σ) (rename (· ∘ Inert.of) θ)) (κ.K * R ^ d * (a + a)) := by
  refine eventually_inf_principal (s := {T : Sheaves Y | _}).1 ?_
  set 𝓣 := (whole Y).rich ⊓ 𝓟 {T : Sheaves Y | Fit κ T ∧ R • T.H - (F.H ∘ Inert.of) ∘ ρ ∈ T.Nef ∧ R • T.H - (F.H ∘ Inert.of) ∘ σ ∈ T.Nef}
  have rich : 𝓣 ≤ (whole Y).rich := inf_le_left
  have pos {y} (p : 0 < C y) : C y ≤ F.z (.of (ρ y)) := (sub y p).trans (low _ (p.trans_le (sub y p)))
  let ι := {E // E ∈ (whole Y).Div ∧ ∀ᶠ T in 𝓣, ∀ c χ, T.IsTest (T.LiesOn (Q ∘ ρ)) c χ → T.IsTest (T.LiesOn (Q ∘ ρ ⊓ E)) ((a + a) * c) (T.op (back R ρ θ - back R σ θ) χ)}
  have cover (l : ℕ) : ∃ t : Finset ι, ∀ y, 0 < C y ∧ τ y < (l + 1 : ℕ) * F.z (.of (ρ y)) → ∃ E ∈ t, F.z (.of (ρ y)) ≤ E.1 y := by
    by_contra! no
    choose y on far using no
    let U := Ultrafilter.of (atTop.map y)
    have all : ∀ᶠ y in U, 0 < C y ∧ τ y < (l + 1 : ℕ) * F.z (.of (ρ y)) := Ultrafilter.of_le _ (Eventually.of_forall (f := atTop) on)
    obtain ⟨B, e⟩ := exists_twin dim pR dQ low rich r s ez eQ (eventually_inf_principal.2 (.of_forall fun _ => id)) (all.mono fun _ h => h.1.trans_le (pos h.1))
    obtain ⟨E, d, le, good⟩ := (e ▸ h U _ all B :) a pa
    obtain ⟨_, le, lt⟩ := (Eventually.and le (Ultrafilter.of_le (atTop.map y) (eventually_map (P := fun y => E y < F.z (.of (ρ y))).2
      ((eventually_ge_atTop {⟨E, d, good⟩}).mono fun t m => far t _ (singleton_subset_iff.1 m))))).exists
    exact le.not_gt lt
  choose t cover using cover
  have dC := div_of_concave concavity
  have parts (l : ℕ) := exists_parts (Y := whole Y) (D := (C - (l + 1 : ℝ)⁻¹ • (τ ⊔ 0)) ⊔ 0) (F := fun E : t l => E.1.1 ⊔ 0) univ
    (fun E => sup_div E.1.2.1 (zero_mem _)) (fun _ => le_sup_right) (by divisor) le_sup_right fun y => by
      have sum : 0 ≤ ∑ E : t l, max (E.1.1 y) 0 := by positivity
      have p : 0 ≤ (l + 1 : ℝ)⁻¹ * max (τ y) 0 := by positivity
      rw [Finset.sum_apply]
      refine max_le ((le_or_gt _ 0).elim (·.trans sum) fun (q : 0 < C y - (l + 1 : ℝ)⁻¹ * max (τ y) 0) => ?_) sum
      have le := pos (y := y) (by linarith)
      obtain ⟨E, m, k⟩ := cover l y ⟨by linarith, (le_max_left _ 0).trans_lt (by rw [Nat.cast_succ, ← inv_mul_lt_iff₀ (by positivity)]; linarith)⟩
      exact (sub_le_self _ p).trans (le.trans ((le_max_of_le_left k).trans (single_le_sum (f := fun E : t l => max (E.1.1 y) 0) (by simp) (mem_univ ⟨E, m⟩))))
  choose B hB sum using parts
  filter_upwards [eventually_countable_forall.2 fun l => eventually_all.2 fun E : t l => E.1.2.2, (eventually_inf_principal.2 (.of_forall fun _ => And.left) : ∀ᶠ T in 𝓣, Fit κ T),
    rich (r.op_eq deg fun u i => Setup.tame_div (MvPolynomial.mem_supported.1 mem i)), rich (s.op_eq deg fun u i => Setup.tame_div (MvPolynomial.mem_supported.1 mem i)),
    rich (eventually_nef (Y := whole Y) concavity), rich (eventually_nef ((whole Y).sup_mem concavity (zero_mem _))), rich (eventually_eff dτ),
    rich (eventually_countable_forall.2 fun l => eventually_all.2 fun i => eventually_div (hB l i).1)] with T all fit e₁ e₂ n₁ n₂ eff div c c' χ t near
  have := near.nonneg; have := κ.one_le
  refine ⟨thick_top.additive_op t.1 _ |>.mono (by simp), by positivity, fun {M} lies => ?_⟩
  have shallow := (fit.thick eff).2
  refine (shallow (a := R ^ d * ((a + a) * c)) n₁ n₂ lies (thick_top.exists_op t _).choose_spec (by positivity) fun l =>
    ⟨_, inferInstance, B l, fun i => ⟨div l i, (hB l i).2.1⟩, ?_, fun y => ?_, fun i L e _ => ?_⟩).trans_eq (by ring)
  · rw [sum]; exact sup_le_sup_right (sub_le_self _ (smul_nonneg (by positivity) le_sup_right)) _
  · have : 0 ≤ (l + 1 : ℝ)⁻¹ * max (τ y) 0 := by positivity
    rw [sum]
    calc _ ≤ l * ((l + 1 : ℝ)⁻¹ * max (τ y) 0) := mul_le_mul_of_nonneg_left (by dsimp; generalize _ * max (τ _) 0 = y at this; clear * - this; grind) l.cast_nonneg
      _ ≤ max (τ y) 0 := by rw [← mul_assoc]; exact mul_le_of_le_one_left (by simp) (mul_inv_le_one_of_le₀ (by simp) (by positivity))
  have := (all l i c χ near).le (M := L) <| e.mono fun y q => by
    obtain ⟨u, v⟩ := le_min_iff.1 ((hB l i).2.2 y)
    replace u := ((le_max_iff.1 u).resolve_right q.not_ge).trans (sub_le_self (C y) (by dsimp; positivity))
    exact le_min (u.trans (sub y (q.trans_le u))) ((le_max_iff.1 v).resolve_right q.not_ge)
  have same (ρ : Y → P) : T.op (back R ρ θ) = (Push.inert T ρ (inv_pos.2 pR)).sheaves.op θ := .symm <| (Push.op_eq _).trans <| congrArg _ <|
    MvPolynomial.hom_congr_vars (f₁ := (rename _).toRingHom) (f₂ := (rename _).toRingHom) (by ext1; simp) (fun u i _ => by
      simpa using! congrArg (X (R := ℝ) ∘ (Push.inert T ρ (inv_pos.2 pR)).map) (inert_div (Setup.tame_div (MvPolynomial.mem_supported.1 mem i))).symm) rfl
  rw [map_sub, LinearMap.sub_apply] at this ⊢
  rwa [same, same, e₁ _ t, e₂ _ t, ← smul_sub, Pi.smul_apply, smul_eq_mul, abs_mul, inv_pow, abs_of_pos (by positivity), inv_mul_le_iff₀ (by positivity), ← mul_assoc] at this

end FormsAsCovers.Summit.Exact.Steady
