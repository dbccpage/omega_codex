import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.GraphContinuity.ThomTranslation
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.GraphContinuity.PointPairs

namespace FormsAsCovers.Summit.Exact.Steady
open Filter Topology FormsAsCovers.Infinity FormsAsCovers.Infinity.Norm.Setup
open FormsAsCovers.Infinity.Norm (Setup)
open FormsAsCovers.Infinity.True.Tubes (Generic wt level)
open Polar (move Labels)
open Grand.Limit (Divisors units)
open FormsAsCovers.Graph (IsDivisor)
open FormsAsCovers.Near.Copy (whole isWhole slot)
open MvPolynomial (X rename aeval)
variable {P Y : Type} [Divisors P] {n : ℕ} (L : Labels n P) (e : P → ℝ) (Θ : Tests.Poly P) (ρ σ : Y → P) (h : Matrix (Fin n) (Fin n) ℂ)

def IsRound : Prop := e ∈ (whole P).Div ∧ ∃ (u : Thom.Slot n → P → ℝ) (r : Ray n → P → ℝ), ∃ v ∈ units P,
  Θ = rename u (Thom.thomPoly (Thom.slots X)) ∧ (∀ s, IsDivisor (u s)) ∧ (∀ a, IsDivisor (r a)) ∧
    ∀ p, 0 < L.z p → 0 < e p → ∃ κ x, L.At κ p x ∧ Generic x ∧ (∀ s, u s p + wt s * v p = L.z p * slot s x) ∧ ∀ a, r a p = L.z p * rays x a

def Turns : Prop := ∃ v ∈ units P, ∀ y κ x, L.At κ (ρ y) x → Generic x →
  ∃ ν, L.At ν (σ y) (rescale (v (ρ y) / L.z (ρ y)).exp (-(v (ρ y) / L.z (ρ y))).exp (move h 1 x))

variable {L e Θ}

theorem level_eq {κ ν p x y} (a : L.At κ p x) (b : L.At ν p y) (s) : level s y = level s x := by
  have key κ : L.key 1 κ = 0 := by simpa using L.key_lt.choose_spec 1 one_ne_zero κ
  obtain ⟨γ, unit, c, d, c1, d1, e⟩ := L.unique a b one_ne_zero (by rw [key, key])
  simp only [e, True.Tubes.level_move (True.Tubes.isUnit_complex unit) (show ‖c * d‖ = 1 by simp [c1, d1]) (L.tame a).2.p_ne, c1, Real.log_one, mul_zero, add_zero]

theorem exists_lipschitz {ι : Type} (q : MvPolynomial ι ℝ) {a : ℝ} (pa : 0 ≤ a) : ∃ C ≥ 0, ∀ {A : Type} [NormedCommRing A] [NormedAlgebra ℝ A] {x y : ι → A} {η}, ‖(1 : A)‖ ≤ 1 →
    0 ≤ η → (∀ i, ‖x i‖ ≤ a ∧ ‖y i‖ ≤ a ∧ ‖x i - y i‖ ≤ η) → ‖aeval x q‖ ≤ C ∧ ‖aeval x q - aeval y q‖ ≤ C * η := by
  induction q using MvPolynomial.induction_on with
  | C c => exact ⟨‖c‖, norm_nonneg _, fun one p _ => ⟨by grw [MvPolynomial.aeval_C, norm_algebraMap, one, mul_one], by simp; positivity⟩⟩
  | add _ _ h k =>
    obtain ⟨⟨B, _, h⟩, C, _, k⟩ := And.intro h k
    refine ⟨B + C, by positivity, fun one p l => ?_⟩
    simp only [map_add, add_sub_add_comm, add_mul]
    exact ⟨norm_add_le_of_le (h one p l).1 (k one p l).1, norm_add_le_of_le (h one p l).2 (k one p l).2⟩
  | mul_X q i h =>
    obtain ⟨C, _, h⟩ := h
    refine ⟨C * (a + 1), by positivity, fun {A _ _ x y η} one p l => ?_⟩
    simp only [map_mul, MvPolynomial.aeval_X]
    refine ⟨norm_mul_le_of_le (h one p l).1 (by linarith [(l i).1]), le_of_eq_of_le (congrArg _ (by ring))
      ((norm_add_le_of_le (norm_mul_le_of_le (h one p l).1 (l i).2.2) (norm_mul_le_of_le (h one p l).2 (l i).2.1)).trans_eq (by ring))⟩

theorem IsRound.exists_close (round : IsRound L e Θ) (dz : IsDivisor L.z) (pz : 0 ≤ L.z) : ∃ S ⊆ ((whole P).Div : Set (P → ℝ)), S.Finite ∧
    ∀ {F : Setup (whole P)} {e' Θ'}, F.z = L.z → S ⊆ F.Tame → IsRound L e' Θ' → ∀ ε > 0, ∀ᶠ h in 𝓝 1, ∀ {Y} {U : Ultrafilter Y} {ρ σ} (B : Twin F U ρ σ),
      Turns L ρ σ h → F.z ≤ᶠ[U.map ρ] e → F.z ≤ᶠ[U.map σ] e' → B.Close Θ Θ' ε := by
  obtain ⟨de, u, r, a, ha, rfl, du, dr, first⟩ := round
  obtain ⟨H, cH, gentle⟩ := exists_gentle dz pz dr
  refine ⟨insert H (.range u), Set.insert_subset (Tests.Space.mem_div cH) (Set.range_subset_iff.2 fun s => isWhole.div.2 (du s)), Set.toFinite _, ?_⟩
  rintro F e' _ ez tame ⟨de', w, _, b, hb, rfl, dw, -, second⟩ ε pε
  obtain ⟨⟨R, pR, dom⟩, tame⟩ := Set.insert_subset_iff.1 tame
  replace tame := Set.range_subset_iff.1 tame
  obtain ⟨M, pM, big, up⟩ := ((eventually_gt_atTop 0).and ((eventually_ge_atTop R).and (eventually_all.2 fun s =>
    (eventually_ge_atTop (tame s).choose).mono fun _ => (tame s).choose_spec.2.mono))).exists
  have := F.K_pos
  obtain ⟨C, -, lip⟩ := exists_lipschitz (Thom.thomPoly (n := n) (Thom.slots X)) (show 0 ≤ M * F.K + M * F.K by positivity)
  obtain ⟨η, pη, one, small⟩ := ((eventually_le_nhds one_pos).and ((Continuous.tendsto' (f := fun η => C * (η * M * F.K)) (by fun_prop) 0 0 (by simp)).eventually_le_const pε)).exists_gt
  filter_upwards [eventually_slight, eventually_slots pη] with h slight slots Y U ρ σ B ⟨c, hc, turns⟩ on on'
  choose ψ smooth moved using slots
  choose v near value using fun s => gentle η pη _ (smooth s)
  replace near s : F.Dom (η * M) (v s) := (near s).mono (by rw [mul_smul, ← smul_sub]; exact PointedCone.smul_mem _ pη.le (dom.mono big).2)
  have mem s : v s ∈ F.Tame := ⟨_, by positivity, near s⟩
  have polys {u : Thom.Slot n → P → ℝ} (t : ∀ s, u s ∈ F.Tame) (q : MvPolynomial _ ℝ) : rename u q ∈ F.polys :=
    MvPolynomial.mem_supported.2 fun _ i => let ⟨s, _, e⟩ := MvPolynomial.mem_vars_rename _ _ i; e ▸ t s
  refine B.near (B.same (u := u + v) (v := w) (S := {p | 0 < F.z p ∧ 0 < e p}) (S' := {p | 0 < F.z p ∧ 0 < e' p}) (Thom.thomPoly (Thom.slots X))
    ⟨e, de, on, fun _ z _ p => ⟨z, p⟩⟩ ⟨e', de', on', fun _ z _ p => ⟨z, p⟩⟩ fun s => ⟨tame_div (add_mem (tame s) (mem s)), isWhole.div.2 (dw s),
      _, Submodule.smul_mem _ (wt s) (add_mem ha hc), _, Submodule.smul_mem _ (wt s) hb, fun y i j => ?_⟩)
    (sub_mem (polys tame _) (polys (fun s => add_mem (tame s) (mem s)) _)) (by simp) (b := C * (η * M * F.K)) ?_ Twin.norm_self (by simpa)
  · have z := B.z y
    rw [ez] at i j z
    obtain ⟨⟨_, x, l, gen, eu, er⟩, _, x', l', gen', ew, -⟩ := And.intro (first _ i.1 i.2) (second _ j.1 j.2)
    have g := gen.move (γ := 1) slight.unit (by simp)
    have eq := level_eq (turns y _ x l gen).choose_spec l' s
    rw [True.Tubes.weight_level s _ _ (True.Tubes.exp_phase _) _ g.1, g.level, gen'.level, Complex.norm_of_nonneg (Real.exp_pos _).le, Real.log_exp, moved s x gen] at eq
    dsimp
    rw [ew, eq, z, value s _ _ norm_rays er]
    linear_combination eu s - wt s * mul_div_cancel₀ (c (ρ y)) (ne_of_gt i.1)
  have eval (u : Thom.Slot n → P → ℝ) l q : F.cls l (rename u q) = aeval (fun s => F.cls l (X (u s))) q := by rw [MvPolynomial.rename_eq_aeval, MvPolynomial.comp_aeval_apply]; rfl
  have norm {u c} (p : 0 < c) (d : F.Dom c u) l := norm_cls_le (l := l) (X_mem ⟨c, p.le, d⟩) univ_mem (bound_dom p d)
  rw [map_sub, eval, eval]
  refine (lip (by simpa only [map_one, abs_one] using norm_cls_le (l := F.near F.z (U.map ρ)) (F.polys.algebraMap_mem 1) univ_mem (F.bound_const 1)) (show 0 ≤ η * M * F.K by positivity) fun s => ?_).2
  rw [Pi.add_apply, cls_add (tame s) (mem s), sub_add_cancel_left, norm_neg]
  exact ⟨(norm pM (up s) _).trans (by simp; positivity), norm_add_le_of_le (norm pM (up s) _) (norm pM ((near s).mono (mul_le_of_le_one_left pM.le one)) _),
    norm (by positivity) (near s) _⟩

end FormsAsCovers.Summit.Exact.Steady
