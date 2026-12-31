import Gln.GaussianModel.Cohomology.Field.Hardness.GaussianToSigns
import Gln.GaussianModel.Cohomology.Field.Hardness.EqualDimensions
import Gln.GaussianModel.Cohomology.Statement
import Gln.GaussianModel.Ramanujan.Field.ScalarExtension
noncomputable section
namespace GaussianCohomology.Fields
open Filter MeasureTheory GaussianFoundations GaussianFoundations.Laurent RamanujanBound Equiv
open Maass.HardSubspace₂.Permutations (gauss)
open scoped BigOperators
variable {N N' R σ : Type} [Ring N] [Norm N] [Ring N'] [Norm N'] [OpField R] [Fintype σ] [DecidableEq σ] {n : ℕ} {K K' : ℝ}

variable (N) in
def Hard : Prop := ∃ K > (0 : ℝ), ∃ᶠ n : ℕ in atTop, ∃ (r : ℕ) (ν : ℝ → N) (H : _) (s : Fin r → Fin n → Bool), Steady ν H (K ^ 2 / n) ∧
  √n / K ≤ 𝔼 ξ, width ν H (matchSum ξ s)

theorem Hard.map [Neumann N] [Neumann N'] (φ : N →+* N') : Hard N → Hard N' := fun ⟨K, p, h⟩ =>
  ⟨K, p, h.mono fun _ ⟨r, _, _, s, h, w⟩ => ⟨r, _, _, s, h.map φ, by simpa only [width_map]⟩⟩

theorem nonempty_hardFlag {y : GaussianFoundations.Flag ((lin R).Sub (Perm σ))} {s} (b : IsBdd y) (l : normalisedDist y 0 ≤ 1) (m : moved y id ^ 2 ≤ K ^ 2 / n) (p : 0 < K)
    (big : K ≤ K') (w : √n / K' ≤ 𝔼 ξ : σ → Fin n → Bool, wid y (matchSum ξ s)) : Nonempty (HardFlag (lin R) (max K' 1) n) :=
  ⟨{ σ, α := Perm σ, π := id, ν := y, word := s, bdd := b, norm_le := l
     still := by grw [← le_max_left, ← big]; exact le_of_sq_le_sq (m.trans_eq (by simp [div_pow])) (by positivity)
     wide := by have := p.trans_le big; grw [← le_max_left]; exact w }⟩

theorem Hard.isHard : Hard R → IsHard (lin R) := fun ⟨K, p, h⟩ => ⟨_, le_max_right K 1, h.mono fun n ⟨r, ν, H, s, h, w⟩ => by
  obtain ⟨y, b, l, m, e⟩ := h.exists_flag
  refine nonempty_hardFlag (s := s) b l m p le_rfl ?_
  simp only [e]; rw [Finset.expect_comm]
  refine Finset.le_expect Finset.univ_nonempty fun τ _ => w.trans_eq (Fintype.expect_equiv (τ.symm.arrowCongr (.refl _)) _ _ fun ξ => ?_)
  exact congrArg _ (funext fun π => congrArg (· / _) (Equiv.sum_comp τ _).symm)⟩

variable (R) in
theorem nonempty_flatten (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] : Nonempty (Matrix ι ι R →+* R) := by
  obtain ⟨E, e, o, -⟩ := exists_matrix_units R ι
  obtain ⟨m, d⟩ := RamanujanBound.exists_copies R ℕ Bool
  have c (x y) := (d Bool.false_ne_true x y).commute.symm.mul_mul_mul_comm
  refine ⟨.mk' ⟨⟨fun A => ∑ i, ∑ j, m false (A i j) * m true (E i j), by simp [Matrix.one_apply, ← map_sum, o]⟩, fun A B => ?_⟩
    (by simp [add_mul, Finset.sum_add_distrib])⟩
  simp only [Matrix.mul_apply, map_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm.trans (by simp only [Finset.mul_sum, c, ← map_mul (m true), e]; simp [apply_ite (m true)])

variable (R) in
theorem hard_of_isHard [h : IsHard (lin R)] : Hard R := by
  obtain ⟨K, one, h⟩ := h
  refine ⟨K, by positivity, h.mono fun n ⟨H⟩ => ?_⟩
  have := Classical.decEq H.α
  have e := Fintype.equivFin H.σ
  generalize Fintype.card H.σ = r at e
  obtain ⟨p, f, h⟩ := exists_isFlag H.bdd
  obtain ⟨φ⟩ := nonempty_flatten R ((Fin r → Bool) × H.α)
  refine ⟨r, _, _, H.word ∘ e.symm, (h.steady (π := e.permCongr ∘ H.π) f H.norm_le ?_).map (φ.comp (Matrix.compRingEquiv ..).toRingHom), H.wide.trans_eq ?_⟩
  · convert pow_le_pow_left₀ (normalisedDist_nonneg ..) H.still 2 using 1; swap; · simp [div_pow]
    let c := e.arrowCongr (.refl Bool)
    have q : (question H.π).trans (c.prodCongr (.refl _)) = (c.prodCongr (.refl _)).trans (question (e.permCongr ∘ H.π)) := by ext <;> simp [c]
    rw [← normalisedDist_move _ _ (c.prodCongr (.refl _)), move_move, q, ← move_move, move_rep, move_refl, moved]
  · simp only [width_map, h.width]
    refine Fintype.expect_equiv (e.arrowCongr (.refl _)) _ _ fun ξ => congrArg _ (funext fun a => ?_)
    rw [matchSum, matchSum, ← e.sum_comp, Fintype.card_congr e]; simp

theorem isHard_of_gauss (p : 0 < K) (h : ∃ᶠ n : ℕ in atTop, ∃ r > 0, ∃ (ν : ℝ → R) (H : _), Steady ν H (K ^ 2 / n) ∧
    √n / K ≤ 𝔼 s : Fin r → Fin n → Bool, ∫ ξ, width ν H (score ξ s) ∂gauss _) : IsHard (lin R) := by
  obtain ⟨K', big, signs⟩ := exists_signs p
  refine ⟨_, le_max_right K' 1, (h.and_eventually (eventually_gt_atTop 0)).mono fun n ⟨⟨r, r0, ν, H, h, w⟩, n0⟩ => ?_⟩
  have := NeZero.of_pos r0; have := NeZero.of_pos n0
  obtain ⟨s, -, w⟩ := Finset.exists_le_of_le_expect Finset.univ_nonempty w
  obtain ⟨y, b, l, m, e⟩ := h.exists_flag
  refine nonempty_hardFlag (s := s) b l m p big (signs (π := id) l (w.trans_eq ?_))
  have int := Integrable.of_integral_ne_zero (w.trans_lt' (by positivity)).ne'
  have (τ : Perm (Fin r)) : Integrable (fun ξ => width ν H fun π => score ξ s (π * τ)) (gauss _) ∧
      ∫ ξ, (width ν H fun π => score ξ s (π * τ)) ∂gauss _ = ∫ ξ, width ν H (score ξ s) ∂gauss _ := by
    have keep := measurePreserving_arrowCongr' (fun _ => ProbabilityTheory.gaussianReal 0 1) (fun _ => ProbabilityTheory.gaussianReal 0 1)
      (τ.prodCongr (.refl (Fin n))) (.refl ℝ) fun _ => .id _
    have (ξ : _ → ℝ) (π) : score ξ s (π * τ) = score (MeasurableEquiv.arrowCongr' (τ.prodCongr (.refl (Fin n))) (.refl ℝ) ξ) s π :=
      congrArg (· / _) (Fintype.sum_equiv (τ.prodCongr (.refl _)) _ _ fun p => congrArg (ξ · * _) (symm_apply_apply (τ.prodCongr (.refl _)) p).symm)
    simp only [this]; exact ⟨keep.integrable_comp_of_integrable int, keep.integral_comp' fun ξ => width ν H (score ξ s)⟩
  simp only [e, id, Finset.expect_eq_sum_div_card]
  rw [integral_div, integral_finsetSum _ fun τ _ => (this τ).1]; simp [(this _).2]

open Statement (RealField)
variable {F : Type} [RealField F]

theorem mul_le_left (x y : F) : ‖x * y‖ ≤ ‖x‖ := (le_min_iff.1 (RealField.mul_le x y)).1
theorem mul_le_right (x y : F) : ‖x * y‖ ≤ ‖y‖ := (le_min_iff.1 (RealField.mul_le x y)).2

local instance neumann : Neumann F := by
  refine ⟨RealField.norm_one, RealField.eq_zero, RealField.add_le, mul_le_left, mul_le_right, RealField.norm_add, RealField.regular,
    fun {x y} a b => ?_, RealField.complete⟩
  have pos {x : F} (h : x ≠ 0) : 0 < ‖x‖ := (le_trans (by simpa using RealField.add_le (0 : F) 0) (mul_le_left x 0)).lt_of_ne' (mt RealField.eq_zero h)
  obtain ⟨S, -, c, l⟩ := RealField.lies x
  obtain ⟨T, -, d, m⟩ := RealField.lies y
  obtain ⟨g, o⟩ : ∃ g : Statement.Sym, Disjoint S (g '' T) := Site.exists_disjoint d c
  have e := (RealField.tensor (y := g • y) ⟨S, le_rfl, c, l⟩ ⟨_, o.subset_compl_left, d.image g, fun h f => by
    simpa [mul_smul, inv_smul_eq_iff] using m (g⁻¹ * h * g) fun s n => by simp [f _ ⟨s, n, rfl⟩]⟩).2
  obtain ⟨_, -, ⟨θ, rfl⟩, -, h⟩ := RealField.swaps g ∅ {y} (by simp) (by simp) _ (mul_pos (pos a) (pos ((smul_ne_zero_iff_ne g).2 b)))
  refine ⟨θ, fun z => (h y (by simp)).not_ge (le_trans ?_ ((mul_le_left _ (-↑θ⁻¹)).trans (mul_le_right x _)))⟩
  simp [mul_sub, ← mul_assoc, z, e]

theorem steady_iff {r ν δ} {H : Perm (Fin r) → F} : Statement.Steady ν H δ ↔ Steady ν H δ :=
  ⟨fun h => ⟨⟨h.le, h.bounded⟩, h.parts, h.norm_le, h.question⟩, fun h => ⟨h.parts, h.le, h.bounded, h.norm_le, h.question⟩⟩

theorem hard_iff : Statement.Hard F ↔ Hard F := by unfold Statement.Hard Hard matchSum; simp only [steady_iff, Fintype.card_fin]; rfl

theorem _root_.GaussianCohomology.Statement.Hard.isHard (h : Statement.Hard F) (φ : F →+* R) : IsHard (lin R) := ((hard_iff.1 h).map φ).isHard

theorem _root_.GaussianCohomology.Statement.Hard.of_isHard [IsHard (lin R)] (φ : R →+* F) : Statement.Hard F := hard_iff.2 ((hard_of_isHard R).map φ)

theorem _root_.GaussianCohomology.Statement.Hard.map {L : Type} [RealField L] (h : Statement.Hard F) (φ : F →+* L) : Statement.Hard L :=
  hard_iff.2 ((hard_iff.1 h).map φ)

variable (F) in
def HardViaSteadyFamilies : Prop := ∃ K ≥ (1 : ℝ), ∃ᶠ n : ℕ in atTop, ∃ r ≥ 2, ∃ (ν : ℝ → F) (H : _), Statement.Steady ν H (K ^ 2 / n) ∧
  √n / K ≤ 𝔼 s : Fin r → Fin n → Bool, ∫ ξ : Fin r × Fin n → ℝ,
    (Statement.width ν H fun π => (∑ i, ∑ l, ξ (i, l) * if s (π i) l then 1 else -1) / √r) ∂.pi fun _ => ProbabilityTheory.gaussianReal 0 1

theorem HardViaSteadyFamilies.isHard (φ : F →+* R) : HardViaSteadyFamilies F → IsHard (lin R) := fun ⟨K, one, h⟩ =>
  isHard_of_gauss (K := K) (by positivity) <| h.mono fun _ ⟨r, _, _, _, h, w⟩ => ⟨r, by omega, _, _, (steady_iff.1 h).map φ, by
    unfold score; simp only [width_map, Fintype.sum_prod_type, Fintype.card_fin]; exact w⟩

end GaussianCohomology.Fields
