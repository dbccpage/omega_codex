import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.FarguesFontaine.NewtonMethod
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces.Far
open C.Rec (Unif)
variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
  [IsUltrametricDist K] {U : Unif p K} {T : Type} [NormedField T] [IsUltrametricDist T] {r : C.Rec.LF.O K →+* T}
variable (P : Per U r) [IsAlgClosed T] [CharP T p] {j : ℕ} {x : T} {w : P.B}
namespace Per

theorem exists_lam_near (h : w ∈ P.E 1) : ∃ x, ‖x‖ < 1 ∧ P.N 0 (w - P.lam 1 x) ≤ ‖U.π‖ * P.N 0 w := 
  (sim_lam h).imp fun _ k => ⟨k.1, gaussNorm_sub_le_symm (k.2.2 0)⟩

theorem factor (h : w ∈ P.E (j + 1)) : ∃ y : Fin (j + 1) → P.B, (∀ i, y i ∈ P.E 1) ∧ ∏ i, y i = w := by
  induction j generalizing w with
  | zero => exact ⟨fun _ => w, fun _ => h, by simp⟩
  | succ j ih =>
    obtain ⟨y, hy, g, hg, rfl⟩ := exists_factor h
    obtain ⟨z, hz, rfl⟩ := ih hg
    exact ⟨Fin.cons y z, Fin.cases hy hz, Fin.prod_cons _ _⟩
theorem E_pow (j : ℕ) : P.E 1 ^ j = P.E j := by
  induction j with
  | zero => exact (Submodule.one_le.2 (mem_E.2 (by simp))).antisymm fun w h => Submodule.mem_one.2 (exists_const h)
  | succ j ih =>
    rw [pow_succ, ih]
    refine (Submodule.mul_le.2 fun _ a _ => mul_mem_E a).antisymm fun w h => ?_
    obtain ⟨y, hy, g, hg, rfl⟩ := exists_factor h
    exact Submodule.mul_mem_mul_rev hg hy

variable (U) in
theorem eval {M₀ : ℝ} (h : 0 < M₀) : ∃ M : ℕ → ℝ, ∀ (T : Type) [NormedField T] [IsUltrametricDist T] [IsAlgClosed T] [CharP T p]
    (r : C.Rec.LF.O K →+* T) (P : Per U r), ∀ y ∈ P.E 1, M₀⁻¹ ≤ P.N 0 y → ∃ θ : MulRingSeminorm P.B, θ y = 0 ∧ ∀ j,
    (∀ c ∈ P.E j, θ c ≤ M j * P.N 0 c) ∧ (∀ c ∈ P.E (j + 1), ∃ r ∈ P.E j, P.N 0 (c - y * r) ≤ M j * θ c) ∧
    ∀ b c, θ b ≠ 0 → ∃ v ∈ P.E (j + 1), θ (c - b * v) = 0 := by
  have pp := pi_pos U
  refine ⟨fun j => (‖U.π‖ ^ (j + 1))⁻¹, fun T _ _ _ _ r P y hy le => ?_⟩
  obtain ⟨a, S, -⟩ := zeros hy ((P.N 0).pos_iff.1 ((inv_pos.2 h).trans_le le))
  obtain ⟨i, hi, -⟩ := existsUnique_sub_zsmul_mem_Ico (ell_pos U) a 0
  obtain ⟨l, s⟩ := S (a - i • ell U) i (by simp)
  generalize a - i • ell U = t at s hi
  refine ⟨s.abs, Q_dvd dvd_rfl, fun j => ⟨fun c hc => (Q_le_N.trans (anti hc hi.1)).trans
    (le_mul_of_one_le_left (by simp) ((one_le_inv₀ (by positivity)).2 (pow_le_one₀ pp.le U.lt.le))), fun c hc => ?_, fun b c hb => ?_⟩⟩
  · obtain ⟨v, hv, n, q⟩ := s.onto (u := 1) (by simp [Q_dvd, s.pos.le]) c j
    obtain ⟨g, hg, e⟩ := s.divide hy (sub_mem hc hv) (by simpa using q)
    refine ⟨g, hg, ?_⟩
    rw [← e, sub_sub_cancel, le_inv_mul_iff₀ (by positivity), ← pow_one (_ ^ _), ← N_E hv]
    exact (anti hv (by simpa using hi.2.le)).trans n
  · obtain ⟨x, k, e⟩ := s.digit b
    obtain ⟨u, hu⟩ := (isUnit_teichmuller (P := P) (x := x) fun z => hb (e.symm.trans (by simp [z]))).exists_right_inv
    have := quotientNorm_mul_le (quotientNorm_sub_le_symm k) (Q_le_N (w := u))
    rw [← e, mul_assoc, ← map_mul, sub_mul, hu, map_one, mul_one] at this
    obtain ⟨v, hv, -, q⟩ := s.onto this (c * u) j
    exact ⟨v, hv, (quotientNorm_le_of_eq ((quotientNorm_mul_le (u := P.tm x) le_rfl q.le).trans_eq (mul_zero _)) (by linear_combination (b * v - c) * hu)).antisymm Q_nonneg⟩

end Per
end ArtinSoluble.L.BerkovichSpaces.Far
