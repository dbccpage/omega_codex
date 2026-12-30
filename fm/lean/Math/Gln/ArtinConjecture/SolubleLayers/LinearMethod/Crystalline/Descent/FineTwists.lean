import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Descent.LocalRestriction
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.LimitFields.Main
open Filter Topology
open scoped Matrix
namespace ArtinSoluble.L.Crys.Desc
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {C A ν : Type} [NormedField C] [NormedAlgebra ℚ_[p] C] [NormedAlgebra (PadicAlgCl p) C]
  [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [NormedCommRing A] [NormedAlgebra C A] [IsJet C A]
  [Fintype ν] [DecidableEq ν] {S S' : Site p C A ν}
  [NormedAlgebra (PadicAlgCl p) A] [IsScalarTower (PadicAlgCl p) C A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A]
  {X : Geo S} {X' : Geo S'} (E : X.Step X') {χ : S.X}

theorem exists_eps (K : LimitField p) {w : Place p} (h : w.IsFixed) (hw : w ∉ pPlaces p) :
    ∃ g ∈ w.D, g ∈ K ∧ ∃ q : ℕ, 2 ≤ q ∧ (eps p g : ℤ_[p]) * q = 1 := by
  obtain ⟨v, e, -⟩ := h.exists_qPlace
  obtain ⟨φ, hφ⟩ := w.exists_isFrob K
  refine ⟨φ, hφ.mem_D, hφ.mem, v.char ^ w.resDeg K, Nat.one_lt_pow (w.resDeg_pos K).ne' v.char_prime.one_lt, ?_⟩
  have := hφ.eps_mul_norm hw
  rwa [Cheb.norm_eq e tendsto_const_nhds, ← Nat.cast_pow] at this

theorem eventually_isUnit (M : Matrix ν ν A) {c : ℕ → C} (z : ∀ n, c n ≠ 0) (h : c.Injective) : ∀ᶠ n in atTop, IsUnit (c n • M - 1) := by
  have fin : (spectrum C M).Finite := (Module.End.finite_spectrum (Algebra.lmul C _ M)).subset fun a ha u =>
    ha ((Algebra.lmul_isUnit_iff (R := C)).1 (by rwa [map_sub, AlgHom.commutes]))
  rw [← Nat.cofinite_eq_atTop]
  filter_upwards [(inv_injective.comp h).tendsto_cofinite.eventually fin.eventually_cofinite_notMem] with n hn
  have := (spectrum.notMem_iff.1 hn).neg.smul (Units.mk0 _ (z n))
  simpa [smul_sub, Algebra.algebraMap_eq_smul_one, z n] using this

theorem fine (c : χ ∈ S.clean) (c' : χ.comp E.φ ∈ S'.clean) : ∀ᶠ n in atTop, E.Fine (S.seq χ n) := by
  let Q (χ : S.X) (w : Place p) : Prop := ∃ g : X.K.toSubgroup, g.1 ∈ w.D ∧ g.1 ∈ X'.K ∧ IsUnit (X.tw X.ι χ g - 1) ∧
    IsUnit (X.tw X.ι (χ / S.eps) g - 1)
  have un (χ : S.X) (a g : X.K.toSubgroup) (h : IsUnit (X.tw X.ι χ g - 1)) : IsUnit (X.tw X.ι χ (a * g * a⁻¹) - 1) := by
    have := (((Group.isUnit a).map (X.ρ.map X.ι)).mul h).mul ((Group.isUnit a⁻¹).map (X.ρ.map X.ι))
    simp only [Geo.tw, mul_sub, sub_mul, mul_one, Matrix.mul_smul, Matrix.smul_mul, ← map_mul, mul_inv_cancel, map_one] at this
    rwa [Geo.tw, show X.tor (a * g * a⁻¹) = X.tor g by simp]
  have conj {χ w} (a : X.K.toSubgroup) : Q χ w → Q χ (a.1 • w) := fun ⟨g, d, k, x, y⟩ =>
    ⟨a * g * a⁻¹, by simpa using d, (E.ker _).1 (by simpa using (E.ker _).2 k), un _ _ _ x, un _ _ _ y⟩
  have one (w) (hw : w ∈ E.T₁) : ∀ᶠ n in atTop, w ∉ pPlaces p → Q (S.seq χ n) w := by
    refine eventually_imp_distrib_left.2 fun hp => ?_
    rcases E.small w hw with f | ⟨a, ha, m⟩
    · obtain ⟨g, d, k, q, hq, e⟩ := exists_eps X'.K f hp
      have e : (S.eps (X.tor ⟨g, E.le k⟩) : C) = (q : C)⁻¹ := eq_inv_of_mul_eq_one_left <| by
        simpa [X.eps_eq] using congrArg (fun x : ℤ_[p] => algebraMap ℚ_[p] C x) e
      have := S.charZero
      have u (ξ : S.X) : ∀ᶠ n in atTop, IsUnit (X.tw X.ι (S.seq ξ n) ⟨g, E.le k⟩ - 1) :=
        eventually_isUnit _ (fun _ => Units.ne_zero _) fun m n h => by
          have : (q : C) ^ p ^ m = (q : C) ^ p ^ n := by simpa [Site.seq, e] using h
          exact Nat.pow_right_injective (Fact.out : p.Prime).two_le (Nat.pow_right_injective hq (by exact_mod_cast this))
      filter_upwards [u χ, u (χ / S.eps)] with n x y
      exact ⟨_, d, k, x, by rwa [Site.seq, mul_div_right_comm]⟩
    · filter_upwards [Site.seq_gen c'] with n hn
      rw [← seq_comp] at hn
      generalize S.seq χ n = ξ at hn
      obtain ⟨g, d, e, u⟩ := X'.clean_tame _ hn.1 _ ⟨m, by simpa using hp⟩
      have u : IsUnit (X.tw X.ι ξ ⟨g, E.le g.2⟩ - 1) := by
        rw [Geo.tw, ← E.φ_tor, ← E.ρ_eq]; simpa using u 1 one_pos
      have e : (ξ / S.eps) (X.tor ⟨g, E.le g.2⟩) = ξ (X.tor ⟨g, E.le g.2⟩) := by
        ext; simp [div_eq_mul_inv, X.eps_eq, e]
      simpa using conj (χ := ξ) (w := a • w) ⟨a, ha⟩⁻¹ ⟨_, d, g.2, u, by rwa [Geo.tw, e]⟩
  obtain ⟨m, v, hv⟩ := E.level.exists_reps
  filter_upwards [Site.seq_gen c, Site.seq_gen c', eventually_all.2 fun i => one _ (hv.mem i)] with n a b h
  refine ⟨a, seq_comp E χ n ▸ b, fun w hw => ?_⟩
  obtain ⟨i, g, hg, rfl⟩ := hv.surj w hw.1
  exact conj ⟨g, hg⟩ (h i (by simpa using hw.2))

end ArtinSoluble.L.Crys.Desc
