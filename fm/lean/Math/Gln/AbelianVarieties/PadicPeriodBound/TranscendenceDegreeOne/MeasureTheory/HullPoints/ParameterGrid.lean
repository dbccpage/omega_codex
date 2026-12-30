import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.MeasureTheory.HullPoints.LiftsOfPoints
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.MeasureTheory.HullPoints.Statement
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Algebra.Register.ScalesAndPlaces

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems Classical JetModuleSystems JetModuleSystems.S
open JetTheory (NameSampleSpace Ren coord iv nm FZ Loc variableMap₂ FunOf Indep)
open MumfordTateTateForms.AS (hd)
open MumfordTateTateForms.N (mx Tri)
open PeriodBoundJetGap (Fld)
variable {k : ℕ} {ℛ 𝒞 : Type} [Fintype ℛ] [DecidableEq ℛ] [Fintype 𝒞] [DecidableEq 𝒞] {A : Arith} {𝕂 : Fld} {c : Rc A 𝕂 k ℛ 𝒞}
open Rc HullContext MvPolynomial
namespace To
variable {V P : Type} [Fintype V] [Fintype P] {h : HullContext c V} {ν : ExponentialSizeIndexSets c.b} {𝒯 : HullAuxiliaryType V}
variable (c P) in
def lev : BoxSides c.b P := ⟨fun j _ => c.Q j + 1, fun _ _ => Nat.succ_pos _, card P * 3, by
  filter_upwards [c.H₀_ge, c.eventually_logScale_le₂, c.τ_pos, c.Q_top.eventually_gt_atTop 0] with j a b p q
  have p : (1 : ℝ) ≤ c.τ j := Nat.one_le_cast.2 p
  have q : (1 : ℝ) ≤ c.Q j := Nat.one_le_cast.2 q
  have := Real.log_le_log (by positivity) (show (c.Q j + 1 : ℝ) ≤ 2 * c.Q j by linarith)
  rw [Real.log_mul two_ne_zero (by positivity)] at this
  simp only [card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ, Nat.cast_pow, Real.log_pow, mul_assoc, Nat.cast_succ]
  exact mul_le_mul_of_nonneg_left (by nlinarith [Real.log_two_lt_d9, show Real.log (c.Q j) ≤ _ from b]) (Nat.cast_nonneg _)⟩
variable (c P) in
def grid : PolynomialModuleFamily c.F.L P (lev c P).ix := fun j => (diagonalAlgHom _).comp (Pi.algHom _ _ fun p => aeval fun i => ((p i : ℕ) : c.F.L j))
theorem size (z : Cen c V P) (i : ℕ) : ∀ᶠ j in c.UU, i * (c.sc 2 j * (z.C * c.Q j / c.Q₀ j + 1) * c.τ j ^ 2) ≤ c.Q j := by
  filter_upwards [(c.κτ_κ 2 (r := 0) (r' := 2 * c.E) (by have := c.E_pos; omega)).le (i * (z.C + 1)), c.Q₀_le] with j a b
  have := Nat.mul_le_mul (Nat.mul_le_mul_right (c.sc 2 j) a |>.trans (c.sc_le 2 j)) (le_refl (z.C * c.Q j / c.Q₀ j + 1))
  refine Nat.le_of_mul_le_mul_left (le_trans (le_of_eq (by ring)) (this.trans ?_)) (Nat.add_one_pos z.C)
  rw [mul_add, mul_one, add_mul, one_mul]; exact add_le_add (Nat.mul_div_le _ _) b
theorem to_all (X : h.HullReadingLaws) (z : Cen c V P) (ψ : PolynomialModuleFamily c.F.L P ν) {x} (m : x ∈ h.Eqv 𝒯) (r : ℕ → Ren)
    (e : c.g.m.ms.ren r (h.vl (pull z.w (grid c P)) x) = h.vl (pull z.w (grid c P)) x) : c.g.m.ms.ren r (h.vl (pull z.w ψ) x) = h.vl (pull z.w ψ) x := by
  let θ : PM c.F.L P (c.O h.e) (c.O h.e) := fun j y x => ∏ u, (z.w j u + (y.2 u : ℕ)) ^ (x.2 u : ℕ)
  have k : ∀ ν (ψ : PolynomialModuleFamily c.F.L P ν), c.g.m.ms.AsymptoticMatrixCondition (ι := (c.O h.e).mul ν) (κ := (c.O h.e).mul ν) (fun j => atM (ψ j) (θ j)) ∧ c.g.m.ms.op (ι := (c.O h.e).mul ν)
      (fun j => atM (ψ j) (θ j)) (c.g.m.ms.cp 1 x) = c.g.m.ms.op (swM _ _ ν h.e.ix) (c.g.m.ms.cp (fun j s => 𝒯 j (s ·)) (h.vl (pull z.w ψ) x)) := fun ν ψ => by
    let t : Mat c.F.L (((one c.b).mul ν).mul h.e.ix) ((c.O h.e).mul ν) := fun j y x => pull z.w ψ j (∏ u, (.X u + (y.2 u : ℕ)) ^ (x.1.2 u : ℕ)) y.1.2 x.2
    obtain ⟨q, ev⟩ := X.ev ν (pull z.w ψ) 𝒯 t fun _ _ _ => rfl
    have s := auxiliary_matrix_admissible (S := c.g.m.ms) (ι := one c.b) (ν := ν) (μ := h.e.ix)
    have e : (fun j => atM (ψ j) (θ j)) = fun j => swM _ _ ν h.e.ix j * t j := by
      funext j
      refine Eq.trans (Matrix.ext fun y x => ?_) (permMatrix_mul_eq_submatrix ⟨fun a => ((a.1.1, a.2), a.1.2), fun a => ((a.1.1, a.2), a.1.2), fun _ => rfl, fun _ => rfl⟩ (t j)).symm
      exact congrArg (ψ j · y.2 x.2) (show θ j y.1 x.1 = aeval (z.w j) (∏ u, (.X u + (y.1.2 u : ℕ)) ^ (x.1.2 u : ℕ) : MvPolynomial V (c.F.L j)) by
        simp only [θ, map_prod, map_pow, map_add, aeval_X, map_natCast])
    rw [e]
    exact ⟨UltrafilterModuleSystem.AsymptoticMatrixCondition.mul s q, ((moduleSystemLawsStatement_holds _ _ _ c.g.m.ms).op_mul _ _ s q _).trans (congrArg _ (ev x m))⟩
  refine transfer (valAll _ _ _ _ (tendsto_atTop_mono' _ c.H₀_ge ((tendsto_pow_atTop two_ne_zero).comp (tendsto_natCast_atTop_atTop.comp c.τ_top))) P).some (lev c P) θ (fun ε p => ?_) x _ r ψ _ (k _ _).1 (k _ _).1 (k _ _).2 (k _ _).2 (o := one c.b) (fun _ _ _ => 1) ?_ e
  · filter_upwards [size z (⌈ε⁻¹⌉₊ * card V), z.ok, h.e_eq, c.τ_pos, c.κ_le, c.κ_pos] with j a b e t q q' y x v
    have : (θ j y x).totalDegree ≤ card V * (c.sc 2 j * (z.C * c.Q j / c.Q₀ j + 1) * c.τ j ^ 2) := (totalDegree_finset_prod _ _).trans
      (Finset.sum_le_card_nsmul _ _ _ fun u _ => (totalDegree_pow _ _).trans (le_trans (Nat.mul_le_mul ((x.2 u).2.le.trans_eq (e u)) ((totalDegree_add _ _).trans (max_le
        ((totalDegree_mul _ _).trans (by
          rw [totalDegree_C, zero_add]
          exact (Finset.sup_mono (support_map_subset _ _)).trans (((Nat.le_div_iff_mul_le ((pow_pos q' _).trans_le q)).2 (b.2 u).1).trans (Nat.le_succ _))))
        (by rw [← map_natCast MvPolynomial.C, totalDegree_C]; exact Nat.zero_le _)))) (Nat.le_mul_of_pos_right _ (pow_pos t 2))))
    refine (inv_mul_le_iff₀ p).1 ((mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg _)).trans ?_)
    exact_mod_cast (Nat.mul_le_mul_left _ ((degreeOf_le_totalDegree _ _).trans this)).trans (((mul_assoc _ _ _).ge.trans a).trans (Nat.le_succ _))
  · convert ((IsQuasiIsomorphism₂.one (ι := c.O h.e)).kron (IsQuasiIsomorphism₂.unit (ι := (lev c P).ix) (θ := fun j => boxVandermonde (c.F.L j) _) (.of_forall fun _ => isUnit_gridVandermonde fun _ _ _ => Nat.cast_eq_zero.1))).mul
      (IsQuasiIsomorphism₂.equiv (ι := ((c.O h.e).mul (lev c P).ix).mul (one c.b)) fun _ => Equiv.prodUnique _ _) using 1
    refine iff_of_eq (congrArg IsQuasiIsomorphism₂ (funext fun j => ?_))
    rw [mul_functionMatrix]
    ext y x
    refine (if_congr Iff.rfl ((diagonal_mul _ _ _ _).trans ((mul_one _).trans ((aeval_monomial _ _ _).trans ?_))) rfl).trans (boole_mul _ _).symm
    rw [map_one, one_mul, Finsupp.prod_fintype _ _ fun _ => pow_zero _]; rfl
theorem grid_eq (z : Cen c V P) : ∀ j F, pull z.w (grid c P) j F = diagonal fun p => aeval (fun u => (z.N j : c.F.L j)⁻¹ * (eval (fun i => ((p i : ℕ) : 𝓞 _)) (z.a j u) : 𝓞 _)) F := fun j F =>
    congrArg diagonal (_root_.funext fun p => (comp_aeval_apply (z.w j) (aeval fun i => ((p i : ℕ) : c.F.L j)) F).trans (congrArg (aeval · F) (_root_.funext fun u => by
      have := map_eval (algebraMap (𝓞 (c.F.L j)) (c.F.L j)) (fun i => ((p i : ℕ) : 𝓞 _)) (z.a j u)
      simp only [Function.comp_def, map_natCast] at this
      simp only [Cen.w, map_mul, aeval_C, coe_aeval_eq_eval, aeval_eq_eval, ← this]; rfl)))
theorem low (h : HullContext c V) (z : Cen c V P) : ∀ᶠ j in c.UU, z.N j ≠ 0 ∧ c.sc 1 j ≤ 1 * (c.Q j / c.τ j) ∧ ∃ m : ℝ, 0 ≤ m ∧ c.sc 2 j * m ≤ (1 : ℕ) * (c.Q j / c.τ j : ℕ) ∧ ∀ s : c.F.L j →+* ℂ,
      ‖s (z.N j)‖ ≤ Real.exp m ∧ ∀ (p : (lev c P).ix.ι j) u, ∀ i ≤ c.Q j, ‖s (eval (fun i => ((p i : ℕ) : 𝓞 (c.F.L j))) (z.a j u) + z.N j * i : 𝓞 (c.F.L j))‖ ≤ Real.exp m := by
    filter_upwards [z.ok, size z (2 * card P + 7), size z 1, (c.sc_Q 1 (r := 0) (i := 1) (by omega) (by simpa using c.E_pos)).lt, c.τ_pos, c.κ_le, c.κ_pos, c.eventually_logScale_le₂,
      (c.sc_top (i := 2) (by omega)).eventually_gt_atTop 0, c.Q_top.eventually_ge_atTop 2] with j a b b' f t q q' lg s2 Q2
    have q := (pow_pos q' _).trans_le q
    set D := z.C * c.Q j / c.Q₀ j
    have hD : (z.C * c.Q j / c.Q₀ j : ℝ) ≤ (D + 1 : ℕ) := (div_le_iff₀ (Nat.cast_pos.2 q)).2 (by exact_mod_cast (Nat.lt_div_mul_add q).le.trans_eq (Nat.succ_mul _ _).symm)
    have DQ : D + 1 ≤ c.Q j := le_trans (by rw [one_mul]; exact (Nat.le_mul_of_pos_left _ s2).trans (Nat.le_mul_of_pos_right _ (pow_pos t 2))) b'
    have n := fun s => (a.2 h.ne.some).2 _ (.inl rfl) s |>.trans (Real.exp_le_exp.2 hD)
    have w : Real.exp (D + 1 : ℕ) * (c.Q j ^ (card P + D + 2) : ℕ) ≤ Real.exp ((2 * card P + 7) * (D + 1) * c.τ j : ℕ) := by
      rw [Nat.cast_pow, ← Real.exp_log (x := c.Q j) (by positivity), ← Real.exp_nat_mul, ← Real.exp_add]
      refine Real.exp_le_exp.2 ((add_le_add_right (mul_le_mul_of_nonneg_left lg (Nat.cast_nonneg _)) _).trans ?_)
      exact_mod_cast (by nlinarith [Nat.le_mul_of_pos_right D t, Nat.zero_le (card P * D * c.τ j)])
    refine ⟨a.1, by simpa using (Nat.le_div_iff_mul_le t).2 (by simpa using f.le), _, Nat.cast_nonneg _, ?_, fun s => ⟨(n s).trans (le_trans (le_mul_of_one_le_right
      (by positivity) (Nat.one_le_cast.2 (Nat.one_le_pow _ _ (by omega)))) w), fun p u i hi => le_trans ?_ w⟩⟩
    · exact_mod_cast ((Nat.le_div_iff_mul_le t).2 (le_of_eq_of_le (by ring) b)).trans_eq (one_mul _).symm
    have := norm_eval (z.a j u) s (Q := c.Q j) (by omega) ((Nat.le_div_iff_mul_le q).2 (a.2 u).1) (fun m => ((a.2 u).2 _ (.inr ⟨m, rfl⟩) s).trans (Real.exp_le_exp.2 hD))
      (p ·) fun i => Nat.lt_succ_iff.1 (p i).2
    change ‖(s.comp (algebraMap (𝓞 _) _)) _‖ ≤ _
    rw [map_add, map_mul, map_natCast]
    refine (norm_add_le _ _).trans ((add_le_add this ((norm_mul_le _ _).trans (mul_le_mul (n s) (Complex.norm_natCast _).le (norm_nonneg _) (by positivity)))).trans ?_)
    rw [← mul_add, ← Nat.cast_add]
    gcongr
    have := Nat.mul_le_mul_right (c.Q j ^ D) (Nat.pow_le_pow_left DQ (card P))
    rw [← pow_add] at this
    rw [pow_add]
    exact (add_le_add this (hi.trans (Nat.le_mul_of_pos_left _ (pow_pos (by omega) (card P + D))))).trans
      ((mul_one_add _ _).symm.trans_le (Nat.mul_le_mul_left _ (by clear * - Q2; nlinarith)))
end To

end TranscendenceDegreeOne.E
