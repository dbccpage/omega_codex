import Gln.AnabelianGeometry.TeichmullerForms.Moduli.NodalFibre
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Nodal.Derivations
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Deformation

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli
open Rigidity WithZero MulAction Series Polynomial Nodal Nodal.Point

variable {k E : Type} [Field k] [IsAlgClosed k] [CharZero k] [CommRing E] [Algebra k E] [IsFunctionRing k E]
  {G : Type} [Group G] [Fintype G] [MulSemiringAction G E] [SMulCommClass G k E] {n g : ℕ}
  {W : Cover G n k} {Δ : k[X]}

namespace Nodal

theorem isDeformation_torsion {c : Series G n k →ₗ[k] Series G n k} (h : W.IsAdmissible Δ) (hc : W.IsDeformation c)
    {w : Series G n k} (hw : w ∈ W.ring) : poly Δ * c w ∈ W.ring ∧ c (poly Δ * w) ∈ W.ring := by
  let N : Submodule W.ring (Series G n k) := ⟨W.ring.toAddSubmonoid, fun a _ h => W.ring.mul_mem a.2 h⟩
  let d : Derivation k W.ring (Series G n k ⧸ N) := .mk' (N.mkQ.restrictScalars k ∘ₗ c ∘ₗ W.ring.val.toLinearMap)
    fun a b => (Submodule.Quotient.eq N).2 (by rw [← sub_sub]; exact hc.leibniz _ a.2 _ b.2)
  let x : W.ring := ⟨coord, W.coord_mem⟩
  have hx : d x = 0 := (Submodule.Quotient.mk_eq_zero N).2 hc.coord_mem
  have h₁ := branch_smul_derivation h d rfl hx ⟨w, hw⟩
  have h₂ : d (aeval x Δ * ⟨w, hw⟩) = 0 := by rw [d.leibniz, h₁, d.map_aeval, hx, smul_zero, smul_zero, add_zero]
  rw [← aeval_subalgebra_coe Δ _ x]
  exact ⟨(Submodule.Quotient.mk_eq_zero N).1 h₁, (Submodule.Quotient.mk_eq_zero N).1 h₂⟩

theorem Point.coeff_aeval_mul_derivation {P : Point k E} {x f : E} (hx : IsNonconstant k x) (hP : x ∈ P.stalk 0) {m : ℤ}
    (hf : f ∈ P.stalk m) {p : k[X]} (hp : p.IsRoot (P.eval x)) :
    (P.ordDiff x + 1 : k) * P.coeff m (aeval x p * derivation k x f) = -m * p.derivative.eval (P.eval x) * P.coeff m f := by
  have := eval_aeval_mul hx hP (Point.mul_mem (derivation_mem hx hf) (P.power_mem (-m))) hp
  rw [← mul_assoc, coeff_mul_power, residue_eq, mul_right_comm _ (P.power _), P.derivation_mul_diff hx, coeff_mul_power,
    coeff_diff] at this
  simp at this
  linear_combination this

def Coordinate.pull (j : Coordinate k G n E) : (Series G n k →ₗ[k] Series G n k) →ₗ[k] E →ₗ[k] E :=
  LinearMap.llcomp k _ _ _ j.expand.toLinearMap.leftInverse ∘ₗ LinearMap.lcomp k _ j.expand.toLinearMap

theorem Coordinate.pull_eq (j : Coordinate k G n E) {c : Series G n k →ₗ[k] Series G n k} {w f : E}
    (h : j.expand f = c (j.expand w)) : j.pull c w = f :=
  (congrArg _ h.symm).trans (LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.2 j.injective) f)

namespace Gluing.Models
variable {X : Gluing k E} {j : Coordinate k G n E} (h : X.Models j W Δ) {c : Series G n k →ₗ[k] Series G n k}
  {P : Point k E}

def smoothing (h : X.Models j W Δ) (P : Point k E) : (Series G n k →ₗ[k] Series G n k) →ₗ[k] k := h.nodeCoeff P ∘ₗ j.pull

theorem smoothing_of_notMem (hP : P ∉ X.branches) : h.smoothing P = 0 := by
  rw [smoothing, h.nodeCoeff_of_notMem hP, LinearMap.zero_comp]

include h in
theorem expand_pull (hc : W.IsDeformation c) {w : E} (hw : j.expand w ∈ W.ring) : j.expand (j.pull c w) = c (j.expand w) := by
  obtain ⟨f, hf⟩ : ∃ f, j.expand f = _ := h.range_eq.ge ⟨Δ, h.branch.monic, (isDeformation_torsion h.isAdmissible hc hw).1⟩
  rw [j.pull_eq hf, hf]

include h in
theorem isTorsionDerivation (hc : W.IsDeformation c) : IsTorsionDerivation j W Δ (j.pull c) where
  leibniz v w hv hw := by simpa [h.expand_pull hc, hv, hw, W.ring.mul_mem] using hc.leibniz _ hv _ hw
  mul_apply w hw := by
    simpa [h.expand_pull hc hw, j.expand_aeval, mul_comm] using (isDeformation_torsion h.isAdmissible hc hw).1
  apply_mul w hw := by
    simpa [h.expand_pull hc, j.expand_aeval, W.ring.mul_mem (W.poly_mem Δ) hw] using (isDeformation_torsion h.isAdmissible hc hw).2

include h in
private theorem pull_smul (hc : W.IsDeformation c) (γ : G) {w : E} (hw : j.expand w ∈ W.ring) (hP : j.x ∈ P.stalk 0) :
    j.pull c (γ • w) - γ • j.pull c w ∈ P.stalk 0 :=
  j.mem_stalk_of_mem_ring (W := W) (by simpa [h.expand_pull hc, j.expand_smul, W.smul_mem, hw] using hc.equivariant γ _ hw) hP

theorem smoothing_partner (hc : W.IsDeformation c) (P : Point k E) :
    h.smoothing (X.partner P) c = h.smoothing P c := h.nodeCoeff_partner (h.isTorsionDerivation hc) P

private theorem exists_polar_pull (hc : W.IsDeformation c) : ∃ ξ, ∀ w, j.expand w ∈ W.ring → ∀ P : Point k E, j.x ∈ P.stalk 0 →
    j.pull c w - (h.smoothing P c * (X.partner P).coeff (-1) w) • P.power 1 - ξ * derivation k j.x w ∈ P.stalk 0 := by
  refine (h.exists_vectorField (h.isTorsionDerivation hc)).imp fun ξ H w hw P hP => ?_
  have : j.pull c w - h.smoothing P c • _ - _ ∈ P.stalk 0 := (H w hw P hP).1
  by_cases e : P ∈ X.branches
  · convert add_mem this (Submodule.smul_mem _ (h.smoothing P c) (nodeDerivation_sub_mem e w)) using 1
    module
  · simpa [h.smoothing_of_notMem e] using this

theorem exists_coeff_pull (hc : W.IsDeformation c) (hP : j.x ∈ P.stalk 0) : ∃ m, ∀ w, j.expand w ∈ W.ring → w ∈ P.stalk m →
    j.pull c w ∈ P.stalk 1 ∧ P.coeff 1 (j.pull c w) = h.smoothing P c * (X.partner P).coeff (-1) w := by
  obtain ⟨ξ, H⟩ := h.exists_polar_pull hc
  refine (exists_mul_derivation_mem j P ξ 0).imp fun m hm w hw e => ?_
  have := (Submodule.sub_mem_iff_left _ (hm w e)).1 (H w hw P hP)
  exact ⟨(Submodule.sub_mem_iff_left _ (Submodule.smul_mem _ _ (P.power_mem 1))).1 (mem_of_le this),
    by simpa using coeff_congr (l := 1) this⟩

include h in
private theorem exists_test (e : P ∈ X.branches) (m : ℤ) :
    ∃ w, j.expand w ∈ W.ring ∧ w ∈ P.stalk m ∧ w ∈ (X.partner P).stalk (-1) ∧ (X.partner P).coeff (-1) w = 1 := by
  obtain ⟨w, a, b, c⟩ := h.exists_single (h.finite _ (partner_mem e)) (power_mem _ _) {P} (min m (-2))
  exact ⟨w, a, mem_of_le (c P (by simp) (partner_ne e).symm (h.finite P e)),
    (valuation_eq_of_sub_mem (valuation_power _ _) b).le, by simpa using coeff_congr (l := -1) b⟩

private theorem smoothing_smul_aux (hc : W.IsDeformation c) (γ : G) (P : Point k E) :
    h.smoothing (γ • P) c * (γ • X.partner P).coeff (-1) (γ • (X.partner P).power (-1)) =
      h.smoothing P c * (γ • P).coeff 1 (γ • P.power 1) := by
  by_cases! e : P ∉ X.branches
  · simp [h.smoothing_of_notMem, e, smul_mem_branches h.partner_smul]
  have fin := h.finite _ ((smul_mem_branches h.partner_smul γ).2 e)
  obtain ⟨l, hl⟩ := h.exists_coeff_pull hc (h.finite P e)
  obtain ⟨m, hm⟩ := h.exists_coeff_pull hc fin
  obtain ⟨w, hw, a, b, d⟩ := h.exists_test e (min l m)
  obtain ⟨h₁, h₂⟩ := hl w hw (mem_of_le a)
  have := (hm (γ • w) (j.expand_smul γ w ▸ W.smul_mem γ _ hw) (by simpa using mem_of_le (m := m) a)).2
  rwa [coeff_congr (h.pull_smul hc γ hw fin), h.partner_smul, smul_coeff γ h₁, smul_coeff γ b, h₂, d, mul_one, one_mul, eq_comm] at this

theorem smoothing_smul (hc : W.IsDeformation c) (γ : G) (P : Point k E) :
    h.smoothing (γ • P) c * (γ • P).coeff (-1) (γ • P.parameter.1) *
      (γ • X.partner P).coeff (-1) (γ • (X.partner P).parameter.1) = h.smoothing P c := by
  rw [← power_neg_one, ← power_neg_one, mul_right_comm, h.smoothing_smul_aux hc, mul_assoc,
    ← Point.coeff_mul (r := 0) (l := 1) (m := -1) (by simp [power_mem]) (by simp [power_mem]), ← smul_mul', power_mul_power]
  simp

theorem exists_polar (hc : W.IsDeformation c) : ∃ ξ : E, (∀ γ : G, γ • ξ = ξ) ∧
    ∀ w, j.expand w ∈ W.ring → ∃ f, j.expand f = c (j.expand w) ∧ ∀ P : Point k E, j.x ∈ P.stalk 0 →
      f - ξ * derivation k j.x w - (h.smoothing P c * (X.partner P).coeff (-1) w) • (P.parameter⁻¹ : Eˣ).1 ∈
        P.stalk 0 := by
  obtain ⟨ξ, H⟩ := h.exists_polar_pull hc
  refine ⟨mean k G ξ, by simp, fun w hw => ⟨_, h.expand_pull hc hw, fun P hP => ?_⟩⟩
  rw [sub_right_comm, ← power_one]
  refine sub_map_mean_mem (.mulRight k (derivation k j.x w)) fun γ => ?_
  obtain ⟨w, rfl⟩ : ∃ v, γ • v = w := MulAction.surjective γ w
  obtain ⟨P, rfl⟩ : ∃ Q, γ • Q = P := MulAction.surjective γ P
  replace hw : j.expand w ∈ W.ring := by simpa [j.expand_smul] using W.smul_mem γ⁻¹ _ hw
  have fin : j.x ∈ P.stalk 0 := by simpa using hP
  have move {f m} (hf : f ∈ P.stalk m) : γ • f ∈ (γ • P).stalk m := by simpa
  have := smul_coeff γ (sub_eval_mem (j.mem_stalk_of_mem_ring hw (h.finite_partner fin)))
  simp [smul_sub] at this
  rw [h.partner_smul, this, mul_left_comm, h.smoothing_smul_aux hc]
  convert add_mem (add_mem (move (H w hw P fin)) (h.pull_smul hc γ hw hP))
    (Submodule.smul_mem _ (h.smoothing P c * (X.partner P).coeff (-1) w) (sub_power_mem (move (P.power_mem 1)))) using 1
  simp only [smul_sub, smul_mul', j.smul_derivation, smul_comm γ (_ : k), LinearMap.mulRight_apply]
  simp only [Algebra.smul_def (R := k) (A := E), map_mul]
  ring

theorem smoothing_eq_zero_of_eval (hc : W.IsDeformation c) (e : P ∈ X.branches) (h₀ : h.smoothing P c = 0) {Q : Point k E}
    (hQ : Q.eval j.x = P.eval j.x) : h.smoothing Q c = 0 := by
  by_cases! b : Q ∉ X.branches
  · simp [h.smoothing_of_notMem b]
  obtain ⟨γ, rfl | rfl⟩ := h.simple.conjugate Q P (h.canonical_pos b) (h.canonical_pos e) hQ
  · rw [← h.smoothing_smul hc γ, h₀, zero_mul, zero_mul]
  · rw [← h.smoothing_partner hc, ← h.smoothing_smul hc γ, h₀, zero_mul, zero_mul]

theorem forall_smoothing_eq_zero_iff (hc : W.IsDeformation c) :
    (∀ P, h.smoothing P c = 0) ↔ ∃ p, ∀ w ∈ W.ring, c w - poly p * deriv w ∈ W.ring := by
  refine ⟨fun h₀ => ?_, fun ⟨p, hp⟩ P => ?_⟩
  · obtain ⟨ξ, H⟩ := h.exists_vectorField (h.isTorsionDerivation hc)
    replace H (w) (hw : w ∈ W.ring) : c w - j.expand ξ * Series.deriv w ∈ W.ring := by
      obtain ⟨w, rfl⟩ := h.exists_of_mem_ring hw
      rw [← h.expand_pull hc hw, ← j.expand_derivation, ← map_mul, ← map_sub, h.mem_ring]
      simpa [show ∀ P, h.nodeCoeff P (j.pull c) = 0 from h₀] using H w hw
    replace H (w) (hw : w ∈ W.ring) : c w - mean k G (j.expand ξ) * Series.deriv w ∈ W.ring :=
      sub_map_mean_mem (N := W.ring.toSubmodule) (.mulRight k (Series.deriv w)) fun γ => by
        have := W.smul_mem γ⁻¹ w hw
        simpa [smul_sub, deriv_group_smul] using add_mem (hc.equivariant γ _ this) (W.smul_mem γ _ (H _ this))
    have mem : mean k G (j.expand ξ) ∈ W.ring := by simpa [deriv_coord] using sub_mem hc.coord_mem (H _ W.coord_mem)
    obtain ⟨η, hη⟩ := Covers.exists_isGenerator h.isAdmissible
    refine (hη.exists_sub_mul_mem mem fun γ => smul_mean γ _).imp fun p hp w hw => ?_
    simpa [sub_mul] using add_mem (H w hw) (hη.mul_mem_ring (sub_mem mem (W.poly_mem p)) hp (W.deriv_mem_dualizing hw))
  by_cases! e : P ∉ X.branches
  · simp [h.smoothing_of_notMem e]
  obtain ⟨l, hl⟩ := h.exists_coeff_pull hc (h.finite P e)
  obtain ⟨m, hm⟩ := exists_mul_derivation_mem j P (aeval j.x p) 0
  obtain ⟨w, hw, a, -, b⟩ := h.exists_test e (min l m)
  have := hp _ hw
  rw [← h.expand_pull hc hw, ← j.expand_derivation, ← j.expand_aeval, ← map_mul, ← map_sub] at this
  rw [← coeff_eq_zero (l := 1) (hm w (mem_of_le a)), ← coeff_congr (j.mem_stalk_of_mem_ring this (h.finite P e)),
    (hl w hw (mem_of_le a)).2, b, mul_one]

theorem smoothing_mulLeft (hc : W.IsDeformation c) (q : k[X]) : W.IsDeformation (.mulLeft k (poly q) ∘ₗ c) ∧
    ∀ P, h.smoothing P (.mulLeft k (poly q) ∘ₗ c) = q.eval (P.eval j.x) * h.smoothing P c := by
  have mul {w} := W.ring.mul_mem (y := w) (W.poly_mem q)
  refine ⟨⟨mul hc.coord_mem, fun v hv w hw => by simpa [mul_sub, mul_left_comm] using mul (hc.leibniz v hv w hw),
    fun γ w hw => by simpa [mul_sub, smul_poly] using mul (hc.equivariant γ w hw)⟩, fun P => ?_⟩
  by_cases! e : P ∉ X.branches
  · simp [h.smoothing_of_notMem e]
  have fin := h.finite P e
  simp only [smoothing, LinearMap.comp_apply, h.nodeCoeff_of_mem e]
  rw [← eval_aeval fin, ← Point.coeff_mul (r := 1) (aeval_mem fin q) (h.node_equation (h.isTorsionDerivation hc) e).1]
  exact congrArg _ (j.pull_eq (by simp [j.expand_aeval, h.expand_pull hc (h.localCoordinate_spec (h.finite_partner fin)).1]))

theorem smoothing_eq_zero_iff (hc : W.IsDeformation c) (hP : P ∈ X.branches) : h.smoothing P c = 0 ↔
    ∃ p q : k[X], q.eval (P.eval j.x) ≠ 0 ∧ ∀ w ∈ W.ring, poly q * c w - poly p * deriv w ∈ W.ring := by
  classical
  have key (q : k[X]) := h.forall_smoothing_eq_zero_iff (h.smoothing_mulLeft hc q).1
  simp only [(h.smoothing_mulLeft hc _).2, mul_eq_zero] at key
  refine ⟨fun h₀ => ?_, fun ⟨p, q, hq, H⟩ => ((key q).2 ⟨p, H⟩ P).resolve_left hq⟩
  obtain ⟨q, hq⟩ := exists_eval_derivative (X.branches.image (·.eval j.x)) (Pi.single (P.eval j.x) 1) 0
  rw [Finset.forall_mem_image] at hq
  refine ((key q).1 fun Q => ?_).imp fun p H => ⟨q, by simp [hq hP], H⟩
  by_cases! e : Q ∉ X.branches
  · simp [h.smoothing_of_notMem e]
  exact (ne_or_eq _ _).imp (fun n => by simp [hq e, n]) (h.smoothing_eq_zero_of_eval hc hP h₀)

include h in
theorem poly_mul_deriv_mem_iff (p : k[X]) :
    (∀ w ∈ W.ring, poly p * deriv w ∈ W.ring) ↔ ∀ a, Δ.IsRoot a → p.IsRoot a := by
  rw [← j.expand_aeval, h.vectorField_iff]
  refine ⟨fun H a ha => ?_, fun H P fin => ?_⟩
  · obtain ⟨P, hP, rfl⟩ := h.branch.exists_point a ha
    exact (eval_aeval (finite_of_critical hP) p).symm.trans (coeff_eq_zero (H P (finite_of_critical hP)))
  have := X.canonical_bounds P j.x
  by_cases hP : 0 < X.canonical j.x P
  exacts [mem_of_le (aeval_mem_of_isRoot j.isNonconstant fin (H _ (h.isRoot hP))), mem_of_le (aeval_mem fin p)]

theorem smoothing_weight (hc : W.IsDeformation c) {p r : k[X]} {μ : k}
    (hp : ∀ w ∈ W.ring, poly p * deriv w ∈ W.ring)
    (hμ : ∀ w ∈ W.ring, c (poly p * deriv w) - poly p * deriv (c w) - μ • c w - poly r * deriv w ∈ W.ring)
    (hP : h.smoothing P c ≠ 0) : μ * Nat.card (stabilizer G P) = 2 * p.derivative.eval (P.eval j.x) := by
  have e : P ∈ X.branches := by_contra fun e => by simp [h.smoothing_of_notMem e] at hP
  have fin := h.finite P e
  have root := (h.poly_mul_deriv_mem_iff p).1 hp _ (h.isRoot (h.canonical_pos e))
  obtain ⟨l, hl⟩ := h.exists_coeff_pull hc fin
  obtain ⟨m, hm⟩ := exists_mul_derivation_mem j P (aeval j.x p) l
  obtain ⟨m', hm'⟩ := exists_mul_derivation_mem j P (aeval j.x r) 0
  obtain ⟨w, hw, a, b, d⟩ := h.exists_test e (min l (min m m'))
  have hw' : j.expand (aeval j.x p * derivation k j.x w) ∈ W.ring := by simpa [j.expand_aeval, j.expand_derivation] using hp _ hw
  have key := coeff_eq_zero (l := 1) <| j.mem_stalk_of_mem_ring (W := W) (f := j.pull c (aeval j.x p * derivation k j.x w) -
    aeval j.x p * derivation k j.x (j.pull c w) - μ • j.pull c w - aeval j.x r * derivation k j.x w)
    (by simpa [h.expand_pull hc hw, h.expand_pull hc hw', j.expand_aeval, j.expand_derivation] using hμ _ hw) fin
  obtain ⟨h₁, h₂⟩ := hl w hw (mem_of_le a)
  have h₃ := coeff_aeval_mul_derivation j.isNonconstant fin h₁ root
  have h₄ := coeff_aeval_mul_derivation j.isNonconstant (h.finite_partner fin) b (h.eval_partner_x P ▸ root)
  simp only [map_sub, map_smul, (hl _ hw' (hm w (mem_of_le a))).2, coeff_eq_zero (l := 1) (hm' w (mem_of_le a)), h₂, d,
    h.eval_partner_x, h.ordDiff_partner, smul_eq_mul] at key h₃ h₄
  rw [← Int.cast_natCast, ← h.simple.node P e]
  refine mul_right_cancel₀ hP ?_
  push_cast at h₃ h₄ ⊢
  linear_combination h.smoothing P c * h₄ - h₃ - (P.ordDiff j.x + 1 : k) * key

end Gluing.Models
end Nodal

open Module in
theorem Cover.IsStable.card_le_natDegree (h : W.IsStable g Δ) {ι : Type} [Fintype ι]
    (c : ι → Series G n k →ₗ[k] Series G n k) (hc : ∀ i, W.IsDeformation (c i))
    (hi : ∀ a : ι → k, (∀ w ∈ W.ring, ∑ i, a i • c i w ∈ W.ring) → a = 0) : Fintype.card ι ≤ Δ.natDegree := by
  classical
  obtain ⟨E, _, _, _, _, _, j, hj⟩ := exists_functionRing W
  obtain ⟨X, H, -⟩ := h.exists_models j hj
  let L := Fintype.linearCombination k c
  have hL (a : ι → k) (w) : L a w = ∑ i, a i • c i w := by simp [L, Fintype.linearCombination_apply]
  have comb (a : ι → k) : W.IsDeformation (L a) := by
    have sum {f : ι → Series G n k} (hf : ∀ i, f i ∈ W.ring) : ∑ i, a i • f i ∈ W.ring :=
      sum_mem fun i _ => W.ring.smul_mem (hf i) _
    exact ⟨by simpa [hL] using sum fun i => (hc i).coord_mem,
      fun v hv w hw => by simpa [hL, smul_sub, Finset.mul_sum] using sum fun i => (hc i).leibniz v hv w hw,
      fun γ w hw => by simpa [hL, smul_sub, Finset.smul_sum, smul_comm γ] using sum fun i => (hc i).equivariant γ w hw⟩
  let R := Δ.roots.toFinset
  let D := {a ∈ R | 1 < Δ.rootMultiplicity a}
  have hR {a} : a ∈ R ↔ Δ.IsRoot a := by simp [R, h.monic.ne_zero]
  have count : R.card + D.card ≤ Δ.natDegree := by
    rw [← IsAlgClosed.card_roots_eq_natDegree, ← Multiset.toFinset_sum_count_eq, Finset.card_filter, Finset.card_eq_sum_ones,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a ha => ?_
    have := (rootMultiplicity_pos h.monic.ne_zero).2 (hR.1 ha)
    rw [count_roots]; split_ifs <;> omega
  choose P h₁ h₂ using fun a : D => H.one_lt_rootMultiplicity_iff.1 (Finset.mem_filter.1 a.2).2
  let F : (ι → k) →ₗ[k] D → k := .pi fun a => H.smoothing (P a) ∘ₗ L
  have (a : LinearMap.ker F) := (H.forall_smoothing_eq_zero_iff (comb a)).1 fun Q => by
    by_cases! e : Q ∉ X.branches
    · simp [H.smoothing_of_notMem e]
    let b : D := ⟨Q.eval j.x, by simp [D, hR.2 (H.isRoot (H.canonical_pos e)), H.branch.node Q e]⟩
    exact H.smoothing_eq_zero_of_eval (comb a) (h₁ b) (congrFun a.2 b) (h₂ b).symm
  choose p hp using this
  let b := finBasis k (LinearMap.ker F)
  have : LinearIndependent k fun l (a : R) => (p (b l)).eval a.1 := Fintype.linearIndependent_iff.2 fun s hs => by
    refine Fintype.linearIndependent_iff.1 b.linearIndependent s (Subtype.ext (hi _ fun w hw => ?_))
    rw [← hL]
    simpa [smul_sub, Finset.sum_mul] using add_mem (W.ring.sum_mem (t := .univ) fun l _ => W.ring.smul_mem (hp (b l) w hw) (s l))
      ((H.poly_mul_deriv_mem_iff (∑ l, s l • p (b l))).2
        (fun a ha => by simpa [eval_finsetSum] using congrFun hs ⟨a, hR.2 ha⟩) w hw)
  have h₃ := this.fintype_card_le_finrank
  have h₄ := F.finrank_range_add_finrank_ker
  have h₅ := (LinearMap.range F).finrank_le
  simp only [finrank_fintype_fun_eq_card, Fintype.card_coe, Fintype.card_fin] at h₃ h₄ h₅
  omega

end MainClauses.AnabelianReciprocity.Forms.Moduli
