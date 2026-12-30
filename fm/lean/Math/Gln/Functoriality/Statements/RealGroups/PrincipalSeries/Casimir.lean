import Gln.Functoriality.Statements.Statements.LanglandsQuotients.RealQuotients
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Statement
section
open Matrix Complex
open scoped ContDiff
set_option linter.unusedSectionVars false
noncomputable section
namespace InducedModule.CasimirScalarAction
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc
open LocalHarmonicAnalysis.Lr (Eqv G)
open LocalHarmonicAnalysis.Lr.D (MM ch fac)
variable {n : ℕ} {e : Fin n → ℕ} {u : Fin n → ℂ} {f : G ℝ n → ℂ}

theorem lieDeriv_blockTriangular_one (h : Eqv (ch e u) f) {U : MM n} (hU : U.BlockTriangular id) :
    lD U f 1 = (∑ c, (u c + rhoB n c) * U c c) * f 1 := by
  have d (i j) : HasDerivAt (fun t => (matrixExpGL U t).val i j) (U i j) 0 := by simpa [expG_zero] using exp_deriv U 0 i j
  have b : HasDerivAt (fun t => exp (∑ c, Real.log ((matrixExpGL U t).val c c) * (u c + rhoB n c)) * f 1) _ 0 :=
    (HasDerivAt.fun_sum fun c _ => (((d c c).log (by simp [expG_zero])).ofReal_comp.mul_const _)).cexp.mul_const _
  refine (lD_eq_of_hasDerivAt (b.congr_of_eventuallyEq ?_)).trans (by simp [expG_zero, mul_comm])
  have : ∀ᶠ t in nhds (0 : ℝ), ∀ c, 0 < (matrixExpGL U t).val c c := Filter.eventually_all.2 fun c =>
    (d c c).continuousAt.eventually (lt_mem_nhds (by simp [expG_zero]))
  filter_upwards [this] with t ht
  have e1 := h (matrixExpGL U t) 1 (by rw [expG_val]; exact BlockTriangular.exp (fun _ _ l => by simp [hU l]))
  rw [mul_one] at e1
  rw [one_mul, e1, exp_sum]
  congr 1
  exact Finset.prod_congr rfl fun c _ => fac _ _ _ (ht c)

theorem equivariant_lieDeriv {χ : Fin n → ℝ → ℂ} (h : Eqv χ f) (X : MM n) : Eqv χ (lD X f) := fun b g hb => by
  show deriv (fun t : ℝ => f (b * g * (MonoidHom.id _) (matrixExpGL X t))) 0 =
    cB χ b * deriv (fun t : ℝ => f (g * (MonoidHom.id _) (matrixExpGL X t))) 0
  simp only [mul_assoc, h b _ hb]
  exact deriv_const_mul_field _

theorem equivariant_rightTranslate {χ : Fin n → ℝ → ℂ} (h : Eqv χ f) (k : G ℝ n) : Eqv χ (rt k f) := fun b g hb => by
  simp only [rt, mul_assoc]
  exact h b _ hb

theorem tri_single {a b : Fin n} (h : a ≤ b) : (single a b (1 : ℝ)).BlockTriangular id := fun p q hq => by
  simp only [id] at hq
  rw [single_apply_of_ne]
  rintro ⟨rfl, rfl⟩
  exact absurd hq (not_lt.2 h)

theorem wt_single (l : Fin n → ℂ) (a b : Fin n) :
    ∑ c, l c * (((single a b (1 : ℝ)) c c : ℝ) : ℂ) = if a = b then l a else 0 := by
  by_cases h : a = b
  · subst h
    rw [if_pos rfl, Finset.sum_eq_single a (fun c _ hc => by simp [Ne.symm hc]) (by simp)]
    simp
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun c _ => ?_
    have : (single a b (1 : ℝ)) c c = 0 := single_apply_of_ne _ _ _ _ _ (by rintro ⟨rfl, rfl⟩; exact h rfl)
    simp [this]

abbrev lam (u : Fin n → ℂ) (c : Fin n) : ℂ := u c + rhoB n c

theorem up (h : Eqv (ch e u) f) {a b : Fin n} (hab : a < b) : lD (single a b (1 : ℝ)) f 1 = 0 := by
  rw [lieDeriv_blockTriangular_one h (tri_single hab.le), wt_single (lam u), if_neg hab.ne, zero_mul]

theorem dg (h : Eqv (ch e u) f) (a : Fin n) : lD (single a a (1 : ℝ)) f 1 = lam u a * f 1 := by
  rw [lieDeriv_blockTriangular_one h (tri_single le_rfl), wt_single (lam u), if_pos rfl]

theorem dg2 (h : Eqv (ch e u) f) (a b : Fin n) :
    lD (single a a (1 : ℝ) - single b b (1 : ℝ)) f 1 = (lam u a - lam u b) * f 1 := by
  have t : (single a a (1 : ℝ) - single b b (1 : ℝ)).BlockTriangular id := fun p q hq => by
    rw [Matrix.sub_apply, tri_single le_rfl hq, tri_single le_rfl hq, sub_zero]
  rw [lieDeriv_blockTriangular_one h t]
  simp only [Matrix.sub_apply, ofReal_sub, mul_sub, Finset.sum_sub_distrib]
  rw [wt_single (lam u), wt_single (lam u), if_pos rfl, if_pos rfl]

theorem term (hs : SmoothG f) (h : Eqv (ch e u) f) (i j : Fin n) :
    lD (single i j (1 : ℝ)) (lD (single j i (1 : ℝ)) f) 1 =
      ((if i = j then lam u i ^ 2 else 0) + if j < i then lam u i - lam u j else 0) * f 1 := by
  rcases lt_trichotomy i j with l | rfl | l
  · rw [up (equivariant_lieDeriv h _) l, if_neg l.ne, if_neg (not_lt.2 l.le)]; simp
  · rw [dg (equivariant_lieDeriv h _), dg h, if_pos rfl, if_neg (lt_irrefl _)]; ring
  · rw [if_neg l.ne', if_pos l, LocalHarmonicAnalysis.Lr.F.lD_lD_eq_commutator_add hs (single j i (1 : ℝ)) (single i j (1 : ℝ)), Pi.add_apply, up (equivariant_lieDeriv h _) l]
    have : single i j (1 : ℝ) * single j i (1 : ℝ) - single j i (1 : ℝ) * single i j (1 : ℝ) =
        single i i (1 : ℝ) - single j j (1 : ℝ) := by simp [single_mul_single_same]
    rw [this, dg2 h]; ring

theorem sum_lt (l : Fin n → ℂ) : ∑ i : Fin n, ∑ j : Fin n, (if j < i then l i - l j else 0) =
    -2 * ∑ c, rhoB n c * l c := by
  have e1 (i : Fin n) : ∑ j : Fin n, (if j < i then l i else 0) = (i : ℂ) * l i := by
    rw [← Finset.sum_filter, Finset.sum_const, show Finset.univ.filter (· < i) = Finset.Iio i from by ext; simp,
      Fin.card_Iio]; simp
  have e2 (j : Fin n) : ∑ i : Fin n, (if j < i then l j else 0) = ((n : ℂ) - 1 - j) * l j := by
    rw [← Finset.sum_filter, Finset.sum_const, show Finset.univ.filter (j < ·) = Finset.Ioi j from by ext; simp,
      Fin.card_Ioi, nsmul_eq_mul]
    have := j.2
    congr 1
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
  have : ∀ i j : Fin n, (if j < i then l i - l j else 0) = (if j < i then l i else 0) - if j < i then l j else 0 := by
    intro i j; split_ifs <;> simp
  simp only [this, Finset.sum_sub_distrib, e1]
  rw [Finset.sum_comm (f := fun i j => if j < i then l j else 0)]
  simp only [e2, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [rhoB]; ring

def cz (n : ℕ) : ℂ := -∑ c, rhoB n c ^ 2

theorem casimir_apply_one (hs : SmoothG f) (h : Eqv (ch e u) f) :
    ∑ i, ∑ j, lD (single i j (1 : ℝ)) (lD (single j i (1 : ℝ)) f) 1 = (∑ a, u a ^ 2 + cz n) * f 1 := by
  simp only [term hs h, ← Finset.sum_mul, Finset.sum_add_distrib]
  rw [sum_lt]
  congr 1
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, cz, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  ring

end InducedModule.CasimirScalarAction
end
end
section
open Matrix Complex
open scoped ContDiff
set_option linter.unusedSectionVars false
noncomputable section
namespace InducedModule.CasimirScalarAction
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc
open LocalHarmonicAnalysis.Lr (Eqv G)
open LocalHarmonicAnalysis.Lr.D (MM ch)
variable {n : ℕ} {e : Fin n → ℕ} {u : Fin n → ℂ} {f : G ℝ n → ℂ}

def bl (hs : SmoothG f) : MM n →ₗ[ℝ] MM n →ₗ[ℝ] (G ℝ n → ℂ) :=
  LinearMap.mk₂ ℝ (fun X Y => lD X (lD Y f))
    (fun X X' Y => (lX (smoothG_lieDerivative hs Y)).map_add X X')
    (fun c X Y => (lX (smoothG_lieDerivative hs Y)).map_smul c X)
    (fun X Y Y' => by
      rw [show lD (Y + Y') f = lD Y f + lD Y' f from (lX hs).map_add Y Y']
      exact funext fun g => lD_eq_of_hasDerivAt ((hasDerivAt_lD_of_smoothG (smoothG_lieDerivative hs Y) X g).add (hasDerivAt_lD_of_smoothG (smoothG_lieDerivative hs Y') X g)))
    (fun c X Y => by
      rw [show lD (c • Y) f = c • lD Y f from (lX hs).map_smul c Y]
      refine funext fun g => lD_eq_of_hasDerivAt ?_
      have := (hasDerivAt_lD_of_smoothG (smoothG_lieDerivative hs Y) X g).const_mul (c : ℂ)
      simpa only [Pi.smul_apply, Complex.real_smul] using this)

theorem bl_apply₃ (hs : SmoothG f) (X Y : MM n) : bl hs X Y = lD X (lD Y f) := rfl

theorem ex_single (x : MM n) : x = ∑ a, ∑ b, x a b • single a b (1 : ℝ) := by
  simpa using matrix_eq_sum_single x

section inv
variable {W : Type} [AddCommGroup W] [Module ℝ W] (B : MM n →ₗ[ℝ] MM n →ₗ[ℝ] W)

theorem bil (x y : MM n) : B x y = ∑ a, ∑ b, ∑ c, ∑ d, (x a b * y c d) • B (single a b 1) (single c d 1) := by
  have h1 : B x y = ∑ a, ∑ b, x a b • B (single a b 1) y := by
    conv_lhs => rw [ex_single x]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  have h2 (X : MM n) : B X y = ∑ c, ∑ d, y c d • B X (single c d 1) := by
    conv_lhs => rw [ex_single y]
    simp only [map_sum, map_smul]
  rw [h1]
  simp only [h2, Finset.smul_sum, smul_smul]

theorem bilinear_eq_sum_single_single (x y : MM n) : B x y = ∑ p : Fin n × Fin n × Fin n × Fin n,
    (x p.1 p.2.1 * y p.2.2.1 p.2.2.2) • B (single p.1 p.2.1 1) (single p.2.2.1 p.2.2.2 1) := by
  simp only [Fintype.sum_prod_type]
  exact bil B x y

theorem en (g g' : MM n) (i j a b : Fin n) : (g * single i j (1 : ℝ) * g') a b = g a i * g' j b := by
  simp [mul_apply, single_apply, ite_and, Finset.sum_ite_eq]

theorem coef {g g' : MM n} (h : g * g' = 1) (a b c d : Fin n) :
    ∑ i, ∑ j, (g a i * g' j b) * (g c j * g' i d) = if d = a then (if c = b then 1 else 0) else 0 := by
  have h1 : (∑ i, g a i * g' i d) = if d = a then 1 else 0 := by
    rw [← mul_apply, h, one_apply]; simp only [eq_comm]
  have h2 : (∑ j, g c j * g' j b) = if c = b then 1 else 0 := by
    rw [← mul_apply, h, one_apply]
  have : ∑ i, ∑ j, (g a i * g' j b) * (g c j * g' i d) = (∑ i, g a i * g' i d) * ∑ j, g c j * g' j b := by
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [this, h1, h2]
  split_ifs <;> simp

theorem inv_sum {g g' : MM n} (h : g * g' = 1) :
    ∑ i, ∑ j, B (g * single i j 1 * g') (g * single j i 1 * g') = ∑ i, ∑ j, B (single i j 1) (single j i 1) := by
  simp only [bilinear_eq_sum_single_single B (g * single _ _ 1 * g'), en]
  have s (i : Fin n) := Finset.sum_comm (s := (Finset.univ : Finset (Fin n)))
    (t := (Finset.univ : Finset (Fin n × Fin n × Fin n × Fin n)))
    (f := fun j p => ((g p.1 i * g' j p.2.1) * (g p.2.2.1 j * g' i p.2.2.2)) •
      B (single p.1 p.2.1 1) (single p.2.2.1 p.2.2.2 1))
  simp only [s]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, coef h, Fintype.sum_prod_type, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

end inv

end InducedModule.CasimirScalarAction

namespace InducedModule
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc
open InducedModule.CasimirScalarAction (bl bl_apply₃ inv_sum casimir_apply_one equivariant_rightTranslate cz)

theorem casimirScalarAction_holds : CasimirScalarAction := fun n => ⟨cz n, fun e u f hs h => by
  funext g
  have F := smoothG_rightTranslate hs g
  have q := equivariant_rightTranslate h g
  have hm : g.val * (g⁻¹).val = 1 := by simp
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have k : ∀ i j, lD (single i j (1 : ℝ)) (lD (single j i (1 : ℝ)) f) g =
      (bl F) (g.val * single i j 1 * (g⁻¹).val) (g.val * single j i 1 * (g⁻¹).val) 1 := fun i j => by
    rw [bl_apply₃, ← rt_lD_eq_lD_conj, ← rt_lD_eq_lD_conj]
    simp [rt]
  simp only [k]
  have t := congrFun (inv_sum (bl F) hm) 1
  simp only [Finset.sum_apply] at t
  rw [t]
  exact (casimir_apply_one F q).trans (by simp [rt])⟩

end InducedModule

end
end
