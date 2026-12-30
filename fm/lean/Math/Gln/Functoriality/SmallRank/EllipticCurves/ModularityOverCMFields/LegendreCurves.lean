import Gln.Functoriality.SmallRank.EllipticCurves.ModularityOverCMFields.IntermediateStatements
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.PointMapAdditivity
import Gln.Functoriality.SmallRank.EllipticCurves.ModularityOverCMFields.FunctionFieldStatements
section
open WeierstrassCurve WeierstrassCurve.Affine EllipticTateModule CharactersWithLocalConditions
open scoped Classical
noncomputable section
namespace ModularityOverCMFields.LegendreTranslateComposition
open ModularityOverCMFields.CurveReductionLemmas

theorem eqn (e : Fin 3 → Qb) (x y : Qb) :
    (lg e).toAffine.Equation x y ↔ y ^ 2 = (x - e 0) * (x - e 1) * (x - e 2) := by
  rw [Affine.equation_iff]; simp only [lg]
  constructor <;> intro h <;> linear_combination h

theorem dlt (e : Fin 3 → Qb) : (lg e).Δ = 16 * ((e 0 - e 1) * (e 0 - e 2) * (e 1 - e 2)) ^ 2 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈, lg]; ring

theorem legendre_discriminant_ne_zero {e : Fin 3 → Qb} (he : DistinctRoots e) : (lg e).Δ ≠ 0 := by
  rw [dlt]
  have := he.1; have := he.2.1; have := he.2.2
  have : ((e 0 - e 1) * (e 0 - e 2) * (e 1 - e 2)) ≠ 0 := by
    simp only [ne_eq, mul_eq_zero, sub_eq_zero, not_or]; tauto
  exact mul_ne_zero (by norm_num) (pow_ne_zero _ this)

theorem ns {e : Fin 3 → Qb} (he : DistinctRoots e) {x y : Qb} (h : y ^ 2 = (x - e 0) * (x - e 1) * (x - e 2)) :
    (lg e).toAffine.Nonsingular x y :=
  (equation_iff_nonsingular_of_Δ_ne_zero (legendre_discriminant_ne_zero he)).1 ((eqn e x y).2 h)

theorem pt_ex (e : Fin 3 → Qb) (j : Fin 3) : ∃ Q : Pt (lg e), Q ≠ 0 ∧ xc Q ≠ e j := by
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset ({e 0, e 1, e 2} : Finset Qb)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq ((x - e 0) * (x - e 1) * (x - e 2)) two_pos
  have y0 : y ≠ 0 := by
    have : (x - e 0) * (x - e 1) * (x - e 2) ≠ 0 := by
      simp only [ne_eq, mul_eq_zero, sub_eq_zero, not_or]; tauto
    rintro rfl; exact this (by rw [← hy]; ring)
  have h : (lg e).toAffine.Nonsingular x y := by
    rw [nonsingular_iff']
    refine ⟨(eqn e x y).2 hy, Or.inr ?_⟩
    simp only [lg, zero_mul, add_zero]
    exact mul_ne_zero two_ne_zero y0
  refine ⟨.some x y h, Point.some_ne_zero h, ?_⟩
  show x ≠ e j
  fin_cases j <;> simp <;> tauto

theorem some_eq {W : WeierstrassCurve Qb} {x y x' y' : Qb} (h : W.toAffine.Nonsingular x y)
    (hx : x = x') (hy : y = y') : ∃ h', (Point.some x y h : Pt W) = .some x' y' h' := by
  subst hx hy; exact ⟨h, rfl⟩

def vc0 (u : Qbˣ) (r : Qb) : VariableChange Qb := { u := u, r := r, s := 0, t := 0 }

theorem vc0_smul_lg_eq (e e' : Fin 3 → Qb) (u : Qbˣ) (r : Qb) (h : ∀ i, e i = (u : Qb) ^ 2 * e' i + r) :
    vc0 u r • lg e = lg e' := by
  have hu : (u : Qb) ≠ 0 := u.ne_zero
  ext <;> simp only [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
    variableChange_a₆, lg, vc0, Units.val_inv_eq_inv_val, h, inv_pow] <;> field_simp <;> ring

theorem iso_pt (W W' : WeierstrassCurve Qb) (C : VariableChange Qb) (h : C • W = W') :
    ∃ ψ : Pt W' →+ Pt W, Function.Bijective ψ ∧ ∀ x y hxy,
      ∃ h', ψ (.some x y hxy) = .some (variableChangeX C x) (variableChangeY C x y) h' := by
  subst h
  exact ⟨(PointMapAdditivity.variableChangeAddEquiv C W).toAddMonoidHom, (PointMapAdditivity.variableChangeAddEquiv C W).bijective, fun x y hxy => ⟨_, rfl⟩⟩

theorem iso : ∀ e e' : Fin 3 → Qb, DistinctRoots e → DistinctRoots e' → lam e = lam e' → ∃ ψ : Pt (lg e') →+ Pt (lg e),
    Function.Bijective ψ ∧ ∃ u r : Qb, u ≠ 0 ∧ (∀ i, e i = u ^ 2 * e' i + r) ∧
      ∀ x y h, ∃ h', ψ (.some x y h) = .some (u ^ 2 * x + r) (u ^ 3 * y) h' := by
  intro e e' he he' hl
  have h20 : e 2 - e 0 ≠ 0 := sub_ne_zero.2 he.2.1.symm
  have h20' : e' 2 - e' 0 ≠ 0 := sub_ne_zero.2 he'.2.1.symm
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq ((e 2 - e 0) / (e' 2 - e' 0)) two_pos
  have u0 : u ≠ 0 := by
    rintro rfl
    exact div_ne_zero h20 h20' (by rw [← hu]; norm_num)
  have hi : ∀ i, e i = u ^ 2 * e' i + (e 0 - u ^ 2 * e' 0) := by
    have hl' := hl
    simp only [lam] at hl'
    rw [div_eq_div_iff h20 h20'] at hl'
    intro i; fin_cases i
    · simp
    · simp only [Fin.mk_one, Fin.isValue]; rw [hu]; field_simp; linear_combination hl'
    · simp only [Fin.reduceFinMk, Fin.isValue]; rw [hu]; field_simp; ring
  obtain ⟨ψ, hb, hψ⟩ := iso_pt _ _ _ (vc0_smul_lg_eq e e' (Units.mk0 u u0) _ hi)
  refine ⟨ψ, hb, u, _, u0, hi, fun x y h => ?_⟩
  obtain ⟨h', e1⟩ := hψ x y h
  obtain ⟨h'', e2⟩ := some_eq h' (x' := u ^ 2 * x + (e 0 - u ^ 2 * e' 0)) (y' := u ^ 3 * y)
    (by simp [variableChangeX, vc0]) (by simp [variableChangeY, vc0])
  exact ⟨h'', e1.trans e2⟩

end ModularityOverCMFields.LegendreTranslateComposition
end
end
section
open WeierstrassCurve WeierstrassCurve.Affine EllipticTateModule CharactersWithLocalConditions
open scoped Classical
noncomputable section
namespace ModularityOverCMFields.LegendreTranslateComposition
open ModularityOverCMFields.CurveReductionLemmas
variable {e e' : Fin 3 → Qb} {C : Finset (Pt (lg e))} {φ : Pt (lg e) →+ Pt (lg e')}

def tw (he : DistinctRoots e) (j : Fin 3) : Pt (lg e) := .some (e j) 0 (ns he (by fin_cases j <;> simp))

theorem zero_mem (hQ : Quo e e' C φ) : (0 : Pt (lg e)) ∈ C := (hQ.ker 0).2 (map_zero φ)

theorem eq_twoTorsion_of_xCoord_eq (he : DistinctRoots e) {j : Fin 3} {T : Pt (lg e)} (hT : T ≠ 0) (hx : xc T = e j) : T = tw he j := by
  rcases T with _ | ⟨x, y, h⟩
  · exact absurd rfl hT
  · have hy := (eqn e x y).1 h.1
    change x = e j at hx
    subst hx
    have : y ^ 2 = 0 := by rw [hy]; fin_cases j <;> simp
    have : y = 0 := pow_eq_zero_iff two_ne_zero |>.1 this
    subst this; rfl

theorem twoTorsion_not_mem_kernel (he : DistinctRoots e) (hQ : Quo e e' C φ) (j : Fin 3) : tw he j ∉ C := by
  intro hm
  have c0 : cc C (e j) = 0 :=
    Finset.prod_eq_zero (Finset.mem_erase.2 ⟨Point.some_ne_zero _, hm⟩) (sub_self (e j))
  obtain ⟨Q, hQ0, hQx⟩ := pt_ex e' j
  obtain ⟨P, rfl⟩ := hQ.onto Q
  by_cases hP : P ∈ C
  · exact hQ0 ((hQ.ker P).1 hP)
  · have := hQ.nrm P hP j
    rw [c0, div_zero, sub_eq_zero] at this
    exact hQx this

theorem xne (he : DistinctRoots e) (hQ : Quo e e' C φ) {j : Fin 3} {T : Pt (lg e)} (hT : T ∈ C.erase 0) : xc T ≠ e j :=
  fun hx => twoTorsion_not_mem_kernel he hQ j (eq_twoTorsion_of_xCoord_eq he (Finset.ne_of_mem_erase hT) hx ▸ Finset.mem_of_mem_erase hT)

theorem cc_ne (he : DistinctRoots e) (hQ : Quo e e' C φ) (j : Fin 3) : cc C (e j) ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _ hT => sub_ne_zero.2 (xne he hQ hT)

theorem xCoord_map_twoTorsion (he : DistinctRoots e) (hQ : Quo e e' C φ) (j : Fin 3) : xc (φ (tw he j)) = e' j := by
  have := hQ.nrm _ (twoTorsion_not_mem_kernel he hQ j) j
  rwa [Finset.prod_eq_zero (zero_mem hQ) (by rw [add_zero]; exact sub_self (e j)), zero_div,
    sub_eq_zero] at this

theorem fac (he : DistinctRoots e) (j k : Fin 3)
    (hp : ∀ x, (x - e 0) * (x - e 1) * (x - e 2) = (x - e 0) * (x - e j) * (x - e k))
    (hs : e 1 + e 2 = e j + e k) (T : Pt (lg e)) (hT : T ≠ 0) (hx : xc T ≠ e j) :
    xc (tw he j + T) - e 0 = (e j - e 0) * (xc T - e k) / (xc T - e j) := by
  rcases T with _ | ⟨x, y, h⟩
  · exact absurd rfl hT
  change x ≠ e j at hx
  have hy := (eqn e x y).1 h.1
  rw [hp] at hy
  have hxj : x - e j ≠ 0 := sub_ne_zero.2 hx
  have hjx : e j - x ≠ 0 := sub_ne_zero.2 (Ne.symm hx)
  rw [tw, Point.add_of_X_ne (Ne.symm hx)]
  change (lg e).toAffine.addX (e j) x ((lg e).toAffine.slope (e j) x 0 y) - e 0 =
    (e j - e 0) * (x - e k) / (x - e j)
  rw [slope_of_X_ne (Ne.symm hx)]
  simp only [Affine.addX, lg]
  rw [eq_div_iff hxj, div_pow, zero_sub, neg_sq, hy]
  have : (e j - x) ^ 2 = (x - e j) ^ 2 := by ring
  rw [this]
  field_simp
  linear_combination -(x - e j) * (x - e j) * hs

theorem diff (he : DistinctRoots e) (hQ : Quo e e' C φ) (j k : Fin 3)
    (hp : ∀ x, (x - e 0) * (x - e 1) * (x - e 2) = (x - e 0) * (x - e j) * (x - e k))
    (hs : e 1 + e 2 = e j + e k) :
    e' j - e' 0 = (e j - e 0) ^ C.card * cc C (e k) / (cc C (e j) * cc C (e 0)) := by
  have n := hQ.nrm _ (twoTorsion_not_mem_kernel he hQ j) 0
  rw [xCoord_map_twoTorsion he hQ] at n
  rw [n, ← Finset.mul_prod_erase C _ (zero_mem hQ), add_zero,
    Finset.prod_congr rfl fun T hT => fac he j k hp hs T (Finset.ne_of_mem_erase hT) (xne he hQ hT),
    Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const,
    ← Finset.card_erase_add_one (zero_mem hQ)]
  have := cc_ne he hQ 0; have := cc_ne he hQ j
  change (e j - e 0) * _ / _ = _
  simp only [cc] at *
  field_simp
  ring

theorem lambda_quotient_eq : ∀ (e e' : Fin 3 → Qb) (C : Finset (Pt (lg e))) φ, DistinctRoots e → Quo e e' C φ →
    lam e' = lam e ^ C.card * (cc C (e 2) / cc C (e 1)) ^ 2 := by
  intro e e' C φ he hQ
  have d1 := diff he hQ 1 2 (fun x => by ring) (by ring)
  have d2 := diff he hQ 2 1 (fun x => by ring) (by ring)
  simp only [lam]; rw [d1, d2]
  have := cc_ne he hQ 0; have := cc_ne he hQ 1; have := cc_ne he hQ 2
  have : e 2 - e 0 ≠ 0 := sub_ne_zero.2 he.2.1.symm
  have : e 1 - e 0 ≠ 0 := sub_ne_zero.2 he.1.symm
  rw [div_pow, div_pow]
  field_simp

end ModularityOverCMFields.LegendreTranslateComposition
end
end
section
open WeierstrassCurve WeierstrassCurve.Affine EllipticTateModule CharactersWithLocalConditions
open scoped Classical
noncomputable section
namespace ModularityOverCMFields.LegendreTranslateComposition
open ModularityOverCMFields.CurveReductionLemmas
variable {e e' e'' : Fin 3 → Qb} {C : Finset (Pt (lg e))} {C' : Finset (Pt (lg e'))} {D : Finset (Pt (lg e))}
  {φ : Pt (lg e) →+ Pt (lg e')} {ψ : Pt (lg e') →+ Pt (lg e'')}

def gg (a : Qb) (U : Pt (lg e)) : Qb := if U = 0 then 1 else xc U - a

theorem cc_eq_prod_gg {X : Finset (Pt (lg e))} (h0 : 0 ∈ X) (a : Qb) : cc X a = ∏ T ∈ X, gg a T := by
  rw [← Finset.mul_prod_erase X _ h0, gg, if_pos rfl, one_mul]
  exact Finset.prod_congr rfl fun T hT => (if_neg (Finset.ne_of_mem_erase hT)).symm

theorem alg (a B c : Qb) (k : ℕ) (hc : c ≠ 0) : (a / c ^ (k + 1)) / (B / c ^ k) = a / (c * B) := by
  rcases eq_or_ne B 0 with rfl | hB
  · simp
  · field_simp
    ring

theorem comp_nrm (he : DistinctRoots e) (hQ : Quo e e' C φ) (hQ' : Quo e' e'' C' ψ) (hD : ∀ P, P ∈ D ↔ φ P ∈ C') :
    ∀ P ∉ D, ∀ i, xc (ψ.comp φ P) - e'' i = (∏ T ∈ D, (xc (P + T) - e i)) / cc D (e i) := by
  choose S hS using hQ.onto
  set R : Pt (lg e') → Pt (lg e) := fun Q => if Q = 0 then 0 else S Q with hRd
  have hR : ∀ Q, φ (R Q) = Q := fun Q => by
    by_cases h : Q = 0
    · subst h; show φ (if (0 : Pt (lg e')) = 0 then 0 else S 0) = 0; rw [if_pos rfl, map_zero]
    · simp only [hRd, if_neg h, hS]
  have hR0 : R 0 = 0 := if_pos rfl
  have bij : ∀ F : Pt (lg e) → Qb, ∏ T' ∈ C', ∏ T ∈ C, F (R T' + T) = ∏ U ∈ D, F U := by
    intro F
    rw [← Finset.prod_product']
    refine Finset.prod_bij (fun p _ => R p.1 + p.2) (fun p hp => ?_) (fun p hp p' hp' h => ?_)
      (fun U hU => ?_) (fun _ _ => rfl)
    · rw [Finset.mem_product] at hp
      rw [hD, map_add, hR, (hQ.ker _).1 hp.2, add_zero]; exact hp.1
    · rw [Finset.mem_product] at hp hp'
      have h1 := congrArg φ h
      rw [map_add, map_add, hR, hR, (hQ.ker _).1 hp.2, (hQ.ker _).1 hp'.2, add_zero, add_zero] at h1
      rw [h1] at h
      exact Prod.ext h1 (add_left_cancel h)
    · refine ⟨(φ U, U - R (φ U)), Finset.mem_product.2 ⟨(hD U).1 hU, (hQ.ker _).2 ?_⟩, ?_⟩
      · rw [map_sub, hR, sub_self]
      · simp
  intro P hP i
  have hφP : φ P ∉ C' := fun h => hP ((hD P).2 h)
  rw [AddMonoidHom.comp_apply, hQ'.nrm _ hφP i]
  have hc := cc_ne he hQ i
  have num : ∀ T' ∈ C', xc (φ P + T') - e' i = (∏ T ∈ C, (xc (P + (R T' + T)) - e i)) / cc C (e i) := by
    intro T' hT'
    have hm : P + R T' ∉ C := fun h => hφP ((hQ'.ker _).2 (by
      have h1 := (hQ.ker _).1 h
      rw [map_add, hR, add_eq_zero_iff_eq_neg] at h1
      rw [h1, map_neg, (hQ'.ker _).1 hT', neg_zero]))
    have := hQ.nrm _ hm i
    rw [map_add, hR] at this
    rw [this]
    simp only [add_assoc]
  have den : ∀ T' ∈ C'.erase 0, xc T' - e' i = (∏ T ∈ C, gg (e i) (R T' + T)) / cc C (e i) := by
    intro T' hT'
    have h0 := Finset.ne_of_mem_erase hT'
    have hm : R T' ∉ C := fun h => h0 (by rw [← hR T']; exact (hQ.ker _).1 h)
    have := hQ.nrm _ hm i
    rw [hR] at this
    rw [this]
    congr 1
    refine Finset.prod_congr rfl fun T hT => (if_neg fun h => h0 ?_).symm
    have h1 := congrArg φ h
    rwa [map_add, hR, (hQ.ker _).1 hT, add_zero, map_zero] at h1
  have hD0 : (0 : Pt (lg e)) ∈ D := (hD 0).2 (by rw [map_zero]; exact zero_mem hQ')
  have hccD : cc D (e i) = cc C (e i) * ∏ T' ∈ C'.erase 0, ∏ T ∈ C, gg (e i) (R T' + T) := by
    rw [cc_eq_prod_gg hD0, ← bij, ← Finset.mul_prod_erase C' _ (zero_mem hQ'), hR0]
    simp only [zero_add]
    rw [← cc_eq_prod_gg (zero_mem hQ)]
  rw [Finset.prod_congr rfl num, show cc C' (e' i) = ∏ T' ∈ C'.erase 0, (xc T' - e' i) from rfl, Finset.prod_congr rfl den, Finset.prod_div_distrib,
    Finset.prod_div_distrib, Finset.prod_const, Finset.prod_const,
    ← Finset.card_erase_add_one (zero_mem hQ'), bij (fun U => xc (P + U) - e i), hccD]
  exact alg _ _ _ _ hc

end ModularityOverCMFields.LegendreTranslateComposition
end
end
section
open WeierstrassCurve WeierstrassCurve.Affine EllipticTateModule CharactersWithLocalConditions MvPolynomial
open scoped Classical
noncomputable section
namespace ModularityOverCMFields.LegendreTranslateComposition
open ModularityOverCMFields.CurveReductionLemmas

theorem sub_ev (F a b c d : MvPolynomial (Fin 2) Qb) : ∃ k, ∀ m ≥ k, ∃ G : MvPolynomial (Fin 2) Qb,
    ∀ z : Fin 2 → Qb, b.eval z ≠ 0 → d.eval z ≠ 0 →
      F.eval ![a.eval z / b.eval z, c.eval z / d.eval z] * (b.eval z * d.eval z) ^ m = G.eval z := by
  induction F using MvPolynomial.induction_on with
  | C r => exact ⟨0, fun m _ => ⟨C r * (b * d) ^ m, fun z _ _ => by simp⟩⟩
  | add p q hp hq =>
    obtain ⟨k, hk⟩ := hp; obtain ⟨k', hk'⟩ := hq
    refine ⟨max k k', fun m hm => ?_⟩
    obtain ⟨G, hG⟩ := hk m (le_of_max_le_left hm)
    obtain ⟨G', hG'⟩ := hk' m (le_of_max_le_right hm)
    exact ⟨G + G', fun z hb hd => by rw [map_add, add_mul, hG z hb hd, hG' z hb hd, map_add]⟩
  | mul_X p n hp =>
    obtain ⟨k, hk⟩ := hp
    refine ⟨k + 1, fun m hm => ?_⟩
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    obtain ⟨G, hG⟩ := hk m' (by omega)
    fin_cases n
    · refine ⟨G * (a * d), fun z hb hd => ?_⟩
      rw [map_mul, map_mul, ← hG z hb hd, map_mul, eval_X]
      simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      field_simp
      ring
    · refine ⟨G * (c * b), fun z hb hd => ?_⟩
      rw [map_mul, map_mul, ← hG z hb hd, map_mul, eval_X]
      simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      field_simp
      ring

theorem comp_rat {e e' e'' : Fin 3 → Qb} {C : Finset (Pt (lg e))} {C' : Finset (Pt (lg e'))}
    {φ : Pt (lg e) →+ Pt (lg e')} {ψ : Pt (lg e') →+ Pt (lg e'')} (hQ : Quo e e' C φ) (hQ' : Quo e' e'' C' ψ) :
    ∃ p₁ q₁ p₂ q₂ : MvPolynomial (Fin 2) Qb, {P : Pt (lg e) | ¬ ∃ x y h, P = .some x y h ∧
      q₁.eval ![x, y] ≠ 0 ∧ q₂.eval ![x, y] ≠ 0 ∧ ∃ h', ψ.comp φ P =
        .some (p₁.eval ![x, y] / q₁.eval ![x, y]) (p₂.eval ![x, y] / q₂.eval ![x, y]) h'}.Finite := by
  obtain ⟨a, b, c, d, hf⟩ := hQ.rat
  obtain ⟨a', b', c', d', hf'⟩ := hQ'.rat
  obtain ⟨k1, h1⟩ := sub_ev a' a b c d
  obtain ⟨k2, h2⟩ := sub_ev b' a b c d
  obtain ⟨k3, h3⟩ := sub_ev c' a b c d
  obtain ⟨k4, h4⟩ := sub_ev d' a b c d
  obtain ⟨G1, g1⟩ := h1 (k1 + k2 + k3 + k4) (by omega)
  obtain ⟨G2, g2⟩ := h2 (k1 + k2 + k3 + k4) (by omega)
  obtain ⟨G3, g3⟩ := h3 (k1 + k2 + k3 + k4) (by omega)
  obtain ⟨G4, g4⟩ := h4 (k1 + k2 + k3 + k4) (by omega)
  refine ⟨G1, G2, G3, G4, ?_⟩
  have exists_place_above₆ : ∀ Q, (φ ⁻¹' {Q}).Finite := fun Q => by
    obtain ⟨R, hR⟩ := hQ.onto Q
    refine (C.finite_toSet.image (fun T => R + T)).subset fun P hP => ⟨P - R, Finset.mem_coe.2 ((hQ.ker _).2 ?_), by simp⟩
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hP
    rw [map_sub, hP, hR, sub_self]
  refine (hf.union (hf'.preimage' fun Q _ => exists_place_above₆ Q)).subset fun P hP => ?_
  by_contra hn
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_preimage, not_or, not_not] at hn hP
  obtain ⟨⟨x, y, h, rfl, hb, hd, h', hφ⟩, ⟨X, Y, hXY, hφ', hb', hd', h'', hψ⟩⟩ := hn
  rw [hφ, Point.some.injEq] at hφ'
  obtain ⟨rfl, rfl⟩ := hφ'
  apply hP
  have bdm : (b.eval ![x, y] * d.eval ![x, y]) ^ (k1 + k2 + k3 + k4) ≠ 0 := pow_ne_zero _ (mul_ne_zero hb hd)
  have e1 := g1 _ hb hd; have e2 := g2 _ hb hd; have e3 := g3 _ hb hd; have e4 := g4 _ hb hd
  refine ⟨x, y, h, rfl, by rw [← e2]; exact mul_ne_zero hb' bdm, by rw [← e4]; exact mul_ne_zero hd' bdm, ?_⟩
  obtain ⟨h3, q⟩ := some_eq h'' (x' := G1.eval ![x, y] / G2.eval ![x, y]) (y' := G3.eval ![x, y] / G4.eval ![x, y])
    (by rw [← e1, ← e2, mul_div_mul_right _ _ bdm]) (by rw [← e3, ← e4, mul_div_mul_right _ _ bdm])
  exact ⟨h3, by rw [AddMonoidHom.comp_apply, hψ, q]⟩

theorem comp : ∀ (e e' e'' : Fin 3 → Qb) (C : Finset (Pt (lg e))) (C' : Finset (Pt (lg e'))) (D : Finset (Pt (lg e)))
    φ ψ, DistinctRoots e → DistinctRoots e' → Quo e e' C φ → Quo e' e'' C' ψ → (∀ P, P ∈ D ↔ φ P ∈ C') → Quo e e'' D (ψ.comp φ) := by
  intro e e' e'' C C' D φ ψ he _ hQ hQ' hD
  refine ⟨fun P => (hD P).trans (hQ'.ker _), fun Q => ?_, comp_rat hQ hQ', comp_nrm he hQ hQ' hD⟩
  obtain ⟨P', h1⟩ := hQ'.onto Q
  obtain ⟨P, h2⟩ := hQ.onto P'
  exact ⟨P, by rw [AddMonoidHom.comp_apply, h2, h1]⟩

end ModularityOverCMFields.LegendreTranslateComposition
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain EllipticTateModule Polynomial
open scoped Classical
noncomputable section
namespace ModularityOverCMFields.LegendreQuotientExistence
open ModularityOverCMFields.CurveReductionLemmas ModularityOverCMFields.LegendreTwoTorsion

variable {e : Fin 3 → Qb} {C : Finset (Pt (lg e))}

theorem ccNe (hS : CurveReductionLemmas.Sub C) (i : Fin 3) : cc C (e i) ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _ hT =>
    sub_ne_zero.2 fun hx => (Finset.mem_erase.1 hT).1
      (noOrdTwo hS (Finset.mem_erase.1 hT).2 (ordTwo (Finset.mem_erase.1 hT).1 hx))

theorem rootPt (hd : DistinctRoots e) (j : Fin 3) : ∃ Q : Pt (lg e), Q ≠ 0 ∧ xc Q = e j := by
  have h : (lg e).toAffine.Nonsingular (e j) 0 :=
    ModularityOverCMFields.LegendreTranslateComposition.ns hd (by fin_cases j <;> simp)
  exact ⟨.some _ _ h, Affine.Point.some_ne_zero h, rfl⟩

theorem notMem (hS : CurveReductionLemmas.Sub C) {Q : Pt (lg e)} {j : Fin 3} (h0 : Q ≠ 0) (hx : xc Q = e j) : Q ∉ C :=
  fun hm => h0 (noOrdTwo hS hm (ordTwo h0 hx))

theorem normX_eq_zero_of_x_eq_root (hS : CurveReductionLemmas.Sub C) {Q : Pt (lg e)} {i : Fin 3} (hx : xc Q = e i) : nX C i Q = 0 := by
  rw [nX, Finset.prod_eq_zero hS.1 (by simp [hx]), zero_div]

theorem kap (hX : QuotientXDifferenceConstant) (hV : QuotientValueAtTwoTorsion) (hd : DistinctRoots e) (hS : CurveReductionLemmas.Sub C) {i k : Fin 3} (hi : i ≠ 0)
    (hk : k ≠ 0) (hik : i ≠ k) {P : Pt (lg e)} (hP : P ∉ C) :
    nX C 0 P - nX C i P = (e i - e 0) ^ C.card * cc C (e k) / (cc C (e 0) * cc C (e i)) := by
  obtain ⟨Q, h0, hx⟩ := rootPt hd 0
  obtain ⟨κ, hκ⟩ := hX e C hd hS 0 i
  have h1 := hκ Q (notMem hS h0 hx)
  rw [normX_eq_zero_of_x_eq_root hS hx, hV e C hd hS i 0 k hi hik hk.symm Q h0 hx] at h1
  rw [hκ P hP, ← h1, ← neg_sub (e i) (e 0), hS.2.2.neg_pow, mul_comm (cc C (e 0))]
  ring

theorem normX_sub_quotient_root (hX : QuotientXDifferenceConstant) (hV : QuotientValueAtTwoTorsion) (hd : DistinctRoots e) (hS : CurveReductionLemmas.Sub C) {P : Pt (lg e)} (hP : P ∉ C)
    (i : Fin 3) : nX C 0 P - ep C i = nX C i P := by
  have a1 : nX C 0 P - nX C 1 P = ep C 1 :=
    kap hX hV hd hS (i := 1) (k := 2) (by decide) (by decide) (by decide) hP
  have a2 : nX C 0 P - nX C 2 P = ep C 2 :=
    kap hX hV hd hS (i := 2) (k := 1) (by decide) (by decide) (by decide) hP
  fin_cases i
  · show nX C 0 P - 0 = nX C 0 P
    ring
  · show nX C 0 P - ep C 1 = nX C 1 P
    rw [← a1]; ring
  · show nX C 0 P - ep C 2 = nX C 2 P
    rw [← a2]; ring

theorem quotient_roots_distinct (hX : QuotientXDifferenceConstant) (hV : QuotientValueAtTwoTorsion) (hd : DistinctRoots e) (hS : CurveReductionLemmas.Sub C) : DistinctRoots (ep C) := by
  have c0 := ccNe hS (e := e) 0
  have c1 := ccNe hS (e := e) 1
  have c2 := ccNe hS (e := e) 2
  have n1 : ep C 1 ≠ 0 := div_ne_zero (mul_ne_zero (pow_ne_zero _ (sub_ne_zero.2 hd.1.symm)) c2)
    (mul_ne_zero c0 c1)
  have n2 : ep C 2 ≠ 0 := div_ne_zero (mul_ne_zero (pow_ne_zero _ (sub_ne_zero.2 hd.2.1.symm)) c1)
    (mul_ne_zero c0 c2)
  refine ⟨fun h => n1 h.symm, fun h => n2 h.symm, fun h => ?_⟩
  obtain ⟨Q, h0, hx⟩ := rootPt hd 2
  have hm := notMem hS h0 hx
  have b1 := normX_sub_quotient_root hX hV hd hS hm 1
  have b2 := normX_sub_quotient_root hX hV hd hS hm 2
  rw [normX_eq_zero_of_x_eq_root hS hx] at b2
  have b3 : nX C 1 Q = 0 := by rw [← b1, h, b2]
  rw [hV e C hd hS 1 2 0 (by decide) (by decide) (by decide) Q h0 hx] at b3
  exact div_ne_zero (mul_ne_zero (pow_ne_zero _ (sub_ne_zero.2 hd.2.2.symm)) c0)
    (mul_ne_zero c1 c2) b3

theorem onCurve (hX : QuotientXDifferenceConstant) (hV : QuotientValueAtTwoTorsion) (hY : QuotientLegendreEquation) (hd : DistinctRoots e) (hS : CurveReductionLemmas.Sub C) {P : Pt (lg e)}
    (hP : P ∉ C) : (nY C P / 2) ^ 2 =
      (nX C 0 P - ep C 0) * (nX C 0 P - ep C 1) * (nX C 0 P - ep C 2) := by
  rw [normX_sub_quotient_root hX hV hd hS hP 0, normX_sub_quotient_root hX hV hd hS hP 1, normX_sub_quotient_root hX hV hd hS hP 2, div_pow,
    hY e C hd hS P hP, Fin.prod_univ_three]
  ring

theorem infPt (hd : DistinctRoots e) : Infinite (Pt (lg e)) := by
  have hs : Function.Surjective (xc : Pt (lg e) → Qb) := fun x => by
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq ((x - e 0) * (x - e 1) * (x - e 2)) two_pos
    exact ⟨.some x y (ModularityOverCMFields.LegendreTranslateComposition.ns hd hy), rfl⟩
  exact Infinite.of_surjective _ hs

theorem exists_quotientIsogenyMap (hX : QuotientXDifferenceConstant) (hV : QuotientValueAtTwoTorsion) (hY : QuotientLegendreEquation) (hd : DistinctRoots e) (hS : CurveReductionLemmas.Sub C) :
    ∃ φ : Pt (lg e) → Pt (lg (ep C)), IsQuotientIsogenyMap C φ := by
  have hns : ∀ P (_ : P ∉ C), (lg (ep C)).toAffine.Nonsingular (nX C 0 P) (nY C P / 2) :=
    fun P hP => ModularityOverCMFields.LegendreTranslateComposition.ns (quotient_roots_distinct hX hV hd hS) (onCurve hX hV hY hd hS hP)
  refine ⟨fun P => if h : P ∉ C then .some _ _ (hns P h) else 0, fun P hP => ?_, fun P hP => ?_⟩
  · simp [hP]
  · simp only [dif_pos hP]
    refine ⟨Affine.Point.some_ne_zero _, rfl, ?_⟩
    show 2 * (nY C P / 2) + 0 * nX C 0 P + 0 = nY C P
    ring

end ModularityOverCMFields.LegendreQuotientExistence
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain EllipticTateModule Polynomial
open scoped Classical
noncomputable section
namespace ModularityOverCMFields.LegendreSubgroupProducts
open ModularityOverCMFields.CurveReductionLemmas EllipticTateModule.OrdinaryReductionKernel

variable {e : Fin 3 → Qb} {D : CurveFunctionField (lg e)} (H : ParallelogramDegreeForm.Hy D)

include H in
theorem quotient_x_valuation_pole {C : Finset (Pt (lg e))} (hC : CurveReductionLemmas.Sub C) (i : Fin 3) (k : D.ι) (ψ : Pt ((lg e).map D.j))
    (hψ : ∀ T, ψ + D.c T ≠ 0) (h : D.ev k ψ ∈ C) :
    D.v k (QuotientXCoordinateAt D C i ψ) = D.v k (xc (ψ + D.c (-D.ev k ψ))) ∧ 1 < D.v k (xc (ψ + D.c (-D.ev k ψ))) := by
  have hT0 : -D.ev k ψ ∈ C := LegendreTwoTorsion.neg_mem hC h
  have e0 : D.ev k (ψ + D.c (-D.ev k ψ)) = 0 := by rw [evT H, add_neg_cancel]
  have hlt : 1 < D.v k (xc (ψ + D.c (-D.ev k ψ))) := by
    rcases (H.ee1 k _).1 e0 with h0 | h0
    · exact absurd h0 (hψ _)
    · exact h0
  have f0 : D.v k (xc (ψ + D.c (-D.ev k ψ)) - D.j (e i)) = D.v k (xc (ψ + D.c (-D.ev k ψ))) :=
    Valuation.map_sub_eq_of_lt_left _ ((D.cst k _).1.trans_lt hlt)
  have f1 : ∀ T ∈ C.erase (-D.ev k ψ), D.v k (xc (ψ + D.c T) - D.j (e i)) = 1 := by
    intro T hT
    have hS : D.ev k ψ + T ≠ 0 := fun h0 => (Finset.ne_of_mem_erase hT) (eq_neg_of_add_eq_zero_right h0)
    have hSC : D.ev k ψ + T ∈ C := hC.2.1 _ h _ (Finset.mem_of_mem_erase hT)
    have h0 : D.ev k (ψ + D.c T) ≠ 0 := by rw [evT H]; exact hS
    have a := xCoordinate_specialisation H k _ h0
    have b := reduction_sub₃ (D.rd k) a.1 (D.cst k (e i)).1
    rw [a.2, (D.cst k (e i)).2, evT H] at b
    have hne : xc (D.ev k ψ + T) - e i ≠ 0 := fun hx =>
      hS (LegendreTwoTorsion.noOrdTwo hC hSC (LegendreTwoTorsion.ordTwo hS (sub_eq_zero.1 hx)))
    refine le_antisymm b.1 (not_lt.1 fun hl => hne ?_)
    rw [← b.2]
    exact ((D.rd k).ker _ b.1).2 hl
  refine ⟨?_, hlt⟩
  unfold QuotientXCoordinateAt
  rw [← Finset.mul_prod_erase C _ hT0, map_div₀, map_mul, f0, map_prod, Finset.prod_eq_one f1,
    vc1 k (cc_ne hC i), mul_one, div_one]

include H in
theorem vanish (hd : DistinctRoots e) {C : Finset (Pt (lg e))} (hC : CurveReductionLemmas.Sub C) (ψ : Pt ((lg e).map D.j))
    (hψ : ∀ T, ψ + D.c T ≠ 0) (F : D.L) (hF : ∀ k, D.ev k ψ ∉ C → D.v k F < 1) : F = 0 := by
  by_contra hF0
  have h1 : {k | D.ev k ψ ∉ C}.Finite := (D.fin F hF0).subset fun k hk => (hF k hk).ne
  have h2 : {k | D.ev k ψ ∈ C}.Finite := by
    refine (C.finite_toSet.biUnion fun T _ => H.fin _ (hψ T)).subset fun k hk => ?_
    refine Set.mem_biUnion (x := -D.ev k ψ) (LegendreTwoTorsion.neg_mem hC hk) ?_
    show D.ev k (ψ + D.c (-D.ev k ψ)) = 0
    rw [evT H, add_neg_cancel]
  have hu : (Set.univ : Set D.ι).Finite := (h1.union h2).subset fun k _ => by
    by_cases hk : D.ev k ψ ∈ C
    · exact Or.inr hk
    · exact Or.inl hk
  have := Set.finite_univ_iff.1 hu
  have : Finite (Pt (lg e)) := Finite.of_surjective _ H.bij.2
  have := LegendreQuotientExistence.infPt hd
  exact not_finite (Pt (lg e))

theorem rmul (k : D.ι) {x y : D.L} (hx : D.v k x ≤ 1) (hy : D.v k y ≤ 1) :
    D.v k (x * y) ≤ 1 ∧ D.π k (x * y) = D.π k x * D.π k y :=
  ⟨by rw [map_mul]; exact mul_le_one' hx hy, (D.rd k).mul _ _ hx hy⟩

theorem residue_sub_const (k : D.ι) {x : D.L} (hx : D.v k x ≤ 1) (c : Qb) :
    D.v k (x - D.j c) ≤ 1 ∧ D.π k (x - D.j c) = D.π k x - c := by
  have := reduction_sub₃ (D.rd k) hx (D.cst k c).1
  rwa [(D.cst k c).2] at this

include H in
theorem eqL (hX : QuotientXDifferenceConstant) (hV : QuotientValueAtTwoTorsion) (hY : QuotientLegendreEquation) (hd : DistinctRoots e) {C : Finset (Pt (lg e))} (hC : CurveReductionLemmas.Sub C)
    (ψ : Pt ((lg e).map D.j)) (hψ : ∀ T, ψ + D.c T ≠ 0) :
    (QuotientTwoYAtPoint D C ψ / D.j 2) ^ 2 = (QuotientXCoordinateAt D C 0 ψ - D.j (ep C 0)) * (QuotientXCoordinateAt D C 0 ψ - D.j (ep C 1)) *
      (QuotientXCoordinateAt D C 0 ψ - D.j (ep C 2)) := by
  refine sub_eq_zero.1 (vanish H hd hC ψ hψ _ fun k hk => ?_)
  rw [sq]
  obtain ⟨ax, px⟩ := quotient_x_specialize H hC 0 k ψ hk
  obtain ⟨ay, py⟩ := quotient_y_specialize H hC k ψ hk
  have b := cdiv k ay 2
  have b2 := rmul k b.1 b.1
  have c0 := residue_sub_const k ax (ep C 0)
  have c1 := residue_sub_const k ax (ep C 1)
  have c2 := residue_sub_const k ax (ep C 2)
  have d1 := rmul k c0.1 c1.1
  have d2 := rmul k d1.1 c2.1
  have f := reduction_sub₃ (D.rd k) b2.1 d2.1
  refine lt_of_le_of_ne f.1 fun h1 => ?_
  have := ((D.rd k).ker _ f.1).1
  rw [f.2, b2.2, d2.2, d1.2, c0.2, c1.2, c2.2, b.2, px, py, ← sq,
    LegendreQuotientExistence.onCurve hX hV hY hd hC hk, sub_self] at this
  exact absurd (this rfl) (by rw [h1]; exact lt_irrefl 1)

end ModularityOverCMFields.LegendreSubgroupProducts
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain EllipticTateModule Polynomial
open scoped Classical
noncomputable section
namespace ModularityOverCMFields.LegendreSubgroupProducts
open ModularityOverCMFields.CurveReductionLemmas EllipticTateModule.OrdinaryReductionKernel

variable {e : Fin 3 → Qb} {D : CurveFunctionField (lg e)} (H : ParallelogramDegreeForm.Hy D)

theorem eqnMap {L : Type} [Field L] (j : Qb →+* L) (f : Fin 3 → Qb) (x y : L)
    (h : y ^ 2 = (x - j (f 0)) * (x - j (f 1)) * (x - j (f 2))) : ((lg f).map j).toAffine.Equation x y := by
  rw [Affine.equation_iff]
  simp only [lg, WeierstrassCurve.map, map_zero, map_neg, map_add, map_mul]
  linear_combination h

theorem gdE (f : Fin 3 → Qb) (hf : DistinctRoots f) (k : D.ι) : Gd (D.v k) (D.π k) ((lg f).map D.j) (lg f) where
  rd := D.rd k
  int := ⟨(D.cst k _).1, (D.cst k _).1, (D.cst k _).1, (D.cst k _).1, (D.cst k _).1,
    by rw [WeierstrassCurve.map_Δ]; exact vc1 k (ModularityOverCMFields.LegendreTranslateComposition.legendre_discriminant_ne_zero hf)⟩
  eq := by
    have hc : ∀ c, D.π k (D.j c) = c := fun c => (D.cst k c).2
    simp only [WeierstrassCurve.map, hc]

theorem ptE {f : Fin 3 → Qb} (R : Pt (lg f)) (hR : R ≠ 0) {x y : Qb} (h : (lg f).toAffine.Nonsingular x y)
    (hx : xc R = x) (hy : TotallyRealModularity.X.ps R = 2 * y) : Affine.Point.some x y h = R := by
  rcases R with _ | ⟨a, b, hab⟩
  · exact absurd rfl hR
  have hy' : 2 * b + 0 * a + 0 = 2 * y := hy
  have hb : b = y := by linear_combination hy' / 2
  exact ParallelogramDegreeForm.pt_congr _ _ hx.symm hb.symm

include H in
theorem exists_generic_image_point (hR : T.ReductionIsHom) (hX : QuotientXDifferenceConstant) (hV : QuotientValueAtTwoTorsion) (hY : QuotientLegendreEquation) (hd : DistinctRoots e) {C : Finset (Pt (lg e))}
    (hC : CurveReductionLemmas.Sub C) {φ : Pt (lg e) → Pt (lg (ep C))} (hφ : IsQuotientIsogenyMap C φ) (ψ : Pt ((lg e).map D.j))
    (hψ : ∀ T, ψ + D.c T ≠ 0) : ∃ Φ : Pt ((lg (ep C)).map D.j),
      ∀ k, rho hR (gdE (ep C) (LegendreQuotientExistence.quotient_roots_distinct hX hV hd hC) k) Φ = φ (D.ev k ψ) := by
  have hd' := LegendreQuotientExistence.quotient_roots_distinct hX hV hd hC
  have hΔ : ((lg (ep C)).map D.j).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ]; exact (map_ne_zero D.j).2 (ModularityOverCMFields.LegendreTranslateComposition.legendre_discriminant_ne_zero hd')
  have hns : ((lg (ep C)).map D.j).toAffine.Nonsingular (QuotientXCoordinateAt D C 0 ψ) (QuotientTwoYAtPoint D C ψ / D.j 2) :=
    (Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).1 (eqnMap _ _ _ _ (eqL H hX hV hY hd hC ψ hψ))
  refine ⟨.some _ _ hns, fun k => ?_⟩
  obtain ⟨-, -, r3, r4, -⟩ := hR _ _ _ _ _ _ _ (gdE (ep C) hd' k)
  by_cases hk : D.ev k ψ ∈ C
  · rw [hφ.1 _ hk]
    refine (r3 _).2 (Or.inr ?_)
    show 1 < D.v k (QuotientXCoordinateAt D C 0 ψ)
    rw [(quotient_x_valuation_pole H hC 0 k ψ hψ hk).1]
    exact (quotient_x_valuation_pole H hC 0 k ψ hψ hk).2
  · obtain ⟨ax, px⟩ := quotient_x_specialize H hC 0 k ψ hk
    obtain ⟨ay, py⟩ := quotient_y_specialize H hC k ψ hk
    obtain ⟨-, h', he⟩ := r4 _ _ hns ax
    obtain ⟨n0, nx, ny⟩ := hφ.2 _ hk
    refine he.trans (ptE _ n0 h' (by rw [nx, px]) ?_)
    rw [ny, (cdiv k ay 2).2, py]
    ring

end ModularityOverCMFields.LegendreSubgroupProducts
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain EllipticTateModule Polynomial WithZero
open scoped Classical
noncomputable section
namespace ModularityOverCMFields.LegendreSubgroupProducts
open ModularityOverCMFields.CurveReductionLemmas EllipticTateModule.OrdinaryReductionKernel

variable {e : Fin 3 → Qb} {D : CurveFunctionField (lg e)} (H : ParallelogramDegreeForm.Hy D)

include H in
theorem gne (T : Pt (lg e)) : D.g + D.c T ≠ 0 := fun h => by
  have d : D.dg (D.g + D.c T) = D.dg D.g := H.dgc _ T
  have g2 : D.dg D.g = 2 := D.two
  rw [h, H.curve_degree_zero, g2] at d
  exact absurd d (by norm_num)

include H in
theorem quotient_x_pole_order_le_two {C : Finset (Pt (lg e))} (hC : CurveReductionLemmas.Sub C) (c : Qb) (k : D.ι) (hk : D.ev k D.g ∈ C) :
    1 < D.v k (QuotientXCoordinateAt D C 0 D.g - D.j c) ∧ D.v k (QuotientXCoordinateAt D C 0 D.g - D.j c) ≤ exp 2 := by
  obtain ⟨e1, e2⟩ := quotient_x_valuation_pole H hC 0 k D.g (gne H) hk
  have hv : D.v k (QuotientXCoordinateAt D C 0 D.g - D.j c) = D.v k (QuotientXCoordinateAt D C 0 D.g) :=
    Valuation.map_sub_eq_of_lt_left _ ((D.cst k _).1.trans_lt (e1 ▸ e2))
  refine ⟨hv ▸ e1 ▸ e2, ?_⟩
  rw [hv, e1]
  have heq : D.g + D.c (-D.ev k D.g) = D.g - D.c (D.ev k D.g) := by
    rw [sub_eq_add_neg]; congr 1; exact map_neg (ParallelogramDegreeForm.Hy.cH D H) _
  rw [heq]
  have hx : D.v k (xc (D.g - D.c (D.ev k D.g))) ≤ LocalNaiveHeight (D.v k) (D.g - D.c (D.ev k D.g)) := le_max_right _ _
  refine hx.trans (le_of_eq ?_)
  rw [← H.loc k, exp_log]
  exact (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne'

include H in
theorem count {C : Finset (Pt (lg e))} (hC : CurveReductionLemmas.Sub C) (b : Pt (lg e))
    (Z : Finset (Pt (lg e))) (hZ : ∀ a ∈ Z, a ∉ C ∧ nX C 0 a = nX C 0 b) : Z.card ≤ 2 * C.card := by
  set f := QuotientXCoordinateAt D C 0 D.g - D.j (nX C 0 b) with hf
  have hreg : ∀ k, D.ev k D.g ∉ C → D.v k f ≤ 1 ∧ (D.ev k D.g ∈ Z → D.v k f < 1) := by
    intro k hk
    obtain ⟨ax, px⟩ := quotient_x_specialize H hC 0 k D.g hk
    have c := residue_sub_const k ax (nX C 0 b)
    refine ⟨c.1, fun hz => lt_of_le_of_ne c.1 fun h1 => ?_⟩
    have := ((D.rd k).ker _ c.1).1
    rw [c.2, px, (hZ _ hz).2, sub_self] at this
    exact absurd (this rfl) (by rw [h1]; exact lt_irrefl 1)
  have hf0 : f ≠ 0 := by
    obtain ⟨k0, hk0⟩ := H.bij.2 0
    have := (quotient_x_pole_order_le_two H hC (nX C 0 b) k0 (by rw [show D.ev k0 D.g = 0 from hk0]; exact hC.1)).1
    intro h0
    rw [← hf, h0, map_zero] at this
    exact absurd this (not_lt.2 zero_le)
  have hne : ∀ k, D.v k f ≠ 0 := fun k => (D.v k).ne_zero_iff.2 hf0
  let w : D.ι → ℤ := fun k => (if D.ev k D.g ∈ C then 2 else 0) - (if D.ev k D.g ∈ Z then 1 else 0)
  have hle : ∀ k, log (D.v k f) ≤ w k := by
    intro k
    by_cases hk : D.ev k D.g ∈ C
    · have hz : D.ev k D.g ∉ Z := fun hz => (hZ _ hz).1 hk
      simp only [w, hk, hz, if_true, if_false, sub_zero]
      exact (log_le_iff_le_exp (hne k)).2 (quotient_x_pole_order_le_two H hC _ k hk).2
    · by_cases hz : D.ev k D.g ∈ Z
      · simp only [w, hk, hz, if_true, if_false, zero_sub]
        have := (log_lt_iff_lt_exp (hne k) (a := 0)).2 (by rw [exp_zero]; exact (hreg k hk).2 hz)
        omega
      · simp only [w, hk, hz, if_false, sub_zero]
        exact (log_le_iff_le_exp (hne k)).2 (by rw [exp_zero]; exact (hreg k hk).1)
  have hs1 : (Function.support fun k => log (D.v k f)).Finite :=
    (D.fin f hf0).subset fun k hk h1 => hk (by show log (D.v k f) = 0; rw [h1, log_one])
  have hs2 : (Function.support w).Finite := by
    refine ((C ∪ Z).finite_toSet.preimage H.bij.1.injOn).subset fun k hk => ?_
    simp only [Set.mem_preimage, Finset.coe_union, Set.mem_union, Finset.mem_coe]
    by_contra hc
    rw [not_or] at hc
    exact hk (by simp only [w, hc.1, hc.2, if_false, sub_zero])
  have h1 := finsum_le_finsum' (f := fun k => log (D.v k f)) hs1 hs2 hle
  rw [D.prod f hf0] at h1
  let W' : Pt (lg e) → ℤ := fun P => (if P ∈ C then 2 else 0) - (if P ∈ Z then 1 else 0)
  have hw : ∑ᶠ k, w k = ∑ᶠ P, W' P := finsum_comp_equiv (f := W') (Equiv.ofBijective _ H.bij)
  have hW : ∑ᶠ P, W' P = ∑ P ∈ C ∪ Z, W' P := by
    refine finsum_eq_sum_of_support_subset W' fun P hP => ?_
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe]
    by_contra hc
    rw [not_or] at hc
    exact hP (by simp only [W', hc.1, hc.2, if_false, sub_zero])
  rw [hw, hW] at h1
  simp only [W', Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.union_inter_cancel_left,
    Finset.union_inter_cancel_right, Finset.sum_const, nsmul_eq_mul, mul_one] at h1
  omega

end ModularityOverCMFields.LegendreSubgroupProducts
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain EllipticTateModule Polynomial
open scoped Classical
noncomputable section
namespace ModularityOverCMFields.LegendreSubgroupProducts
open ModularityOverCMFields.CurveReductionLemmas

variable {e : Fin 3 → Qb}

theorem psZero {R : Pt (lg e)} (hR : R ≠ 0) (h : TotallyRealModularity.X.ps R = 0) : R + R = 0 := by
  have h1 := LegendreTwoTorsion.ps_sq hR
  rw [h, Fin.prod_univ_three] at h1
  have h3 : (xc R - e 0) * (xc R - e 1) * (xc R - e 2) = 0 := by
    have : (4 : Qb) * ((xc R - e 0) * (xc R - e 1) * (xc R - e 2)) = 0 := by rw [← h1]; ring
    exact (mul_eq_zero.1 this).resolve_left (by norm_num)
  rcases mul_eq_zero.1 h3 with h4 | h4
  · rcases mul_eq_zero.1 h4 with h5 | h5 <;> exact LegendreTwoTorsion.ordTwo hR (sub_eq_zero.1 h5)
  · exact LegendreTwoTorsion.ordTwo hR (sub_eq_zero.1 h4)

theorem eq_two_torsion_point_of_add_self (hd : DistinctRoots e) {R : Pt (lg e)} (hR : R ≠ 0) (h2 : R + R = 0) : ∃ k, R = tp hd k := by
  rcases R with _ | ⟨x, y, h⟩
  · exact absurd rfl hR
  have h1 : (Affine.Point.some x y h : Pt (lg e)) = -(Affine.Point.some x y h) := eq_neg_of_add_eq_zero_left h2
  rw [Affine.Point.neg_some] at h1
  have hy : y = (lg e).toAffine.negY x y := (Affine.Point.some.inj h1).2
  simp only [Affine.negY, lg, zero_mul, sub_zero] at hy
  have y0 : y = 0 := by linear_combination hy / 2
  have hc := LegendreTwoTorsion.curveEqn h
  rw [y0] at hc
  have hk : ∃ k, x = e k := by
    rcases mul_eq_zero.1 (by simpa using hc.symm : (x - e 0) * (x - e 1) * (x - e 2) = 0) with h3 | h3
    · rcases mul_eq_zero.1 h3 with h4 | h4
      · exact ⟨0, sub_eq_zero.1 h4⟩
      · exact ⟨1, sub_eq_zero.1 h4⟩
    · exact ⟨2, sub_eq_zero.1 h3⟩
  obtain ⟨k, hk⟩ := hk
  exact ⟨k, ParallelogramDegreeForm.pt_congr _ _ hk y0⟩

theorem cardSmul {C : Finset (Pt (lg e))} (hC : CurveReductionLemmas.Sub C) {T : Pt (lg e)} (hT : T ∈ C) : C.card • T = 0 := by
  let t : LegendreTwoTorsion.finsetAddSubgroup hC := ⟨T, hT⟩
  have hc : Nat.card (LegendreTwoTorsion.finsetAddSubgroup hC) = C.card := by
    show Nat.card (↑(↑C : Set (Pt (lg e)))) = C.card
    simp
  have := card_nsmul_eq_zero' (G := LegendreTwoTorsion.finsetAddSubgroup hC) (x := t)
  rw [hc] at this
  simpa [t] using congrArg Subtype.val this

theorem subMem {C : Finset (Pt (lg e))} (hC : CurveReductionLemmas.Sub C) {S T : Pt (lg e)} (hS : S ∈ C) (hT : T ∈ C) : S - T ∈ C := by
  rw [sub_eq_add_neg]; exact hC.2.1 _ hS _ (LegendreTwoTorsion.neg_mem hC hT)

theorem normX_twoTorsion_eq_quotient_root (hX : QuotientXDifferenceConstant) (hV : QuotientValueAtTwoTorsion) (hd : DistinctRoots e) {C : Finset (Pt (lg e))} (hC : CurveReductionLemmas.Sub C) (k : Fin 3) :
    nX C 0 (tp hd k) = ep C k := by
  have := LegendreQuotientExistence.normX_sub_quotient_root hX hV hd hC (tp_not_mem_subgroup hd hC k) k
  rw [nX_tp_self_eq_zero hd hC k] at this
  exact (sub_eq_zero.1 this)

theorem half (hd : DistinctRoots e) {C : Finset (Pt (lg e))} (hC : CurveReductionLemmas.Sub C) {a : Pt (lg e)} (ha : a ∉ C) (h2 : a + a ∈ C) :
    ∃ k, ∃ T ∈ C, a = tp hd k + T := by
  obtain ⟨r, hr⟩ := hC.2.2
  set T := (r + 1) • (a + a) with hTdef
  have hT : T ∈ C := by
    have := (LegendreTwoTorsion.finsetAddSubgroup hC).nsmul_mem (x := a + a) h2 (r + 1)
    exact this
  have e2 : T + T = C.card • (a + a) + (a + a) := by
    rw [← two_nsmul, hTdef, smul_smul, show 2 * (r + 1) = C.card + 1 by omega, add_nsmul, one_nsmul]
  have h0 : (a - T) + (a - T) = 0 := by
    have e1 : (a - T) + (a - T) = (a + a) - (T + T) := by abel
    rw [e1, e2, cardSmul hC h2, zero_add, sub_self]
  have hR : a - T ≠ 0 := fun h => ha (by rw [sub_eq_zero.1 h]; exact hT)
  obtain ⟨k, hk⟩ := eq_two_torsion_point_of_add_self hd hR h0
  exact ⟨k, T, hT, by rw [← hk, sub_add_cancel]⟩

theorem torCase (hX : QuotientXDifferenceConstant) (hV : QuotientValueAtTwoTorsion) (hd : DistinctRoots e) {C : Finset (Pt (lg e))} (hC : CurveReductionLemmas.Sub C) {a b : Pt (lg e)}
    (ha : a ∉ C) (hb : b ∉ C) (ha2 : a + a ∈ C) (hb2 : b + b ∈ C) (hx : nX C 0 a = nX C 0 b) : a - b ∈ C := by
  obtain ⟨k, T, hT, rfl⟩ := half hd hC ha ha2
  obtain ⟨m, T', hT', rfl⟩ := half hd hC hb hb2
  rw [nX_add_of_mem hC hT, nX_add_of_mem hC hT', normX_twoTorsion_eq_quotient_root hX hV hd hC, normX_twoTorsion_eq_quotient_root hX hV hd hC] at hx
  have hkm : k = m := by
    by_contra hkm
    exact ne_of_distinct_legendre_roots (LegendreQuotientExistence.quotient_roots_distinct hX hV hd hC) hkm hx
  subst hkm
  rw [show tp hd k + T - (tp hd k + T') = T - T' by abel]
  exact subMem hC hT hT'

end ModularityOverCMFields.LegendreSubgroupProducts
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain EllipticTateModule Polynomial
open scoped Classical
noncomputable section
namespace ModularityOverCMFields.LegendreSubgroupProducts
open ModularityOverCMFields.CurveReductionLemmas

variable {e : Fin 3 → Qb} {D : CurveFunctionField (lg e)} (H : ParallelogramDegreeForm.Hy D)

theorem cosDisj {C : Finset (Pt (lg e))} (hC : CurveReductionLemmas.Sub C) {c d : Pt (lg e)} (h : c - d ∉ C) :
    Disjoint (C.image (c + ·)) (C.image (d + ·)) := by
  refine Finset.disjoint_left.2 fun x hx hx' => ?_
  obtain ⟨T, hT, rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨T', hT', h'⟩ := Finset.mem_image.1 hx'
  have h1 : c = d + T' - T := eq_sub_of_add_eq h'.symm
  exact h (by rw [h1, show d + T' - T - d = T' - T by abel]; exact subMem hC hT' hT)

include H in
theorem triple {C : Finset (Pt (lg e))} (hC : CurveReductionLemmas.Sub C) (b : Pt (lg e)) {c d f : Pt (lg e)}
    (hc : c ∉ C) (hd' : d ∉ C) (hf : f ∉ C) (vc : nX C 0 c = nX C 0 b) (vd : nX C 0 d = nX C 0 b)
    (vf : nX C 0 f = nX C 0 b) (hcd : c - d ∉ C) (hcf : c - f ∉ C) (hdf : d - f ∉ C) : False := by
  have mem : ∀ u, u ∉ C → nX C 0 u = nX C 0 b → ∀ x ∈ C.image (u + ·), x ∉ C ∧ nX C 0 x = nX C 0 b := by
    intro u hu vu x hx
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.1 hx
    refine ⟨fun h => hu ?_, by rw [nX_add_of_mem hC hT, vu]⟩
    rw [show u = u + T - T by abel]
    exact subMem hC h hT
  have hZ := count H hC b (C.image (c + ·) ∪ C.image (d + ·) ∪ C.image (f + ·)) fun x hx => by
    rcases Finset.mem_union.1 hx with hx | hx
    · rcases Finset.mem_union.1 hx with hx | hx
      · exact mem c hc vc x hx
      · exact mem d hd' vd x hx
    · exact mem f hf vf x hx
  have k : ∀ u : Pt (lg e), (C.image (u + ·)).card = C.card := fun u =>
    Finset.card_image_of_injective _ (add_right_injective u)
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.2 ⟨cosDisj hC hcf, cosDisj hC hdf⟩),
    Finset.card_union_of_disjoint (cosDisj hC hcd), k, k, k] at hZ
  have := Finset.card_pos.2 ⟨0, hC.1⟩
  omega

theorem negNot {C : Finset (Pt (lg e))} (hC : CurveReductionLemmas.Sub C) {u : Pt (lg e)} (h : u ∉ C) : -u ∉ C :=
  fun h' => h (by simpa using LegendreTwoTorsion.neg_mem hC h')

include H in
theorem injC (hX : QuotientXDifferenceConstant) (hV : QuotientValueAtTwoTorsion) (hd : DistinctRoots e) {C : Finset (Pt (lg e))} (hC : CurveReductionLemmas.Sub C)
    {φ : Pt (lg e) → Pt (lg (ep C))} (hφ : IsQuotientIsogenyMap C φ) {a b : Pt (lg e)} (ha : a ∉ C) (hb : b ∉ C)
    (h : φ a = φ b) : a - b ∈ C := by
  obtain ⟨-, xa, ya⟩ := hφ.2 a ha
  obtain ⟨-, xb, yb⟩ := hφ.2 b hb
  have hx : nX C 0 a = nX C 0 b := by rw [← xa, ← xb, h]
  have hy : nY C a = nY C b := by rw [← ya, ← yb, h]
  by_contra hab
  by_cases h2 : a + a ∈ C ∧ b + b ∈ C
  · exact hab (torCase hX hV hd hC ha hb h2.1 h2.2 hx)
  by_cases hs : a + b ∈ C
  · have hn : nY C a = -nY C b := by
      rw [show a = -b + (a + b) by abel, nY_add_of_mem hC hs, nY_neg_eq_neg hC]
    have hy0 : nY C b = 0 := by linear_combination (hy.symm.trans hn) / 2
    unfold nY at hy0
    rcases div_eq_zero_iff.1 hy0 with h0 | h0
    · obtain ⟨T, hT, hT0⟩ := Finset.prod_eq_zero_iff.1 h0
      have hbT : b + T ≠ 0 := fun h' => hb (by rw [eq_neg_of_add_eq_zero_left h']; exact LegendreTwoTorsion.neg_mem hC hT)
      have psz := psZero hbT hT0
      have hbb : b + b ∈ C := by
        rw [show b + b = ((b + T) + (b + T)) - (T + T) by abel, psz, zero_sub]
        exact LegendreTwoTorsion.neg_mem hC (hC.2.1 T hT T hT)
      have haa : a + a ∈ C := by
        rw [show a + a = ((a + b) + (a + b)) - (b + b) by abel]
        exact subMem hC (hC.2.1 _ hs _ hs) hbb
      exact h2 ⟨haa, hbb⟩
    · obtain ⟨T, hT, hT0⟩ := Finset.prod_eq_zero_iff.1 h0
      have hT1 := Finset.ne_of_mem_erase hT
      exact hT1 (LegendreTwoTorsion.noOrdTwo hC (Finset.mem_of_mem_erase hT) (psZero hT1 hT0))
  have hs' : -(a + b) ∉ C := negNot hC hs
  rcases not_and_or.1 h2 with h2a | h2b
  · refine triple H hC b ha (negNot hC ha) hb hx (by rw [nX_neg_eq_self hC, hx]) rfl
      (by rwa [sub_neg_eq_add]) hab (by rwa [show -a - b = -(a + b) by abel]) 
  · refine triple H hC b hb (negNot hC hb) ha rfl (by rw [nX_neg_eq_self hC]) hx
      (by rwa [sub_neg_eq_add]) (fun h' => hab (by simpa using LegendreTwoTorsion.neg_mem hC h'))
      (by rwa [show -b - a = -(a + b) by abel])

end ModularityOverCMFields.LegendreSubgroupProducts
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain EllipticTateModule Polynomial
open scoped Classical
noncomputable section
namespace ModularityOverCMFields.LegendreSubgroupProducts
open ModularityOverCMFields.CurveReductionLemmas EllipticTateModule.OrdinaryReductionKernel

variable {e : Fin 3 → Qb}

theorem ptEq {f : Fin 3 → Qb} {R S : Pt (lg f)} (hR : R ≠ 0) (hS : S ≠ 0) (hx : xc R = xc S)
    (hy : TotallyRealModularity.X.ps R = TotallyRealModularity.X.ps S) : R = S := by
  rcases R with _ | ⟨x, y, h⟩
  · exact absurd rfl hR
  exact ptE S hS h hx.symm (by rw [← hy]; show 2 * y + 0 * x + 0 = 2 * y; ring)

theorem addMem {C : Finset (Pt (lg e))} (hC : CurveReductionLemmas.Sub C) {φ : Pt (lg e) → Pt (lg (ep C))} (hφ : IsQuotientIsogenyMap C φ)
    {P : Pt (lg e)} (hP : P ∈ C) (Q : Pt (lg e)) : φ (P + Q) = φ P + φ Q := by
  rw [hφ.1 P hP, zero_add]
  by_cases hQ : Q ∈ C
  · rw [hφ.1 Q hQ, hφ.1 _ (hC.2.1 _ hP _ hQ)]
  have hPQ : P + Q ∉ C := fun h => hQ (by rw [show Q = P + Q - P by abel]; exact subMem hC h hP)
  obtain ⟨a0, ax, ay⟩ := hφ.2 _ hPQ
  obtain ⟨b0, bx, bY⟩ := hφ.2 _ hQ
  refine ptEq a0 b0 ?_ ?_
  · rw [ax, bx, add_comm, nX_add_of_mem hC hP]
  · rw [ay, bY, add_comm, nY_add_of_mem hC hP]

theorem addAll (hR : T.ReductionIsHom) (hD : T.DegreeIsQuadraticForm) {D : CurveFunctionField (lg e)} (H : ParallelogramDegreeForm.Hy D) (hX : QuotientXDifferenceConstant) (hV : QuotientValueAtTwoTorsion) (hY : QuotientLegendreEquation)
    (hd : DistinctRoots e) {C : Finset (Pt (lg e))} (hC : CurveReductionLemmas.Sub C) {φ : Pt (lg e) → Pt (lg (ep C))} (hφ : IsQuotientIsogenyMap C φ)
    (P Q : Pt (lg e)) : φ (P + Q) = φ P + φ Q := by
  by_cases hP : P ∈ C
  · exact addMem hC hφ hP Q
  have hd' := LegendreQuotientExistence.quotient_roots_distinct hX hV hd hC
  obtain ⟨Φ0, h0⟩ := exists_generic_image_point H hR hX hV hY hd hC hφ D.g (gne H)
  obtain ⟨ΦP, hPh⟩ := exists_generic_image_point H hR hX hV hY hd hC hφ (D.g + D.c P)
    (fun T => by rw [add_assoc, ← H.constAdd]; exact gne H _)
  set ρ := fun k => rho hR (gdE (ep C) hd' (D := D) k)
  have hΘ : ∀ k, ρ k (ΦP - Φ0) = φ (D.ev k D.g + P) - φ (D.ev k D.g) := by
    intro k
    rw [map_sub]
    simp only [ρ]
    rw [hPh k, h0 k, evT H]
  have hne : ∀ k, ρ k (ΦP - Φ0) ≠ 0 := by
    intro k h
    rw [hΘ k, sub_eq_zero] at h
    set q := D.ev k D.g
    by_cases hq : q ∈ C
    · have hqP : q + P ∉ C := fun h' => hP (by rw [show P = q + P - q by abel]; exact subMem hC h' hq)
      exact (hφ.2 _ hqP).1 (h.trans (hφ.1 _ hq))
    by_cases hqP : q + P ∈ C
    · exact (hφ.2 _ hq).1 ((hφ.1 _ hqP).symm.trans h).symm
    have := injC H hX hV hd hC hφ hqP hq h
    exact hP (by rwa [show q + P - q = P by abel] at this)
  obtain ⟨k0, hk0⟩ := H.bij.2 0
  have hk0' : D.ev k0 D.g = 0 := hk0
  obtain ⟨-, -, -, -, -, -, -, -, -, -, cst⟩ := hD _ _ D (ModularityOverCMFields.LegendreTranslateComposition.legendre_discriminant_ne_zero hd)
  have key : ∀ k, ρ k (ΦP - Φ0) = ρ k0 (ΦP - Φ0) := by
    rcases hT : ΦP - Φ0 with _ | ⟨x, y, hxy⟩
    · exact absurd (by rw [hT]; exact map_zero (ρ k0)) (hne k0)
    have loc : ∀ k, D.v k x ≤ 1 ∧ D.v k y ≤ 1 ∧ ∃ h',
        ρ k (.some x y hxy) = .some (D.π k x) (D.π k y) h' := by
      intro k
      obtain ⟨-, -, r3, r4, -⟩ := hR _ _ _ _ _ _ _ (gdE (ep C) hd' (D := D) k)
      have n1 : ¬ E1 (D.v k) (Affine.Point.some x y hxy : Pt ((lg (ep C)).map D.j)) :=
        fun h1 => hne k (by rw [hT]; exact (r3 _).2 h1)
      have vx : D.v k x ≤ 1 := by
        by_contra h2
        exact n1 (Or.inr (lt_of_not_ge h2))
      obtain ⟨vy, h', he⟩ := r4 x y hxy vx
      exact ⟨vx, vy, h', he⟩
    obtain ⟨a, rfl⟩ := cst x fun k => (loc k).1
    obtain ⟨b, rfl⟩ := cst y fun k => (loc k).2.1
    intro k
    obtain ⟨-, -, h1, e1⟩ := loc k
    obtain ⟨-, -, h2, e2⟩ := loc k0
    rw [e1, e2]
    exact ParallelogramDegreeForm.pt_congr _ _ (by rw [(D.cst k a).2, (D.cst k0 a).2]) (by rw [(D.cst k b).2, (D.cst k0 b).2])
  obtain ⟨kQ, hkQ⟩ := H.bij.2 Q
  have e1 : φ (Q + P) - φ Q = ρ kQ (ΦP - Φ0) := by rw [hΘ kQ, show D.ev kQ D.g = Q from hkQ]
  have e2 : φ (0 + P) - φ 0 = ρ k0 (ΦP - Φ0) := by rw [hΘ k0, hk0']
  rw [key kQ, ← e2, zero_add, hφ.1 0 hC.1, sub_zero, sub_eq_iff_eq_add] at e1
  rw [add_comm P Q, e1, add_comm]

theorem qAdd' (hP : T.PointMapAdditive) (hR : T.ReductionIsHom) (hD : T.DegreeIsQuadraticForm) (hPl : T.FunctionFieldPlacesExist) : QuotientGenericAdditive := by
  intro e C φ hd hC hX hV hY hφ P
  obtain ⟨D⟩ := hPl Qb (lg e) (ModularityOverCMFields.LegendreTranslateComposition.legendre_discriminant_ne_zero hd)
  exact ⟨∅, fun Q _ => addAll hR hD (ParallelogramDegreeForm.hy hP hR hD D (ModularityOverCMFields.LegendreTranslateComposition.legendre_discriminant_ne_zero hd)) hX hV hY hd hC hφ P Q⟩

end ModularityOverCMFields.LegendreSubgroupProducts
end
end
