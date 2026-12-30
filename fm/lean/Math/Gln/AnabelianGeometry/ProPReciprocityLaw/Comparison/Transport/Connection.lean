import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Transport.Derivations
import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Transport.Symplectic
import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Model.Family

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Comparison.Transport
open MvPowerSeries Model

variable {κ Q : Type} {g : ℕ} [CommRing Q] [Algebra ℚ Q] (δ : Derivation ℚ Q Q)
  (c : Matrix (Fin (g + g)) (Fin (g + g)) Q) (ζ : Fin g → MvPowerSeries (Fin g) Q)

theorem sum_sum_congr_symm {f h : Fin g → Fin g → Q} (e : ∀ k j, f k j + f j k = h k j + h j k) :
    ∑ k, ∑ j, f k j = ∑ k, ∑ j, h k j := by
  have two (f : Fin g → Fin g → Q) : (2 : ℚ) • ∑ k, ∑ j, f k j = ∑ k, ∑ j, (f k j + f j k) := by
    simp only [two_smul, Finset.sum_add_distrib, add_right_inj]
    exact Finset.sum_comm
  exact smul_right_injective Q (two_ne_zero (α := ℚ)) (by simp only [two, e])

def heatTerm (f : MvPowerSeries (Fin g) Q) (k j : Fin g) : MvPowerSeries (Fin g) Q :=
  C (c (k.castAdd g) (j.natAdd g)) * pderiv k (pderiv j f) +
    C (2 * c (k.castAdd g) (j.castAdd g)) * X j * pderiv k f -
      C (c (k.natAdd g) (j.castAdd g)) * X k * X j * f

def twiceHeatOperator : MvPowerSeries (Fin g) Q →+ MvPowerSeries (Fin g) Q :=
  .mk' (fun f => C 2 * mapDeriv δ f + ∑ k, ∑ j, heatTerm c f k j) fun f h => by
    simp only [heatTerm, map_add, mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring

theorem heat_apply (f) : twiceHeatOperator δ c f = C 2 * mapDeriv δ f + ∑ k, ∑ j, heatTerm c f k j := rfl

def velocity (i : Fin (g + g)) : MvPowerSeries (Fin g) Q :=
  ∑ j : Fin g, (C (c i (j.castAdd g)) * X j + C (c i (j.natAdd g)) * ζ j)

def lift : Derivation ℚ (MvPowerSeries (Fin g) Q) (MvPowerSeries (Fin g) Q) :=
  mapDeriv δ + ∑ k : Fin g, velocity c ζ (k.castAdd g) • (pderiv (R := Q) k).restrictScalars ℚ

theorem lift_apply (f) :
    lift δ c ζ f = mapDeriv δ f + ∑ k : Fin g, velocity c ζ (k.castAdd g) * pderiv k f := by
  rw [lift, Derivation.add_apply, add_right_inj, ← Derivation.coeFnAddMonoidHom_apply, map_sum,
    Finset.sum_apply]
  rfl

def laplacian (f : MvPowerSeries (Fin g) Q) : MvPowerSeries (Fin g) Q :=
  ∑ k : Fin g, ∑ j : Fin g, C (c (k.castAdd g) (j.natAdd g)) * pderiv k (pderiv j f)

variable {c ζ}

theorem twiceHeatOperator_mul (hc : IsHamiltonian c) {ϑ : MvPowerSeries (Fin g) Q} (hϑ : ∀ k, pderiv k ϑ = ϑ * ζ k)
    (u) : twiceHeatOperator δ c (ϑ * u) = twiceHeatOperator δ c ϑ * u + ϑ * (2 * lift δ c ζ u + laplacian c u) := by
  have : ∑ k, ∑ j, heatTerm c (ϑ * u) k j = (∑ k, ∑ j, heatTerm c ϑ k j) * u +
      ϑ * (2 * ∑ k : Fin g, velocity c ζ (k.castAdd g) * pderiv k u + laplacian c u) := by
    simp only [velocity, laplacian, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine sum_sum_congr_symm fun k j => ?_
    simp only [heatTerm, Derivation.leibniz, map_add, smul_eq_mul, hϑ, map_mul, map_ofNat]
    rw [hc.upper j k]
    ring
  simp only [heat_apply, lift_apply, this, Derivation.leibniz, smul_eq_mul, map_ofNat]
  ring

theorem heat_C_mul {w : Q} (hw : δ w = 0) (f) : twiceHeatOperator δ c (C w * f) = C w * twiceHeatOperator δ c f := by
  have (k j : Fin g) : heatTerm c (C w * f) k j = C w * heatTerm c f k j := by
    simp only [heatTerm, Derivation.leibniz, pderiv_C, smul_eq_mul, mul_zero, add_zero]
    ring
  simp only [heat_apply, this, ← Finset.mul_sum, Derivation.leibniz, mapDeriv_C, hw, map_zero,
    smul_eq_mul]
  ring

theorem heat_pderiv (hc : IsHamiltonian c) {ϑ : MvPowerSeries (Fin g) Q}
    (hϑ : ∀ k, pderiv k ϑ = ϑ * ζ k) (m : Fin g) :
    twiceHeatOperator δ c (pderiv m ϑ) = pderiv m (twiceHeatOperator δ c ϑ) + 2 * ϑ * velocity c ζ (m.natAdd g) := by
  have hv : 2 * ϑ * velocity c ζ (m.natAdd g) =
      ∑ k : Fin g, pderiv m (X k) * (2 * ϑ * velocity c ζ (k.natAdd g)) := by
    simp [pderiv_X, Pi.single_apply]
  have : ∑ k, ∑ j, heatTerm c (pderiv m ϑ) k j =
      pderiv m (∑ k, ∑ j, heatTerm c ϑ k j) + 2 * ϑ * velocity c ζ (m.natAdd g) := by
    rw [hv]
    simp only [velocity, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine sum_sum_congr_symm fun k j => ?_
    simp only [heatTerm, Derivation.leibniz, map_add, map_sub, smul_eq_mul, pderiv_C,
      pderiv_pderiv m k, pderiv_pderiv m j, hc.diag]
    simp only [map_mul, map_ofNat, map_neg, hϑ k, hϑ j, hc.lower j k]
    ring
  simp only [heat_apply, this, map_add, Derivation.leibniz, smul_eq_mul, pderiv_C, pderiv_mapDeriv]
  ring

variable {R : Subring Q} {U : κ → MvPowerSeries (Fin g) Q} {δ}

omit [Algebra ℚ Q] in
theorem const_mem {w : Q} (hw : w ∈ R) : C w ∈ regular R U :=
  polynomials_le_regular (C_mem_polynomials hw)

omit [Algebra ℚ Q] in
theorem coordinate_mem (i : κ) : U i ∈ regular R U := polynomials_le_regular (self_mem_polynomials i)

theorem mapDeriv_mem_regular (hR : ∀ w ∈ R, δ w ∈ R) (hU : ∀ i, mapDeriv δ (U i) ∈ regular R U)
    {f} (hf : f ∈ regular R U) : mapDeriv δ f ∈ regular R U := by
  have hP {q} (hq : q ∈ polynomials R U) : mapDeriv δ q ∈ regular R U := by
    induction hq using Subring.closure_induction with
    | mem x hx =>
      obtain ⟨w, hw, rfl⟩ | ⟨i, rfl⟩ := hx
      exacts [by simpa using const_mem (hR w hw), hU i]
    | zero => simp
    | one => simp
    | add _ _ _ _ h k => simpa using add_mem h k
    | neg _ _ h => simpa using h
    | mul _ _ hx hy h k =>
      simpa using add_mem (mul_mem (polynomials_le_regular hx) k) (mul_mem (polynomials_le_regular hy) h)
  have ⟨q, hq, h1, hfq⟩ := hf
  refine mem_regular_of_mul ?_ (polynomials_le_regular hq) h1
  simpa [mul_comm] using sub_mem (hP hfq) (mul_mem hf (hP hq))

variable (R δ c) in
structure SolvesHeat (S : ThetaSystem Q κ g) : Prop where
  half : ∃ w ∈ R, w * 2 = 1
  isHamiltonian : IsHamiltonian c
  mem : ∀ i j, c i j ∈ R
  weight_mem : ∀ j i, S.weight j i ∈ R
  deriv_weight : ∀ j i, δ (S.weight j i) = 0
  heat_eq : ∀ i, ∃ γ ∈ R, twiceHeatOperator δ c (S.theta i) = C γ * S.theta i

namespace SolvesHeat
variable [Fintype κ] {S : ThetaSystem Q κ g} {F : ThetaLaw Q g} (H : SolvesHeat δ c R S)
  (L : S.HasLaw R F U)
include L

theorem form_mul (f) : S.form none * (f * S.inv) = f := by rw [mul_left_comm, L.form_mul_inv, mul_one]

theorem pderiv_mem {f} (hf : f ∈ regular R S.ratio) (k) : pderiv k f ∈ regular R S.ratio :=
  pderiv_mem_regular (fun i => polynomials_le_regular (L.pderiv_ratio i k)) hf

theorem subst_mem_iff {f} : subst S.parameter f ∈ regular R S.ratio ↔ f ∈ regular R U := by
  have h0 (a) : constantCoeff (F.log a) = 0 := by
    simpa [ThetaLaw.quasiLog] using L.isOver.constantCoeff_quasiLog (a.castAdd g)
  have inv (f : MvPowerSeries (Fin g) Q) : subst F.log (subst S.parameter f) = f := by
    rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero L.isTangent.constantCoeff_eq)
      (hasSubst_of_constantCoeff_zero h0), funext L.subst_parameter, subst_self, id]
  exact ⟨fun h => by simpa only [← L.subst_ratio, inv] using subst_mem_regular h0 h,
    fun h => by simpa only [L.subst_ratio] using subst_mem_regular L.isTangent.constantCoeff_eq h⟩

include H

theorem heat_form : ∃ e ∈ regular R S.ratio, twiceHeatOperator δ c (S.form none) = S.form none * e := by
  choose γ hγ e using H.heat_eq
  refine ⟨_, ?_, (form_mul L _).symm⟩
  simp only [ThetaSystem.form, map_sum, heat_C_mul δ (H.deriv_weight _ _), e, Finset.sum_mul, mul_assoc]
  exact sum_mem fun i _ =>
    mul_mem (const_mem (H.weight_mem _ i)) (mul_mem (const_mem (hγ i)) (coordinate_mem (U := S.ratio) i))

theorem lift_sub_mem {u v w} (hu : ∀ k, pderiv k u ∈ polynomials R S.ratio) (hw : w ∈ regular R S.ratio)
    (e : twiceHeatOperator δ c (S.form none * u) = twiceHeatOperator δ c (S.form none) * u + S.form none * (2 * v + w)) :
    lift δ c S.zeta u - v ∈ regular R S.ratio := by
  obtain ⟨t, ht, h2⟩ := H.half
  rw [twiceHeatOperator_mul δ (ζ := S.zeta) H.isHamiltonian fun k => (form_mul L _).symm, add_right_inj,
    (IsUnit.of_mul_eq_one _ L.form_mul_inv).mul_right_inj] at e
  have hl : laplacian c u ∈ regular R S.ratio := sum_mem fun k _ => sum_mem fun j _ =>
    mul_mem (const_mem (H.mem _ _)) (pderiv_mem L (polynomials_le_regular (hu j)) k)
  have h2 : (C t : MvPowerSeries (Fin g) Q) * 2 = 1 := by rw [← map_ofNat C, ← map_mul, h2, map_one]
  convert mul_mem (const_mem ht) (sub_mem hw hl) using 1
  linear_combination C t * e - (lift δ c S.zeta u - v) * h2

theorem lift_ratio (i) : lift δ c S.zeta (S.ratio i) ∈ regular R S.ratio := by
  obtain ⟨e, he, hϑ⟩ := H.heat_form L
  obtain ⟨γ, hγ, hθ⟩ := H.heat_eq i
  rw [← show S.form none * S.ratio i = S.theta i from form_mul L _] at hθ
  simpa using H.lift_sub_mem L (v := 0) (L.pderiv_ratio i)
    (mul_mem (sub_mem (const_mem hγ) he) (coordinate_mem i)) (by rw [hθ, hϑ]; ring)

theorem lift_zeta (m : Fin g) :
    lift δ c S.zeta (S.zeta m) - velocity c S.zeta (m.natAdd g) ∈ regular R S.ratio := by
  obtain ⟨e, he, hϑ⟩ := H.heat_form L
  have hζ (k) : pderiv k (S.form none) = S.form none * S.zeta k := (form_mul L _).symm
  refine H.lift_sub_mem L (L.pderiv_zeta m) (pderiv_mem L he m) ?_
  rw [← hζ, heat_pderiv δ H.isHamiltonian hζ, hϑ, Derivation.leibniz, hζ, smul_eq_mul, smul_eq_mul]
  ring

theorem mapDeriv_sub_mem {f h : MvPowerSeries (Fin g) Q} (hf : ∀ a, pderiv a f ∈ regular R U)
    (e : lift δ c S.zeta (subst S.parameter f) - subst S.parameter h ∈ regular R S.ratio) :
    mapDeriv δ f - h ∈ regular R U := by
  have hC (w : Q) : lift δ c S.zeta (C w) = C (δ w) := by simp [lift_apply]
  have hx (a) : lift δ c S.zeta (S.parameter a) ∈ regular R S.ratio := by
    rw [ThetaSystem.parameter, ThetaSystem.form, Finset.sum_mul, map_sum]
    refine sum_mem fun i _ => ?_
    rw [mul_assoc, Derivation.leibniz, hC, H.deriv_weight, map_zero, smul_zero, add_zero]
    exact mul_mem (const_mem (H.weight_mem _ i)) (H.lift_ratio L i)
  rw [derivation_subst δ _ hC L.isTangent.constantCoeff_eq, add_sub_right_comm] at e
  rw [← subst_mem_iff L, subst_sub (hasSubst_of_constantCoeff_zero L.isTangent.constantCoeff_eq)]
  exact (add_mem_cancel_right (sum_mem fun a _ => mul_mem ((subst_mem_iff L).2 (hf a)) (hx a))).1 e

theorem mapDeriv_coordinate (i) : mapDeriv δ (U i) ∈ regular R U := by
  simpa using H.mapDeriv_sub_mem L (h := 0) (L.pderiv_coordinate i)
    (sub_mem (L.subst_ratio i ▸ H.lift_ratio L i) ((subst_mem_iff L).2 (zero_mem _)))

theorem mapDeriv_quasiLog (i) :
    mapDeriv δ (F.quasiLog i) - ∑ j, C (c i j) * F.quasiLog j ∈ regular R U := by
  refine H.mapDeriv_sub_mem L (L.pderiv_quasiLog i) ?_
  have hs := hasSubst_of_constantCoeff_zero L.isTangent.constantCoeff_eq
  have : subst S.parameter (∑ j, C (c i j) * F.quasiLog j) = velocity c S.zeta i := by
    rw [← coe_substAlgHom hs, map_sum, Fin.sum_univ_add, ← Finset.sum_add_distrib]
    simp only [coe_substAlgHom, subst_mul hs, subst_C, ThetaLaw.quasiLog, Fin.append_left,
      Fin.append_right, L.subst_log, L.subst_zeta, velocity]
  rw [this, ThetaLaw.quasiLog]
  induction i using Fin.addCases with
  | left k => simp [L.subst_log, lift_apply, pderiv_X, Pi.single_apply]
  | right k => simpa only [Fin.append_right, L.subst_zeta] using H.lift_zeta L k

end SolvesHeat

end MainClauses.AnabelianReciprocity.ProP.Comparison.Transport
