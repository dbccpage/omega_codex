import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.SliceData.MeasureHypotheses
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.BasicData
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Points
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Kurihara.Main
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.Basic

noncomputable section
namespace ArtinSoluble.R
open Polynomial Iwasawa IsLocalRing

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {A B ι : Type} [CommRing A] [CommRing B] [Fintype ι] [DecidableEq ι]
  {w : Place p} {S : Set (Place p)} {G : Type} [CommGroup G] [TopologicalSpace G]

namespace LawsAux

theorem eval₂_charpolyRev (f : A →+* B) (x : B) (M : Matrix ι ι A) :
    M.charpolyRev.eval₂ f x = (1 - x • M.map f).det := by
  rw [Matrix.charpolyRev, ← coe_eval₂RingHom, RingHom.map_det]
  congr 1; ext i j
  by_cases h : i = j <;> simp [h, mul_comm x]

theorem charpolyRev_smul (a : A) (M : Matrix ι ι A) : (a • M).charpolyRev = M.charpolyRev.comp (C a * X) := by
  rw [comp, eval₂_charpolyRev, Matrix.charpolyRev]
  congr 2; refine Matrix.ext fun i j => ?_
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, C_mul]; ring

theorem charpolyRev_map (f : A →+* B) (M : Matrix ι ι A) : (M.map f).charpolyRev = M.charpolyRev.map f := by
  rw [Polynomial.map, eval₂_charpolyRev]; rfl

theorem charpolyRev_diagonal (d : ι → A) : (Matrix.diagonal d).charpolyRev = ∏ i, (1 - C (d i) * X) := by
  rw [Matrix.charpolyRev, ← Matrix.det_diagonal]
  congr 1; refine Matrix.ext fun i j => ?_
  by_cases h : i = j <;> simp [h]

end LawsAux
open LawsAux

namespace Setting
variable (D)

theorem branch_Kω (b : Bool) {g : D.GK} (hg : (g : 𝔾 p) ∈ D.Kω) : D.branch A b g = 1 := by
  cases b
  · rfl
  · ext; simp [(D.mem_Kω.1 hg).2]

theorem branch_sq (b : Bool) (g : D.GK) : (D.branch A b g : A) ^ 2 = 1 := by
  cases b
  · simp
  · rcases Int.units_eq_one_or (D.ω g) with h | h <;> simp [h]

theorem inertia_mem_Kω {g : D.GK} (hg : (g : 𝔾 p) ∈ w.I) : (g : 𝔾 p) ∈ D.Kω :=
  D.K1_le_Kω (D.K1_unram w ⟨hg, D.K_le_F g.2⟩)

variable [Algebra ℤ_[p] A]

theorem eulerPoly_congr (hw : w ∉ pPlaces p) {U : Subgroup (𝔾 p)} {φ ψ : D.GK} (hφ : w.IsFrob U φ) (hψ : w.IsFrob U ψ)
    (b) (H : A[X]) : D.eulerPoly b φ H = D.eulerPoly b ψ H := by
  have h : ((φ⁻¹ * ψ : D.GK) : 𝔾 p) ∈ w.I := (hφ.isFrob_iff.1 hψ).1
  have h1 := D.sqrtEps_eq_one (Place.eps_eq_one_of_mem_I hw h)
  have h2 := D.branch_Kω (A := A) b (D.inertia_mem_Kω h)
  rw [map_mul, map_inv, inv_mul_eq_one] at h1 h2
  rw [eulerPoly, eulerPoly, h1, h2]

theorem eulerPoly_deep {φ : D.GK} (h : eps p φ = 1) (b) (H : A[X]) :
    D.eulerPoly b φ H = H.comp (C (D.branch A b φ : A) * X) := by
  simp [eulerPoly, D.sqrtEps_eq_one h]

theorem eulerPoly_deep_Kω {φ : D.GK} (h : eps p φ = 1) (h' : (φ : 𝔾 p) ∈ D.Kω) (b) (H : A[X]) : D.eulerPoly b φ H = H := by
  simp [D.eulerPoly_deep h, D.branch_Kω b h']

theorem eulerPoly_map [Algebra ℤ_[p] B] (f : A →ₐ[ℤ_[p]] B) (b φ) (H : A[X]) :
    (D.eulerPoly b φ H).map f.toRingHom = D.eulerPoly b φ (H.map f.toRingHom) := by
  have := D.map_branch f.toRingHom b φ
  simp only [eulerPoly, map_comp, Polynomial.map_mul, map_C, map_X, RingHom.map_mul f.toRingHom, this]
  simp

theorem eulerPoly_map_char (f : A →+* B) (hp : (p : B) = 0) (b φ) (H : A[X]) :
    (D.eulerPoly b φ H).map f = (H.map f).comp (C (D.branch B b φ : B) * X) := by
  have h : (D.sqrtEps φ : ℤ_[p]) - 1 ∈ RingHom.ker (PadicInt.toZMod (p := p)) := by
    simp [D.sqrtEps_spec.2.1 φ]
  rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at h
  obtain ⟨a, ha⟩ := h
  have : f (algebraMap ℤ_[p] A (D.sqrtEps φ)) = 1 := by rw [eq_add_of_sub_eq ha]; simp [hp]
  simp only [eulerPoly, map_comp, Polynomial.map_mul, map_C, map_X, RingHom.map_mul f, this, one_mul, map_branch]

end Setting

namespace Slice
variable (X : Slice D) {L : D.Layer}

def θ : D.W →* X.Λbarˣ := (Units.map X.axis₀.toMonoidHom).comp D.θ₀

theorem V_eq : X.V = D.V X.θ := D.V_map _ _

theorem twistBy_eq_Vtw (b) (γ : D.GK →ₜ* G) :
    (X.V.twist (D.branch _ b)).twistBy γ = (D.Vtw X.toSliceRing γ).twist (D.branch _ b) := by
  refine MonoidHom.ext fun g => Matrix.ext fun i j => ?_
  rw [MatRep.twistBy_apply]
  by_cases h : i = D.act g j <;> simp [Setting.Vtw, Setting.V_apply, Setting.θtw, h, mul_left_comm]

theorem sys_H (t b) (hw : w ∉ pPlaces p) {φ : D.GK} (hφ : w.IsFrob D.K φ) : (X.sys t b).H w = D.eulerPoly b φ (X.H w) :=
  D.eulerPoly_congr hw (D.isFrob_someFrob _ _ _) hφ _ _

theorem layerSystem_eulerPolynomial (t) (hw : w ∉ pPlaces p) {φ : D.GK} (hφ : w.IsFrob L.U φ) :
    (X.layerMeasureSystem t L).H w = D.eulerPoly false φ (X.HL L w) :=
  D.eulerPoly_congr hw (D.isFrob_someFrob _ _ _) hφ _ _

theorem sys_H_eq_at_probe (t b) (q : D.Probe) : (X.sys t b).H q.w = X.H q.w := by
  rw [X.sys_H t b q.notMem_pPlaces (φ := q.φK) q.isDeep.isFrob]
  exact D.eulerPoly_deep_Kω (φ := q.φK) ((q.isDeep.isFrob.isDeep_iff q.notMem_pPlaces).1 q.isDeep.deep) (D.K1_le_Kω q.φ_mem_K1) _ _

namespace Laws
variable {X} (hX : X.Laws)
include hX

theorem sys_H_axis (t b) (hw : w ∉ D.pR) {φ : D.GK} (hφ : w.IsFrob D.K φ) :
    ((X.sys t b).H w).map (Ideal.Quotient.mk X.𝔓) = (X.V.twist (D.branch _ b) φ).charpolyRev := by
  rw [X.sys_H t b (fun h => hw (.inl h)) hφ, D.eulerPoly_map_char _ (CharP.cast_eq_zero X.Λbar p), hX.H_axis w hw φ hφ,
    MatRep.twist_apply, charpolyRev_smul]

theorem layerSystem_eulerPolynomial_map_eq_charpolyRev (t) (hL : L.Safe) (hw : w ∉ pPlaces p) (hR : w ∈ D.R → L.Clean X.n) {φ : D.GK} (hφ : w.IsFrob L.U φ) :
    ((X.layerMeasureSystem t L).H w).map (Ideal.Quotient.mk X.𝔓) = (X.V φ).charpolyRev := by
  rw [X.layerSystem_eulerPolynomial t hw hφ, D.eulerPoly_map_char _ (CharP.cast_eq_zero X.Λbar p), hX.HL_axis L hL w hw hR φ hφ]
  simp

theorem sysL_H_marked_eq (t) (hL : L.Safe) {q : D.Probe} (hq : q.w.Split D.K L.U) (a : L.Gal) :
    (X.layerMeasureSystem t L).H (L.marked q a).w = X.H q.w := by
  have hd := Setting.Layer.marked_isDeep hq a
  have hp := hd.moving.not_mem_pPlaces
  have h0 := q.notMem D.isGoodModulus_basePlaces
  have hg := (L.lift a).2
  rw [X.layerSystem_eulerPolynomial t hp (φ := ⟨_, L.le_K hd.isFrob.1⟩) hd.isFrob,
    D.eulerPoly_deep_Kω (φ := ⟨(L.marked q a).φ, L.le_K hd.isFrob.1⟩) ((hd.isFrob.isDeep_iff hp).1 hd.deep) (L.le_Kω hd.isFrob.1), hX.LayerPolynomial_split L hL]
  · exact hX.H_smul _ h0 _ hg
  · exact fun h => h0 ((D.isGoodModulus_basePlaces.stable.smul_mem_iff hg).1 h)
  · intro x hx
    have := L.conj_mem _ (D.setting_le_conjugationFixedField hg) _ (hq ⟨Place.mem_D_smul.1 hx.1, D.K.toSubgroup.mul_mem (D.K.toSubgroup.mul_mem (D.K.toSubgroup.inv_mem hg) hx.2) hg⟩)
    simpa [mul_assoc] using this

theorem normRel (t b) (hS : D.IsModulus S) : (X.sys t b).NormRel S :=
  (hX.Z1 t b).mono hS.toIsLevel (Set.union_subset hS.pPlaces_subset hS.R_subset)

theorem normRelL (t) (hL : L.Safe) (hS : IsLevel L.U S) (hR : D.R ⊆ S ∨ L.Clean X.n) : (X.layerMeasureSystem t L).NormRel S :=
  hR.elim (fun h => (hX.Z1_layer t L hL).mono hS (Set.union_subset hS.pPlaces_subset h))
    fun h => (hX.Z1_clean t L hL h).mono hS hS.pPlaces_subset

theorem auxiliaryPrime_eulerPolynomial_map_eq_prod (q : D.Probe) :
    (X.H q.w).map (Ideal.Quotient.mk X.𝔓) = ∏ j, (1 - C (X.θ (D.ξ j q.φ) : X.Λbar) * Polynomial.X) := by
  rw [hX.H_axis _ (q.notMem D.isGoodModulus_basePlaces) q.φK q.isDeep.isFrob, V_eq, D.V_K1 _ (g := q.φK) q.φ_mem_K1,
    charpolyRev_diagonal]
  rfl

theorem auxiliaryPrime_eulerPolynomial_eval_one (q : D.Probe) : (X.H q.w).eval 1 = 0 := by
  have h0 := q.notMem D.isGoodModulus_basePlaces
  have hc := hX.H_c _ h0
  obtain ⟨n, hn, h⟩ := q.c_fixes
  have e : D.c • q.w = (D.c * n⁻¹ * D.c⁻¹) • q.w := by
    conv_rhs => rw [← Place.mem_D.1 h, ← mul_smul]
    congr 1; group
  rw [e, hX.H_smul _ h0 _ (D.conj_mem_K D.c_mem_F (inv_mem (D.N_le_K hn)))] at hc
  let _ : Invertible (1 : X.Λ) := invertibleOne
  have h1 := eval₂_reflect_mul_pow (RingHom.id X.Λ) 1 p _ (hX.H_natDegree _ h0)
  rw [hc] at h1
  by_contra hne
  have ha : (X.H q.w).coeff p = 1 := by simpa [hne] using h1
  have hξ : ∏ j, D.ξ j q.φ = 1 := by
    have : ∏ j, D.ξ j q.φ = (∏ j, D.ξ j q.φ)⁻¹ := by
      rw [← Finset.prod_inv_distrib, ← Equiv.prod_comp (Equiv.neg (ZMod p))]
      exact Finset.prod_congr rfl fun j _ => q.ξ_neg_φ j
    exact self_eq_inv.1 this
  have h2 := coeff_prod_of_natDegree_le (s := Finset.univ) (fun j : ZMod p => 1 - C (X.θ (D.ξ j q.φ) : X.Λbar) * Polynomial.X) 1
    (fun j _ => by compute_degree)
  rw [← hX.auxiliaryPrime_eulerPolynomial_map_eq_prod, Finset.card_univ, ZMod.card, mul_one, coeff_map, ha, map_one] at h2
  have h3 : (1 : X.Λbar) = -1 := by
    refine h2.trans ?_
    have : ∏ j, (X.θ (D.ξ j q.φ) : X.Λbar) = 1 := by rw [← Units.coe_prod, ← map_prod, hξ]; simp
    simp [coeff_one, Finset.prod_neg, this, D.p_odd.neg_one_pow]
  have : Fact (2 < p) := ⟨by have := D.seven_le; omega⟩
  exact CharP.neg_one_ne_one X.Λbar p h3.symm

theorem auxiliaryPrime_eulerPolynomial_factorisation (q : D.Probe) : ∃ H' : X.Λ[X], X.H q.w = (1 - C 1 * Polynomial.X) * H' ∧
    Ideal.Quotient.mk X.𝔓 (H'.eval 1) = ∏ j ∈ Finset.univ.erase 0, (1 - (X.θ (D.ξ j q.φ) : X.Λbar)) := by
  obtain ⟨H', h⟩ : ∃ H' : X.Λ[X], X.H q.w = (1 - C 1 * Polynomial.X) * H' := by
    obtain ⟨H', h⟩ := dvd_iff_isRoot.2 (hX.auxiliaryPrime_eulerPolynomial_eval_one q)
    exact ⟨-H', by rw [h, C_1]; ring⟩
  refine ⟨H', h, ?_⟩
  have e := hX.auxiliaryPrime_eulerPolynomial_map_eq_prod q
  rw [h, ← Finset.mul_prod_erase _ _ (Finset.mem_univ 0)] at e
  simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_one, map_X, q.ξ_zero_φ, map_one, Units.val_one,
    one_mul] at e
  have := mul_left_cancel₀ (fun h => by simpa using congrArg (Polynomial.eval 0) h) e
  simpa [eval_prod] using congrArg (Polynomial.eval 1) this

theorem simple_iff_derivative (y : D.Pt X.toSliceRing) (q : D.Probe) : D.Simple y q ↔
    algebraMap X.Λbar _ (((X.H q.w).map (Ideal.Quotient.mk X.𝔓)).derivative.eval 1) ∉ y.asIdeal := by
  obtain ⟨H', h, h'⟩ := hX.auxiliaryPrime_eulerPolynomial_factorisation q
  have : ((X.H q.w).map (Ideal.Quotient.mk X.𝔓)).derivative.eval 1 = -Ideal.Quotient.mk X.𝔓 (H'.eval 1) := by
    rw [h]; simp
  rw [this, h', map_neg, neg_mem_iff, map_prod, Ideal.IsPrime.prod_mem_iff, Setting.simple_iff]
  simp only [Finset.mem_erase, Finset.mem_univ, and_true, not_exists, not_and, map_sub, map_one]
  exact forall₂_congr fun j _ => not_congr sub_mem_comm_iff

theorem simple_of_sameRoots {y : D.Pt X.toSliceRing} {q q' : D.Probe}
    (h : (X.H q'.w).map (Ideal.Quotient.mk X.𝔓) = (X.H q.w).map (Ideal.Quotient.mk X.𝔓)) (hq : D.Simple y q) :
    D.Simple y q' := by
  rwa [hX.simple_iff_derivative, h, ← hX.simple_iff_derivative]

end Laws
end Slice
end ArtinSoluble.R
