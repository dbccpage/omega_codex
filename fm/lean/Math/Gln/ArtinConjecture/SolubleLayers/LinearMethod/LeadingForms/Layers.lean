import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.Defs
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Cube.Units
namespace ArtinSoluble.L.SliceTheory
open Polynomial Iwasawa IsLocalRing R.LawsAux R.Slice
open R hiding Setting
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {X : R.Slice D.toR} {M : Meas X}

structure Meas.Layers (M : Meas X) : Prop extends M.Laws where
  clean : ∀ t {L : D.Layer} (s : L.Safe), L.Clean X.n → (M.sys t false (.of (lay s))).NormRel (pPlaces p)
  LayerPolynomial_coeff_zero : ∀ {L : D.Layer} (s : L.Safe), ∀ w ∉ X.level L, (M.H (.of (lay s)) w).coeff 0 = 1
  LayerPolynomial_split : ∀ {L : D.Layer} (s : L.Safe), ∀ w ∉ D.pR, w.Split D.K L.U → M.H (.of (lay s)) w = X.H w
  HL_axis : ∀ {L : D.Layer} (s : L.Safe), ∀ w ∉ X.level L, ∀ φ : D.GK, w.IsFrob L.U φ →
    (M.H (.of (lay s)) w).map (Ideal.Quotient.mk X.𝔓) = (X.V φ).charpolyRev
  congr : ∀ (B L : Fld D) (h : IsGalPExt p B.U.toSubgroup L.U.toSubgroup) (T : KuriharaNumbers.KuriharaLevel B.U), D.R ⊆ T.S → UnramOutside B.U L.U T.S →
    ∃ (b : Bool → KuriharaNumbers.Rg D.B X.Λ T) (u : X.Λˣ), b true * b false = algebraMap X.Λ _ u ∧
      ∀ t, (p : KuriharaNumbers.Rg D.B X.Λ T) ∣ KuriharaNumbers.norm T h.le (M.Θ t false L _) - b t * M.Θ t false B T ^ L.U.toSubgroup.relIndex B.U
  congrω : ∀ T : KuriharaNumbers.KuriharaLevel D.K, D.R ⊆ T.S → ∃ (b : Bool → KuriharaNumbers.Rg D.B X.Λ T) (u : X.Λˣ), b true * b false = algebraMap X.Λ _ u ∧
    ∀ t, KuriharaNumbers.norm T (Fld.le_K .Kω) (M.Θ t false .Kω _) = b t * ∏ c, M.Θ t c .K T

namespace Meas.Layers
variable (hX : M.Layers)
include hX

theorem map_H_probe_eq_prod (q : D.Probe) :
    (X.H q.w).map (Ideal.Quotient.mk X.𝔓) = ∏ j, (1 - C (X.θ (D.ξ j q.φ) : X.Λbar) * Polynomial.X) := by
  rw [hX.H_axis _ (q.notMem D.isGoodModulus_basePlaces) q.φK q.isDeep.isFrob, V_eq, D.V_K1 _ (g := q.φK) q.φ_mem_K1,
    charpolyRev_diagonal]
  rfl

theorem eval_one_H_probe_eq_zero₂ (q : D.Probe) : (X.H q.w).eval 1 = 0 := by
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
  rw [← hX.map_H_probe_eq_prod, Finset.card_univ, ZMod.card, mul_one, coeff_map, ha, map_one] at h2
  have h3 : (1 : X.Λbar) = -1 := by
    refine h2.trans ?_
    have : ∏ j, (X.θ (D.ξ j q.φ) : X.Λbar) = 1 := by rw [← Units.coe_prod, ← map_prod, hξ]; simp
    simp [coeff_one, Finset.prod_neg, this, D.p_odd.neg_one_pow]
  have : Fact (2 < p) := ⟨by have := D.seven_le; omega⟩
  exact CharP.neg_one_ne_one X.Λbar p h3.symm

theorem exists_factorisation_at_testPrime (q : D.Probe) : ∃ H' : X.Λ[X], X.H q.w = (1 - C 1 * Polynomial.X) * H' ∧
    Ideal.Quotient.mk X.𝔓 (H'.eval 1) = ∏ j ∈ Finset.univ.erase 0, (1 - (X.θ (D.ξ j q.φ) : X.Λbar)) := by
  obtain ⟨H', h⟩ : ∃ H' : X.Λ[X], X.H q.w = (1 - C 1 * Polynomial.X) * H' := by
    obtain ⟨H', h⟩ := dvd_iff_isRoot.2 (hX.eval_one_H_probe_eq_zero₂ q)
    exact ⟨-H', by rw [h, C_1]; ring⟩
  refine ⟨H', h, ?_⟩
  have e := hX.map_H_probe_eq_prod q
  rw [h, ← Finset.mul_prod_erase _ _ (Finset.mem_univ 0)] at e
  simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_one, map_X, q.ξ_zero_φ, map_one, Units.val_one,
    one_mul] at e
  have := mul_left_cancel₀ (fun h => by simpa using congrArg (Polynomial.eval 0) h) e
  simpa [eval_prod] using congrArg (Polynomial.eval 1) this

theorem simple_iff_derivative (y : D.Pt X.toSliceRing) (q : D.Probe) : D.Simple y q ↔
    algebraMap X.Λbar _ (((X.H q.w).map (Ideal.Quotient.mk X.𝔓)).derivative.eval 1) ∉ y.asIdeal := by
  obtain ⟨H', h, h'⟩ := hX.exists_factorisation_at_testPrime q
  have : ((X.H q.w).map (Ideal.Quotient.mk X.𝔓)).derivative.eval 1 = -Ideal.Quotient.mk X.𝔓 (H'.eval 1) := by
    rw [h]; simp
  rw [this, h', map_neg, neg_mem_iff, map_prod, Ideal.IsPrime.prod_mem_iff, R.Setting.simple_iff]
  simp only [Finset.mem_erase, Finset.mem_univ, and_true, not_exists, not_and, map_sub, map_one]
  exact forall₂_congr fun j _ => not_congr sub_mem_comm_iff

end Meas.Layers
end ArtinSoluble.L.SliceTheory
