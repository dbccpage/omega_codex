import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.SliceData.EulerPolynomials
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.BasicData.TwistAtCharacter

noncomputable section
namespace ArtinSoluble.R.Slice
open Polynomial Iwasawa LawsAux

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {B : Type} [CommRing B] {w : Place p} {S S₀ : Set (Place p)}
  (X : Slice D) {U : LimitField p} (hU : U ≤ D.K) {L : D.Layer}

def barAt (h : S₀ ⊆ S) : Iwasawa X.Λ (Cl U.toSubgroup S) →+* Iwasawa X.Λbar (D.T S₀) :=
  (mapCoeff _ (Ideal.Quotient.mk X.𝔓)).comp (push X.Λ (D.toTorus hU h)).toRingHom

theorem barAt_apply (h : S₀ ⊆ S) (r) :
    X.barAt hU h r = mapCoeff _ (Ideal.Quotient.mk X.𝔓) (push X.Λ (D.toTorus hU h) r) := rfl

variable {X}

theorem barAt_euler (h : S₀ ⊆ S) {θ : System U.toSubgroup X.Λ} {b} {φ : D.GK} (hφ : (φ : 𝔾 p) ∈ U)
    (hH : (θ.H w).map (Ideal.Quotient.mk X.𝔓) = (X.V.twist (D.branch _ b) φ).charpolyRev) :
    X.barAt hU h (θ.euler S w φ) = (1 - (D.Vtw X.toSliceRing (D.toT S₀)).twist (D.branch _ b) φ).det := by
  have : (X.barAt hU h).comp (algebraMap X.Λ _) = (algebraMap X.Λbar _).comp (Ideal.Quotient.mk X.𝔓) :=
    RingHom.ext fun a => by simp only [RingHom.comp_apply, barAt_apply, AlgHom.commutes, mapCoeff_algebraMap]
  rw [System.apply_euler, this, ← Polynomial.map_map, hH, eval_map, eval₂_charpolyRev, barAt_apply, push_of, mapCoeff_of,
    D.toTorus_cl hU h hφ, ← twistBy_eq_Vtw]
  rfl

variable {y : D.Pt X.toSliceRing}

theorem kuriharaRichHypotheses_of_isUnit (h : pPlaces p ⊆ S) {θ : System U.toSubgroup X.Λ} (hθ : θ.NormRel S) {b}
    (hH : ∀ w ∉ S, ∀ φ : D.GK, w.IsFrob U φ → (θ.H w).map (Ideal.Quotient.mk X.𝔓) = (X.V.twist (D.branch _ b) φ).charpolyRev)
    (hy : D.MemOpenSet y) {f : Iwasawa X.Λ (Cl U.toSubgroup S) →+* B} (hf : ∀ r, X.barAt hU h r ∉ y.asIdeal → IsUnit (f r)) :
    θ.KuriharaRichHypotheses S f := by
  refine ⟨D.p_ne_two, D.K_complex.mono hU, hθ, .isRichPrimeClass_of_frobenius_mem (hy.rich_isHarmlessFrobenius hU) hθ.level fun a ha haU q hq _ hS hk => hf _ ?_⟩
  let φ : D.GK := ⟨q.φ, hU hq.isFrob.1⟩
  let a' : D.GK := ⟨a, hU haU⟩
  have h1 : D.VΓ X.toSliceRing (a'⁻¹ * φ) = 1 :=
    (Setting.VΓ_isRep subset_rfl).ramKer (isLevel_pPlaces _).stable (ramKer_mono hU h hk)
  have h2 : D.VΓ X.toSliceRing φ = D.VΓ X.toSliceRing a' := by
    rw [← mul_inv_cancel_left a' φ, map_mul, h1, mul_one]
  rw [barAt_euler hU h (φ := φ) hq.isFrob.1 (hH _ hS φ hq.isFrob), MatRep.twist_apply, h2]
  exact Setting.IsHarmlessFrobenius.det_notMem (g := a') ha (D.branch_sq _ _)

namespace Laws
variable (hX : X.Laws)
include hX

theorem barAt_euler (t b) (h : S₀ ⊆ S) (hw : w ∉ D.pR) {φ : D.GK} (hφ : w.IsFrob D.K φ) :
    X.barAt le_rfl h ((X.sys t b).euler S w φ) = (1 - (D.Vtw X.toSliceRing (D.toT S₀)).twist (D.branch _ b) φ).det :=
  Slice.barAt_euler _ h φ.2 (hX.sys_H_axis t b hw hφ)

theorem barAt_eulerL (t) (hL : L.Safe) (h : S₀ ⊆ S) (hw : w ∉ pPlaces p) (hR : w ∈ D.R → L.Clean X.n) {φ : D.GK}
    (hφ : w.IsFrob L.U φ) :
    X.barAt L.le_K h ((X.layerMeasureSystem t L).euler S w φ) = (1 - D.Vtw X.toSliceRing (D.toT S₀) φ).det := by
  rw [Slice.barAt_euler _ h (b := false) hφ.1 (by rw [hX.layerSystem_eulerPolynomial_map_eq_charpolyRev t hL hw hR hφ]; simp)]
  simp

theorem euler_notMem (t b) (h : pPlaces p ⊆ S) (hw : D.Harmless y w) (hR : w ∉ D.R) {φ : 𝔾 p} (hφ : w.IsFrob D.K φ) :
    X.barAt le_rfl h ((X.sys t b).euler S w φ) ∉ y.asIdeal := by
  rw [hX.barAt_euler t b h (fun k => k.elim hw.good.1 hR) (φ := ⟨φ, hφ.1⟩) hφ]
  exact Setting.IsHarmlessFrobenius.det_notMem (g := ⟨φ, hφ.1⟩) ((Setting.harmless_iff le_rfl hw.good.1 hφ).1 hw) (D.branch_sq _ _)

theorem eulerL_notMem (t) (hL : L.Safe) (h : pPlaces p ⊆ S) (hw : D.Harmless y w) (hR : w ∈ D.R → L.Clean X.n) {φ : 𝔾 p}
    (hφ : w.IsFrob L.U φ) : X.barAt L.le_K h ((X.layerMeasureSystem t L).euler S w φ) ∉ y.asIdeal := by
  rw [hX.barAt_eulerL t hL h hw.good.1 hR (φ := ⟨φ, L.le_K hφ.1⟩) hφ]
  have := Setting.IsHarmlessFrobenius.det_notMem (g := ⟨φ, L.le_K hφ.1⟩) ((Setting.harmless_iff L.le_K hw.good.1 hφ).1 hw) (one_pow 2)
  rwa [one_smul] at this

theorem root_simple (h : pPlaces p ⊆ S) {θ : System U.toSubgroup X.Λ} {f : Iwasawa X.Λ (Cl U.toSubgroup S) →+* B}
    (hf : ∀ r, X.barAt hU h r ∉ y.asIdeal → IsUnit (f r)) {q : D.Probe} (hq : D.Simple y q) {m : Marked p}
    (hH : θ.H m.w = X.H q.w) (h1 : f (of X.Λ (cl U S m.φ)) = 1) :
    f (θ.euler S m.w m.φ) = 0 ∧ IsUnit (f (θ.cofactor S m)) := by
  rw [System.apply_euler, System.apply_cofactor, h1, hH, derivative_map, eval_one_map, eval_one_map, hX.auxiliaryPrime_eulerPolynomial_eval_one,
    map_zero, neg_one_mul, IsUnit.neg_iff]
  refine ⟨rfl, hf _ ?_⟩
  rw [hX.simple_iff_derivative, derivative_map, eval_one_map] at hq
  rwa [barAt_apply, AlgHom.commutes, mapCoeff_algebraMap]

theorem through (t b) (hS : D.IsModulus S) (hy : D.MemOpenSet y) {Q : Finset D.Probe} (hQ : (⊤ : D.Layer).Splits Q)
    (hs : ∀ q ∈ Q, D.Simple y q) (hQS : ∀ q ∈ Q, q.w ∉ S) {f : Iwasawa X.Λ (Cl D.K.toSubgroup S) →+* B}
    (hf : ∀ r, X.barAt le_rfl hS.pPlaces_subset r ∉ y.asIdeal → IsUnit (f r))
    (h1 : ∀ q ∈ Q, f (of X.Λ (cl D.K S q.φ)) = 1) : (X.sys t b).Through S (fun q : Q => q.1.toMarked) f := by
  have k (q : Q) := hX.root_simple le_rfl _ hf (hs q q.2) (m := q.1.toMarked) (X.sys_H_eq_at_probe t b q) (h1 q q.2)
  exact ⟨kuriharaRichHypotheses_of_isUnit le_rfl _ (hX.normRel t b hS) (fun w hw φ hφ =>
      hX.sys_H_axis t b (fun h => hw (Set.union_subset hS.pPlaces_subset hS.R_subset h)) hφ) hy hf,
    fun q => q.1.isDeep, fun q => hQS q q.2, fun q q' g hg e => Subtype.ext (hQ.distinct q q.2 q' q'.2 ⟨g, hg, e⟩),
    fun q => (k q).1, fun q => (k q).2⟩

theorem throughL (t) (hL : L.Safe) (hS : IsLevel L.U S) (hR : D.R ⊆ S ∨ L.Clean X.n) (hy : D.MemOpenSet y) {Q : Finset D.Probe}
    (hQ : L.Splits Q) (hs : ∀ q ∈ Q, D.Simple y q) (hQS : ∀ z : L.Places Q, (L.marked z.1 z.2).w ∉ S)
    {f : Iwasawa X.Λ (Cl L.U.toSubgroup S) →+* B} (hf : ∀ r, X.barAt L.le_K hS.pPlaces_subset r ∉ y.asIdeal → IsUnit (f r))
    (h1 : ∀ z : L.Places Q, f (of X.Λ (cl L.U S (L.marked z.1 z.2).φ)) = 1) :
    (X.layerMeasureSystem t L).Through S (fun z : L.Places Q => L.marked z.1 z.2) f := by
  have k (z : L.Places Q) := hX.root_simple L.le_K _ hf (hs _ z.1.2) (hX.sysL_H_marked_eq t hL (hQ.split _ z.1.2) z.2) (h1 z)
  refine ⟨kuriharaRichHypotheses_of_isUnit L.le_K _ (hX.normRelL t hL hS hR) (b := false) (fun w hw φ hφ => ?_) hy hf,
    fun z => Setting.Layer.marked_isDeep (hQ.split _ z.1.2) _, hQS, hQ.isReps.inj, fun q => (k q).1, fun q => (k q).2⟩
  rw [hX.layerSystem_eulerPolynomial_map_eq_charpolyRev t hL (fun h => hw (hS.pPlaces_subset h)) (fun h => hR.resolve_left fun k => hw (k h)) hφ]
  simp

theorem throughL_torus (t) (hL : L.Safe) (hS : IsLevel D.K S) (hg : ∀ w ∈ S, w ∉ pPlaces p → D.Good w)
    (hR : D.R ⊆ S ∨ L.Clean X.n) (h0 : pPlaces p ⊆ S₀) (h : S₀ ⊆ S) (hy : D.MemOpenSet y) {Q : Finset D.Probe} (hQ : L.Splits Q)
    (hs : ∀ q ∈ Q, D.Simple y q) (e : Iwasawa X.Λ (D.T S₀) →+* B)
    (he : ∀ a, push X.Λbar (D.TorusToGamma h0) (mapCoeff _ (Ideal.Quotient.mk X.𝔓) a) ∉ y.asIdeal → IsUnit (e a)) :
    (X.layerMeasureSystem t L).Through S (fun z : L.Places Q => L.marked z.1 z.2) (e.comp (push X.Λ (D.toTorus L.le_K h)).toRingHom) := by
  have hq (q : D.Probe) : q.w ∉ S := fun k => q.not_good (hg _ k q.notMem_pPlaces)
  refine hX.throughL t hL (hS.mono L.le_K) hR hy hQ hs (fun z k => hq z.1 ((hS.stable.smul_mem_iff (L.lift z.2).2).1 k))
    (fun r hr => he _ ?_) fun z => ?_
  · have : (D.TorusToGamma h0).comp (D.toTorus L.le_K h) = D.toTorus L.le_K hS.pPlaces_subset := by
      ext x
      obtain ⟨g, rfl⟩ := toCl_surjective _ _ x
      simp
    rwa [push_mapCoeff, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, push_push, this]
  · have : D.toTorus L.le_K h (cl L.U S (L.marked z.1 z.2).φ) = 1 := by
      rw [D.toTorus_cl _ _ (Setting.Layer.marked_isDeep (hQ.split _ z.1.2) z.2).isFrob.1]
      change D.toT S₀ (L.lift z.2 * z.1.1.φK * (L.lift z.2)⁻¹) = 1
      rw [map_mul, map_mul, z.1.1.toT_eq_one_of_mem_decomposition (fun k => hq _ (h k)) (g := z.1.1.φK) z.1.1.isDeep.isFrob.mem_D]
      simp
    simp [this]

end Laws
end ArtinSoluble.R.Slice
