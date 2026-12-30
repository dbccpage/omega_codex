import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.GeometricTower.Defs
import Gln.AnabelianGeometry.Foundations.LFunctions.GeometricTower.PlaceDegree
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCorrespondenceLevels.FrobeniusConjugation
import Gln.AnabelianGeometry.Foundations.LFunctions.GeometricTower.Constants

noncomputable section

namespace PadicSections
namespace G
namespace FrobeniusConstantEigenvalue

open GeometricTowerFields
open scoped Matrix

theorem card_eq {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K]
    (w : ValuationSubring (HE.Cl K)) (g : HE.GK K) (hg : HE.FrobAt g w) :
    Nat.card (IsLocalRing.ResidueField (HE.below w)) =
      Nat.card ka ^ EigenvalueRatioUnit.placeDegreeLog (Nat.card ka) (HE.below w) := by
  have hQ := PlaceBelowFiniteField.card_ne_zero_of_frob w g hg
  have : Finite (IsLocalRing.ResidueField (HE.below w)) := Nat.finite_of_card_ne_zero hQ
  have hq : 1 < Nat.card ka := Finite.one_lt_card
  have hmem : ∀ c : ka, algebraMap ka K c ∈ HE.below w := by
    intro c
    have := Fintype.ofFinite ka
    refine PlaceBelowFiniteField.mem_of_pow_eq_self _ _ (Nat.card ka) hq ?_
    rw [← map_pow, Nat.card_eq_fintype_card, FiniteField.pow_card]
  let f0 : ka →+* HE.below w := (algebraMap ka K).codRestrict (HE.below w).toSubring hmem
  let f : ka →+* IsLocalRing.ResidueField (HE.below w) := (IsLocalRing.residue (HE.below w)).comp f0
  let _ : Algebra ka (IsLocalRing.ResidueField (HE.below w)) := f.toAlgebra
  have : Module.Finite ka (IsLocalRing.ResidueField (HE.below w)) := Module.Finite.of_finite
  unfold EigenvalueRatioUnit.placeDegreeLog
  rw [Module.natCard_eq_pow_finrank (K := ka) (V := IsLocalRing.ResidueField (HE.below w)),
    Nat.log_pow hq]

theorem frob_const {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]
    (w : ValuationSubring (HE.Cl K)) (g : HE.GK K) (hg : HE.FrobAt g w)
    (c : HE.Cl K) (hc : c ∈ HE.kSet (K := K) p) :
    g c = c ^ Nat.card (IsLocalRing.ResidueField (HE.below w)) := by
  have hcn : c ^ Nat.card (IsLocalRing.ResidueField (HE.below w)) ∈ HE.kSet (K := K) p := by
    obtain ⟨a, ha, hca⟩ := hc
    exact ⟨a, ha, by rw [← pow_mul, mul_comm, pow_mul, hca]⟩
  have hd := FrobeniusOnConstants.sub_mem_kSet₃ p (FrobeniusOnConstants.map_mem_kSet₂ p g hc) hcn
  have hv := hg.2 c (FrobeniusOnConstants.mem_valuationSubring_of_mem_kSet p w hc)
  rw [FrobeniusOnConstants.val_lt_one_iff] at hv
  rcases hv with h | h
  · exact sub_eq_zero.mp h
  · exact absurd (FrobeniusOnConstants.mem_valuationSubring_of_mem_kSet p w (FrobeniusOnConstants.inv_mem_kSet p hd)) h


theorem cmp_mat {O E : Type} [CommRing O] [Field E] (ι : O →+* E) {n : ℕ}
    (M : Matrix (Fin n) (Fin n) E) (f : (Fin n → O) →ₗ[O] (Fin n → O)) (h : Cmp ι M f) :
    (LinearMap.toMatrix (Pi.basisFun O (Fin n)).dualBasis (Pi.basisFun O (Fin n)).dualBasis
      f.dualMap).map ι = Mᵀ := by
  rw [LinearMap.dualMap_def, LinearMap.toMatrix_transpose]
  ext i j
  have := congrFun (h (Pi.single i 1)) j
  simp [Matrix.mulVec, dotProduct, Pi.single_apply] at this
  simp [Matrix.transpose_apply, this]

theorem cmp_symm {O E : Type} [CommRing O] [Field E] (ι : O →+* E) {n : ℕ}
    (U : Matrix.GeneralLinearGroup (Fin n) E) (Φ : (Fin n → O) ≃ₗ[O] (Fin n → O))
    (h : Cmp ι (U : Matrix (Fin n) (Fin n) E) Φ) :
    Cmp ι ((U⁻¹ : Matrix.GeneralLinearGroup (Fin n) E) : Matrix (Fin n) (Fin n) E) Φ.symm := by
  intro v
  have h1 := h (Φ.symm v)
  simp only [LinearEquiv.apply_symm_apply] at h1
  rw [h1, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]

theorem root_of {F : Type} [Field F] {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (v : Fin n → F)
    (hv : v ≠ 0) (t : F) (h : Aᵀ.mulVec v = t • v) : A.charpoly.eval t = 0 := by
  rw [← Matrix.charpoly_transpose, Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨v, hv, ?_⟩
  rw [Matrix.sub_mulVec, h]
  ext i
  simp [Matrix.scalar_apply]


theorem frobeniusLift_apply_const {p : ℕ} {K : Type} [Field K] {l : ℕ} {S : Set (ValuationSubring K)} (q : ℕ)
    (ph0 : HE.GK K) (ph : RingAut (TT p K l S)) (hph : IsTowerRestriction ph0 ph) (hF : twFrob q ph)
    (c : HE.Cl K) (hc : c ∈ HE.kSet (K := K) p) : ph0 c = c ^ q := by
  have hck : c ∈ kk p K := Subfield.subset_closure hc
  have h := hF.2.2.2.1 ⟨c, hck⟩
  have h2 := hph (algebraMap (LL p K) (TT p K l S) (algebraMap (kk p K) (LL p K) ⟨c, hck⟩))
  rw [h] at h2
  have hz : ((algebraMap (LL p K) (TT p K l S) (algebraMap (kk p K) (LL p K) ⟨c, hck⟩) :
      TT p K l S) : HE.Cl K) = c := rfl
  rw [hz] at h2
  rw [← h2]
  push_cast
  rfl

theorem frobeniusLift_pow_apply_const {p : ℕ} {K : Type} [Field K] {l : ℕ} {S : Set (ValuationSubring K)} (q : ℕ)
    (ph0 : HE.GK K) (ph : RingAut (TT p K l S)) (hph : IsTowerRestriction ph0 ph) (hF : twFrob q ph) :
    ∀ (d : ℕ) (c : HE.Cl K), c ∈ HE.kSet (K := K) p → (ph0 ^ d) c = c ^ (q ^ d) := by
  intro d
  induction d with
  | zero => intro c _; simp
  | succ d ih =>
    intro c hc
    have hcq : c ^ q ∈ HE.kSet (K := K) p := by
      obtain ⟨a, ha, hca⟩ := hc
      exact ⟨a, ha, by rw [← pow_mul, mul_comm, pow_mul, hca]⟩
    rw [pow_succ, AlgEquiv.mul_apply, frobeniusLift_apply_const q ph0 ph hph hF c hc, ih _ hcq, ← pow_mul,
      mul_comm, ← pow_succ]

theorem fixes_compositum_of_fixes_constants₂ {p : ℕ} {K : Type} [Field K] (h : HE.GK K)
    (hf : ∀ c ∈ HE.kSet (K := K) p, h c = c) : ∀ x ∈ LL p K, h x = x := by
  intro x hx
  have e : LL p K = IntermediateField.adjoin K (HE.kSet (K := K) p) :=
    GeometricTowerConstants.adjClosure K _ _
  rw [e] at hx
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => exact hf x hx
  | algebraMap x => exact h.commutes x
  | add x y _ _ hx hy => rw [map_add, hx, hy]
  | inv x _ hx => rw [map_inv₀, hx]
  | mul x y _ _ hx hy => rw [map_mul, hx, hy]

theorem res_ex {p : ℕ} {K : Type} [Field K] {l : ℕ} {S : Set (ValuationSubring K)}
    (h : HE.GK K) (hf : ∀ x ∈ LL p K, h x = x) :
    ∃ g : towerGaloisGroup₂ (kk p K) (LL p K) (HE.Cl K) l (SL p K S), IsRestrictionToTower h g := by
  let h' : HE.Cl K ≃ₐ[LL p K] HE.Cl K :=
    AlgEquiv.ofRingEquiv (f := h.toRingEquiv) (fun x => hf x.1 x.2)
  have hN : Normal (LL p K) (TT p K l S) := by
    unfold TT twT
    exact IntermediateField.normal_iSup _ (h := fun i => i.2.2.1.to_normal)
  refine ⟨h'.restrictNormal (TT p K l S), fun x => ?_⟩
  exact AlgEquiv.restrictNormal_commutes h' (TT p K l S) x

theorem resT_inv {p : ℕ} {K : Type} [Field K] {l : ℕ} {S : Set (ValuationSubring K)}
    (σ : HE.GK K) (g : towerGaloisGroup₂ (kk p K) (LL p K) (HE.Cl K) l (SL p K S)) (h : IsRestrictionToTower σ g) :
    IsRestrictionToTower σ⁻¹ g⁻¹ := by
  intro x
  have h1 := h (g⁻¹ x)
  rw [AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply] at h1
  rw [AlgEquiv.aut_inv, AlgEquiv.aut_inv, h1, AlgEquiv.symm_apply_apply]

theorem pow_eig {F : Type} [Field F] {n : ℕ} (X : Matrix (Fin n) (Fin n) F) (v : Fin n → F)
    (t : F) (h : X.mulVec v = t • v) : ∀ d : ℕ, (X ^ d).mulVec v = t ^ d • v := by
  intro d
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, ih, smul_smul, pow_succ,
      mul_comm]


theorem geometricTower_invariants_holds : GeometricTowerFields.H0P := by
  intro l p _ hp hlp E _ _ _ _ _ ka K _ _ _ _ _ hF n R hc hi hl2 S hSf htop h3 hur O _ _ _ _ _
    ι hι hιr ph0 ph hph hFr ρ Φ hLf hKr hρ hΦ γ hγ w hw hws g hg
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  have hfixk : ∀ c ∈ HE.kSet (K := K) p,
      ((ph0 ^ EigenvalueRatioUnit.placeDegreeLog (Nat.card ka) (HE.below w))⁻¹ * g) c = c := by
    intro c hc
    have e1 := frob_const w g hg c hc
    rw [card_eq (ka := ka) w g hg] at e1
    have e2 := frobeniusLift_pow_apply_const (Nat.card ka) ph0 ph hph hFr (EigenvalueRatioUnit.placeDegreeLog (Nat.card ka) (HE.below w)) c hc
    rw [AlgEquiv.mul_apply, e1, ← e2, AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply]
  obtain ⟨gb, hgb⟩ := res_ex (l := l) (S := S) _ (fixes_compositum_of_fixes_constants₂ _ hfixk)
  obtain ⟨v, hv0, hvinv, hveig⟩ := hγ
  set hh : HE.GK K := (ph0 ^ EigenvalueRatioUnit.placeDegreeLog (Nat.card ka) (HE.below w))⁻¹ * g with hhdef
  set d := EigenvalueRatioUnit.placeDegreeLog (Nat.card ka) (HE.below w) with hd
  let al := algebraMap E (AlgebraicClosure E)
  have hB := cmp_mat ι _ (ρ gb⁻¹) (hρ gb⁻¹ hh⁻¹ (resT_inv hh gb hgb))
  have hC := cmp_mat ι _ (Φ.symm : (Fin n → O) →ₗ[O] (Fin n → O)) (cmp_symm ι (R ph0) Φ hΦ)
  have hBv : (((R hh⁻¹ : Matrix (Fin n) (Fin n) E)ᵀ).map al).mulVec v = v := by
    have := hvinv gb
    rw [RingHom.coe_comp, ← Matrix.map_map, hB] at this
    exact this
  have hCv : (((R ph0⁻¹ : Matrix (Fin n) (Fin n) E))ᵀ.map al).mulVec v = γ • v := by
    rw [map_inv R ph0]
    have := hveig
    rw [RingHom.coe_comp, ← Matrix.map_map, hC] at this
    exact this
  have hg' : g⁻¹ = hh⁻¹ * (ph0⁻¹) ^ d := by
    rw [hhdef, mul_inv_rev, inv_inv, inv_pow, mul_assoc, mul_inv_cancel, mul_one]
  have hRg : (R g⁻¹ : Matrix (Fin n) (Fin n) E) =
      (R hh⁻¹ : Matrix (Fin n) (Fin n) E) *
        (R ph0⁻¹ : Matrix (Fin n) (Fin n) E) ^ d := by
    rw [hg', map_mul, map_pow, Units.val_mul, Units.val_pow_eq_pow_val]
  have hA : (((R g⁻¹ : Matrix (Fin n) (Fin n) E).map al)ᵀ).mulVec v = γ ^ d • v := by
    have hmp : ∀ (M : Matrix (Fin n) (Fin n) E) (j : ℕ), (M ^ j).map al = (M.map al) ^ j :=
      fun M j => by simpa using map_pow al.mapMatrix M j
    rw [hRg, Matrix.map_mul, hmp, Matrix.transpose_mul, Matrix.transpose_pow,
      ← Matrix.mulVec_mulVec,
      ← Matrix.transpose_map (M := (R hh⁻¹ : Matrix (Fin n) (Fin n) E)), hBv, ← Matrix.transpose_map]
    exact pow_eig _ v γ hCv d
  rw [← Matrix.charpoly_map]
  exact root_of _ v hv0 _ hA

end FrobeniusConstantEigenvalue
end G
end PadicSections

end
