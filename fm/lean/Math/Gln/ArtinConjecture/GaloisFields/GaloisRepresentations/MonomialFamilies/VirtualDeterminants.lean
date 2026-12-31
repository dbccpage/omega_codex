import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.MonomialFamilies.Unitarity
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.RankOne.LocalComponent
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical Matrix
noncomputable section
namespace ArtinGaloisProofs.MonomialFamilySmallness
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.BaseChangeIntermediate
open LocalCorrespondence (lf WD)
variable {x : LocalCorrespondence.LF}

theorem det_of_tr {n m : ℕ} (V : WD x n) (U : WD x m) (e : V.tr = U.tr) (w : x.W) :
    (V.ρ w).det = (U.ρ w).det := by
  obtain rfl := ArtinGaloisProofs.WeilDeligneDecomposition.dim_of_tr e
  obtain ⟨_, g, hg⟩ := ArtinGaloisProofs.WeilDeligneDecomposition.iso_of_tr V U e
  have h := congrArg Matrix.det (hg w)
  rw [Matrix.det_mul, Matrix.det_mul, mul_comm] at h
  exact mul_left_cancel₀ ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero h

theorem add_dec {n : ℕ} {d : Bool → ℕ} {U : ∀ b, WD x (d b)} {V : WD x n} (h : WD.IsSum U 0 V) :
    ∃ j, ArtinGaloisProofs.WeilDeligneDecomposition.Dec V U j := by
  obtain ⟨hn, j, hj, hr⟩ := h
  refine ⟨j, hn, hj, fun b w => ?_⟩
  rw [(hr b).2 w]
  simp [LocalCorrespondence.LF.nrm]

theorem det_add {n : ℕ} {d : Bool → ℕ} {U : ∀ b, WD x (d b)} {V : WD x n} (h : WD.IsSum U 0 V) (w : x.W) :
    (V.ρ w).det = ((U true).ρ w).det * ((U false).ρ w).det := by
  obtain ⟨j, hn, hj, hr⟩ := add_dec h
  obtain ⟨p, h1, h2, h3⟩ := ArtinGaloisProofs.WeilDeligneDecomposition.proj_ex j hn hj
  rw [Fintype.sum_bool] at h1
  have e1 : (j true).fromCols (j false) * (p true).fromRows (p false) = 1 := by
    rw [Matrix.fromCols_mul_fromRows, h1]
  have e2 : (p true).fromRows (p false) * (j true).fromCols (j false) = 1 := by
    rw [Matrix.fromRows_mul_fromCols, h2, h2, h3 true false (by decide), h3 false true (by decide),
      Matrix.fromBlocks_one]
  have e : V.ρ w = (j true).fromCols (j false) *
      (Matrix.fromBlocks ((U true).ρ w) 0 0 ((U false).ρ w) * (p true).fromRows (p false)) := by
    rw [← Matrix.mul_assoc, Matrix.fromCols_mul_fromBlocks]
    simp only [Matrix.mul_zero, add_zero, zero_add, ← hr]
    rw [← Matrix.mul_fromCols, Matrix.mul_assoc, e1, Matrix.mul_one]
  rw [e, Matrix.det_comm' e1 e2, Matrix.mul_assoc, e2, Matrix.mul_one, Matrix.det_fromBlocks_zero₂₁]

theorem det_dual {n : ℕ} {V U : WD x n} (h : V.IsDual U) (w : x.W) : (V.ρ w).det * (U.ρ w).det = 1 := by
  obtain ⟨B, -, hB⟩ := h
  have hb := ((Matrix.isUnit_iff_isUnit_det _).1 B.isUnit).ne_zero
  have e := congrArg Matrix.det (hB w)
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at e
  refine mul_left_cancel₀ hb ?_
  linear_combination e

theorem realDet_add₂ (P Q : RealParameter₄) : detReal (P + Q) = ((detReal P).1 * (detReal Q).1, (detReal P).2 + (detReal Q).2) := by
  simp only [detReal, Multiset.map_add, Multiset.prod_add, Multiset.sum_add]

theorem realDet_dual (P : RealParameter₄) : detReal (dualReal P) = ((detReal P).1, -(detReal P).2) := by
  induction P using Multiset.induction_on with
  | empty => simp [detReal, dualReal, SymmetricPowerDeduction.Loc.dualP, Multiset.map_zero]; try exact ⟨rfl, rfl⟩
  | cons a P ih =>
    have e : dualReal (a ::ₘ P) = (SymmetricPowerDeduction.RI.dual a.1, -a.2) ::ₘ dualReal P := Multiset.map_cons _ _ _
    simp only [detReal, Prod.mk.injEq] at ih
    obtain ⟨⟨b, t⟩ | ⟨k, t⟩, y⟩ := a <;> rw [e] <;>
      simp [detReal, SymmetricPowerDeduction.RI.dual, Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, ih.1, ih.2] <;> ring

theorem realDet_sign_mul_self (P : RealParameter₄) : (detReal P).1 * (detReal P).1 = 1 := by
  induction P using Multiset.induction_on with
  | empty => simp [detReal]
  | cons a P ih =>
    simp only [detReal, Multiset.map_cons, Multiset.prod_cons] at ih ⊢
    rw [mul_mul_mul_comm, ih, mul_one]
    obtain ⟨⟨b, t⟩ | ⟨k, t⟩, y⟩ := a
    · cases b <;> simp
    · simp [← pow_add, ← two_mul, pow_mul]

theorem det_dual_complex_eq_neg (P : ComplexParameter₅) : detComplex (dualComplex P) = -detComplex P := by
  induction P using Multiset.induction_on with
  | empty => simp [detComplex, dualComplex]
  | cons a P ih =>
    simp only [detComplex, dualComplex, Multiset.map_cons, Multiset.sum_cons] at ih ⊢
    rw [ih, neg_add]
    rfl

variable {F : Type} [Field F] [NumberField F]

theorem detOK_of_det_eq {r : LocalCorrespondence.Rec} {φ ψ : Fam F} (hd : HasAutomorphicDeterminant r ψ)
    (h1 : ∀ v w, ((φ.fin v).ρ w).det = ((ψ.fin v).ρ w).det) (h2 : ∀ w hw, detReal (φ.re w hw) = detReal (ψ.re w hw))
    (h3 : ∀ w hw, detComplex (φ.co w hw) = detComplex (ψ.co w hw)) : HasAutomorphicDeterminant r φ := by
  obtain ⟨S, ω, hS, hω, e1, e2, e3⟩ := hd
  exact ⟨S, ω, hS, hω, fun v w => (h1 v w).trans (e1 v w), fun w hw => (h2 w hw).trans (e2 w hw),
    fun w hw => (h3 w hw).trans (e3 w hw)⟩

theorem add_tr {φ ψ η : Fam F} (h : ArtinGalois.Par.Add φ ψ η) (v : RamanujanSelberg.Pl F) : (η.fin v).tr = (φ.fin v).tr + (ψ.fin v).tr := by
  obtain ⟨j, hj⟩ := add_dec (h.1 v)
  rw [ArtinGaloisProofs.WeilDeligneDecomposition.tr_dec hj, Fintype.sum_bool]
  rfl

theorem iter_add {r : LocalCorrespondence.Rec} (hex : ∀ φ ψ : Fam F, ∃ η, ArtinGalois.Par.Add φ ψ η)
    (hk : ∀ φ ψ η : Fam F, ArtinGalois.Par.Add φ ψ η → HasAutomorphicDeterminant r φ → HasAutomorphicDeterminant r ψ → HasAutomorphicDeterminant r η) (c : Fam F) (hc : HasAutomorphicDeterminant r c) :
    ∀ (k : ℕ) (θ : Fin k → Fam F), (∀ i, HasAutomorphicDeterminant r (θ i)) → ∃ A, HasAutomorphicDeterminant r A ∧
      (∀ v, (A.fin v).tr = (c.fin v).tr + ∑ i, ((θ i).fin v).tr) ∧
      (∀ w hw, A.re w hw = c.re w hw + ∑ i, (θ i).re w hw) ∧ ∀ w hw, A.co w hw = c.co w hw + ∑ i, (θ i).co w hw := by
  intro k
  induction k with
  | zero => exact fun θ _ => ⟨c, hc, fun v => by simp, fun w hw => by simp, fun w hw => by simp⟩
  | succ k ih =>
    intro θ hθ
    obtain ⟨A, hA, a1, a2, a3⟩ := ih (fun i => θ i.castSucc) fun i => hθ _
    obtain ⟨B, hB⟩ := hex A (θ (Fin.last k))
    refine ⟨B, hk _ _ _ hB hA (hθ _), fun v => ?_, fun w hw => ?_, fun w hw => ?_⟩
    · rw [add_tr hB v, a1, Fin.sum_univ_castSucc, add_assoc]
    · rw [hB.2.1, a2, Fin.sum_univ_castSucc, add_assoc]
    · rw [hB.2.2, a3, Fin.sum_univ_castSucc, add_assoc]

theorem dual_det {φ ψ : Fam F} (h : Dual φ ψ) : (∀ v w, ((φ.fin v).ρ w).det * ((ψ.fin v).ρ w).det = 1) ∧
    (∀ w hw, detReal (ψ.re w hw) = ((detReal (φ.re w hw)).1, -(detReal (φ.re w hw)).2)) ∧
    ∀ w hw, detComplex (ψ.co w hw) = -detComplex (φ.co w hw) := by
  obtain ⟨hn, h1, h2, h3⟩ := h
  refine ⟨fun v w => ?_, fun w hw => by rw [h2, realDet_dual], fun w hw => by rw [h3, det_dual_complex_eq_neg]⟩
  have := det_dual (h1 v) w
  clear h1 h2 h3
  obtain ⟨n, fin, re, co, q1, q2, q3⟩ := φ
  change n = ψ.n at hn
  subst hn
  exact this

theorem detOK_of_virtual_sum {r : LocalCorrespondence.Rec} (hex : ∀ φ ψ : Fam F, ∃ η, ArtinGalois.Par.Add φ ψ η) (hdual : ∀ φ : Fam F, ∃ η, Dual φ η)
    (hk : ∀ φ ψ η : Fam F, ArtinGalois.Par.Add φ ψ η → HasAutomorphicDeterminant r φ → HasAutomorphicDeterminant r ψ → HasAutomorphicDeterminant r η)
    (hkd : ∀ φ η : Fam F, Dual φ η → HasAutomorphicDeterminant r φ → HasAutomorphicDeterminant r η) (c : Fam F) (hc : HasAutomorphicDeterminant r c) {k l : ℕ} (V : Fam F)
    (θ : Fin k → Fam F) (θ' : Fin l → Fam F) (hθ : ∀ i, HasAutomorphicDeterminant r (θ i)) (hθ' : ∀ i, HasAutomorphicDeterminant r (θ' i))
    (hs : ArtinGalois.Par.SumEq (fun o : Option (Fin l) => o.elim V θ') θ) : HasAutomorphicDeterminant r V := by
  obtain ⟨A, hA, a1, a2, a3⟩ := iter_add hex hk c hc k θ hθ
  obtain ⟨B, hB, b1, b2, b3⟩ := iter_add hex hk c hc l θ' hθ'
  obtain ⟨B', hB'⟩ := hdual B
  obtain ⟨η, hη⟩ := hex A B'
  obtain ⟨W, hW⟩ := hex V B
  obtain ⟨d1, d2, d3⟩ := dual_det hB'
  refine detOK_of_det_eq (hk _ _ _ hη hA (hkd _ _ hB' hB)) (fun v w => ?_) (fun w hw => ?_) (fun w hw => ?_)
  · have ht : (W.fin v).tr = (A.fin v).tr := by
      have := hs.1 v
      rw [Fintype.sum_option] at this
      rw [add_tr hW v, a1, b1, ← this, add_left_comm]
      rfl
    have e1 := det_of_tr (W.fin v) (A.fin v) ht w
    rw [det_add (hW.1 v)] at e1
    rw [det_add (hη.1 v)]
    change ((V.fin v).ρ w).det * ((B.fin v).ρ w).det = _ at e1
    change _ = ((A.fin v).ρ w).det * ((B'.fin v).ρ w).det
    rw [← e1, mul_assoc, d1, mul_one]
  · have := hs.2.1 w hw
    rw [Fintype.sum_option] at this
    have e : A.re w hw = V.re w hw + B.re w hw := by
      rw [a2, b2, ← this, add_left_comm]
      rfl
    rw [hη.2.1, realDet_add₂, d2, e, realDet_add₂, mul_assoc, realDet_sign_mul_self, mul_one, add_neg_cancel_right]
  · have := hs.2.2 w hw
    rw [Fintype.sum_option] at this
    have e : A.co w hw = V.co w hw + B.co w hw := by
      rw [a3, b3, ← this, add_left_comm]
      rfl
    simp only [detComplex] at d3 ⊢
    rw [hη.2.2, Multiset.sum_add, d3, e, Multiset.sum_add, add_neg_cancel_right]

end ArtinGaloisProofs.MonomialFamilySmallness
