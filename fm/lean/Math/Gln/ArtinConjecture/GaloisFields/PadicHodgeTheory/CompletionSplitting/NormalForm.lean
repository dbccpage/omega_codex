import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CompletionSplitting.BalancedMap
set_option autoImplicit false
open ArtinSoluble.P PadicHodge ArtinGalois.AinfAnnulus Module
open scoped TensorProduct
namespace ArtinGaloisProofs.CircleQuotientSplitting
noncomputable section

variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [Algebra (Polynomial ℤ_[p]) R]
  {z : Fl p} {n : ℕ} {Φ : Q p →+ ArtinGalois.FrobeniusAnnulusCircle.Circ p}
  (hn : PolynomialVariableImage p R ^ n ∣ (p : R)) (hnt : ∀ r : R, PolynomialVariableImage p R * r = 0 → r = 0) (hX : PolynomialVariableImage p R ∣ (p : R)) (h : IsEquivariantCircleMap z Φ)

theorem mul_add' (a b c : AnnulusTensor p R) : c * (a + b) = c * a + c * b := by ring
theorem mul_zero' (c : AnnulusTensor p R) : c * 0 = 0 := by ring

theorem normalForm_X_pow_mul (k : ℕ) (t : AnnulusTensor p R) :
    Lam hn hnt hX h (iR p R (PolynomialVariableImage p R ^ k) * t) = Finsupp.mapRange (mulXQuotient z n k) (map_zero _) (Lam hn hnt hX h t) := by
  induction t using TensorProduct.induction_on with
  | zero => rw [mul_zero', map_zero, Finsupp.mapRange_zero]
  | tmul r q =>
    rw [baseChangeInclusion_apply_eq_tmul_one, Algebra.TensorProduct.tmul_mul_tmul, one_mul, Lam_tmul, Lam_tmul, splittingMap_X_pow, Psi_mulX]
  | add a b ha hb => rw [mul_add', map_add, map_add, ha, hb, Finsupp.mapRange_add (map_add _)]

theorem Lam_Xn (t : AnnulusTensor p R) : Lam hn hnt hX h (iR p R (PolynomialVariableImage p R ^ n) * t) = 0 := by
  induction t using TensorProduct.induction_on with
  | zero => rw [mul_zero', map_zero]
  | tmul r q => rw [baseChangeInclusion_apply_eq_tmul_one, Algebra.TensorProduct.tmul_mul_tmul, one_mul, Lam_tmul, mk_Xn, map_zero]
  | add a b ha hb => rw [mul_add', map_add, ha, hb, add_zero]

theorem normalForm_X_mul (t : AnnulusTensor p R) :
    Lam hn hnt hX h (AnnulusTensorVariable p R * t) = Finsupp.mapRange (mulXQuotient z n 1) (map_zero _) (Lam hn hnt hX h t) := by
  have := normalForm_X_pow_mul hn hnt hX h 1 t
  rwa [pow_one] at this

theorem Lam_act (g : Γ p) (t : AnnulusTensor p R) :
    Lam hn hnt hX h (annulusTensorAction p R g t) = Finsupp.mapRange (mapWQuotient h g n) (map_zero _) (Lam hn hnt hX h t) := by
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, Finsupp.mapRange_zero]
  | tmul r q =>
    rw [annulusTensorAction, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Lam_tmul, Lam_tmul]
    change Psi _ (Φ (annulusGaloisAction p g q)) _ = _
    rw [h.act, Psi_mapW h]
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb, Finsupp.mapRange_add (map_add _)]

theorem Phi_one (h' : IsEquivariantCircleMap z Φ) : Φ 1 = 0 := (h'.ker 1).2 ⟨0, 1, by rw [mul_zero, zero_add, map_one]⟩

theorem normalForm_base_eq_zero (r : R) : Lam hn hnt hX h (iR p R r) = 0 := by
  rw [baseChangeInclusion_apply_eq_tmul_one, Lam_tmul, Phi_one h, Psi_zero]; rfl

def Tm : (Idx p R →₀ Q p) →+ AnnulusTensor p R :=
  Finsupp.liftAddHom (fun i => (TensorProduct.mk (Polynomial ℤ_[p]) R (Q p) (bb p R i)).toAddMonoidHom)

theorem Tm_single_eq_tmul (i : Idx p R) (a : Q p) : Tm (Finsupp.single i a) = bb p R i ⊗ₜ a := by
  rw [Tm, Finsupp.liftAddHom_apply_single]; rfl

theorem normalForm_sum_eq_mapRange (hn0 : 0 < n) (q : Idx p R →₀ Q p) :
    Lam hn hnt hX h (Tm q) = Finsupp.mapRange (fun a => mkC z n (Φ a)) (by rw [map_zero, map_zero]) q := by
  induction q using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero, Finsupp.mapRange_zero]
  | add a b ha hb => rw [map_add, map_add, ha, hb, Finsupp.mapRange_add (fun x y => by rw [map_add, map_add])]
  | single i a =>
    rw [Tm_single_eq_tmul, Lam_tmul, Finsupp.mapRange_single]
    have e : (Ideal.Quotient.mk _ (bb p R i) : TruncatedResidueRing p R n) = TruncatedResidueBasis hn hnt hX (⟨0, hn0⟩, i) := by
      rw [Bn_apply_eq_ee, ee]; simp
    rw [e, Psi_basis]
    simp only [mulX_zero]

theorem iR_algebraMap_mul_Tm (s : Polynomial ℤ_[p]) (q : Idx p R →₀ Q p) :
    iR p R (algebraMap _ R s) * Tm q = Tm (Finsupp.mapRange (fun a => s • a) (by rw [Algebra.smul_def, mul_zero]) q) := by
  induction q using Finsupp.induction_linear with
  | zero => rw [map_zero, mul_zero', Finsupp.mapRange_zero, map_zero]
  | add a b ha hb =>
    rw [map_add, mul_add', ha, hb, Finsupp.mapRange_add (fun x y => by rw [Algebra.smul_def, Algebra.smul_def,
      Algebra.smul_def, mul_add]), map_add]
  | single i a =>
    rw [Tm_single_eq_tmul, Finsupp.mapRange_single, Tm_single_eq_tmul, baseChangeInclusion_apply_eq_tmul_one, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
      ← Algebra.smul_def, TensorProduct.smul_tmul]

include hX in
theorem decompT (w : AnnulusTensor p R) : ∃ (q : Idx p R →₀ Q p) (w' : AnnulusTensor p R), w = Tm q + AnnulusTensorVariable p R * w' := by
  induction w using TensorProduct.induction_on with
  | zero => exact ⟨0, 0, by rw [map_zero, mul_zero', add_zero]⟩
  | add a b ha hb =>
    obtain ⟨q1, w1, h1⟩ := ha
    obtain ⟨q2, w2, h2⟩ := hb
    exact ⟨q1 + q2, w1 + w2, by rw [h1, h2, map_add, mul_add']; abel⟩
  | tmul r a =>
    obtain ⟨d, r', hd⟩ := decomp1 hX r
    refine ⟨d.mapRange (fun c => (((c.val : ℕ) : Polynomial ℤ_[p]) • a))
      (by rw [ZMod.val_zero, Nat.cast_zero, Algebra.smul_def, map_zero, zero_mul]), r' ⊗ₜ a, ?_⟩
    rw [AnnulusTensorVariable, baseChangeInclusion_apply_eq_tmul_one, Algebra.TensorProduct.tmul_mul_tmul, one_mul, hd, TensorProduct.add_tmul, TensorProduct.sum_tmul]
    congr 1
    rw [Tm, Finsupp.liftAddHom_apply, Finsupp.sum_mapRange_index (fun i => by simp)]
    unfold Finsupp.sum
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show ((d i).val : R) * bb p R i = (((d i).val : ℕ) : Polynomial ℤ_[p]) • bb p R i by
      rw [Algebra.smul_def, map_natCast], TensorProduct.smul_tmul]
    rfl

include hX in
theorem exists_normal_form_mod_pow (k : ℕ) (t : AnnulusTensor p R) : ∃ (q : Idx p R →₀ Q p) (w : AnnulusTensor p R), t = Tm q + iR p R (PolynomialVariableImage p R ^ k) * w := by
  induction k generalizing t with
  | zero => exact ⟨0, t, by rw [pow_zero, (iR p R).map_one, map_zero, zero_add]; exact (one_mul t).symm⟩
  | succ k ih =>
    obtain ⟨q, w, hw⟩ := ih t
    obtain ⟨q', w', hw'⟩ := decompT hX w
    refine ⟨q + Finsupp.mapRange (fun a => (Polynomial.X ^ k : Polynomial ℤ_[p]) • a)
      (by rw [Algebra.smul_def, mul_zero]) q', w', ?_⟩
    have e : PolynomialVariableImage p R ^ k = algebraMap (Polynomial ℤ_[p]) R (Polynomial.X ^ k) := by rw [map_pow]; rfl
    rw [hw, hw', mul_add', map_add, e, iR_algebraMap_mul_Tm, ← e, AnnulusTensorVariable, pow_succ, map_mul]; ring

end
end ArtinGaloisProofs.CircleQuotientSplitting
