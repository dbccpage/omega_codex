import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveResiduesStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussCompletionMoments.MomentsPart02

open MvPolynomial

noncomputable section

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [CharZero K] {d : ℕ}

variable {HH : Type} [Field HH] [Algebra (GaussCompletion K d) HH]
  [FiniteDimensional (GaussCompletion K d) HH] [IsGalois (GaussCompletion K d) HH]
  {D' : Fin (d + 1) → Derivation ℤ HH HH} {Y : Type} [Fintype Y] {u : Y → Fin (d + 1) → HH}
  {M : Y → HH} {Γ : Type} [Fintype Γ] {x : Γ → Fin (d + 1) → K}

def pointCoordSubfield (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] (d : ℕ) (HH : Type)
    [Field HH] [Algebra (GaussCompletion K d) HH] {Y : Type} (u : Y → Fin (d + 1) → HH) (y : Y) :
    Subfield HH :=
  Subfield.closure (Set.range (extensionConstHom K d HH) ∪ Set.range (u y))

def thetaPointCoordSubfield (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] (d : ℕ) (HH : Type)
    [Field HH] [Algebra (GaussCompletion K d) HH] {Y : Type} (u : Y → Fin (d + 1) → HH) (y : Y) :
    Subfield HH :=
  Subfield.closure (Set.range (ratFuncToExtension K d HH) ∪ Set.range (u y))

theorem ι_mem_Ω (y : Y) (r : MvRationalFunctionField K d) : ratFuncToExtension K d HH r ∈ thetaPointCoordSubfield K d HH u y :=
  Subfield.subset_closure (Or.inl ⟨r, rfl⟩)

theorem u_mem_Ω (y : Y) (j : Fin (d + 1)) : u y j ∈ thetaPointCoordSubfield K d HH u y :=
  Subfield.subset_closure (Or.inr ⟨j, rfl⟩)

theorem κ_mem_F (y : Y) (c : K) : extensionConstHom K d HH c ∈ pointCoordSubfield K d HH u y :=
  Subfield.subset_closure (Or.inl ⟨c, rfl⟩)

theorem u_mem_F (y : Y) (j : Fin (d + 1)) : u y j ∈ pointCoordSubfield K d HH u y :=
  Subfield.subset_closure (Or.inr ⟨j, rfl⟩)

theorem θ_mem_Ω (y : Y) (j : Fin (d + 1)) : extensionVar K d HH j ∈ thetaPointCoordSubfield K d HH u y :=
  ι_mem_Ω y _

theorem F_le_Ω (y : Y) : pointCoordSubfield K d HH u y ≤ thetaPointCoordSubfield K d HH u y := by
  refine Subfield.closure_le.mpr ?_
  rintro _ (⟨c, rfl⟩ | ⟨j, rfl⟩)
  · exact ι_mem_Ω (u := u) y (algebraMap K (MvRationalFunctionField K d) c)
  · exact u_mem_Ω y j

theorem isMomentData_of_isHyperplaneMomentData (h : isHyperplaneMomentData K d HH D' u M x) : isMomentData K d HH D' u M x 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, -⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

theorem extensionVar_zero_eq_neg_sum (h : isHyperplaneMomentData K d HH D' u M x) (y : Y) :
    extensionVar K d HH 0 = -∑ l : Fin d, extensionVar K d HH l.succ * u y l.succ := by
  have h0 := h.2.2.2.2.2.2.2.2.2.2 y
  rw [Fin.sum_univ_succ, h.2.2.1 y, mul_one] at h0
  linear_combination h0

theorem θ_indep {Ω : Type} [Field Ω] [Algebra HH Ω] (P : MvPolynomial (Fin (d + 1)) K)
    (hP : eval₂ ((algebraMap HH Ω).comp (extensionConstHom K d HH))
      (fun j => algebraMap HH Ω (extensionVar K d HH j)) P = 0) : P = 0 := by
  have key : ∀ Q : MvPolynomial (Fin (d + 1)) K,
      eval₂ ((algebraMap HH Ω).comp (extensionConstHom K d HH))
        (fun j => algebraMap HH Ω (extensionVar K d HH j)) Q =
      algebraMap HH Ω (algebraMap (GaussCompletion K d) HH
        (toGaussCompletion K d (algebraMap (MvPolynomial (Fin (d + 1)) K) (MvRationalFunctionField K d) Q))) := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C a =>
      rw [eval₂_C]
      simp only [extensionConstHom, gaussCompletionConst, RingHom.comp_apply,
        IsScalarTower.algebraMap_apply K (MvPolynomial (Fin (d + 1)) K) (MvRationalFunctionField K d),
        MvPolynomial.algebraMap_eq]
    | add p q hp hq =>
      rw [eval₂_add, hp, hq, (algebraMap _ (MvRationalFunctionField K d)).map_add, (toGaussCompletion K d).map_add,
        (algebraMap (GaussCompletion K d) HH).map_add, (algebraMap HH Ω).map_add]
    | mul_X p n hp =>
      rw [eval₂_mul, eval₂_X, hp, map_mul, map_mul, map_mul, map_mul]
      rfl
  rw [key] at hP
  simpa only [map_eq_zero, IsFractionRing.to_map_eq_zero_iff] using hP

theorem derivation_eq_of_isAlgebraic_of_eqOn_subfield {L : Type*} [Field L] [CharZero L] (k : Subfield L)
    (D1 D2 : Derivation ℤ L L) (hk : ∀ c ∈ k, D1 c = D2 c) (z : L) (hz : IsAlgebraic k z) :
    D1 z = D2 z := by
  have : CharZero k := (RingHom.charZero_iff (algebraMap k L).injective).mpr inferInstance
  let D : Derivation ℤ L L := D1 - D2
  have hD : ∀ c ∈ k, D c = 0 := fun c hc => by
    simp only [D, Derivation.coe_sub, Pi.sub_apply, hk c hc, sub_self]
  let Dk : Derivation k L L :=
    { toFun := D
      map_add' := D.map_add
      map_smul' := fun c x => by
        have hc : D (algebraMap k L c) = 0 := hD _ c.2
        rw [RingHom.id_apply, Algebra.smul_def, D.leibniz, hc, smul_zero, add_zero,
          Algebra.smul_def c (D x), smul_eq_mul]
      map_one_eq_zero' := D.map_one_eq_zero
      leibniz' := D.leibniz }
  have hsep : (minpoly k z).Separable := (minpoly.irreducible hz.isIntegral).separable
  have h0 := Dk.map_aeval (minpoly k z) z
  rw [minpoly.aeval, map_zero, smul_eq_mul] at h0
  have h1 : Dk z = 0 :=
    (mul_eq_zero.mp h0.symm).resolve_left (hsep.aeval_derivative_ne_zero (minpoly.aeval k z))
  have h2 : D z = 0 := h1
  simpa only [D, Derivation.coe_sub, Pi.sub_apply, sub_eq_zero] using h2

theorem D'_comm (h : isHyperplaneMomentData K d HH D' u M x) (i j : Fin (d + 1)) (z : HH) :
    D' i (D' j z) = D' j (D' i z) := by
  have : CharZero (GaussCompletion K d) := (RingHom.charZero_iff (gaussCompletionConst K d).injective).mp inferInstance
  have : CharZero HH := (RingHom.charZero_iff (algebraMap (GaussCompletion K d) HH).injective).mp
    inferInstance
  let k : Subfield HH := (algebraMap (GaussCompletion K d) HH).fieldRange
  have hk : ∀ c ∈ k, ⁅D' i, D' j⁆ c = (0 : Derivation ℤ HH HH) c := by
    rintro _ ⟨f, rfl⟩
    rw [Derivation.commutator_apply, h.1, h.1, h.1, h.1, gaussCompletionPderiv_comm, sub_self,
      Derivation.zero_apply]
  have hz : IsAlgebraic k z := by
    obtain ⟨p, hp0, hp⟩ := Algebra.IsAlgebraic.isAlgebraic (R := GaussCompletion K d) z
    let e := (algebraMap (GaussCompletion K d) HH).rangeRestrictField
    refine ⟨p.map e, (Polynomial.map_ne_zero_iff e.injective).mpr hp0, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    exact hp
  have := derivation_eq_of_isAlgebraic_of_eqOn_subfield k _ _ hk z hz
  rw [Derivation.commutator_apply, Derivation.zero_apply] at this
  exact sub_eq_zero.mp this

def hyperplaneDerivation (D' : Fin (d + 1) → Derivation ℤ HH HH) (v : Fin (d + 1) → HH) (l : Fin d) :
    Derivation ℤ HH HH :=
  D' l.succ - v l.succ • D' 0

theorem hyperplaneDerivation_apply (v : Fin (d + 1) → HH) (l : Fin d) (z : HH) :
    hyperplaneDerivation D' v l z = D' l.succ z - v l.succ * D' 0 z := by
  simp [hyperplaneDerivation]

theorem hyperplaneDerivation_u (h : isHyperplaneMomentData K d HH D' u M x) (y : Y) (l : Fin d) (j : Fin (d + 1)) :
    hyperplaneDerivation D' (u y) l (u y j) = 0 := by
  have e := h.2.2.2.2.2.2.2.1 y l.succ j 0
  rw [h.2.2.1 y, mul_one] at e
  rw [hyperplaneDerivation_apply, e]
  ring

theorem hyperplaneDerivation_κ (h : isHyperplaneMomentData K d HH D' u M x) (v : Fin (d + 1) → HH) (l : Fin d) (c : K) :
    hyperplaneDerivation D' v l (extensionConstHom K d HH c) = 0 := by
  rw [hyperplaneDerivation_apply, show extensionConstHom K d HH c = constantsToExtension K d HH c from rfl, extended_derivation_const_eq_zero D' h.1,
    extended_derivation_const_eq_zero D' h.1]
  ring

theorem hyperplaneDerivation_θ (h : isHyperplaneMomentData K d HH D' u M x) (v : Fin (d + 1) → HH) (l m : Fin d) :
    hyperplaneDerivation D' v l (extensionVar K d HH m.succ) = if m = l then 1 else 0 := by
  rw [hyperplaneDerivation_apply, extensionVar, h.1, h.1, gaussCompletionPderiv_th, gaussCompletionPderiv_th]
  simp only [Fin.succ_inj, Fin.succ_ne_zero, if_false, map_zero, mul_zero, sub_zero]
  split_ifs <;> simp

theorem hyperplaneDerivation_θ0 (h : isHyperplaneMomentData K d HH D' u M x) (v : Fin (d + 1) → HH) (l : Fin d) :
    hyperplaneDerivation D' v l (extensionVar K d HH 0) = -v l.succ := by
  rw [hyperplaneDerivation_apply, extensionVar, h.1, h.1, gaussCompletionPderiv_th, gaussCompletionPderiv_th]
  simp [(Fin.succ_ne_zero l).symm]

theorem hyperplaneDerivation_F (h : isHyperplaneMomentData K d HH D' u M x) (y : Y) (l : Fin d) (z : HH)
    (hz : z ∈ pointCoordSubfield K d HH u y) : hyperplaneDerivation D' (u y) l z = 0 := by
  induction hz using Subfield.closure_induction with
  | mem x hx =>
    rcases hx with ⟨c, rfl⟩ | ⟨j, rfl⟩
    · exact hyperplaneDerivation_κ h _ l c
    · exact hyperplaneDerivation_u h y l j
  | one => exact (hyperplaneDerivation D' (u y) l).map_one_eq_zero
  | add x w _ _ hx hw => rw [map_add, hx, hw, add_zero]
  | neg x _ hx => rw [map_neg, hx, neg_zero]
  | inv x _ hx => rw [Derivation.leibniz_inv, hx, smul_zero]
  | mul x w _ _ hx hw => rw [Derivation.leibniz, hx, hw, smul_zero, smul_zero, add_zero]

end
