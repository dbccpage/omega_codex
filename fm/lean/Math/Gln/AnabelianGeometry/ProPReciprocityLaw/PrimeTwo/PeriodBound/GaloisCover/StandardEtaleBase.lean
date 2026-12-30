import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.PeriodBound.GaloisCover.IntegrallyClosedSubrings
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.PeriodBound.NormalisedTower.InvertingTwo

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.ProP.Two.SmallDisc.Cover

open NormalisedTower

variable {O A G J M : Type} [CommRing O] [CommRing A] [Group G] [MulSemiringAction G A]
  [AddCommGroup M] [Module A M]

variable (O A G J) in
structure GaloisCover where
  const : O →+* A
  y : J → A
  a : A
  d : MvPolynomial J O
  inv : A
  base : Subring A
  mul_inv : MvPolynomial.eval₂Hom const y d * inv = 1
  etale : ∃ P u w : Polynomial (MvPolynomial J O), P.Monic ∧ u * P + w * P.derivative = .C d ∧
    P.eval₂ (MvPolynomial.eval₂Hom const y) a = 0
  base_le_iff : ∀ {S}, base ≤ S ↔ (∀ c, const c ∈ S) ∧ (∀ i, y i ∈ S) ∧ a ∈ S ∧ inv ∈ S
  isUnit_two : IsUnit (2 : A)
  fixed_iff : ∀ {f}, (∀ τ : G, τ • f = f) ↔ f ∈ saturation base
  free : ∀ {F : Type} [Field F] (φ : A →+* F) (τ : G), (∀ f, φ (τ • f) = φ f) → τ = 1

namespace GaloisCover

variable (X : GaloisCover O A G J)

abbrev poly : MvPolynomial J O →+* A := MvPolynomial.eval₂Hom X.const X.y

theorem const_mem (c : O) : X.const c ∈ X.base := (X.base_le_iff.1 le_rfl).1 c

theorem y_mem (i : J) : X.y i ∈ X.base := (X.base_le_iff.1 le_rfl).2.1 i

theorem primitive_mem_base : X.a ∈ X.base := (X.base_le_iff.1 le_rfl).2.2.1

theorem inv_mem : X.inv ∈ X.base := (X.base_le_iff.1 le_rfl).2.2.2

theorem poly_mem {S : Subring A} (hc : ∀ c, X.const c ∈ S) (hy : ∀ i, X.y i ∈ S) (p) : X.poly p ∈ S :=
  MvPolynomial.eval₂_mem (fun _ _ => hc _) hy

theorem smul_base (τ : G) {f : A} (hf : f ∈ X.base) : τ • f = f := X.fixed_iff.2 (le_saturation hf) τ

theorem fixed_mem (S : Subring A) (hc : ∀ c, X.const c ∈ S) (hy : ∀ i, X.y i ∈ S)
    (ha : (∀ p, X.poly p ∈ S) → X.a ∈ S) (inv : ∀ f f', f * f' = 1 → f ∈ S → f' ∈ S) {f : A}
    (fixed : ∀ τ : G, τ • f = f) : f ∈ S := by
  have poly := X.poly_mem hc hy
  obtain ⟨k, hk⟩ := X.fixed_iff.1 fixed
  obtain ⟨u, e⟩ := (X.isUnit_two.pow k).exists_right_inv
  have := mul_mem (X.base_le_iff.2 ⟨hc, hy, ha poly, inv _ _ X.mul_inv (poly _)⟩ hk)
    (inv _ _ e (pow_mem (ofNat_mem S 2) k))
  rwa [mul_right_comm, e, one_mul] at this

variable [Fintype G]

include X in
theorem exists_dual_basis [DecidableEq G] : ∃ (t : Finset A) (x : A → A), ∀ τ : G,
    ∑ f ∈ t, x f * τ • f = if τ = 1 then 1 else 0 := by
  let o : A →* G → A := ⟨⟨fun f τ => τ • f, funext smul_one⟩, fun _ _ => funext fun _ => smul_mul' _ _ _⟩
  let W := Algebra.adjoin A (MonoidHom.mrange o : Set (G → A))
  have separate (τ : G) (ne : τ ≠ 1) : ∃ w, (w ∈ W ∧ w τ = 0) ∧ w 1 = 1 := by
    let I : Ideal A := (W.toSubmodule ⊓ LinearMap.ker (.proj τ)).map (.proj 1)
    refine I.eq_top_iff_one.1 (not_not.1 fun proper => ?_)
    obtain ⟨m, max, le⟩ := I.exists_le_maximal proper
    let := Ideal.Quotient.field m
    exact ne (X.free (Ideal.Quotient.mk m) τ fun f => Ideal.Quotient.eq.2 (le
      ⟨algebraMap _ _ (τ • f) - o f, ⟨W.sub_mem (W.algebraMap_mem _) (Algebra.subset_adjoin ⟨f, rfl⟩),
        sub_self (τ • f)⟩, congrArg (τ • f - ·) (one_smul G f)⟩))
  choose w hw one using fun τ : {τ : G // τ ≠ 1} => separate τ τ.2
  have mem : ∏ τ, w τ ∈ W.toSubmodule := W.prod_mem fun τ _ => (hw τ).1
  rw [Algebra.adjoin_eq_span, Submonoid.closure_eq] at mem
  obtain ⟨x, e⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 mem
  refine ⟨x.support, x, fun τ => (Finset.sum_apply τ _ _).symm.trans (congrFun e τ) |>.trans ?_⟩
  rw [Finset.prod_apply]
  split_ifs with h
  exacts [Finset.prod_eq_one fun τ _ => h ▸ one τ, Finset.prod_eq_zero (Finset.mem_univ ⟨τ, h⟩) (hw _).2]

theorem derivation_eq_zero (D : A →+ M) (mul : ∀ f f', D (f * f') = f • D f' + f' • D f)
    (hc : ∀ c, D (X.const c) = 0) (hy : ∀ i, D (X.y i) = 0) (f : A) : D f = 0 := by
  classical
  have one : D 1 = 0 := by simpa using hc 1
  let S : Subring A := { D.ker with
    one_mem' := one
    mul_mem' := fun (h : D _ = 0) (h' : D _ = 0) => (mul _ _).trans (by simp [h, h']) }
  have fixed {f : A} : (∀ τ : G, τ • f = f) → D f = 0 := X.fixed_mem S hc hy
    (fun (poly : ∀ p, D _ = 0) => by
      have chain (P : Polynomial _) : D (P.eval₂ X.poly X.a) = P.derivative.eval₂ X.poly X.a • D X.a := by
        induction P using Polynomial.induction_on with
        | C p => simpa using poly p
        | add P Q h h' => simp only [map_add, Polynomial.eval₂_add, h, h', add_smul]
        | monomial k p h =>
          rw [pow_succ, ← mul_assoc]
          generalize Polynomial.C p * Polynomial.X ^ k = P at h
          rw [Polynomial.eval₂_mul_X, mul, h]
          simp [add_smul, smul_smul, mul_comm, add_comm]
      obtain ⟨P, u, w, -, e, root⟩ := X.etale
      replace e := congrArg (Polynomial.eval₂ X.poly X.a) e
      simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C, root, mul_zero,
        zero_add] at e
      exact (isUnit_of_mul_isUnit_right (e ▸ IsUnit.of_mul_eq_one _ X.mul_inv)).smul_eq_zero.1
        (by rw [← chain, root, map_zero]))
    fun f f' e (h : D f = 0) => (IsUnit.of_mul_eq_one _ e).smul_eq_zero.1
      (by simpa [e, one, h] using (mul f f').symm)
  obtain ⟨t, x, dual⟩ := X.exists_dual_basis
  obtain ⟨m, hm⟩ : ∃ m : G → M, ∀ f, D f = ∑ τ, (τ • f) • m τ := by
    refine ⟨fun τ => ∑ b ∈ t, (τ • b) • D (x b), fun f => ?_⟩
    have e : f = ∑ b ∈ t, x b * ∑ τ : G, τ • (b * f) := by
      simp only [Finset.mul_sum, smul_mul', ← mul_assoc]
      rw [Finset.sum_comm]
      simp [← Finset.sum_mul, dual]
    have trace (f : A) : D (∑ τ : G, τ • f) = 0 := fixed fun τ => Finset.smul_sum.trans
      (Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun _ => smul_smul _ _ _)
    rw [congrArg D e, map_sum]
    simp only [mul, trace, smul_zero, zero_add]
    simp only [Finset.sum_smul, Finset.smul_sum, smul_smul, smul_mul', mul_comm]
    exact Finset.sum_comm
  have key (f : A) : ∑ b ∈ t, x b • D (b * f) = f • m 1 := by
    simp only [hm, Finset.smul_sum, smul_smul, smul_mul', ← mul_assoc]
    rw [Finset.sum_comm]
    simp [← Finset.sum_smul, ← Finset.sum_mul, dual]
  have e₀ : ∑ b ∈ t, x b * b = 1 := by simpa using dual 1
  have e₁ : ∑ b ∈ t, x b • D b = m 1 := by simpa using key 1
  have e := key f
  simp only [mul, smul_add, Finset.sum_add_distrib, smul_comm (x _) f, ← Finset.smul_sum, e₁] at e
  simpa [smul_smul, ← Finset.sum_smul, e₀] using e

open MvPowerSeries in
theorem coeff_mem_range {B : Type} [CommRing B] [Algebra A B] (T : A →+* MvPowerSeries J B)
    (zero : ∀ f, coeff 0 (T f) = algebraMap A B f)
    (hc : ∀ c β, coeff β (T (X.const c)) ∈ (⊥ : Subalgebra A B))
    (hy : ∀ i β, coeff β (T (X.y i)) ∈ (⊥ : Subalgebra A B)) (β : J →₀ ℕ) (f : A) :
    coeff β (T f) ∈ (⊥ : Subalgebra A B) := by
  classical
  induction β using WellFoundedLT.induction generalizing f with | _ β ih
  obtain rfl | ne := eq_or_ne β 0
  · exact zero f ▸ Subalgebra.algebraMap_mem _ f
  let q := (⊥ : Subalgebra A B).toSubmodule.mkQ
  have mem {b : B} : q b = 0 ↔ b ∈ (⊥ : Subalgebra A B) := Submodule.Quotient.mk_eq_zero _
  refine mem.1 (X.derivation_eq_zero (.mk' (fun f => q (coeff β (T f))) (by simp)) (fun f f' => ?_)
    (fun c => mem.2 (hc c β)) (fun i => mem.2 (hy i β)) f)
  simp only [AddMonoidHom.mk'_apply, map_mul, coeff_mul, map_sum]
  rw [Finset.sum_eq_add_of_mem (0, β) (β, 0) (by simp) (by simp) (by simp [ne])]
  · simp only [zero, ← q.map_smul, Algebra.smul_def, mul_comm]
  rintro ⟨γ, δ⟩ h ⟨h₁, h₂⟩
  obtain rfl : γ + δ = β := Finset.HasAntidiagonal.mem_antidiagonal.1 h
  exact mem.2 (mul_mem (ih _ (lt_add_of_pos_right _ (pos_of_ne_zero (by simpa using h₂))) _)
    (ih _ (lt_add_of_pos_left _ (pos_of_ne_zero (by simpa using h₁))) _))

variable [Algebra.IsAlgebraic ℤ O]

theorem isAlgebraic {F : Type} [CommRing F] [IsDomain F] (χ : A →+* F) (hy : ∀ i, χ (X.y i) = 0) (f : A) :
    IsAlgebraic ℤ (χ f) := by
  let E := Subalgebra.algebraicClosure ℤ F
  have closed : IsIntegrallyClosedIn E.toSubring F :=
    Subring.isIntegrallyClosedIn_iff.2 fun _ h => IsIntegral.trans_isAlgebraic (S := E) ℤ h
  let S := E.toSubring.comap χ
  have : Algebra.IsInvariant S A G := ⟨fun f fixed => ⟨⟨f, X.fixed_mem S
    (fun c => (Algebra.IsAlgebraic.isAlgebraic c).algHom (χ.comp X.const).toIntAlgHom)
    (fun i => show χ _ ∈ E from hy i ▸ zero_mem _)
    (fun poly => let ⟨P, _, _, monic, _, root⟩ := X.etale
      letI := X.poly.toAlgebra
      map_mem_of_isIntegral (R := MvPolynomial J O) closed χ poly ⟨P, monic, root⟩)
    (fun f f' e h => IsAlgebraic.of_mul ((IsUnit.of_mul_eq_one _ e).map χ).mem_nonZeroDivisors h
      (by rw [← map_mul, e, map_one]; exact isAlgebraic_one)) fixed⟩, rfl⟩⟩
  exact map_mem_of_isIntegral (R := S) closed χ (·.2) ((Algebra.IsInvariant.isIntegral S A G).1 f)

def fibre : Ideal A := .span (.range X.y)

theorem exists_aeval_mem (f : A) : ∃ p : Polynomial ℤ, p ≠ 0 ∧ p.aeval f ∈ X.fibre := by
  by_contra! none
  obtain ⟨I, prime, le, apart⟩ := X.fibre.exists_le_prime_disjoint
    ((nonZeroDivisors (Polynomial ℤ)).map (Polynomial.aeval f))
    (Set.disjoint_right.2 fun _ ⟨p, h, e⟩ => e ▸ none p (nonZeroDivisors.ne_zero h))
  obtain ⟨p, ne, root⟩ := X.isAlgebraic (Ideal.Quotient.mk I)
    (fun i => Ideal.Quotient.eq_zero_iff_mem.2 (le Ideal.mem_span_range_self)) f
  exact Set.disjoint_right.1 apart ⟨p, mem_nonZeroDivisors_of_ne_zero ne, rfl⟩
    (Ideal.Quotient.eq_zero_iff_mem.1
      ((Polynomial.aeval_algHom_apply (Ideal.Quotient.mk I).toIntAlgHom f p).symm.trans root))

end GaloisCover

end MainClauses.AnabelianReciprocity.ProP.Two.SmallDisc.Cover
