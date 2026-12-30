import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSurfaces.WeilBound
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSurfaces.IntegralPolynomials
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.Schemes.JacobianRelativeGroupLawFiniteKernel
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Homomorphisms.JacobianFiniteOfFiniteKernel
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Homomorphisms.JacobianFiniteEndomorphismFlat
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RelativeGroupLaw.JacobianEndomorphismDegreeFinrank
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.EndomorphismDegree.JacobianMultiplicativeOfNeZero
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.EndomorphismDegree.JacobianHomogeneousPolynomial
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.Polynomials.MultiplicativeFunctionResultant
section
open CategoryTheory Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian Polynomial
open GoodReductionJacobian.RelativeGroupLaw
set_option linter.style.haveILetI false
noncomputable section
namespace AbelianSurfaceModularity.IsogenyDegreePolynomial

alias IsogenyKernelFiniteness.one_comp := FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_isFinite_endKerStr_and_endDegree_ne_zero_of_hom_of_schemeHomOverComp_eq_nsmul.KerFinSol.one_comp
alias IsogenyKernelFiniteness.connectedSpace := FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_isFinite_endKerStr_and_endDegree_ne_zero_of_hom_of_schemeHomOverComp_eq_nsmul.KerFinSol.connectedSpace
alias IsogenyKernelFiniteness.locallyOfFiniteType := FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_isFinite_endKerStr_and_endDegree_ne_zero_of_hom_of_schemeHomOverComp_eq_nsmul.KerFinSol.locallyOfFiniteType

variable {K : Type} [Field K] {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of K)}
  (L : RelativeGroupLaw K f) (hc : L.IsCommutative)

abbrev cm (x y : SchemeHomOver f f) : SchemeHomOver f f := NeronModelInfra.schemeHomOverComp x y

theorem nat_mul {T : Scheme.{0}} {t : T ⟶ Spec (CommRingCat.of K)} (a : SchemeHomOver t f)
    (x y : SchemeHomOver f f) : NeronModelInfra.schemeHomOverComp a (L.mul f x y) =
      L.mul t (NeronModelInfra.schemeHomOverComp a x) (NeronModelInfra.schemeHomOverComp a y) :=
  L.mul_natural f t a.1 a.2 x y

theorem nat_one {T : Scheme.{0}} {t : T ⟶ Spec (CommRingCat.of K)} (a : SchemeHomOver t f) :
    NeronModelInfra.schemeHomOverComp a (L.one f) = L.one t :=
  L.one_natural f t a.1 a.2

theorem nat_inv {T : Scheme.{0}} {t : T ⟶ Spec (CommRingCat.of K)} (a : SchemeHomOver t f)
    (x : SchemeHomOver f f) : NeronModelInfra.schemeHomOverComp a (L.inv f x) =
      L.inv t (NeronModelInfra.schemeHomOverComp a x) := by
  let _ := L.pointGroup t
  have h : L.mul t (NeronModelInfra.schemeHomOverComp a (L.inv f x))
      (NeronModelInfra.schemeHomOverComp a x) = L.one t := by
    rw [← nat_mul, L.inv_mul_cancel, nat_one]
  exact eq_inv_of_mul_eq_one_left h

include hc in
theorem hom_mul {x y : SchemeHomOver f f} (hx : IsHomE L x) (hy : IsHomE L y) :
    IsHomE L (L.mul f x y) := fun {T} t a b => by
  rw [nat_mul, nat_mul, nat_mul, hx, hy]
  let _ := L.pointCommGroup hc t
  exact mul_mul_mul_comm _ _ _ _

theorem hom_one : IsHomE L (L.one f) := fun {T} t a b => by
  rw [nat_one, nat_one, nat_one, L.one_mul]

include hc in
theorem hom_inv {x : SchemeHomOver f f} (hx : IsHomE L x) : IsHomE L (L.inv f x) := fun {T} t a b => by
  rw [nat_inv, nat_inv, nat_inv, hx]
  let _ := L.pointCommGroup hc t
  exact mul_inv _ _

def homs : letI := L.pointCommGroup hc f; Subgroup (SchemeHomOver f f) :=
  letI := L.pointCommGroup hc f
  { carrier := {y | IsHomE L y}
    mul_mem' := by
      intro a b hx hy
      change IsHomE L (L.mul f a b)
      exact hom_mul L hc hx hy
    one_mem' := by
      change IsHomE L (L.one f)
      exact hom_one L
    inv_mem' := by
      intro a hx
      change IsHomE L (L.inv f a)
      exact hom_inv L hc hx }

theorem mem_homs {y : SchemeHomOver f f} (h : IsHomE L y) :
    letI := L.pointCommGroup hc f; y ∈ homs L hc := h

theorem of_mem_homs {y : SchemeHomOver f f} (h : letI := L.pointCommGroup hc f; y ∈ homs L hc) :
    IsHomE L y := h

theorem hom_id : IsHomE L (schemeHomOverId f) := fun {T} t a b => by
  simp only [NeronModelInfra.schemeHomOverComp_id_right]

theorem hom_comp {x y : SchemeHomOver f f} (hx : IsHomE L x) (hy : IsHomE L y) :
    IsHomE L (cm x y) := fun {T} t a b => by
  rw [← NeronModelInfra.schemeHomOverComp_assoc, hx, hy,
    NeronModelInfra.schemeHomOverComp_assoc, NeronModelInfra.schemeHomOverComp_assoc]

theorem rg (β : SchemeHomOver f f) (hβ : IsHomE L β) :
    letI := L.pointCommGroup hc f
    Rg (schemeHomOverNpow β) cm (schemeHomOverId f) β (homs L hc) := by
  let _ := L.pointCommGroup hc f
  exact
  { np0 := rfl
    np_succ := fun _ => rfl
    idr := NeronModelInfra.schemeHomOverComp_id_right
    asc := NeronModelInfra.schemeHomOverComp_assoc
    lm := fun x y z => nat_mul L x y z
    rm := fun x y z hz => of_mem_homs L hc hz f x y
    eH := mem_homs L hc (hom_id L)
    bH := mem_homs L hc hβ
    cH := fun x y hx hy => mem_homs L hc (hom_comp L (of_mem_homs L hc hx) (of_mem_homs L hc hy)) }

theorem aeval_eq (β : SchemeHomOver f f) (p : ℤ[X]) :
    L.endAeval hc β p = letI := L.pointCommGroup hc f; ev (schemeHomOverNpow β) p := rfl

theorem hom_aeval (β : SchemeHomOver f f) (hβ : IsHomE L β) (p : ℤ[X]) :
    IsHomE L (L.endAeval hc β p) := by
  letI := L.pointCommGroup hc f
  exact @of_mem_homs _ _ _ _ L hc _ ((rg L hc β hβ).ev_mem p)

theorem aeval_mul (β : SchemeHomOver f f) (hβ : IsHomE L β) (p q : ℤ[X]) :
    L.endAeval hc β (p * q) = cm (L.endAeval hc β p) (L.endAeval hc β q) := by
  letI := L.pointCommGroup hc f
  exact (rg L hc β hβ).ev_mul p q

theorem aeval_one (β : SchemeHomOver f f) : L.endAeval hc β 1 = schemeHomOverId f := by
  letI := L.pointCommGroup hc f
  exact ev_one (schemeHomOverNpow β)

theorem fin_left (hA : AbelianSchemePropertyBundle K f) {x y : SchemeHomOver f f}
    (hx : IsHomE L x) (hy : IsHomE L y) (h : IsFinite (L.endKerStr (cm x y))) :
    L.endDegree x ≠ 0 := by
  let e : Spec (CommRingCat.of K) ⟶ X := (L.one (𝟙 (Spec (CommRingCat.of K)))).1
  haveI : IsProper f := hA.proper
  haveI : IsClosedImmersion e := by
    have : IsClosedImmersion (e ≫ f) := by
      rw [show e ≫ f = 𝟙 _ from (L.one (𝟙 (Spec (CommRingCat.of K)))).2]; infer_instance
    exact IsClosedImmersion.of_comp e f
  have hγ1 : e ≫ y.1 = e := IsogenyKernelFiniteness.one_comp L y (fun t a b => hy t a b)
  have hsq : L.endKerι x ≫ (cm x y).1 = L.endKerStr x ≫ e := by
    rw [show (cm x y).1 = x.1 ≫ y.1 from rfl, ← Category.assoc, RelativeGroupLaw.endKerι_comp,
      Category.assoc, hγ1]
  let j : L.endKer x ⟶ L.endKer (cm x y) := pullback.lift (L.endKerι x) (L.endKerStr x) hsq
  have hj1 : j ≫ L.endKerι (cm x y) = L.endKerι x := pullback.lift_fst _ _ _
  have hj2 : j ≫ L.endKerStr (cm x y) = L.endKerStr x := pullback.lift_snd _ _ _
  haveI : IsClosedImmersion (L.endKerι x) := by
    change IsClosedImmersion (pullback.fst x.1 e); infer_instance
  haveI : IsClosedImmersion (L.endKerι (cm x y)) := by
    change IsClosedImmersion (pullback.fst (cm x y).1 e); infer_instance
  haveI : IsClosedImmersion j := by
    have : IsClosedImmersion (j ≫ L.endKerι (cm x y)) := by rw [hj1]; infer_instance
    exact IsClosedImmersion.of_comp j (L.endKerι (cm x y))
  haveI : IsFinite (L.endKerStr x) := by rw [← hj2]; infer_instance
  haveI : IsFinite x.1 := RelativeGroupLaw.isFinite_of_isFinite_endKerStr K f L x
    (fun t a b => hx t a b)
  haveI : Flat x.1 := AbelianSchemePropertyBundle.flat_of_isFinite K hA x
  haveI : LocallyOfFiniteType f := IsogenyKernelFiniteness.locallyOfFiniteType hA
  haveI : PreconnectedSpace X := by haveI := IsogenyKernelFiniteness.connectedSpace hA; infer_instance
  exact Nat.pos_iff_ne_zero.mp
    (RelativeGroupLaw.surjective_and_endDegree_eq_finrank_of_isFinite_of_flat K f L x).2.1

theorem deg_mul [IsAlgClosed K] (hA : AbelianSchemePropertyBundle K f) (g : ℕ)
    [SmoothOfRelativeDimension g f] (β : SchemeHomOver f f) (hβ : IsHomE L β) (p q : ℤ[X]) :
    L.endDegree (L.endAeval hc β (p * q)) =
      L.endDegree (L.endAeval hc β p) * L.endDegree (L.endAeval hc β q) := by
  have hp := @hom_aeval _ _ _ _ L hc β hβ p
  have hq := @hom_aeval _ _ _ _ L hc β hβ q
  have h1 := aeval_mul L hc β hβ p q
  have h2 := aeval_mul L hc β hβ q p
  rw [mul_comm] at h2
  by_cases hx : L.endDegree (L.endAeval hc β p) = 0
  · rw [hx, zero_mul]
    exact L.endDegree_of_not_isFinite _ fun hf => fin_left L hA hp hq (h1 ▸ hf) hx
  by_cases hy : L.endDegree (L.endAeval hc β q) = 0
  · rw [hy, mul_zero]
    exact L.endDegree_of_not_isFinite _ fun hf => fin_left L hA hq hp (h2 ▸ hf) hy
  rw [h1]
  exact RelativeGroupLaw.endDegree_schemeHomOverComp_eq_mul_of_ne_zero K f L hc hA g _ _
    (fun t a b => hp t a b) (fun t a b => hq t a b) hx hy

theorem exD [IsAlgClosed K] (hA : AbelianSchemePropertyBundle K f) (g : ℕ)
    [SmoothOfRelativeDimension g f] (β : SchemeHomOver f f) (hβ : IsHomE L β) (b : ℕ) :
    ∃ N : MvPolynomial (Fin (b + 1)) ℚ, N.totalDegree ≤ 2 * g ∧
      N.coeff (Finsupp.single 0 (2 * g)) = 1 ∧ ∀ G : ℤ[X], G.Monic → G.natDegree = b + 1 →
        MvPolynomial.eval (fun i : Fin (b + 1) => ((G.coeff (i : ℕ) : ℤ) : ℚ)) N =
          (L.endDegree (L.endAeval hc β G) : ℚ) := by
  letI := L.pointCommGroup hc f
  have hnp : ∀ i, IsHomE L (schemeHomOverNpow β i) := fun i =>
    @of_mem_homs _ _ _ _ L hc _ ((rg L hc β hβ).np_mem_of_Rg i)
  let α : Fin (b + 2) → SchemeHomOver f f :=
    Fin.cons (schemeHomOverNpow β (b + 1)) (fun i => schemeHomOverNpow β (i : ℕ))
  have hα : ∀ i, IsHomE L (α i) := fun i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hnp _
    · exact hnp _
  obtain ⟨Ph, hh, hv⟩ :=
    RelativeGroupLaw.exists_isHomogeneous_eval_eq_endDegree_of_abelianSchemePropertyBundle K f L hc
      hA g α (fun i {T} t x y => hα i t x y)
  obtain ⟨N, h1, h2, h3⟩ := exN b (2 * g) Ph hh (by
    have hvec : (Fin.cons 0 (Pi.single 0 1) : Fin (b + 2) → ℚ) = fun i =>
        (((Fin.cons 0 (Pi.single 0 1) : Fin (b + 2) → ℤ) i : ℤ) : ℚ) := by
      funext i
      refine Fin.cases (by simp) (fun j => ?_) i
      by_cases hj : j = 0
      · subst hj; simp
      · simp [hj]
    rw [hvec, ← hv]
    have hpr : (∏ i, α i ^ (Fin.cons 0 (Pi.single 0 1) : Fin (b + 2) → ℤ) i) =
        schemeHomOverId f := by
      rw [Fin.prod_univ_succ, Fintype.prod_eq_single 0 (fun j hj => by simp [hj])]
      simp [α]
    rw [hpr, endDegree_schemeHomOverId]; simp)
  refine ⟨N, h1, h2, fun G hG hd => ?_⟩
  have hvec : (Fin.cons 1 (fun i : Fin (b + 1) => ((G.coeff (i : ℕ) : ℤ) : ℚ)) : Fin (b + 2) → ℚ) =
      fun i => (((Fin.cons 1 (fun i : Fin (b + 1) => G.coeff (i : ℕ)) : Fin (b + 2) → ℤ) i : ℤ) : ℚ) := by
    funext i
    refine Fin.cases (by simp) (fun j => by simp) i
  rw [h3, hvec, ← hv]
  have hpr : (∏ i, α i ^ (Fin.cons 1 (fun i : Fin (b + 1) => G.coeff (i : ℕ)) : Fin (b + 2) → ℤ) i) =
      L.endAeval hc β G := by
    rw [aeval_eq, ev_eq _ _ (b + 2) (by omega), Finset.prod_range_succ, Fin.prod_univ_succ,
      Finset.prod_range, mul_comm]
    have h1c : G.coeff (b + 1) = 1 := by rw [← hd]; exact hG.coeff_natDegree
    simp [α, h1c]
  rw [hpr]

end AbelianSurfaceModularity.IsogenyDegreePolynomial
end
end
section
open CategoryTheory Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian Polynomial
open GoodReductionJacobian.RelativeGroupLaw
noncomputable section
namespace AbelianSurfaceModularity

theorem deg : T.CharpolyByDegrees := by
  intro K _ _ Y f L hc g β hA hS hβ
  have := hS
  let D : ℤ[X] → ℚ := fun G => (L.endDegree (L.endAeval hc β G) : ℚ)
  have hD1 : D 1 = 1 := by
    change ((L.endDegree (L.endAeval hc β 1) : ℕ) : ℚ) = 1
    rw [IsogenyDegreePolynomial.aeval_one, endDegree_schemeHomOverId]; simp
  obtain ⟨P, hPm, hPd, hP⟩ := Polynomial.exists_monic_eq_resultant_of_mul_of_forall_exists_mvPolynomial
    K D (2 * g) (even_two_mul g) hD1
    (fun G H _ _ _ _ => by
      change ((L.endDegree (L.endAeval hc β (G * H)) : ℕ) : ℚ) = _
      rw [IsogenyDegreePolynomial.deg_mul L hc hA g β hβ]; simp [D])
    (fun b => by
      obtain ⟨N, h1, h2, h3⟩ := IsogenyDegreePolynomial.exD L hc hA g β hβ b
      exact ⟨N, h1, h2, fun G hG hd _ => h3 G hG hd⟩)
  obtain ⟨P', hP'm, hP'⟩ := IsogenyDegreePolynomial.int_of_res P hPm fun Q hQ hQ0 =>
    ⟨(L.endDegree (L.endAeval hc β Q) : ℤ), by
      rw [← hP Q hQ (by simp [hQ0])]; simp [D]⟩
  have hnd : P'.natDegree = 2 * g := by
    rw [← hPd, ← hP', hP'm.natDegree_map]
  refine ⟨P', hP'm, hnd, fun Q hQ hQ0 => ?_, ?_⟩
  · have h := hP Q hQ hQ0
    rw [← hP', hQ.natDegree_map, hP'm.natDegree_map, resultant_map_map] at h
    have h2 : ((L.endDegree (L.endAeval hc β Q) : ℕ) : ℚ) = ((Q.resultant P' : ℤ) : ℚ) := by
      simpa using h
    exact_mod_cast h2
  · obtain ⟨N, -, -, h3⟩ := IsogenyDegreePolynomial.exD L hc hA g β hβ 0
    have hlin : ∀ c : ℤ, MvPolynomial.eval (fun _ => (c : ℚ)) N =
        D (X + C c) := fun c => by
      have h := h3 (X + C c) (monic_X_add_C c) (natDegree_X_add_C c)
      rw [← show ((L.endDegree (L.endAeval hc β (X + C c)) : ℕ) : ℚ) = D (X + C c) from rfl, ← h]
      congr 2
      funext i
      have hi : (i : ℕ) = 0 := by omega
      rw [hi]; simp
    have hv := IsogenyDegreePolynomial.mvPolynomial_eval_zero_eq_eval_zero N P (fun c => ((c : ℤ) : K) ≠ 0)
      (fun n => by
        by_cases h : ((n : ℤ) : K) = 0
        · right; push_cast at h ⊢; simp [h]
        · exact Or.inl h)
      (fun c hc' => by
        rw [hlin, hP _ (monic_X_add_C c) (by simpa using hc')]
        have h1 : (X + C c : ℤ[X]).map (Int.castRingHom ℚ) = X + C (c : ℚ) := by simp
        rw [h1, natDegree_X_add_C]
        exact resultant_X_add_C_left P _ _ le_rfl)
    have h0 := hlin 0
    have hX : (X + C (0 : ℤ) : ℤ[X]) = X := by simp
    rw [hX] at h0
    have h1 : D X = (L.endDegree β : ℚ) := by
      change ((L.endDegree (L.endAeval hc β X) : ℕ) : ℚ) = _
      rw [endAeval_X]
    have h2 : (L.endDegree β : ℚ) = ((P'.coeff 0 : ℤ) : ℚ) := by
      rw [← h1, ← h0]
      simp only [Int.cast_zero]
      rw [hv, ← hP', ← coeff_zero_eq_eval_zero, coeff_map]; simp
    exact_mod_cast h2

end AbelianSurfaceModularity

end
end
