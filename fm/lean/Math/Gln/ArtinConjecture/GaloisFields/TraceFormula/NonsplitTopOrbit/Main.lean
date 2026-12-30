import Gln.ArtinConjecture.GaloisFields.TraceFormula.NonsplitTopOrbit.LowerLeftBlock
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.InertLastOrbit
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QL G)

theorem integral_prod_point {B U : Type} [MeasurableSpace B] [MeasurableSpace U] [Subsingleton U] (u : U)
    (μ : Measure B) [SFinite μ] (f : B × U → ℂ) : ∫ p, f p ∂μ.prod (Measure.dirac u) = ∫ b, f (b, u) ∂μ := by
  let e : B ≃ᵐ B × U :=
    { toFun := fun b => (b, u)
      invFun := Prod.fst
      left_inv := fun _ => rfl
      right_inv := fun p => Prod.ext rfl (Subsingleton.elim _ _)
      measurable_toFun := measurable_id.prodMk measurable_const
      measurable_invFun := measurable_fst }
  rw [Measure.prod_dirac]
  exact integral_map_equiv e f

theorem upperLeftEmbed_self (r : ℕ) (M : Matrix (Fin r) (Fin r) Q.x.K) : Q.upperLeftEmbed r r M = M := by
  refine Matrix.ext fun i c => ?_
  simp [QL.upperLeftEmbed]

variable {n r j : ℕ}

theorem inner_eq (hj : j + 1 = n) (h2r : 2 * r < n) (hr : r ≤ j)
    (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (a : Matrix (Fin r) (Fin r) Q.x.K) :
    (∫ p : (Fin (j - r) × Fin r → Q.y.K) × ((TYd n r j → Q.y.K) × ((TYk n r j → Q.x.K) × (Fin r × Fin (n - j - 1) → Q.x.K))),
      Φ (Q.act (Q.sX n r (Q.eJ n r j)) (Q.uJ n r j p.1 p.2.1 p.2.2.1 p.2.2.2 * Q.ul n a)) *
        conj (Q.inertSuperdiagonalCharacter (Q.uJ n r j p.1 p.2.1 p.2.2.1 p.2.2.2))
      ∂((Measure.pi fun _ => Q.Dy.dx).prod ((Measure.pi fun _ => Q.Dy.dx).prod
        ((Measure.pi fun _ => Q.Dx.dx).prod (Measure.pi fun _ => Q.Dx.dx))))) =
    ∫ p : (Fin (n - r - 1) × Fin r → Q.y.K) × (Tri (n - r) → Q.y.K),
      Φ (Q.act (Q.sX n r (fun i => if h : i.val < n - r - 1 then (fun c => p.1 (⟨i.val, h⟩, c)) else Q.eLast r))
        (Q.lrU n r p.2 * Q.ul n a)) *
      conj ((Q.Dy.ψ (∑ q : Tri (n - r), if q.1.1.val + 1 = q.1.2.val then p.2 q else 0) : ℂ))
      ∂((Measure.pi fun _ => Q.Dy.dx).prod (Measure.pi fun _ => Q.Dy.dx)) := by
  have : Q.Dy.dx.IsAddHaarMeasure := Q.Dy.haar
  have : Q.Dx.dx.IsAddHaarMeasure := Q.Dx.haar
  have := isEmpty_cornerIndex (r := r) hj
  have : IsEmpty (Fin r × Fin (n - j - 1)) := ⟨fun p => by have := p.2.isLt; omega⟩
  let u : (TYk n r j → Q.x.K) × (Fin r × Fin (n - j - 1) → Q.x.K) := (isEmptyElim, isEmptyElim)
  have hU : ((Measure.pi fun _ : TYk n r j => Q.Dx.dx).prod (Measure.pi fun _ : Fin r × Fin (n - j - 1) => Q.Dx.dx)) =
      Measure.dirac u := by
    rw [Measure.pi_of_empty _ u.1, Measure.pi_of_empty _ u.2, Measure.dirac_prod_dirac]
  let eI : Fin (n - r - 1) × Fin r ≃ Fin (j - r) × Fin r :=
    (finCongr (show n - r - 1 = j - r by omega)).prodCongr (Equiv.refl _)
  have m1 := measurePreserving_arrowCongr' (fun _ : Fin (n - r - 1) × Fin r => Q.Dy.dx)
    (fun _ : Fin (j - r) × Fin r => Q.Dy.dx) eI (MeasurableEquiv.neg Q.y.K)
    (fun _ => Measure.measurePreserving_neg Q.Dy.dx)
  have m2 := measurePreserving_arrowCongr' (fun _ : Tri (n - r) => Q.Dy.dx) (fun _ : TYd n r j => Q.Dy.dx)
    (eY hj) (MeasurableEquiv.refl Q.y.K) (fun _ => MeasurePreserving.id _)
  rw [hU]
  let e : ((Fin (j - r) × Fin r → Q.y.K) × (TYd n r j → Q.y.K)) × ((TYk n r j → Q.x.K) × (Fin r × Fin (n - j - 1) → Q.x.K)) ≃ᵐ
      (Fin (j - r) × Fin r → Q.y.K) × ((TYd n r j → Q.y.K) × ((TYk n r j → Q.x.K) × (Fin r × Fin (n - j - 1) → Q.x.K))) :=
    MeasurableEquiv.prodAssoc
  rw [← (measurePreserving_prodAssoc (Measure.pi fun _ : Fin (j - r) × Fin r => Q.Dy.dx)
    (Measure.pi fun _ : TYd n r j => Q.Dy.dx) (Measure.dirac u)).integral_comp' (f := e)]
  rw [integral_prod_point u]
  rw [← ((m1.prod m2).integral_comp (MeasurableEquiv.prodCongr
    (MeasurableEquiv.arrowCongr' eI (MeasurableEquiv.neg Q.y.K))
    (MeasurableEquiv.arrowCongr' (eY hj) (MeasurableEquiv.refl Q.y.K))).measurableEmbedding)]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  obtain ⟨P, Y⟩ := p
  simp only [e, MeasurableEquiv.prodAssoc, MeasurableEquiv.coe_mk, Equiv.prodAssoc_apply, Prod.map_apply]
  rw [matrixCharacter_section_eq_superdiagonal Q hj hr, uJ_eq_one_add_low_mul_lrU Q hj hr, Matrix.mul_assoc, act_mul', act_shift,
    eJ_sub_X0_eq_dite Q hj h2r hr P _ (fun i i' c hi => ?_)]
  · have hY : (fun q : Tri (n - r) => MeasurableEquiv.arrowCongr' (eY hj) (MeasurableEquiv.refl Q.y.K) Y (eY hj q)) = Y :=
      funext fun q => congrArg Y ((eY hj).symm_apply_apply q)
    rw [hY, Finset.sum_congr rfl (fun q _ => by rw [congrFun hY q])]
  · exact congrArg (fun t => -P t) (Prod.ext (Fin.ext hi) rfl)

theorem outer_eq (L r : ℕ) (hL : L = r) (f : Matrix (Fin r) (Fin r) Q.x.K → ℂ) :
    (∫ U : Tri L → Q.y.K, f (Q.upperLeftEmbed L r (Q.unipotentQuotientRepresentative U)) * conj (Q.inertBaseUnipotentCharacter U) ∂Measure.pi fun _ => Q.Dy.dx) =
      ∫ U : Tri r → Q.y.K, f (Q.unipotentQuotientRepresentative U) * conj (Q.inertBaseUnipotentCharacter U) ∂Measure.pi fun _ => Q.Dy.dx := by
  subst hL
  simp only [upperLeftEmbed_self]

theorem det_nonsplitUnitriangular (U : Tri r → Q.y.K) : (Q.unipotentQuotientRepresentative U).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · exact Finset.prod_eq_one fun i _ => by simp [QL.unipotentQuotientRepresentative]
  · intro i c h
    have h' : c < i := h
    simp [QL.unipotentQuotientRepresentative, ne_of_gt h', not_lt.2 (le_of_lt h')]

end ArtinGaloisProofs.InertLastOrbit

namespace ArtinGalois.EllipticWhittakerLocal
open LocalCorrespondence LocalCorrespondence.LF QL ArtinGaloisProofs.InertLastOrbit

theorem inertLastOrbitUnfoldingAllFields_holds : ArtinGalois.EllipticWhittakerLocal.InertLastOrbitUnfoldingAllFields := by
  unfold ArtinGalois.EllipticWhittakerLocal.InertLastOrbitUnfoldingAllFields InertLastOrbitUnfolding
  intro F k _ _ _ _ _ G m r' h2r Q a εf rr lam _ _ _ _
  refine ⟨1, 0, fun ω Φ _ g => ?_⟩
  have hc : ((‖algebraMap k Q.x.K ((1 : kˣ) : k)‖ : ℝ) : ℂ) ^ (1 / 2 : ℂ) * lam ^ (0 : ℤ) = 1 := by simp
  rw [hc, one_mul, QL.IteratedOrbitalIntegral, outer_eq Q (m + (r' + 1) - (m + 1) + 1) (r' + 1) (by omega)
    (fun M => ∫ p : (Fin (m - (r' + 1)) × Fin (r' + 1) → Q.y.K) × ((TYd (m + 1) (r' + 1) m → Q.y.K) ×
        ((TYk (m + 1) (r' + 1) m → Q.x.K) × (Fin (r' + 1) × Fin (m + 1 - m - 1) → Q.x.K))),
      Φ (Q.act (Q.sX (m + 1) (r' + 1) (Q.eJ (m + 1) (r' + 1) m))
        (Q.uJ (m + 1) (r' + 1) m p.1 p.2.1 p.2.2.1 p.2.2.2 * Q.ul (m + 1) (M * g.val))) *
      conj (Q.inertSuperdiagonalCharacter (Q.uJ (m + 1) (r' + 1) m p.1 p.2.1 p.2.2.1 p.2.2.2))
      ∂((Measure.pi fun _ => Q.Dy.dx).prod ((Measure.pi fun _ => Q.Dy.dx).prod
        ((Measure.pi fun _ => Q.Dx.dx).prod (Measure.pi fun _ => Q.Dx.dx))))), ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  simp only
  rw [inner_eq Q rfl h2r (by omega), ← mul_assoc, QL.InertPartialOrbitalIntegral, QL.absDetPow, Matrix.det_mul, det_nonsplitUnitriangular, one_mul]
  push_cast
  rfl

end ArtinGalois.EllipticWhittakerLocal
