import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ClosedFormPrimitive.FrameForm
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical TensorProduct Matrix Matrix.Norms.Operator
noncomputable section
namespace ArtinGaloisProofs.ClosedFormPrimitive₂
open ArtinGalois.HarmonicFormComparison ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs

theorem orderEmbOfFin_succAbove_eq_erase₂ {α : Type} [LinearOrder α] {n : ℕ} (Q : Finset α) (hQ : Q.card = n + 1) (m : Fin (n + 1))
    (h' : (Q.erase (Q.orderEmbOfFin hQ m)).card = n) :
    (fun i => Q.orderEmbOfFin hQ (m.succAbove i)) = (Q.erase (Q.orderEmbOfFin hQ m)).orderEmbOfFin h' :=
  Finset.orderEmbOfFin_unique h' (fun i => Finset.mem_erase.2 ⟨fun e => Fin.succAbove_ne m i
    ((Q.orderEmbOfFin hQ).injective e), Finset.orderEmbOfFin_mem _ _ _⟩)
    ((Q.orderEmbOfFin hQ).strictMono.comp (Fin.strictMono_succAbove m))

theorem card_erase_orderEmbOfFin {α : Type} [LinearOrder α] {k : ℕ} (Q : Finset α) (hQ : Q.card = k) (m : Fin k) :
    (Q.erase (Q.orderEmbOfFin hQ m)).card = k - 1 := by
  rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem _ _ _), hQ]

variable {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ) [LinearOrder (xPT D j)] (hC : ChartP)

theorem differentiableAt_mul_ex_of_smooth (φ : (xPT D j → GL (Fin D.N) ℂ) → ℂ) (h : UnitaryBaseChange.IsLocallySmoothRestriction (chartSymmetricPair D j).toLG φ) (x : xPT D j → GL (Fin D.N) ℂ)
    (Z : (chartSymmetricPair D j).g) : DifferentiableAt ℝ (fun t : ℝ => φ (x * (chartSymmetricPair D j).ex Z t)) 0 := by
  obtain ⟨F, hF, hE⟩ := h x
  have hc : Filter.Tendsto (fun t : ℝ => x * (chartSymmetricPair D j).ex Z t) (𝓝 0) (𝓝 x) := by
    have hct : Continuous (fun t : ℝ => x * (chartSymmetricPair D j).ex Z t) := continuous_const.mul ((chartSymmetricPair D j).toLG.ex_cont Z)
    have := hct.tendsto 0
    simpa [(chartSymmetricPair D j).toLG.ex_zero] using this
  have hd : DifferentiableAt ℝ (fun t : ℝ => F ((chartSymmetricPair D j).r x * NormedSpace.exp (t • (Z : xPT D j → Matrix (Fin D.N) (Fin D.N) ℂ)))) 0 :=
    (hF.differentiable (by simp)).differentiableAt.comp (0 : ℝ)
      ((differentiableAt_const _).mul ((hasDerivAt_exp_smul_const (𝕂 := ℝ) (Z : xPT D j → Matrix (Fin D.N) (Fin D.N) ℂ) 0).differentiableAt))
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [hc.eventually hE] with t ht
  rw [ht, map_mul, (chartSymmetricPair D j).r_ex]
  rfl

theorem dRight_apply (hSm : SmoothP) (c : LocallySymmetricDeRham.Frm (xPT D j → GL (Fin D.N) ℂ) Unit (xIx D j))
    (hc : ∀ P, UnitaryBaseChange.IsLocallySmoothRestriction (chartSymmetricPair D j).toLG (fun g => c (g, ()) P)) (x : (xPT D j → GL (Fin D.N) ℂ) × Unit) (i : xIx D j)
    (P : Finset (xIx D j)) :
    LocallySymmetricDeRham.dRight (chartSymmetricPair D j) ((chartSymmetricPair D j).Y i) c x P = fderiv ℝ (fun Y : RealLieAlgebraCoordinates D j => c (x.1 * xExp D j Y, ()) P) 0 (chartBasisCoord D j i) := by
  obtain ⟨g, u⟩ := x
  cases u
  unfold LocallySymmetricDeRham.dRight
  rw [deriv_pi (fun P => differentiableAt_mul_ex_of_smooth D j (fun g => c (g, ()) P) (hc P) g _)]
  exact (hSm D j _).2 (hc P) g i
end ArtinGaloisProofs.ClosedFormPrimitive₂

namespace ArtinGaloisProofs.ClosedFormPrimitive₂
open ArtinGalois.HarmonicFormComparison ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs
variable {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ) [LinearOrder (xPT D j)] (hC : ChartP)

theorem sum_det_eQ (hLA : LinAlgP) {k : ℕ} (T : Finset (xIx D j)) (hT : T.card = k)
    (G : {P : Finset (xIx D j) // P.card = k} → ℂ) :
    ∑ Q, xDet D j Q.1 Q.2 (eQ D j T hT) * G Q = G ⟨T, hT⟩ := by
  simp_rw [xDet_eQ D j hLA]
  rw [Finset.sum_eq_single ⟨T, hT⟩]
  · simp
  · intro Q _ hQ; rw [if_neg (fun e => hQ (Subtype.ext e)), zero_mul]
  · simp

theorem eQ_erase {n : ℕ} (Q : Finset (xIx D j)) (hQ : Q.card = n + 1) (m : Fin (n + 1))
    (h' : (Q.erase (Q.orderEmbOfFin hQ m)).card = n) :
    (fun i => xE D j (Q.orderEmbOfFin hQ (m.succAbove i))) = eQ D j (Q.erase (Q.orderEmbOfFin hQ m)) h' := by
  funext i; exact congrArg (xE D j) (congrFun (orderEmbOfFin_succAbove_eq_erase₂ Q hQ m h') i)

theorem dExt_cF_eq_zero (hSm : SmoothP) (hLA : LinAlgP) (hCE : ChevalleyEilenbergMinorFormula) {n : ℕ} (ω : Alt D ℂ (n + 1))
    (hω : ω ∈ Om D j (triv D ℂ) ⊥ (n + 1)) (hcl : ∀ X ℓ x, diagonalChevalleyEilenbergValue D j (triv D ℂ) (n + 1) ω X ℓ x = 0) (f : FiniteAdelicGL₁₁ D) :
    LocallySymmetricDeRham.dExt (chartSymmetricPair D j) (cF D j hC (n + 1) ω f) = 0 := by
  have hc := fun P => smooth_chartSymmetricPair_apply D j _ ((form_cF D j hC hSm hLA ω hω f).2 ()) P
  funext x Q
  show (∑ i, UnitaryBaseChange.eps ℂ i *ᵥ LocallySymmetricDeRham.dRight (chartSymmetricPair D j) ((chartSymmetricPair D j).Y i) (cF D j hC (n + 1) ω f) x) Q = 0
  by_cases hQ : Q.card = n + 1 + 1
  · rw [(hLA D j (n + 1 + 1)).2.2.2.2.2 _ Q hQ]
    have e := hCE hC D j ⊥ (n + 1) ω hω (eQ D j Q hQ) LinearMap.id (pt D j hC f x.1)
    rw [hcl, sum_det_eQ D j hLA Q hQ] at e
    rw [e]
    refine Finset.sum_congr rfl fun m _ => ?_
    congr 1
    have h' : (Q.erase (Q.orderEmbOfFin hQ m)).card = n + 1 := by
      rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem _ _ _), hQ]; rfl
    rw [dRight_apply D j hSm _ hc x, eQ_erase D j Q hQ m h']
    unfold rightDerivative₃
    congr 1
    congr 1
    funext Y
    simp only [cF, dif_pos h', pt_exp, LinearMap.id_apply]
  · rw [(hLA D j Q.card).2.2.2.2.2 _ Q rfl]
    refine Finset.sum_eq_zero fun m _ => ?_
    have h' : (Q.erase (Q.orderEmbOfFin rfl m)).card ≠ n + 1 := by
      rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem _ _ _)]; have := m.isLt; omega
    rw [dRight_apply D j hSm _ hc x]
    simp [cF, hQ]
end ArtinGaloisProofs.ClosedFormPrimitive₂
