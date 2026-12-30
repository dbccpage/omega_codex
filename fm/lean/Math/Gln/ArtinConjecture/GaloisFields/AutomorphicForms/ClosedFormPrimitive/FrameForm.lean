import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ClosedFormPrimitive.MaximalCompact
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix Matrix.Norms.Operator
noncomputable section
namespace ArtinGaloisProofs.ClosedFormPrimitive₂
open ArtinGalois.HarmonicFormComparison ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs

theorem sum_card {ι' M : Type} [Fintype ι'] [AddCommMonoid M] (k : ℕ) (F : Finset ι' → M)
    (hF : ∀ T : Finset ι', T.card ≠ k → F T = 0) : ∑ T, F T = ∑ T : {T : Finset ι' // T.card = k}, F T.1 := by
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter (fun T : Finset ι' => T.card = k)))
    (fun T _ hT => hF T (by simpa using hT))]
  exact Finset.sum_subtype _ (fun T => by simp) F

variable {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ) [LinearOrder (xPT D j)] (hC : ChartP)

def pt (f : FiniteAdelicGL₁₁ D) (g : xPT D j → GL (Fin D.N) ℂ) : RamanujanSelberg.G D.K D.N := sec D j hC f 1 * sec D j hC 1 g

theorem pt_mul (f : FiniteAdelicGL₁₁ D) (g g' : xPT D j → GL (Fin D.N) ℂ) : pt D j hC f (g * g') = pt D j hC f g * sec D j hC 1 g' := by
  unfold pt; rw [sec_mul, mul_assoc]

theorem pt_exp (f : FiniteAdelicGL₁₁ D) (g : xPT D j → GL (Fin D.N) ℂ) (Y : RealLieAlgebraCoordinates D j) :
    pt D j hC f (g * xExp D j Y) = pt D j hC f g * ex D j Y := by
  rw [pt_mul, ex_eq D j hC]

def eQ {k : ℕ} (P : Finset (xIx D j)) (h : P.card = k) : Fin k → ComplexLieAlgebraCoordinates D := fun m => xE D j (P.orderEmbOfFin h m)

def cF (k : ℕ) (ω : Alt D ℂ k) (f : FiniteAdelicGL₁₁ D) : LocallySymmetricDeRham.Frm (xPT D j → GL (Fin D.N) ℂ) Unit (xIx D j) :=
  fun x P => if h : P.card = k then ω (eQ D j P h) (pt D j hC f x.1) else 0

theorem smooth_chartSymmetricPair_of_forall_apply {V : Type} [Fintype V] (φ : (xPT D j → GL (Fin D.N) ℂ) → V → ℂ)
    (h : ∀ P, UnitaryBaseChange.IsLocallySmoothRestriction (chartSymmetricPair D j).toLG (fun x => φ x P)) : UnitaryBaseChange.IsLocallySmoothRestriction (chartSymmetricPair D j).toLG φ := by
  intro x
  choose F hF hE using fun P => h P x
  exact ⟨fun M P => F P M, contDiff_pi.2 hF, by
    filter_upwards [Filter.eventually_all.2 hE] with y hy using funext hy⟩

theorem smooth_chartSymmetricPair_apply {V : Type} [Fintype V] (φ : (xPT D j → GL (Fin D.N) ℂ) → V → ℂ)
    (h : UnitaryBaseChange.IsLocallySmoothRestriction (chartSymmetricPair D j).toLG φ) (P : V) : UnitaryBaseChange.IsLocallySmoothRestriction (chartSymmetricPair D j).toLG (fun x => φ x P) := by
  intro x
  obtain ⟨F, hF, hE⟩ := h x
  exact ⟨fun M => F M P, contDiff_pi.1 hF P, by filter_upwards [hE] with y hy using congrFun hy P⟩

end ArtinGaloisProofs.ClosedFormPrimitive₂

namespace ArtinGaloisProofs.ClosedFormPrimitive₂
open ArtinGalois.HarmonicFormComparison ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs
variable {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ) [LinearOrder (xPT D j)] (hC : ChartP)

theorem triv_apply (κ : (D.K →+* ℂ) → GL (Fin D.N) ℂ) (v : ℂ) : (triv D ℂ) κ v = v := rfl

theorem xDet_eQ (hLA : LinAlgP) {k : ℕ} (P : Finset (xIx D j)) (hP : P.card = k) (T : Finset (xIx D j)) (hT : T.card = k) :
    xDet D j P hP (eQ D j T hT) = if P = T then 1 else 0 := (hLA D j k).2.2.2.1 P hP T hT

theorem sum_delta {k : ℕ} (F : {P : Finset (xIx D j) // P.card = k} → ℂ) (T : Finset (xIx D j)) (hT : T.card = k) :
    ∑ Q : {P : Finset (xIx D j) // P.card = k}, F Q * (if Q.1 = T then 1 else 0) = F ⟨T, hT⟩ := by
  rw [Finset.sum_eq_single ⟨T, hT⟩]
  · simp
  · intro Q _ hQ; rw [if_neg (fun e => hQ (Subtype.ext e)), mul_zero]
  · simp

theorem key_eqK (hLA : LinAlgP) {k : ℕ} (ω : Alt D ℂ k) (hω : ω ∈ Om D j (triv D ℂ) ⊥ k) (f : FiniteAdelicGL₁₁ D)
    {k' : xPT D j → GL (Fin D.N) ℂ} (hk' : k' ∈ (chartSymmetricPair D j).K) (g : xPT D j → GL (Fin D.N) ℂ)
    (T : Finset (xIx D j)) (hT : T.card = k) :
    ω (eQ D j T hT) (pt D j hC f g) = ∑ P : {P : Finset (xIx D j) // P.card = k},
      ((UnitaryBaseChange.Lam ((chartSymmetricPair D j).adp k') T P.1 : ℝ) : ℂ) * ω (eQ D j P.1 P.2) (pt D j hC f (g * k')) := by
  obtain ⟨h1, -, -, h4⟩ := hω
  have hki : k'⁻¹ ∈ (chartSymmetricPair D j).K := inv_mem hk'
  have e1 := h4 (kap D j k'⁻¹) (kap_inUnitaryCompactSubgroup D j hC hki) (sec D j hC 1 k'⁻¹) (kap_IsInfK D j hC hki) (eQ D j T hT)
    (pt D j hC f (g * k'))
  rw [triv_apply, ← pt_mul, mul_inv_cancel_right] at e1
  rw [← e1, (hLA D j k).1 ω h1, Finset.sum_apply]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [Pi.smul_apply, smul_eq_mul]
  congr 1
  have e2 := ((hLA D j k).2.2.2.2.1 _ (kap_inUnitaryCompactSubgroup D j hC hki)).2 P.1 P.2 (eQ D j T hT)
  have e3 : (fun a : xPT D j => kap D j k'⁻¹ a.e) = k'⁻¹ := funext fun a => kap_e D j k'⁻¹ a
  rw [e3] at e2
  rw [show (fun m => ad D (kap D j k'⁻¹) (eQ D j T hT m)) = fun m => ad D (kap D j k'⁻¹) (eQ D j T hT m) from rfl, e2]
  simp_rw [xDet_eQ D j hLA]
  rw [sum_delta D j (fun Q => ((UnitaryBaseChange.Lam ((chartSymmetricPair D j).adp k'⁻¹) P.1 Q.1 : ℝ) : ℂ)) T hT]
  rw [UnitaryBaseChange.Sym.adp_inv_eq_transpose _ hk', UnitaryBaseChange.ExteriorMultiplicationMatrices.Lam_transpose']
  rfl
end ArtinGaloisProofs.ClosedFormPrimitive₂

namespace ArtinGaloisProofs.ClosedFormPrimitive₂
open ArtinGalois.HarmonicFormComparison ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs
variable {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ) [LinearOrder (xPT D j)] (hC : ChartP)

theorem form_cF (hSm : SmoothP) (hLA : LinAlgP) {k : ℕ} (ω : Alt D ℂ k) (hω : ω ∈ Om D j (triv D ℂ) ⊥ k) (f : FiniteAdelicGL₁₁ D) :
    LocallySymmetricDeRham.Form (chartSymmetricPair D j) ⊥ (ArithmeticGroupCohomology.Level.triv ℂ ⊤) (cF D j hC k ω f) := by
  refine ⟨⟨fun k' hk' x => ?_, fun γ hγ x => ?_, fun u x => ?_⟩, fun y => ?_⟩
  · funext Q
    rw [Matrix.mulVec, dotProduct]
    by_cases hQ : Q.card = k
    · rw [sum_card k _ (fun T hT => by simp [cF, hT])]
      simp only [cF, dif_pos hQ]
      rw [key_eqK D j hC hLA ω hω f hk' x.1 Q hQ]
      refine Finset.sum_congr rfl fun P _ => ?_
      simp [dif_pos P.2, LocallySymmetricDeRham.complexify₂]
    · simp only [cF, dif_neg hQ]
      refine Finset.sum_eq_zero fun T _ => ?_
      by_cases hT : T.card = k
      · have hne : T.card ≠ Q.card := fun e => hQ (e.symm.trans hT)
        simp [LocallySymmetricDeRham.complexify₂, UnitaryBaseChange.Lam, hne]
      · simp [hT]
  · rw [Subgroup.mem_bot] at hγ; rw [hγ, one_mul]
  · rw [show (x.1, x.2 * (u : Unit)) = x from Prod.ext rfl (Subsingleton.elim _ _)]
    show _ = (((1 : _ →* ℂˣ) u : ℂˣ) : ℂ) • _
    rw [MonoidHom.one_apply, Units.val_one, one_smul]
  · apply smooth_chartSymmetricPair_of_forall_apply; intro P
    by_cases hP : P.card = k
    · simp only [cF, dif_pos hP]
      refine ((hSm D j _).1).2 fun g0 => ?_
      simp_rw [pt_exp]
      have := hω.2.1 (eQ D j P hP) LinearMap.id (pt D j hC f g0)
      simpa using this
    · simp only [cF, dif_neg hP]
      exact fun x => ⟨fun _ => 0, contDiff_const, Filter.Eventually.of_forall fun _ => rfl⟩
end ArtinGaloisProofs.ClosedFormPrimitive₂
