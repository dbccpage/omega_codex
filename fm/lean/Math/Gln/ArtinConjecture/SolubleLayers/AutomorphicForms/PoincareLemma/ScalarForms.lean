import Gln.ArtinConjecture.GaloisFields.Statements.CochainModel.PoincareLemma
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.PoincareLemma.StarAlgebraForms.ArchimedeanCoordinates
noncomputable section
namespace ArtinSoluble.X.PoincareLemmaSymmetricSpace
open Function ArtinGalois.Fam ArtinGalois.HarmonicFormComparison
open scoped Classical Matrix.Norms.Operator ContDiff
variable {B : Base} {D : Datum B} {j : DworkFamily.St.Qb →+* ℂ} {n : ℕ}

def atPt (w : Alt D ℂ n) (x : RamanujanSelberg.G D.K D.N) : ComplexLieAlgebraCoordinates D [⋀^Fin n]→ₗ[ℂ] ℂ := (LinearMap.proj x).compAlternatingMap w

theorem pairT_eq (w : Alt D ℂ n) (X x) : chevalleyEilenbergPairTerm D n w X x = -pair n (atPt w x) X := by
  cases n with | zero => exact neg_zero.symm | succ n
  rw [chevalleyEilenbergPairTerm, pair, Fin.sum_univ_castSucc, ← Finset.sum_neg_distrib]
  simp only [(Fin.le_last _).not_gt, if_false, Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_succ, if_neg (Fin.not_lt_zero _), zero_add, ← Finset.sum_filter, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr (by ext; simp) fun m _ => ?_
  simp [← add_assoc, pow_succ]; rfl

variable (j) in
def complexChevalleyEilenbergDifferential (w : Alt D ℂ n) (x : RamanujanSelberg.G D.K D.N) (X : Fin (n + 1) → ComplexLieAlgebraCoordinates D) : ℂ :=
  ∑ i : Fin (n + 1), (-1) ^ i.1 * dC D j (w (i.removeNth X)) (X i) x - pair n (atPt w x) X

theorem diagonalChevalleyEilenbergValue_eq (w : Alt D ℂ n) (X ℓ x) : diagonalChevalleyEilenbergValue D j (triv D ℂ) n w X ℓ x = ℓ (complexChevalleyEilenbergDifferential j w x X) := by
  obtain ⟨c, e⟩ : ∃ c : ℂ, ∀ z, ℓ z = c • z := ⟨ℓ 1, fun z => by simpa [mul_comm] using ℓ.map_smul z 1⟩
  have d (F : _ → ℂ) (Y) : rightDerivative₃ D j (fun y => c • F y) Y x = c • rightDerivative₃ D j F Y x :=
    congrArg (· 0 Y) (fderiv_const_smul_field (𝕜 := ℝ) (f := fun Y => F (x * ex D j Y)) c)
  simp only [diagonalChevalleyEilenbergValue, dRho, MonoidHom.one_apply, deriv_const, e, dC, d, pairT_eq, complexChevalleyEilenbergDifferential, sub_eq_add_neg, smul_add, Finset.smul_sum]
  exact congrArg (· + _) (Finset.sum_congr rfl fun i _ => by simp only [smul_eq_mul]; ring)

theorem chevalleyEilenberg_real_eq_complex {w : Alt D ℂ n} {x} {v : (ArchimedeanMatrixAlgebra₄ D j)ˣ → ArchimedeanMatrixAlgebra₄ D j [⋀^Fin n]→L[ℝ] ℂ} (e : ∀ g Y, v g Y = w ((cx D j).r ∘ Y) (x * up D j g)) (g Y) :
    ce v g Y = complexChevalleyEilenbergDifferential j w (x * up D j g) ((cx D j).r ∘ Y) := by
  refine congrArg₂ (· - ·) (Finset.sum_congr rfl fun i _ => congrArg _ ?_) ((congrArg (pair n · Y) (funext (e g))).trans (pair_comp (rep_map_commutator D j) (atPt w _) Y))
  rw [dC_eq_fderiv_add_I_mul_fderiv, comp_apply, Cx.re_r, Cx.im_r, map_zero, mul_zero, add_zero]
  exact congrArg (fderiv ℝ · 0 (Y i)) (funext fun a => (e _ _).trans (by rw [map_mul, mul_assoc]; rfl))

theorem chevalleyEilenbergDifferential_multilinear {w : Alt D ℂ n} (h : ∀ X, IsSmoothAtInfinity₂ D j (w X)) (x) : complexChevalleyEilenbergDifferential j w x ∈ MultilinearFunctions (ComplexLieAlgebraCoordinates D) (n + 1) := by
  refine sub_mem (MultilinearFunctions.sum fun i _ => MultilinearFunctions.mid (fun Z X => dC D j (w X) Z x) (fun Z => ?_) (fun X => ?_) i) (MultilinearFunctions.pair (atPt w x))
  · have d := MultilinearFunctions.der (fun Y => atPt w (x * ex D j Y)) fun X => (h X x).differentiable (by simp) 0
    exact add_mem (d _) (Submodule.smul_mem _ Complex.I (d _))
  · simp only [dC_eq_fderiv_add_I_mul_fderiv]; exact (cx D j).linear (ContinuousLinearMap.toLinearMap _)

theorem exBot : ExBot := by
  intro B D j n w ⟨hor, sm, _, eqv⟩ cl
  choose v hv using fun x g => (cx D j).exists_res (atPt w (x * up D j g))
  replace hv : ∀ x g Y, v x g Y = w ((cx D j).r ∘ Y) (x * up D j g) := hv
  have bv (x) : Basic (v x) := by
    refine ⟨fun g X => ?_, fun g X i e => (hv ..).trans (congrFun (hor _ ⟨i, r_skew D j e⟩) _), fun g k u X => (hv ..).trans (.trans ?_ (hv ..).symm)⟩
    · have := (smooth_iff_contDiff_expU D j).1 (sm ((cx D j).r ∘ X) .id) (x * up D j g)
      simp only [LinearMap.id_apply, mul_assoc, ← map_mul, ← hv] at this; exact this
    have k1 := inUnitaryCompactSubgroup_of_mul_star_eq_one D j u
    have k2 : IsInfK D j (twistedInfiniteCoordinate D j · (up D j k)) (up D j k) := ⟨isInf_up D j k, fun _ => rfl⟩
    have := eqv _ k1 _ k2 ((cx D j).r ∘ X) (x * up D j g)
    simp only [comp_apply, (unitary_and_ad_eq_of_inUnitaryCompactSubgroup D j k1 k2).2, archCoord_section] at this
    rw [map_mul, ← mul_assoc]; exact this.symm
  choose b bb db using fun x => (bv x).exact (cone D j) fun g X => (chevalleyEilenberg_real_eq_complex (hv x) g X).trans ((diagonalChevalleyEilenbergValue_eq w _ .id _).symm.trans (cl ..))
  obtain ⟨s, s1, s2⟩ : ∃ s : RamanujanSelberg.G D.K D.N → RamanujanSelberg.G D.K D.N, (∀ x g, s (x * up D j g) = s x) ∧ ∀ x, s x * up D j (cd D j x) = x :=
    ⟨fun x => x * (up D j (cd D j x))⁻¹, fun x g => by simp [mul_assoc], by simp⟩
  obtain ⟨β, hβ⟩ : ∃ β : Alt D ℂ n, ∀ x Y, β ((cx D j).r ∘ Y) x = b (s x) (cd D j x) Y := by
    choose f hf using fun x => (cx D j).exists_ext (b (s x) (cd D j x))
    exact ⟨.pi f, hf⟩
  have sh (x g Y) : β ((cx D j).r ∘ Y) (x * up D j g) = b (s x) (cd D j x * g) Y := by rw [hβ, s1, map_mul, archCoord_section]
  have ex (X x) := (cx D j).expand (MultilinearFunctions.alt (atPt β x)) X
  simp only [atPt, LinearMap.compAlternatingMap_apply, LinearMap.proj_apply] at ex
  have sβ (X) : IsSmoothAtInfinity₂ D j (β X) := (smooth_iff_contDiff_expU D j).2 fun x => by
    simp only [ex X, sh]; exact .sum fun _ _ => contDiff_const.mul ((bb _).sm _ _)
  refine ⟨β, ⟨fun X ⟨i, e⟩ => funext fun x => (ex X x).trans (Finset.sum_eq_zero fun t _ => mul_eq_zero_of_right _ ((hβ ..).trans ((bb _).hor _ _ i (skew D j e _)))),
    fun X ℓ x => (ℓ.restrictScalars ℝ).toContinuousLinearMap.contDiff.comp (sβ X x), ?_, fun κ k1 h k2 X x => ?_⟩, fun X ℓ x => ?_⟩
  · rintro X u (rfl : u = 1) h x e
    rw [show h = 1 from Units.ext (Matrix.ext fun a b => Prod.ext ((e a b).1.trans ?_) ((e a b).2.trans ?_)), mul_one] <;>
      simp only [Units.val_one, Matrix.one_apply] <;> split_ifs <;> rfl
  · obtain ⟨u, a⟩ := unitary_and_ad_eq_of_inUnitaryCompactSubgroup D j k1 k2
    refine (cx D j).ext_of (f := fun X => β (fun m => ad D κ (X m)) x) (g := (β · (x * h))) (MultilinearFunctions.alt ((atPt β x).compLinearMap (.mulLeftRight ℂ (fun ι => (κ ι).1, fun ι => (κ ι)⁻¹.1)))) (MultilinearFunctions.alt (atPt β _)) (fun Y => ?_) X
    rw [(eq_up D j).2 ⟨rfl, k2.1⟩, sh]
    simp only [comp_apply, a]
    exact (hβ x _).trans ((bb _).eqv _ _ u Y).symm
  · rw [diagonalChevalleyEilenbergValue_eq]
    refine congrArg ℓ ((cx D j).ext_of (chevalleyEilenbergDifferential_multilinear sβ x) (MultilinearFunctions.alt (atPt w x)) (fun Y => ?_) X)
    have c : cd D j (s x) = 1 := by simpa using congrArg (cd D j) (s2 x)
    have := (chevalleyEilenberg_real_eq_complex (w := β) (x := s x) (v := b (s x)) (fun g Y => by rw [sh, c, one_mul, ← s1 (s x) (cd D j x), s2]; rfl) (cd D j x) Y).symm.trans ((db ..).trans (hv ..))
    rw [s2] at this; exact this

end ArtinSoluble.X.PoincareLemmaSymmetricSpace

theorem ArtinSoluble.X.f3.ExBot_holds : ArtinGalois.HarmonicFormComparison.ExBot := @ArtinSoluble.X.PoincareLemmaSymmetricSpace.exBot
theorem ArtinSoluble.X.f3.ExBotOf_holds : ArtinGalois.HarmonicFormComparison.ExBotOf := fun _ => @ExBot_holds
