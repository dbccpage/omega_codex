import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CentralCharacter.Reduction
set_option autoImplicit false
open NumberField IsDedekindDomain Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CentralCharacterTotallyReal
open ArtinGaloisProofs.F8B_cen

variable {k : Type} [Field k] [NumberField k]

theorem sgn_empty : ArtinGalois.AutomorphicHeckeAnalysis.signIdele (∅ : Finset (InfinitePlace k)) = 1 := by
  refine Units.ext (Prod.ext (funext fun w => ?_) rfl)
  show (if w ∈ (∅ : Finset (InfinitePlace k)) then (-1 : w.Completion) else 1) = 1
  simp

theorem sgn_insert {w : InfinitePlace k} {T : Finset (InfinitePlace k)} (hw : w ∉ T) :
    ArtinGalois.AutomorphicHeckeAnalysis.signIdele (insert w T) = ArtinGalois.AutomorphicHeckeAnalysis.signIdele {w} * ArtinGalois.AutomorphicHeckeAnalysis.signIdele T := by
  refine Units.ext (Prod.ext (funext fun u => ?_) (mul_one _).symm)
  show (if u ∈ insert w T then (-1 : u.Completion) else 1) =
    (if u ∈ ({w} : Finset (InfinitePlace k)) then (-1 : u.Completion) else 1) * (if u ∈ T then -1 else 1)
  by_cases h : u = w
  · subst h; simp [hw]
  · simp [h]

theorem pow_bound {n : ℕ} {φ : RamanujanSelberg.G k n → ℂ} (hb : ∃ C, ∀ g, ‖φ g‖ ≤ C) {g0 : RamanujanSelberg.G k n} (h0 : φ g0 ≠ 0)
    {u : RamanujanSelberg.G k n} {a : ℂ} (hu : ∀ g, φ (g * u) = a * φ g) : ‖a‖ ≤ 1 := by
  obtain ⟨C, hC⟩ := hb
  have hm : ∀ m : ℕ, φ (g0 * u ^ m) = a ^ m * φ g0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, ← mul_assoc, hu, ih, pow_succ]; ring
  by_contra h
  replace h := not_le.1 h
  have hp : 0 < ‖φ g0‖ := norm_pos_iff.2 h0
  obtain ⟨m, hm'⟩ := pow_unbounded_of_one_lt (C / ‖φ g0‖) h
  have := hC (g0 * u ^ m)
  rw [hm, norm_mul, norm_pow] at this
  rw [div_lt_iff₀ hp] at hm'
  linarith

theorem jC_dia_exp_pi_mul_I_eq_signIdele [IsTotallyComplex k] {n : ℕ} (w : InfinitePlace k) :
    ArtinGalois.AdelicMeasuresSpectralDensities.complexPlaceInclusion₂ w (RamanujanSelberg.blockScalarDiagonal n (Units.mk0 (Complex.exp (Real.pi * I)) (Complex.exp_ne_zero _))) =
      (RamanujanSelberg.blockScalarDiagonal n (ArtinGalois.AutomorphicHeckeAnalysis.signIdele {w}) : RamanujanSelberg.G k n) := by
  apply Units.ext
  rw [val_scalarGL]
  show (1 : Matrix (Fin n) (Fin n) (RamanujanSelberg.Ad k)) + ((RamanujanSelberg.blockScalarDiagonal n (Units.mk0 (Complex.exp (Real.pi * I)) (Complex.exp_ne_zero _)) : GL (Fin n) ℂ).val - 1).map _ = _
  rw [val_scalarGL]
  ext i j
  rcases eq_or_ne i j with rfl | h
  · rw [Matrix.diagonal_apply_eq]
    refine ad_ext (fun v => ?_) fun u => ?_
    · show evF v ((1 : Matrix (Fin n) (Fin n) (RamanujanSelberg.Ad k)) i i + _) = (1 : v.adicCompletion k)
      rw [Matrix.one_apply_eq]
      show (1 : v.adicCompletion k) + 0 = 1
      rw [add_zero]
    · show evI u ((1 : Matrix (Fin n) (Fin n) (RamanujanSelberg.Ad k)) i i) +
          Pi.single (M := fun w : InfinitePlace k => w.Completion) w ((InfinitePlace.Completion.ringEquivComplexOfIsComplex
            (IsTotallyComplex.isComplex w)).symm ((Matrix.diagonal fun _ => Complex.exp (Real.pi * I)) i i - (1 : Matrix (Fin n) (Fin n) ℂ) i i)) u =
        (if u ∈ ({w} : Finset (InfinitePlace k)) then (-1 : u.Completion) else 1)
      rw [Matrix.one_apply_eq, map_one, Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Complex.exp_pi_mul_I]
      by_cases hu : u = w
      · subst hu
        rw [Pi.single_eq_same, if_pos (Finset.mem_singleton_self _), map_sub, map_neg, map_one]
        ring
      · rw [Pi.single_eq_of_ne hu, if_neg (by simpa using hu), add_zero]
  · rw [Matrix.diagonal_apply_ne _ h]
    refine ad_ext (fun v => ?_) fun u => ?_
    · show evF v ((1 : Matrix (Fin n) (Fin n) (RamanujanSelberg.Ad k)) i j + _) = 0
      rw [Matrix.one_apply_ne h]
      show (0 : v.adicCompletion k) + 0 = 0
      rw [add_zero]
    · show evI u ((1 : Matrix (Fin n) (Fin n) (RamanujanSelberg.Ad k)) i j) +
          Pi.single (M := fun w : InfinitePlace k => w.Completion) w ((InfinitePlace.Completion.ringEquivComplexOfIsComplex
            (IsTotallyComplex.isComplex w)).symm ((Matrix.diagonal fun _ => Complex.exp (Real.pi * I)) i j - (1 : Matrix (Fin n) (Fin n) ℂ) i j)) u = 0
      simp only [Matrix.one_apply_ne h, Matrix.diagonal_apply_ne _ h, sub_zero, map_zero, Pi.single_zero]
      show (0 : u.Completion) + 0 = 0
      exact add_zero _

theorem infinitesimalCharacter_sum_int (hT : ArtinGalois.AutomorphicAnalyticInputs.Tree) (f : RamanujanSelberg.Form k) (hs : ArtinGalois.Aut.Sph f.φ) (hr : UnitaryTraceFormula.RegAlg f) (ho : Odd f.n)
    (τ : k →+* ℂ) : ∃ m : ℤ, (ArtinGalois.AutomorphicAnalyticInputs.formInfinitesimalCharacter f τ).sum = m := by
  obtain ⟨l, hl, -, hz⟩ := hr τ
  have hS : ArtinGalois.AutomorphicAnalyticInputs.HasFormInfinitesimalCharacter f τ l :=
    ⟨f.φ, Submodule.subset_span ⟨hs, f.cusp, Filter.Eventually.of_forall fun _ _ h => h⟩, f.cusp.ne, hl⟩
  have hu := (hT.conductorInfCharCompat₂ k f hs).2.1 τ
  have hex : ∃ l, ArtinGalois.AutomorphicAnalyticInputs.HasFormInfinitesimalCharacter f τ l := ⟨l, hS⟩
  have he : ArtinGalois.AutomorphicAnalyticInputs.formInfinitesimalCharacter f τ = l := by
    rw [ArtinGalois.AutomorphicAnalyticInputs.formInfinitesimalCharacter, dif_pos hex]
    exact hu.unique hex.choose_spec hS
  rw [he]
  obtain ⟨j, hj⟩ := ho
  have hmem : ∀ z ∈ l, z ∈ (Int.castAddHom ℂ).range := fun z hz' => by
    obtain ⟨m, rfl⟩ := hz z hz'
    refine ⟨m + j, ?_⟩
    simp only [Int.coe_castAddHom, hj]
    push_cast
    ring
  obtain ⟨m, hm⟩ := AddSubgroup.multiset_sum_mem _ l hmem
  exact ⟨m, by rw [← hm]; simp⟩

theorem cenfSign : ArtinGalois.AutomorphicHeckeAnalysis.CentralCharTrivialOnSigns := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.CentralCharTrivialOnSigns
  intro hT hInf k _ _ f hp hodd T
  obtain ⟨hs, hr, -⟩ := hp
  obtain ⟨g0, h0⟩ : ∃ g0, f.φ g0 ≠ 0 := Function.ne_iff.1 f.cusp.ne
  have one : ∀ w : InfinitePlace k, ∀ g, f.φ (RamanujanSelberg.blockScalarDiagonal f.n (ArtinGalois.AutomorphicHeckeAnalysis.signIdele {w}) * g) = f.φ g := by
    intro w g
    obtain ⟨m1, h1⟩ := infinitesimalCharacter_sum_int hT f hs hr hodd w.embedding
    obtain ⟨m2, h2⟩ := infinitesimalCharacter_sum_int hT f hs hr hodd (ComplexEmbedding.conjugate w.embedding)
    have b1 := pow_bound f.cusp.bdd h0 (hInf k f hs w 1)
    have b2 := pow_bound f.cusp.bdd h0 (hInf k f hs w (-1))
    rw [h1, h2, Complex.norm_exp] at b1 b2
    simp only [star_one, star_neg, one_mul, neg_mul, Complex.add_re, Complex.neg_re, Complex.intCast_re] at b1 b2
    have c1 := Real.exp_le_one_iff.1 b1
    have c2 := Real.exp_le_one_iff.1 b2
    have hsum : m2 = -m1 := by
      have d1 : (m1 : ℝ) + m2 ≤ 0 := c1
      have d2 : -(m1 : ℝ) + -(m2 : ℝ) ≤ 0 := c2
      have : ((m1 + m2 : ℤ) : ℝ) = 0 := by push_cast; linarith
      have : m1 + m2 = 0 := by exact_mod_cast this
      omega
    have e := hInf k f hs w (Real.pi * I) g
    rw [jC_dia_exp_pi_mul_I_eq_signIdele, h1, h2, hsum] at e
    rw [← mul_scalarMatrix_comm, e, show (Real.pi * I : ℂ) * (m1 : ℂ) + star ((Real.pi : ℂ) * I) * ((-m1 : ℤ) : ℂ) =
      m1 * (2 * Real.pi * I) by simp; ring, Complex.exp_int_mul_two_pi_mul_I, one_mul]
  intro g
  induction T using Finset.induction_on generalizing g with
  | empty => rw [sgn_empty, scalarGL_one₂, one_mul]
  | insert w T hw ih => rw [sgn_insert hw, scalarGL_mul₃, mul_assoc, one, ih]

end ArtinGaloisProofs.CentralCharacterTotallyReal
