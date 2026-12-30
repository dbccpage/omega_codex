import Gln.ArtinConjecture.GaloisFields.LFunctions.ExponentialIdentity.SplitCase
set_option autoImplicit false
open NumberField MeasureTheory Complex
open scoped ComplexConjugate Matrix
noncomputable section
namespace ArtinGaloisProofs.LocalFactorExponentialIdentity
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8 ArtinGalois.AutomorphicHeckeAnalysis.LocalMeanUniqueness ArtinGalois.AutomorphicHeckeAnalysis.LocalIdentityAndLimit ArtinGalois.AutomorphicHeckeAnalysis.LocalIdentityInputs ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue

section ine
variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}

open scoped Classical in
theorem inert_case (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (Tw : Tower2 k) (n R : ℕ)
    (i : ArtinGalois.PW.Fam Tw) (v : (places k).V) {m : ℕ} (π : Fin m → (base T).Form) (t : Fin m → ℝ)
    (hv : v ∉ (W0 T Tw n gc).S) (hs : ¬ (places k).split v)
    (hb : ∀ b, ∀ w ∈ ({v.1, conjOf v.1, conjOf (conjOf v.1)} : Set (RamanujanSelberg.Pl k)),
      ∀ α ∈ roots (π b).out.1 w + roots ((base T).star (π b)).out.1 w, ‖α‖ ≤ (RamanujanSelberg.q w : ℝ) ^ ((1 : ℝ) / 2 - th R))
    (g : (W0 T Tw n gc).K) (u : ℂ) (hu : |u.re| < th R / 8) :
    ratio T Tw n gc i v π t g u = LocalExponentialFactor v (DualShiftDifference (W0 T Tw n gc) π t u) *
      ArtinGalois.AutomorphicHeckeAnalysis.L6.LocalExponentialFactor₂ (W0 T Tw n gc) i v (DualShiftDifference (W0 T Tw n gc) π t u) g := by
  have hu' := abs_lt.1 hu
  have hθ : 0 < th R := by linarith [abs_nonneg u.re]
  have hθ1 : 0 < th R + u.re := by linarith
  have hθ2 : 0 < th R + -u.re := by linarith
  have hc : conjOf v.1 = v.1 := of_not_not hs
  have hq1 := q_gt v.1
  have hR1 : ∀ b, ∀ α ∈ roots (π b).out.1 v.1, ‖α‖ ≤ (RamanujanSelberg.q v.1) ^ ((1 : ℝ) / 2 - th R) := fun b α hα =>
    hb b _ (by simp) α (Multiset.mem_add.2 (Or.inl hα))
  have hS1 : ∀ b, ∀ α ∈ roots ((base T).star (π b)).out.1 (conjOf v.1), ‖α‖ ≤ (RamanujanSelberg.q v.1) ^ ((1 : ℝ) / 2 - th R) :=
    fun b α hα => by rw [← q_conjOf₂]; exact hb b _ (by simp) α (Multiset.mem_add.2 (Or.inr hα))
  set M := (g v).val.val with hMdef
  have hM : star M * M = 1 := Matrix.mem_unitaryGroup_iff'.1 (g v).val.2
  have hmem : (if (base T).split v then M.det = 1 else
      (Mᵀ * DegenerateAlternatingMatrix (W0 T Tw n gc).n * M = DegenerateAlternatingMatrix (W0 T Tw n gc).n ∧ M *ᵥ Pi.single 0 1 = Pi.single 0 1)) := (g v).2
  rw [if_neg (show ¬ (base T).split v from hs)] at hmem
  have hts : ∀ x ∈ M.charpoly.roots, ‖x‖ = 1 := fun x hx => root_norm M hM hx
  have htsi : ∀ x ∈ M.charpoly.roots.map (·⁻¹), ‖x‖ = 1 := by
    intro x hx; obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx; rw [norm_inv, hts y hy, inv_one]
  have h1 : ∀ x ∈ ({1} : Multiset ℂ), ‖x‖ = 1 := by simp
  have hN1 : ∀ b, ∃ L, HasSum (fun m : ℕ+ => psum (roots (π b).out.1 v.1) m * psum M.charpoly.roots m *
      (((RamanujanSelberg.q v.1 : ℝ) : ℂ) ^ (-(t b * I)) * ((RamanujanSelberg.q v.1 : ℝ) : ℂ) ^ (-(1 / 2 + u))) ^ (m : ℕ) / (m : ℕ)) L ∧
      pairEulerPolynomial₂ (roots (π b).out.1 v.1) M.charpoly.roots
        (((RamanujanSelberg.q v.1 : ℝ) : ℂ) ^ (-(t b * I)) * ((RamanujanSelberg.q v.1 : ℝ) : ℂ) ^ (-(1 / 2 + u))) = Complex.exp (-L) :=
    fun b => pairDeterminant_eq_exp_neg_hasSum _ _ _ _ _ _ hq1 hθ1 (hR1 b) hts (norm_cpow_neg_mul_I_mul_cpow_neg_half_add _ (by linarith) _ _)
  have hD1 : ∀ b, ∃ L, HasSum (fun m : ℕ+ => psum (roots ((base T).star (π b)).out.1 (conjOf v.1)) m *
      psum (M.charpoly.roots.map (·⁻¹)) m *
      (((RamanujanSelberg.q v.1 : ℝ) : ℂ) ^ (t b * I) * ((RamanujanSelberg.q v.1 : ℝ) : ℂ) ^ (u - 1 / 2)) ^ (m : ℕ) / (m : ℕ)) L ∧
      pairEulerPolynomial₂ (roots ((base T).star (π b)).out.1 (conjOf v.1)) (M.charpoly.roots.map (·⁻¹))
        (((RamanujanSelberg.q v.1 : ℝ) : ℂ) ^ (t b * I) * ((RamanujanSelberg.q v.1 : ℝ) : ℂ) ^ (u - 1 / 2)) = Complex.exp (-L) :=
    fun b => pairDeterminant_eq_exp_neg_hasSum _ _ _ _ _ _ hq1 hθ2 (hS1 b) htsi (norm_cpow_mul_I_mul_cpow_sub_half _ (by linarith) _ _)
  have hN1' : ∀ b, ∃ L, HasSum (fun m : ℕ+ => psum (roots (π b).out.1 v.1) m * psum ({1} : Multiset ℂ) m *
      (((RamanujanSelberg.q v.1 : ℝ) : ℂ) ^ (-(t b * I)) * ((RamanujanSelberg.q v.1 : ℝ) : ℂ) ^ (-(1 / 2 + u))) ^ (m : ℕ) / (m : ℕ)) L ∧
      pairEulerPolynomial₂ (roots (π b).out.1 v.1) {1}
        (((RamanujanSelberg.q v.1 : ℝ) : ℂ) ^ (-(t b * I)) * ((RamanujanSelberg.q v.1 : ℝ) : ℂ) ^ (-(1 / 2 + u))) = Complex.exp (-L) :=
    fun b => pairDeterminant_eq_exp_neg_hasSum _ _ _ _ _ _ hq1 hθ1 (hR1 b) h1 (norm_cpow_neg_mul_I_mul_cpow_neg_half_add _ (by linarith) _ _)
  have hD1' : ∀ b, ∃ L, HasSum (fun m : ℕ+ => psum (roots ((base T).star (π b)).out.1 (conjOf v.1)) m *
      psum ({1} : Multiset ℂ) m *
      (((RamanujanSelberg.q v.1 : ℝ) : ℂ) ^ (t b * I) * ((RamanujanSelberg.q v.1 : ℝ) : ℂ) ^ (u - 1 / 2)) ^ (m : ℕ) / (m : ℕ)) L ∧
      pairEulerPolynomial₂ (roots ((base T).star (π b)).out.1 (conjOf v.1)) {1}
        (((RamanujanSelberg.q v.1 : ℝ) : ℂ) ^ (t b * I) * ((RamanujanSelberg.q v.1 : ℝ) : ℂ) ^ (u - 1 / 2)) = Complex.exp (-L) :=
    fun b => pairDeterminant_eq_exp_neg_hasSum _ _ _ _ _ _ hq1 hθ2 (hS1 b) h1 (norm_cpow_mul_I_mul_cpow_sub_half _ (by linarith) _ _)
  choose LN hNs hNp using hN1
  choose LD hDs hDp using hD1
  choose LN' hNs' hNp' using hN1'
  choose LD' hDs' hDp' using hD1'
  have eL : ratio T Tw n gc i v π t g u = Complex.exp (∑ b, -LN b) / Complex.exp (∑ b, -LD b) := by
    rw [ratio, if_neg hs]
    show localGammaNumerator T π t v.1 M.charpoly.roots u / localGammaDenominator T π t v.1 M.charpoly.roots u = _
    unfold localGammaNumerator localGammaDenominator
    rw [prod_exp _ _ hNp, prod_exp _ _ hDp]
  set J := DualShiftDifference (W0 T Tw n gc) π t u with hJ
  have trI : ∀ m : ℕ+, (W0 T Tw n gc).tracePowerAtPrime i (pF v m) g = (M ^ (m : ℕ)).trace := by
    intro m
    have h : ¬ (base T).split (pl (pF v m)) := hs
    unfold TowerWithFamilies.tracePowerAtPrime; rw [if_neg h]; rfl
  have psts : ∀ m : ℕ, psum M.charpoly.roots m = (M ^ m).trace := psum_roots M
  have psti : ∀ m : ℕ, psum (M.charpoly.roots.map (·⁻¹)) m = (M ^ m).trace := fun m => by
    rw [psum_inv _ hts, psts, ArtinGaloisProofs.a12_wt.conj_trace_pow M hM hmem.1 hmem.2]
  have ps1 : ∀ m : ℕ, psum ({1} : Multiset ℂ) m = 1 := fun m => by simp [psum]
  have ha : HasSum (fun m : ℕ+ => J (pF v m) * (W0 T Tw n gc).tracePowerAtPrime i (pF v m) g / (Real.sqrt (deg (pF v m)) : ℂ))
      (∑ b, (LD b - LN b)) := by
    have e : (fun m : ℕ+ => J (pF v m) * (W0 T Tw n gc).tracePowerAtPrime i (pF v m) g / (Real.sqrt (deg (pF v m)) : ℂ)) =
        fun m : ℕ+ => ∑ b, (psum (roots ((base T).star (π b)).out.1 (conjOf v.1)) m *
          psum (M.charpoly.roots.map (·⁻¹)) m *
          (((RamanujanSelberg.q v.1 : ℝ) : ℂ) ^ (t b * I) * ((RamanujanSelberg.q v.1 : ℝ) : ℂ) ^ (u - 1 / 2)) ^ (m : ℕ) / (m : ℕ) -
          psum (roots (π b).out.1 v.1) m * psum M.charpoly.roots m *
          (((RamanujanSelberg.q v.1 : ℝ) : ℂ) ^ (-(t b * I)) * ((RamanujanSelberg.q v.1 : ℝ) : ℂ) ^ (-(1 / 2 + u))) ^ (m : ℕ) / (m : ℕ)) := by
      funext m
      rw [hJ, trI m]
      refine (side_term' T Tw n gc π t u (pF v m) hv _ v.1 rfl).trans ?_
      rw [psti, psts, hc]
      rfl
    rw [e]; exact hasSum_sum fun b _ => (hDs b).sub (hNs b)
  have hsum1 : Summable (fun m : ℕ+ => J (pF v m) * 1 / (Real.sqrt (deg (pF v m)) : ℂ)) := by
    have e : (fun m : ℕ+ => J (pF v m) * 1 / (Real.sqrt (deg (pF v m)) : ℂ)) =
        fun m : ℕ+ => ∑ b, (psum (roots ((base T).star (π b)).out.1 (conjOf v.1)) m *
          psum ({1} : Multiset ℂ) m *
          (((RamanujanSelberg.q v.1 : ℝ) : ℂ) ^ (t b * I) * ((RamanujanSelberg.q v.1 : ℝ) : ℂ) ^ (u - 1 / 2)) ^ (m : ℕ) / (m : ℕ) -
          psum (roots (π b).out.1 v.1) m * psum ({1} : Multiset ℂ) m *
          (((RamanujanSelberg.q v.1 : ℝ) : ℂ) ^ (-(t b * I)) * ((RamanujanSelberg.q v.1 : ℝ) : ℂ) ^ (-(1 / 2 + u))) ^ (m : ℕ) / (m : ℕ)) := by
      funext m
      rw [hJ]
      refine (side_term' T Tw n gc π t u (pF v m) hv _ v.1 rfl).trans ?_
      rw [ps1, hc]
      rfl
    rw [e]; exact (hasSum_sum fun b _ => (hDs' b).sub (hNs' b)).summable
  have hm0 : Summable (fun m : ℕ+ => mu (pF v m) * J (pF v m) / (Real.sqrt (deg (pF v m)) : ℂ)) := by
    refine Summable.of_norm_bounded (summable_norm_iff.2 hsum1) (fun m => ?_)
    unfold mu; split_ifs <;> simp <;> positivity
  have hL := hs_inert (B := (base T).toPlaces) v hs
    (fun p => J p * (W0 T Tw n gc).tracePowerAtPrime i p g / (Real.sqrt (deg p) : ℂ)) ha
  have hm := summable_fiber_of_inert (B := (base T).toPlaces) v hs (fun p => mu p * J p / (Real.sqrt (deg p) : ℂ)) hm0
  rw [eL, Aloc_mul_Vl_eq_exp _ i v J g hL hm, ← Complex.exp_sub]
  congr 1
  simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib]; ring
end ine
end ArtinGaloisProofs.LocalFactorExponentialIdentity
