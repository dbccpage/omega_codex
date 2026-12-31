import Gln.ArtinConjecture.GaloisFields.LFunctions.ExponentialIdentity.UnitaryMatrices
set_option autoImplicit false
open NumberField MeasureTheory Complex
open scoped ComplexConjugate Matrix
noncomputable section
namespace ArtinGaloisProofs.LocalFactorExponentialIdentity
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8 ArtinGalois.AutomorphicHeckeAnalysis.LocalMeanUniqueness ArtinGalois.AutomorphicHeckeAnalysis.LocalIdentityAndLimit ArtinGalois.AutomorphicHeckeAnalysis.LocalIdentityInputs ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue

section w
variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}

omit [IsCMField k] in
theorem q_gt (w : RamanujanSelberg.Pl k) : 1 < RamanujanSelberg.q w := by
  unfold RamanujanSelberg.q; exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm w
theorem q_conjOf₂ (w : RamanujanSelberg.Pl k) : RamanujanSelberg.q (conjOf w) = RamanujanSelberg.q w := by
  unfold RamanujanSelberg.q; rw [ArtinGaloisProofs.g1true.absNorm_conjOf]

theorem placeOf_primePower (v : (places k).V) (m : ℕ+) : wOf (pF v m) = v.1 := rfl
theorem wOf_pT (v : (places k).V) (hs : (places k).split v) (m : ℕ+) : wOf (pT v hs m) = conjOf v.1 := rfl

theorem side_term' (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) {m : ℕ}
    (π : Fin m → (base T).Form) (t : Fin m → ℝ) (u : ℂ) (p : (base T).P) (hp : pl p ∉ (W0 T Tw n gc).S) (tr : ℂ)
    (w : RamanujanSelberg.Pl k) (hw : wOf p = w) :
    DualShiftDifference (W0 T Tw n gc) π t u p * tr / (Real.sqrt (deg p) : ℂ) =
      ∑ b, (psum (roots ((base T).star (π b)).out.1 w) (deg p) * tr *
          (((RamanujanSelberg.q w : ℝ) : ℂ) ^ (t b * I) * ((RamanujanSelberg.q w : ℝ) : ℂ) ^ (u - 1 / 2)) ^ (deg p) / (deg p : ℕ) -
        psum (roots (π b).out.1 w) (deg p) * tr *
          (((RamanujanSelberg.q w : ℝ) : ℂ) ^ (-(t b * I)) * ((RamanujanSelberg.q w : ℝ) : ℂ) ^ (-(1 / 2 + u))) ^ (deg p) / (deg p : ℕ)) := by
  rw [← hw]; exact side_term T Tw n gc π t u p hp tr

theorem pairDeterminant_eq_exp_neg_hasSum (A Ts : Multiset ℂ) (X : ℂ) (q θ r : ℝ) (hq : 1 < q) (hθr : 0 < θ + r)
    (hA : ∀ α ∈ A, ‖α‖ ≤ q ^ ((1:ℝ)/2 - θ)) (hT : ∀ x ∈ Ts, ‖x‖ = 1) (hX : ‖X‖ = q ^ (-(1/2:ℝ) - r)) :
    ∃ L, HasSum (fun m : ℕ+ => psum A m * psum Ts m * X ^ (m : ℕ) / (m : ℕ)) L ∧ pairEulerPolynomial₂ A Ts X = Complex.exp (-L) :=
  log_pdet_eq_exp_neg_psum_series A Ts X fun α hα x hx => norm_mul_mul_lt_one_of_exponent_bound hq hθr (hA α hα) (hT x hx) hX

theorem prod_exp {m : ℕ} (f : Fin m → ℂ) (L : Fin m → ℂ) (h : ∀ b, f b = Complex.exp (-L b)) :
    ∏ b, f b = Complex.exp (∑ b, -L b) := by
  rw [Complex.exp_sum]; exact Finset.prod_congr rfl fun b _ => h b

end w
section sp
variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}

theorem split_case (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (Tw : Tower2 k) (n R : ℕ)
    (i : ArtinGalois.PW.Fam Tw) (v : (places k).V) {m : ℕ} (π : Fin m → (base T).Form) (t : Fin m → ℝ)
    (hv : v ∉ (W0 T Tw n gc).S) (hs : (places k).split v)
    (hb : ∀ b, ∀ w ∈ ({v.1, conjOf v.1, conjOf (conjOf v.1)} : Set (RamanujanSelberg.Pl k)),
      ∀ α ∈ roots (π b).out.1 w + roots ((base T).star (π b)).out.1 w, ‖α‖ ≤ (RamanujanSelberg.q w : ℝ) ^ ((1 : ℝ) / 2 - th R))
    (g : (W0 T Tw n gc).K) (u : ℂ) (hu : |u.re| < th R / 8) :
    ratio T Tw n gc i v π t g u = LocalExponentialFactor v (DualShiftDifference (W0 T Tw n gc) π t u) *
      ArtinGalois.AutomorphicHeckeAnalysis.L6.LocalExponentialFactor₂ (W0 T Tw n gc) i v (DualShiftDifference (W0 T Tw n gc) π t u) g := by
  have hu' := abs_lt.1 hu
  have hθ : 0 < th R := by linarith [abs_nonneg u.re]
  have hθ1 : 0 < th R + u.re := by linarith
  have hθ2 : 0 < th R + -u.re := by linarith
  have hq1 := q_gt v.1
  have hq2 := q_gt (conjOf v.1)
  have hqc : RamanujanSelberg.q (conjOf (conjOf v.1)) = RamanujanSelberg.q (conjOf v.1) := by rw [q_conjOf₂, q_conjOf₂]
  have hR1 : ∀ b, ∀ α ∈ roots (π b).out.1 v.1, ‖α‖ ≤ (RamanujanSelberg.q v.1) ^ ((1 : ℝ) / 2 - th R) := fun b α hα =>
    hb b _ (by simp) α (Multiset.mem_add.2 (Or.inl hα))
  have hR2 : ∀ b, ∀ α ∈ roots (π b).out.1 (conjOf v.1), ‖α‖ ≤ (RamanujanSelberg.q (conjOf v.1)) ^ ((1 : ℝ) / 2 - th R) :=
    fun b α hα => hb b _ (by simp) α (Multiset.mem_add.2 (Or.inl hα))
  have hS1 : ∀ b, ∀ α ∈ roots ((base T).star (π b)).out.1 (conjOf v.1), ‖α‖ ≤ (RamanujanSelberg.q v.1) ^ ((1 : ℝ) / 2 - th R) :=
    fun b α hα => by rw [← q_conjOf₂]; exact hb b _ (by simp) α (Multiset.mem_add.2 (Or.inr hα))
  have hS2 : ∀ b, ∀ α ∈ roots ((base T).star (π b)).out.1 (conjOf (conjOf v.1)),
      ‖α‖ ≤ (RamanujanSelberg.q (conjOf v.1)) ^ ((1 : ℝ) / 2 - th R) :=
    fun b α hα => by rw [← hqc]; exact hb b _ (by simp) α (Multiset.mem_add.2 (Or.inr hα))
  set Z := ((W0 T Tw n gc).ζ i v : ℂ) • (g v).val.val with hZdef
  have hZ : star Z * Z = 1 := unit_smul _ _ (Matrix.mem_unitaryGroup_iff'.1 (g v).val.2)
  have hZb := unit_map Z hZ
  have hts : ∀ x ∈ Z.charpoly.roots, ‖x‖ = 1 := fun x hx => root_norm Z hZ hx
  have htb : ∀ x ∈ (Z.map (starRingEnd ℂ)).charpoly.roots, ‖x‖ = 1 := fun x hx => root_norm _ hZb hx
  have htsi : ∀ x ∈ Z.charpoly.roots.map (·⁻¹), ‖x‖ = 1 := by
    intro x hx; obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx; rw [norm_inv, hts y hy, inv_one]
  have htbi : ∀ x ∈ (Z.map (starRingEnd ℂ)).charpoly.roots.map (·⁻¹), ‖x‖ = 1 := by
    intro x hx; obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx; rw [norm_inv, htb y hy, inv_one]
  have hN1 : ∀ b, ∃ L, HasSum (fun m : ℕ+ => psum (roots (π b).out.1 v.1) m * psum Z.charpoly.roots m *
      (((RamanujanSelberg.q v.1 : ℝ) : ℂ) ^ (-(t b * I)) * ((RamanujanSelberg.q v.1 : ℝ) : ℂ) ^ (-(1 / 2 + u))) ^ (m : ℕ) / (m : ℕ)) L ∧
      pairEulerPolynomial₂ (roots (π b).out.1 v.1) Z.charpoly.roots
        (((RamanujanSelberg.q v.1 : ℝ) : ℂ) ^ (-(t b * I)) * ((RamanujanSelberg.q v.1 : ℝ) : ℂ) ^ (-(1 / 2 + u))) = Complex.exp (-L) :=
    fun b => pairDeterminant_eq_exp_neg_hasSum _ _ _ _ _ _ hq1 hθ1 (hR1 b) hts (norm_cpow_neg_mul_I_mul_cpow_neg_half_add _ (by linarith) _ _)
  have hN2 : ∀ b, ∃ L, HasSum (fun m : ℕ+ => psum (roots (π b).out.1 (conjOf v.1)) m *
      psum (Z.map (starRingEnd ℂ)).charpoly.roots m *
      (((RamanujanSelberg.q (conjOf v.1) : ℝ) : ℂ) ^ (-(t b * I)) * ((RamanujanSelberg.q (conjOf v.1) : ℝ) : ℂ) ^ (-(1 / 2 + u))) ^ (m : ℕ) /
        (m : ℕ)) L ∧
      pairEulerPolynomial₂ (roots (π b).out.1 (conjOf v.1)) (Z.map (starRingEnd ℂ)).charpoly.roots
        (((RamanujanSelberg.q (conjOf v.1) : ℝ) : ℂ) ^ (-(t b * I)) * ((RamanujanSelberg.q (conjOf v.1) : ℝ) : ℂ) ^ (-(1 / 2 + u))) =
        Complex.exp (-L) :=
    fun b => pairDeterminant_eq_exp_neg_hasSum _ _ _ _ _ _ hq2 hθ1 (hR2 b) htb (norm_cpow_neg_mul_I_mul_cpow_neg_half_add _ (by linarith) _ _)
  have hD1 : ∀ b, ∃ L, HasSum (fun m : ℕ+ => psum (roots ((base T).star (π b)).out.1 (conjOf v.1)) m *
      psum (Z.charpoly.roots.map (·⁻¹)) m *
      (((RamanujanSelberg.q v.1 : ℝ) : ℂ) ^ (t b * I) * ((RamanujanSelberg.q v.1 : ℝ) : ℂ) ^ (u - 1 / 2)) ^ (m : ℕ) / (m : ℕ)) L ∧
      pairEulerPolynomial₂ (roots ((base T).star (π b)).out.1 (conjOf v.1)) (Z.charpoly.roots.map (·⁻¹))
        (((RamanujanSelberg.q v.1 : ℝ) : ℂ) ^ (t b * I) * ((RamanujanSelberg.q v.1 : ℝ) : ℂ) ^ (u - 1 / 2)) = Complex.exp (-L) :=
    fun b => pairDeterminant_eq_exp_neg_hasSum _ _ _ _ _ _ hq1 hθ2 (hS1 b) htsi (norm_cpow_mul_I_mul_cpow_sub_half _ (by linarith) _ _)
  have hD2 : ∀ b, ∃ L, HasSum (fun m : ℕ+ => psum (roots ((base T).star (π b)).out.1 (conjOf (conjOf v.1))) m *
      psum ((Z.map (starRingEnd ℂ)).charpoly.roots.map (·⁻¹)) m *
      (((RamanujanSelberg.q (conjOf v.1) : ℝ) : ℂ) ^ (t b * I) * ((RamanujanSelberg.q (conjOf v.1) : ℝ) : ℂ) ^ (u - 1 / 2)) ^ (m : ℕ) /
        (m : ℕ)) L ∧
      pairEulerPolynomial₂ (roots ((base T).star (π b)).out.1 (conjOf (conjOf v.1))) ((Z.map (starRingEnd ℂ)).charpoly.roots.map (·⁻¹))
        (((RamanujanSelberg.q (conjOf v.1) : ℝ) : ℂ) ^ (t b * I) * ((RamanujanSelberg.q (conjOf v.1) : ℝ) : ℂ) ^ (u - 1 / 2)) =
        Complex.exp (-L) :=
    fun b => pairDeterminant_eq_exp_neg_hasSum _ _ _ _ _ _ hq2 hθ2 (hS2 b) htbi (norm_cpow_mul_I_mul_cpow_sub_half _ (by linarith) _ _)
  choose LN1 hN1s hN1p using hN1
  choose LN2 hN2s hN2p using hN2
  choose LD1 hD1s hD1p using hD1
  choose LD2 hD2s hD2p using hD2
  have eL : ratio T Tw n gc i v π t g u = Complex.exp (∑ b, -LN1 b) * Complex.exp (∑ b, -LN2 b) /
      (Complex.exp (∑ b, -LD1 b) * Complex.exp (∑ b, -LD2 b)) := by
    rw [ratio, if_pos hs]
    show localGammaNumerator T π t v.1 Z.charpoly.roots u * localGammaNumerator T π t (conjOf v.1) (Z.map (starRingEnd ℂ)).charpoly.roots u /
      (localGammaDenominator T π t v.1 Z.charpoly.roots u * localGammaDenominator T π t (conjOf v.1) (Z.map (starRingEnd ℂ)).charpoly.roots u) = _
    unfold localGammaNumerator localGammaDenominator
    rw [prod_exp _ _ hN1p, prod_exp _ _ hN2p, prod_exp _ _ hD1p, prod_exp _ _ hD2p]
  set J := DualShiftDifference (W0 T Tw n gc) π t u with hJ
  have trF : ∀ m : ℕ+, (W0 T Tw n gc).tracePowerAtPrime i (pF v m) g = (Z ^ (m : ℕ)).trace := by
    intro m
    have h : (base T).split (pl (pF v m)) := hs
    unfold TowerWithFamilies.tracePowerAtPrime; rw [if_pos h]; rfl
  have trT : ∀ m : ℕ+, (W0 T Tw n gc).tracePowerAtPrime i (pT v hs m) g = conj (Z ^ (m : ℕ)).trace := by
    intro m
    have h : (base T).split (pl (pT v hs m)) := hs
    unfold TowerWithFamilies.tracePowerAtPrime; rw [if_pos h]; rfl
  have psts : ∀ m : ℕ, psum Z.charpoly.roots m = (Z ^ m).trace := psum_roots Z
  have pstb : ∀ m : ℕ, psum (Z.map (starRingEnd ℂ)).charpoly.roots m = conj (Z ^ m).trace := psum_conj Z
  have psti : ∀ m : ℕ, psum (Z.charpoly.roots.map (·⁻¹)) m = conj (Z ^ m).trace := fun m => by
    rw [psum_inv _ hts, psts]
  have pstbi : ∀ m : ℕ, psum ((Z.map (starRingEnd ℂ)).charpoly.roots.map (·⁻¹)) m = (Z ^ m).trace := fun m => by
    rw [psum_inv _ htb, pstb, Complex.conj_conj]
  have ha : HasSum (fun m : ℕ+ => J (pF v m) * (W0 T Tw n gc).tracePowerAtPrime i (pF v m) g / (Real.sqrt (deg (pF v m)) : ℂ))
      (∑ b, (LD2 b - LN1 b)) := by
    have e : (fun m : ℕ+ => J (pF v m) * (W0 T Tw n gc).tracePowerAtPrime i (pF v m) g / (Real.sqrt (deg (pF v m)) : ℂ)) =
        fun m : ℕ+ => ∑ b, (psum (roots ((base T).star (π b)).out.1 (conjOf (conjOf v.1))) m *
          psum ((Z.map (starRingEnd ℂ)).charpoly.roots.map (·⁻¹)) m *
          (((RamanujanSelberg.q (conjOf v.1) : ℝ) : ℂ) ^ (t b * I) * ((RamanujanSelberg.q (conjOf v.1) : ℝ) : ℂ) ^ (u - 1 / 2)) ^ (m : ℕ) /
            (m : ℕ) -
          psum (roots (π b).out.1 v.1) m * psum Z.charpoly.roots m *
          (((RamanujanSelberg.q v.1 : ℝ) : ℂ) ^ (-(t b * I)) * ((RamanujanSelberg.q v.1 : ℝ) : ℂ) ^ (-(1 / 2 + u))) ^ (m : ℕ) / (m : ℕ)) := by
      funext m
      rw [hJ, trF m]
      refine (side_term' T Tw n gc π t u (pF v m) hv _ v.1 rfl).trans ?_
      rw [pstbi, psts, ArtinGaloisProofs.g1true.conjOf_conjOf]
      simp only [q_conjOf₂]
      rfl
    rw [e]; exact hasSum_sum fun b _ => (hD2s b).sub (hN1s b)
  have hb' : HasSum (fun m : ℕ+ => J (pT v hs m) * (W0 T Tw n gc).tracePowerAtPrime i (pT v hs m) g /
      (Real.sqrt (deg (pT v hs m)) : ℂ)) (∑ b, (LD1 b - LN2 b)) := by
    have e : (fun m : ℕ+ => J (pT v hs m) * (W0 T Tw n gc).tracePowerAtPrime i (pT v hs m) g / (Real.sqrt (deg (pT v hs m)) : ℂ)) =
        fun m : ℕ+ => ∑ b, (psum (roots ((base T).star (π b)).out.1 (conjOf v.1)) m *
          psum (Z.charpoly.roots.map (·⁻¹)) m *
          (((RamanujanSelberg.q v.1 : ℝ) : ℂ) ^ (t b * I) * ((RamanujanSelberg.q v.1 : ℝ) : ℂ) ^ (u - 1 / 2)) ^ (m : ℕ) / (m : ℕ) -
          psum (roots (π b).out.1 (conjOf v.1)) m * psum (Z.map (starRingEnd ℂ)).charpoly.roots m *
          (((RamanujanSelberg.q (conjOf v.1) : ℝ) : ℂ) ^ (-(t b * I)) * ((RamanujanSelberg.q (conjOf v.1) : ℝ) : ℂ) ^ (-(1 / 2 + u))) ^ (m : ℕ) /
            (m : ℕ)) := by
      funext m
      rw [hJ, trT m]
      refine (side_term' T Tw n gc π t u (pT v hs m) hv _ (conjOf v.1) rfl).trans ?_
      rw [psti, pstb]
      simp only [q_conjOf₂]
      rfl
    rw [e]; exact hasSum_sum fun b _ => (hD1s b).sub (hN2s b)
  have hL := hs_split (B := (base T).toPlaces) v hs (fun p => J p * (W0 T Tw n gc).tracePowerAtPrime i p g / (Real.sqrt (deg p) : ℂ))
    ha hb'
  have hm : Summable (fun p : {p : (base T).P // pl p = v} => mu p.1 * J p.1 / (Real.sqrt (deg p.1) : ℂ)) := by
    have h0 : ∀ p : {p : (base T).P // pl p = v}, mu p.1 = 0 := by
      intro p; unfold mu; rw [if_neg]; rintro ⟨h1, -⟩; exact h1 (by rw [p.2]; exact hs)
    simp only [h0, zero_mul, zero_div]; exact summable_zero
  rw [eL, Aloc_mul_Vl_eq_exp _ i v J g hL hm, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_sub]
  congr 1
  simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib]; ring
end sp

end ArtinGaloisProofs.LocalFactorExponentialIdentity
