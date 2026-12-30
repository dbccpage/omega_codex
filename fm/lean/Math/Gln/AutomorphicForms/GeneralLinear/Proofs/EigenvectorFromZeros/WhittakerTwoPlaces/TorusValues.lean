import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.WhittakerTwoPlaces.OperatorLinearity

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerTwoPlaces
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.Proofs₂.BandIdentitySeriesBounds

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem blockEmbed_scalar_eq_diagonal {R : Type} [CommRing R] (M : MatApi R (m + 1)) (z : Rˣ) :
    up m.le_succ (blockScalarDiagonal m z : GL (Fin m) R) = dg (fun i : Fin (m + 1) => if i.val < m then z else 1) := by
  rw [← (M.dg).2.2.1 m z]
  apply Units.ext
  refine Matrix.ext fun i j => ?_
  rw [(M.up m m.le_succ _).2.2.2.2]
  show _ = (diagonal fun a : Fin (m + 1) => if a.val < m then (z : R) else 1) i j
  by_cases e : i.val < m ∧ j.val < m
  · rw [dif_pos e]
    show (diagonal fun a : Fin m => if a.val < m then (z : R) else 1) ⟨i, e.1⟩ ⟨j, e.2⟩ = _
    by_cases hij : i = j
    · subst hij; rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
    · rw [Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ (fun h => hij (Fin.ext (by simpa using congrArg Fin.val h)))]
  · rw [dif_neg e]
    by_cases hij : i = j
    · subst hij; rw [if_pos rfl, Matrix.diagonal_apply_eq, if_neg (fun h => e ⟨h, h⟩)]
    · rw [if_neg hij, Matrix.diagonal_apply_ne _ hij]

theorem diagonal_pow₂ {R : Type} [CommRing R] {n : ℕ} (M : MatApi R n) (t : Fin n → Rˣ) (N : ℕ) : (dg t) ^ N = dg (t ^ N) := by
  induction N with
  | zero => rw [pow_zero, pow_zero]; exact GeneralLinearForms.Proofs₂.EulerProductOnePlace.diagonalGL_fun_one₂.symm
  | succ N ih => rw [pow_succ, pow_succ, ih, M.dg.1]

theorem partialScalar_inv₃ {R : Type} [CommRing R] {n : ℕ} (i : ℕ) (z : Rˣ) : (blockScalarDiagonal i z⁻¹ : GL (Fin n) R) = (blockScalarDiagonal i z)⁻¹ := Units.ext rfl

theorem adelicBlockEmbed_localEmbed_eq (hc : AdelicGLComponentProperties k (m + 1)) (hc' : AdelicGLComponentProperties k m) (u : Pl k) (x : GL (Fin m) (u.adicCompletion k)) : uh (finitePlaceEmbedding u x : G k m) = finitePlaceEmbedding u (up m.le_succ x) := by
  refine hc.ext _ _ (by rw [archComponent_adelicBlockEmbed, (hc'.jF u x).1, map_one, (hc.jF u _).1]) fun w => ?_
  rw [localComponent_adelicBlockEmbed₂]
  by_cases hw : w = u
  · subst hw; rw [(hc'.jF w x).2.1, (hc.jF w _).2.1]
  · rw [(hc'.jF u x).2.2 w hw, map_one, (hc.jF u _).2.2 w hw]

variable [AdeleTopologyProperties k]

theorem whittakerCoeff_polynomialOperator (hcoL : RecurrencesAndSeparation.CoefficientTranslationLinearity) (c : k) (u₁ : Pl k) (ϖ₁ : (u₁.adicCompletion k)ˣ) (Q : ℂ[X]) (F : G k (m + 1) → ℂ) (hF : Continuous F) (g : G k (m + 1)) :
    co c 0 (opQ u₁ ϖ₁ Q F) g = ∑ j ∈ Q.support, Q.coeff j * co c 0 F (g * uh (finitePlaceEmbedding u₁ (blockScalarDiagonal m ϖ₁⁻¹ ^ j))) := by
  have e : opQ u₁ ϖ₁ Q F = act (∑ j ∈ Q.support, Finsupp.single (uh (finitePlaceEmbedding u₁ (blockScalarDiagonal m ϖ₁⁻¹ ^ j)) : G k (m + 1)) (Q.coeff j)) F :=
    funext fun x => by rw [act_sum]; unfold opQ; rw [Polynomial.sum_def]
  rw [e, hcoL k (m + 1) c 0 _ F hF, act_sum]

section
variable {c : k} {S T : Finset (Pl k)} {u₀ : Pl k} {δ ϖ₀ : (u₀.adicCompletion k)ˣ} {M : (Ad k)ˣ} {a : Sys k} {Θ Θβ : G k (m + 1) → ℂ} {aw : G k m → ℂ}

theorem TT_zero (hk : AdelicBasicFacts) (hC : EisensteinSums.MirabolicCoefficientProperties) (V : PrescribedWeightTypedVector c S T u₀ δ ϖ₀ M a Θ Θβ aw) {u u' : Pl k} (hu : u ∈ T) (hu' : u' ∈ T) (hne : u ≠ u')
    (ϖ : (u.adicCompletion k)ˣ) (ϖ' : (u'.adicCompletion k)ˣ) (hϖ : Unif u ϖ) (hϖ' : Unif u' ϖ') {y₀ : G k (m + 1)} (hy : y₀ ∈ CentreMirabolicLocus S) (h0 : gv u y₀ = 1) (h0' : gv u' y₀ = 1) :
    TT c u u' ϖ ϖ' y₀ Θ = fun x => d0 x.1 * d0 x.2 * co c 0 Θ y₀ := by
  funext ⟨x1, x2⟩
  unfold TT
  simp only
  by_cases h1 : x1 = 0
  · subst h1
    rw [uniformiserPower_zero_eq_one, mul_one]
    by_cases h2 : x2 = 0
    · subst h2; rw [uniformiserPower_zero_eq_one, mul_one]; simp [pz, d0]
    · rw [whittakerCoeff_uniformiserPower_eq_zero hk hC V hu' ϖ' hϖ' hy h0' x2 h2]; simp [d0, h2]
  · have hy' : y₀ * pw u' ϖ' x2 ∈ CentreMirabolicLocus S := mul_adelicBlockEmbed_mem_centreMirabolicSet hk.mat hy _
    rw [whittakerCoeff_uniformiserPower_eq_zero hk hC V hu ϖ hϖ hy' (by rw [map_mul, h0, localComponent_pw_eq_one_of_ne hk.cmp hne, mul_one]) x1 h1]; simp [d0, h1]

theorem key [IsTotallyReal k] (hk : AdelicBasicFacts) (hC : EisensteinSums.MirabolicCoefficientProperties) (hcoL : RecurrencesAndSeparation.CoefficientTranslationLinearity) (hpeR : HeckePolynomialsAreTranslateSums) (hepR : HeckeSumsFiniteRepresentatives) (hepW : HeckeSumOnWhittakerFunction) (V : PrescribedWeightTypedVector c S T u₀ δ ϖ₀ M a Θ Θβ aw)
    {u u' : Pl k} (hu : u ∈ T) (hu' : u' ∈ T) (hne : u ≠ u') (ϖ : (u.adicCompletion k)ˣ) (ϖ' : (u'.adicCompletion k)ˣ) (hϖ : Unif u ϖ) (hϖ' : Unif u' ϖ')
    (P : MvPolynomial (Fin m ⊕ Fin m) ℂ) {y₀ : G k (m + 1)} (hy : y₀ ∈ CentreMirabolicLocus S) (h0 : gv u y₀ = 1) (h0' : gv u' y₀ = 1) (l : (Fin m → ℤ) × (Fin m → ℤ)) :
    TT c u u' ϖ ϖ' y₀ (op2 u u' ϖ ϖ' P Θ) l =
      peL (L2 m) (Sum.elim (fun i : Fin m => EsL (i.val + 1)) fun i : Fin m => EsR (i.val + 1)) P (fun x => d0 x.1 * d0 x.2) l * co c 0 Θ y₀ := by
  obtain ⟨r, hr, -⟩ := V.mg
  have h1 := hk.co1 k (m + 1) c
  have hΘ : Cls u u' Θ := ⟨hr.1, V.inv, V.kH u hu, V.kH u' hu'⟩
  have cp : ∀ P' : MvPolynomial (Fin m ⊕ Fin m) ℂ, co c 0 (peL (L2 m) (Sum.elim (fun i : Fin m => ep u ϖ (i.val + 1)) fun i : Fin m => ep u' ϖ' (i.val + 1)) P' Θ) =
      peL (L2 m) (Sum.elim (fun i : Fin m => ep u ϖ (i.val + 1)) fun i : Fin m => ep u' ϖ' (i.val + 1)) P' (co c 0 Θ) := by
    intro P'
    obtain ⟨μ, -, H⟩ := (hpeR k m u u' ϖ ϖ' hϖ hϖ' hne).2 P'
    rw [(H Θ hΘ.2.2.1 hΘ.2.2.2).2.2, hcoL k (m + 1) c 0 μ Θ hr.1, (H (co c 0 Θ) (blockCompact_invariant_whittakerCoeff h1 hΘ.2.2.1) (blockCompact_invariant_whittakerCoeff h1 hΘ.2.2.2)).2.2]
  have cf : ∀ n : (Fin m ⊕ Fin m) →₀ ℕ, (L2 m).foldr (fun i G => (Sum.elim (fun i : Fin m => ep u ϖ (i.val + 1)) (fun i : Fin m => ep u' ϖ' (i.val + 1)) i)^[n i] G) (co c 0 Θ) =
      co c 0 ((L2 m).foldr (fun i G => (Sum.elim (fun i : Fin m => ep u ϖ (i.val + 1)) (fun i : Fin m => ep u' ϖ' (i.val + 1)) i)^[n i] G) Θ) := by
    intro n; rw [← polynomialOperator_monomial_eq_foldr, ← polynomialOperator_monomial_eq_foldr, cp]
  have uu : IsUnramifiedCharacterOff c {u}ᶜ := unramified_compl_singleton_of_notMem V.un (fun h => h.2 hu)
  have uu' : IsUnramifiedCharacterOff c {u'}ᶜ := unramified_compl_singleton_of_notMem V.un (fun h => h.2 hu')
  have A := fun n : (Fin m ⊕ Fin m) →₀ ℕ => (fold_T (Cls u u') (TT c u u' ϖ ϖ' y₀) _ _
    (fun i F hF => twoPlaceTorusValues_elementaryHecke hk.cmp hepR hepW hne c ϖ ϖ' hϖ hϖ' uu uu' y₀ h0 h0' i F hF) (L2 m) n Θ hΘ).2
  have B := fun n : (Fin m ⊕ Fin m) →₀ ℕ => (fold_T (fun _ => True) (fun (s : (Fin m → ℤ) × (Fin m → ℤ) → ℂ) x => s x * co c 0 Θ y₀) _ _
    (fun i s _ => ⟨trivial, E_mul (co c 0 Θ y₀) i s⟩) (L2 m) n (fun x => d0 x.1 * d0 x.2) trivial).2
  show co c 0 (peL (L2 m) (Sum.elim (fun i : Fin m => ep u ϖ (i.val + 1)) fun i : Fin m => ep u' ϖ' (i.val + 1)) P Θ) (y₀ * pw u' ϖ' l.2 * pw u ϖ l.1) * pz u l.1 * pz u' l.2 = _
  rw [cp P]
  unfold peL
  rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [cf n]
  have h3 := congrFun (A n) l
  rw [TT_zero hk hC V hu hu' hne ϖ ϖ' hϖ hϖ' hy h0 h0', ← B n] at h3
  simp only [TT] at h3
  linear_combination (P.coeff n) * h3
end

end GeneralLinearForms.Proofs₂.WhittakerTwoPlaces
