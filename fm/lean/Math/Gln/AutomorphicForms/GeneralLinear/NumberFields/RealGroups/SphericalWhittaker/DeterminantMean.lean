import Gln.AutomorphicForms.GeneralLinear.NumberFields.RealGroups.SphericalWhittaker.OrthogonalMeans

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate Topology

noncomputable section
namespace GeneralLinearForms.Least
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.GodementJacquet GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.Main.Top
open GeneralLinearForms.ClassicalForms
namespace Mean
variable {n k : ℕ} {ν : Measure (GL (Fin n) ℝ)} (y : Fin k → Fin n → ℝ)

def D (o : GL (Fin n) ℝ) : AlternatingMap ℝ (Fin n → ℝ) ℝ (Fin k) :=
  detRowAlternating.compLinearMap (LinearMap.pi fun b => (dotProductBilin ℝ ℝ).flip (o.val *ᵥ y b))
theorem D_eq (o x) : (Matrix.of fun a b => x a ⬝ᵥ o.val *ᵥ y b).det = D y o x := rfl
theorem D_cont (x) : Continuous fun o => (D y o x : ℂ) := by
  have : Continuous fun o : GL (Fin n) ℝ => o.val := Units.continuous_val
  simp only [← D_eq, det_apply', of_apply]
  fun_prop
theorem D_rot {κ} (h : IsUnitaryGL κ) (o x) : D y (κ * o) (fun a => κ.val *ᵥ x a) = D y o x := by
  simp only [← D_eq, Units.val_mul, ← mulVec_mulVec, dotProduct_mulVec _ κ.val, vecMul_mulVec, ← Proj.inv_val h, Units.inv_mul, vecMul_one]

variable {y}
theorem bdd (hν : NuK ν) {w : GL (Fin n) ℝ → ℂ} (hw : Continuous w) : ∃ B, ∀ᵐ o ∂ν, ‖w o‖ ≤ B :=
  ((s_JacquetFunctionals_St_k2 ℝ n).1.exists_bound_of_continuousOn hw.continuousOn).imp fun _ h => hν.2.1.mono h
theorem intg (hν : NuK ν) {w : GL (Fin n) ℝ → ℂ} (hw : Continuous w) : Integrable w ν :=
  have := hν.1
  (bdd hν hw).elim fun B => .of_bound hw.aestronglyMeasurable B

variable {H : Type} [Group H] {j : GL (Fin n) ℝ →* H} {ξ : H → ℂ} in
theorem fam (hν : NuK ν) (hξ : ∀ g, Continuous fun o => ξ (g * j o)) : ∃ S : Fam H n k, IsFam j S ∧ ∀ x, S x = mean ν j y ξ x := by
  refine ⟨⟨⟨mean ν j y ξ, fun x i a b => funext fun g => ?_, fun x i c a => funext fun g => ?_⟩, fun x a b h hab => funext fun g => ?_⟩, fun κ x g hκ => ?_, fun _ => rfl⟩
  · simp only [mean, D_eq, AlternatingMap.map_update_add, ofReal_add, add_mul, Pi.add_apply]
    exact integral_add (intg hν ((D_cont y _).mul (hξ g))) (intg hν ((D_cont y _).mul (hξ g)))
  · simp only [mean, D_eq, AlternatingMap.map_update_smul, smul_eq_mul, ofReal_mul, mul_assoc, integral_const_mul, Pi.smul_apply, real_smul]
  · simp [mean, D_eq, (D y _).map_eq_zero_of_eq x h hab]
  · have e := (Homeomorph.mulLeft κ).measurableEmbedding.integral_map (μ := ν) fun o => (D y o fun a => κ.val *ᵥ x a) * ξ (g * j o)
    rw [show ν.map (Homeomorph.mulLeft κ) = ν from (hν.2.2 κ hκ).1] at e
    simp only [Homeomorph.coe_mulLeft, D_rot y hκ, map_mul, ← mul_assoc] at e
    exact e.symm

theorem expand {M : Type} [AddCommGroup M] [Module ℝ M] (Ψ : AlternatingMap ℝ (Fin n → ℝ) M (Fin k)) (o) :
    ∑ I : Fin k → Fin n, D y o (fun a => Pi.single (I a) 1) • Ψ (fun a => Pi.single (I a) 1) = (k.factorial : ℝ) • Ψ fun b => o.val *ᵥ y b := by
  have h : ∀ v : Fin k → Fin n → ℝ, ∑ I : Fin k → Fin n, (∏ a, v a (I a)) • Ψ (fun a => Pi.single (I a) 1) = Ψ v := fun v => by
    simp only [← Ψ.map_smul_univ]
    refine (Ψ.toMultilinearMap.map_sum fun a i => v a i • Pi.single i (1 : ℝ)).symm.trans (congrArg Ψ (funext fun a => funext fun i => ?_))
    simp [Pi.single_apply]
  have d : ∀ I : Fin k → Fin n, D y o (fun a => Pi.single (I a) 1) = ∑ σ : Equiv.Perm (Fin k), ((σ.sign : ℤ) : ℝ) * ∏ a, (o.val *ᵥ y (σ a)) (I a) := fun I => by
    rw [← D_eq, ← det_transpose, det_apply']
    simp only [single_one_dotProduct, transpose_apply, of_apply]
  simp only [d, Finset.sum_smul, mul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.smul_sum, fun σ : Equiv.Perm (Fin k) => h fun a => o.val *ᵥ y (σ a)]
  rw [Finset.sum_congr rfl fun σ _ => show _ = Ψ fun b => o.val *ᵥ y b by
    rw [show Ψ (fun a => o.val *ᵥ y (σ a)) = _ from Ψ.map_perm (fun b => o.val *ᵥ y b) σ]
    rcases Int.units_eq_one_or σ.sign with h | h <;> simp [h]]
  simp [Fintype.card_perm, Nat.cast_smul_eq_nsmul]

variable [AdeleTopologyProperties ℚ] {m : ℕ} {F : Newforms.CuspEigenformOfRank ℚ m} {ξ ψ : G ℚ (m + 1) → ℂ}
theorem continuous_cuspidal_bounded_of_mem (h : F.V ξ) : Continuous ξ ∧ IsCuspidalFunction₂ ξ ∧ ∃ C, ∀ g, ‖ξ g‖ ≤ C := by
  rcases h with rfl | h
  · exact ⟨continuous_const, ⟨fun _ _ _ => rfl, fun _ _ _ _ => by simp [avg]⟩, 0, by simp⟩
  · exact ⟨h.1.cont, (adelicAnalysis_cusp_holds ℚ _ _).1 h.1, h.1.bdd⟩
theorem formsInner_rightTranslate (h : F.V ξ) (h' : F.V ψ) (x) : ip (fun g => ξ (g * x)) (fun g => ψ (g * x)) = ip ξ ψ := by
  rcases h with rfl | h
  · simp [ip]
  rcases h' with rfl | h'
  · simp [ip]
  simpa using (s_ClassAdmissibility_St_ipT ℚ F.f _ _ h (s_ClassAdmissibility_St_clX ℚ F.f _ x h')).2.1 x

theorem pair {ν : Measure (GL (Fin (m + 1)) ℝ)} (hν : NuK ν) {j : GL (Fin (m + 1)) ℝ →* G ℚ (m + 1)} (hj : Continuous j) (hξ : F.V ξ) {Ψ : Fam _ (m + 1) k}
    (hΨ : IsFam j Ψ) (hV : ∀ x, F.V (Ψ x)) (y) :
    ∑ I : Fin k → Fin (m + 1), ip (mean ν j y ξ fun a => Pi.single (I a) 1) (Ψ fun a => Pi.single (I a) 1) = k.factorial * ip ξ (Ψ y) := by
  have := hν.1
  have := (slice_measure_integration ℚ (m + 1) m.succ_pos).1
  obtain ⟨hc, -, C, hC⟩ := continuous_cuspidal_bounded_of_mem hξ
  choose B hB using fun x => bdd hν (D_cont y x)
  choose c _ C' hC' using fun x => continuous_cuspidal_bounded_of_mem (hV x)
  have b : ∀ x g, ‖conj (Ψ x g)‖ ≤ C' x := by simpa using hC'
  have e := swap (F := fun g => ξ g * conj (Ψ y g)) (w := fun _ => k.factorial) (ν := ν) hj continuous_const (.of_forall fun _ => le_rfl) (hc.mul (continuous_conj.comp (c y)))
    (fun g => norm_mul_le_of_bounds (b y) (hC g) g) (mu0 ℚ (m + 1)) continuous_id (χ := fun _ => 1) continuous_const (by simp) 1
  simp only [id, mul_one, one_mul, fun x => show ∫ g, ξ (g * x) * conj (Ψ y (g * x)) ∂mu0 ℚ (m + 1) = _ from formsInner_rightTranslate hξ (hV y) x, integral_const,
    probReal_univ, one_smul] at e
  have i1 : ∀ x, Integrable (fun g => mean ν j y ξ x g * conj (Ψ x g)) (mu0 ℚ (m + 1)) := fun x =>
    .of_bound ((cont hj (D_cont y x) (hB x) hc hC).mul (continuous_conj.comp (c x))).measurable.aestronglyMeasurable _
      (.of_forall fun g => norm_mul_le_of_bounds (b x) (norm_weightedMean_le (hB x) hC g) g)
  have i2 : ∀ x g, Integrable (fun o => D y o x * ξ (g * j o) * conj (Ψ x g)) ν := fun x g =>
    intg hν (((D_cont y x).mul (hc.comp (continuous_const.mul hj))).mul continuous_const)
  rw [← e]
  unfold ip
  rw [← integral_finsetSum _ fun I _ => i1 _]
  congr 1
  funext g
  simp only [mw, mean, D_eq, ← integral_mul_const]
  rw [← integral_finsetSum _ fun I _ => i2 _ g]
  refine integral_congr_ae (hν.2.1.mono fun o ho => ?_)
  have := congrArg (fun f => ξ (g * j o) * conj (f g)) (expand (y := y) Ψ o)
  simpa [hΨ o y g ho, Finset.mul_sum, mul_assoc, mul_left_comm] using this

end Mean
open Mean

theorem s_mean : St_mean := by
  intro _ m F X _ ν k y hν
  have := hν.1
  refine ⟨fun L s hs => ?_, fun ξ hξ => ?_⟩
  · obtain ⟨S, hS, e⟩ := fam (y := y) (j := MonoidHom.id _) (ξ := s) hν fun g => (s_JacquetFunctionals_St_k1 ℝ _ s s hs.1 hs.1).1.comp (continuous_const.mul continuous_id)
    refine ⟨S, hS, fun x => ?_⟩
    have H := fun g => s_ArchimedeanRankinSelberg_St_lint ℝ _ L _ (Proofs₂.ArchimedeanAveragedIntegral.ctk s_ArchimedeanWhittaker_St_lam jacquetFunctionals_lst_holds X.μ 1 L X.sd one_ne_zero)
      _ ν (fun o => g * o) _ (continuous_const.mul continuous_id).measurable (D_cont y x).aestronglyMeasurable (fun r => intg hν ((D_cont y x).mul
        ((continuous_ofReal.comp (Proofs₂.WhittakerWeakFunctionalEquation.continuous_matrixSize₄.comp (continuous_const.mul continuous_id))).pow r))) s hs
    have h1 := (H 1).1
    simp only [one_mul] at h1
    rw [e]
    exact ⟨h1, funext fun g => by simpa only [Wf, mean, D_eq, MonoidHom.id_apply, mul_assoc] using (H g).2⟩
  have hj := Proofs₂.GodementJacquetCoefficients.continuous_place_embedding (n := m + 1) X.A X.τ
  rw [X.agree _ _ X.er] at hj
  refine ⟨fun x => ?_, fun 𝔫 Ψ hΨ => pair hν hj hξ (hΨ.1 _ X.er) (fun x => (hΨ.2 x).1) y⟩
  obtain ⟨hc, hu, C, hC⟩ := continuous_cuspidal_bounded_of_mem hξ
  obtain ⟨B, hB⟩ := bdd hν (D_cont y x)
  exact ⟨.ofNormedAddCommGroup _ (cont hj (D_cont y x) hB hc hC) _ (norm_weightedMean_le hB hC), rfl, cu hj (D_cont y x) hB hc hC hu, (fourierCoefficient_weightedMean hj (D_cont y x) hB hc hC 1 _).2.2⟩

end GeneralLinearForms.Least
