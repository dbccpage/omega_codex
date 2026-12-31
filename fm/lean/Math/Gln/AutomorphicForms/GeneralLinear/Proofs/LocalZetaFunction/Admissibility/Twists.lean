import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.Admissibility.UnramifiedCharacter

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TwistAdmissibility
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.AdelicAnalysis

variable {k : Type} [Field k] [NumberField k]

theorem th_cont {θ : (Ad k)ˣ →* ℂ} (hθ : IsChar θ) : Continuous (th1 θ) := hθ.cont.comp GeneralLinearForms.Proofs₂.LocalIntegralOneSide.det_cont

theorem th_mul (θ : (Ad k)ˣ →* ℂ) (g y : G k 1) : th1 θ (g * y) = th1 θ g * th1 θ y := by
  unfold th1; rw [map_mul, map_mul]

theorem lev (Bs : AdeleComponentProperties k) (C : AdelicGLComponentProperties k 1) {θ : (Ad k)ˣ →* ℂ} (hθ : IsChar θ) (S : Finset (Pl k)) (e : Pl k → ℂ) (hun : ∀ u ∉ S, IsUnramifiedWithValueAt θ u (e u)) :
    ∃ M, IsModulus₂ S M ∧ Lev Set.univ M (th1 θ) := by
  have hU : {y : G k 1 | ‖th1 θ y - 1‖ < 1 / 2} ∈ 𝓝 (1 : G k 1) := by
    refine (isOpen_lt ((th_cont hθ).sub continuous_const).norm continuous_const).mem_nhds ?_
    show ‖th1 θ 1 - 1‖ < 1 / 2
    unfold th1
    rw [map_one, map_one, sub_self, norm_zero]; norm_num
  obtain ⟨ε, M, ε0, hM, hN⟩ := C.nhd _ hU S
  refine ⟨M, hM, C.lev Set.univ M _ (th_cont hθ) fun v _ y g hy => ?_⟩
  obtain ⟨t, rfl, h1, h2⟩ := dec C v M y hy
  rw [th_mul]
  suffices h : th1 θ (finitePlaceEmbedding v (blockScalarDiagonal 1 t)) = 1 by rw [h, mul_one]
  by_cases hv : v ∈ S
  · refine no_small fun m => ?_
    have h3 : ‖(t ^ m).val‖ = 1 := by rw [Units.val_pow_eq_pow_val, norm_pow, h1, one_pow]
    have h4 : ‖(t ^ m).val - 1‖ ≤ ‖pv v M.val‖ := by rw [Units.val_pow_eq_pow_val]; exact pow_near Bs h1 h2 m
    have h5 : ‖th1 θ (finitePlaceEmbedding v (blockScalarDiagonal 1 (t ^ m))) - 1‖ < 1 / 2 := hN _ (near_local_scalar_GL1 C (S : Set (Pl k)) v hv ε0.le M h3 h4)
    have h6 : th1 θ (finitePlaceEmbedding v (blockScalarDiagonal 1 (t ^ m))) = th1 θ (finitePlaceEmbedding v (blockScalarDiagonal 1 t)) ^ m := by
      unfold th1; rw [scalar_GL1_pow, map_pow, map_pow, map_pow]
    rw [← h6]; exact h5.le
  · exact unr Bs (hun v hv) t h1

theorem det_rat (γ : GL (Fin 1) k) : GeneralLinearGroup.det (rat γ : G k 1) = Units.map (algebraMap k (Ad k)).toMonoidHom (GeneralLinearGroup.det γ) := by
  refine Units.ext ?_
  show Matrix.det ((algebraMap k (Ad k)).mapMatrix γ.val) = algebraMap k (Ad k) (Matrix.det γ.val)
  rw [RingHom.map_det]

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → NumberFieldPlaces.St_q1 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → GodementJacquet.ZetaIntegrandIntegrable → St_mod → ModulusWithGivenComponent → LevelIffLocalLevel → LocalZetaFunction.GLOneCharacterIsAutomorphic := by
  intro hbas hcmp _ _ _ _ _ _ _ _ k _ _ _ c S θ e hθ hun
  have hko : ∀ u ∉ S, ∀ κ ∈ KO u 1, th1 θ (finitePlaceEmbedding u κ) = 1 := fun u hu κ hκ => by
    rw [← scalar_det_GL1 κ]; exact unr (hbas k) (hun u hu) _ (norm_det_of_mem_integralGL1 (hcmp k 1) hκ)
  refine ⟨⟨0, th_cont hθ, 1, fun g => by rw [pow_zero, mul_one]; exact (hθ.abs _).le⟩, fun γ g _ => ?_, fun z => ⟨th1 θ (blockScalarDiagonal 1 z), fun g => th_mul θ _ _⟩, lev (hbas k) (hcmp k 1) hθ S e hun,
    fun u hu => ⟨⟨rfl, fun κ hκ g => by rw [th_mul, hko u hu κ hκ, mul_one], fun ϖ hϖ i hi g => ?_⟩, ?_⟩, ?_⟩
  · rw [th_mul]
    have : th1 θ (rat γ) = 1 := by unfold th1; rw [det_rat]; exact hθ.triv _
    rw [this, one_mul]
  · unfold hecke
    have h1 : ∀ z : GL (Fin 1) (u.adicCompletion k), (∀ x, z * x = x * z) → ∑ᶠ h ∈ MulAction.orbit (KO u 1) (z : _ ⧸ KO u 1), th1 θ (g * finitePlaceEmbedding u h.out) = th1 θ (g * finitePlaceEmbedding u z) := fun z hz =>
      GeneralLinearForms.Proofs₂.RankOneAdmissibility.sum_one (KO u 1) (fun x => th1 θ (g * finitePlaceEmbedding u x)) (fun x κ hκ => by
        show th1 θ (g * finitePlaceEmbedding u (x * κ)) = _
        rw [map_mul, ← mul_assoc, th_mul, hko u hu κ hκ, mul_one]) z hz
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hi with rfl | rfl
    · rw [GeneralLinearForms.Proofs₂.RankOneAdmissibility.partialScalar_zero₅, h1 1 (fun x => by simp)]; simp [Multiset.esymm]
    · have e1 : ({e u} : Multiset ℂ).esymm 1 = e u := by simp [Multiset.esymm, Multiset.powersetCard_one]
      have e2 : th1 θ (finitePlaceEmbedding u (blockScalarDiagonal 1 ϖ)) = e u := by
        have := hun u hu ϖ 1 hϖ
        rwa [zpow_one] at this
      rw [h1 _ (GeneralLinearForms.Proofs₂.RankOneAdmissibility.scalar_mul_comm_GL ϖ), e1, th_mul, e2]; simp [mul_comm]
  · intro h0
    have h1 := GeneralLinearForms.Proofs₂.GodementJacquetFunctionalEquation.norm_unramified_char_uniformizer_eq_one θ hθ u (e u) (hun u hu)
    rw [← Multiset.mem_singleton.1 h0, norm_zero] at h1
    exact zero_ne_one h1
  · show th1 θ 1 ≠ 0
    unfold th1
    rw [map_one, map_one]; exact one_ne_zero

end GeneralLinearForms.Proofs₂.TwistAdmissibility
