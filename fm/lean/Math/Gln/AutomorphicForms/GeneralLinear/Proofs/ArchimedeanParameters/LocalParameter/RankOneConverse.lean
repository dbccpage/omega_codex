import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.RankOne
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.LocalParameter.RankOne
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.LocalParameter.Uniqueness

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.InfinitesimalCharacterPullback
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.Proofs₂.LocalParameterUniqueness₂ GeneralLinearForms.Proofs₂.RankOneLocalParameter

section loc
variable {𝕜 : Type} [RCLike 𝕜] {H : Type} [Group H] (j : GL (Fin 1) 𝕜 →* H) (v : H → ℂ) (ξ : GL (Fin 1) 𝕜 → ℂ) (c0 : ℂ)

theorem lie_apply_embedding_eq_mul (hv : ∀ t, v (j t) = ξ t * c0) (X : Matrix (Fin 1) (Fin 1) 𝕜) (g : GL (Fin 1) 𝕜) :
    lie j X v (j g) = lie (MonoidHom.id _) X ξ g * c0 := by
  unfold lie
  simp only [← map_mul, hv, MonoidHom.id_apply]
  exact deriv_mul_const_field _

theorem dE_eq_dE_id_mul_const (hv : ∀ t, v (j t) = ξ t * c0) (g : GL (Fin 1) 𝕜) :
    elementaryLieDerivative j 0 0 v (j g) = elementaryLieDerivative (MonoidHom.id _) 0 0 ξ g * c0 := by
  unfold elementaryLieDerivative
  rw [lie_apply_embedding_eq_mul j v ξ c0 hv, lie_apply_embedding_eq_mul j v ξ c0 hv]
  ring

theorem infAt_character_of_infAt (hc : c0 ≠ 0) (hv : ∀ t, v (j t) = ξ t * c0) (a : ℂ) (h : InfAt j v {a}) : InfAt (MonoidHom.id _) ξ {a} := by
  refine ⟨Multiset.card_singleton _, fun g => ?_, fun u g => ?_⟩
  · obtain ⟨Φ, hΦ, hΦ'⟩ := h.2.1 (j g)
    refine ⟨fun m => Φ m * c0⁻¹, hΦ.mul contDiffOn_const, fun y => ?_⟩
    show ξ (g * y) = Φ y.val * c0⁻¹
    rw [← hΦ', ← map_mul, hv, mul_assoc, mul_inv_cancel₀ hc, mul_one]
  · have h1 := h.2.2 u (j g)
    rw [GeneralLinearForms.GodementJacquet.RankOneMultiplicityOne.capelli_rank_one_eq_dE_add_mul, hv, dE_eq_dE_id_mul_const j v ξ c0 hv] at h1
    rw [GeneralLinearForms.GodementJacquet.RankOneMultiplicityOne.capelli_rank_one_eq_dE_add_mul]
    simp only [Multiset.map_singleton, Multiset.prod_singleton] at h1 ⊢
    apply mul_right_cancel₀ hc
    linear_combination h1

theorem infB_character_of_infB (hc : c0 ≠ 0) (hv : ∀ t, v (j t) = ξ t * c0) (b : ℂ) (h : HasAntiholomorphicInfinitesimalCharacter j v {b}) : HasAntiholomorphicInfinitesimalCharacter (MonoidHom.id _) ξ {b} := by
  unfold HasAntiholomorphicInfinitesimalCharacter at h ⊢
  rw [Multiset.map_singleton] at h ⊢
  refine infAt_character_of_infAt j (fun g => conj (v g)) (fun g => conj (ξ g)) (conj c0) ((map_ne_zero _).2 hc) (fun t => ?_) _ h
  show conj (v (j t)) = _
  rw [hv, map_mul]
end loc

theorem main : St_c1 → St_c2 → ArchimedeanConverse.St_rat → ArchimedeanRankinSelberg.RankOneCharacterWeakEquation → ArchimedeanModels.PrincipalSeriesModelExists → St_cs → WhittakerAtOneNonvanishing → AdelicAnalysis.St_char → AdelicAnalysis.CharacterWeakApproximation → RankOneListDeterminesCharacter := by
  intro hc1 hc2 hrat hgg hmod hcs hnz hchar hwa k _ _ _ _ 𝕜 _ _ _ ι _ A μ χ x hμ hn hE hL
  obtain ⟨η, e1, e2, e3⟩ := (hchar k).1 χ
  obtain ⟨S, a, hp⟩ := eig_par hE
  obtain ⟨M, 𝒰, _, hCS, hne, _⟩ := hcs k χ S a hp
  obtain ⟨L₁, _, κ, ⟨y₀, hy₀, hκ⟩, hm⟩ := hmod k 𝕜 μ ι A 1 χ M 𝒰 hμ (Or.inl rfl) hCS hne
  have hc0 : (((1 : ℤ) : 𝕜)) ≠ 0 := by simp
  choose Fi hF hF1 using fun j => hnz 𝕜 μ hμ χ.n (((1 : ℤ) : 𝕜)) (L₁ j) hc0
  obtain ⟨v, hv𝒰, _, hSmA, hco⟩ := hm Fi hF
  have hv0 : v ≠ 0 := by
    intro e
    have t := hco y₀ 1 hy₀
    rw [e] at t
    have z : co (((1 : ℤ) : k)) 0 (⇑(0 : AdelicBoundedContinuous k χ.n)) (y₀ * jE 1) = 0 := by
      rw [BoundedContinuousFunction.coe_zero]; unfold co; rw [fourier_coeff_zero_eq_zero]; rfl
    rw [z] at t
    refine mul_ne_zero hκ (Finset.prod_ne_zero_iff.2 fun w _ => ?_) t.symm
    rw [map_one]; exact hF1 w
  have hCl := (hCS.2 v hv𝒰).1.resolve_left hv0
  have hI := fun i => hL.2 v hCl i
  clear hco hm hCS hv𝒰 hne hF hF1 hL hp hE
  obtain ⟨n, pos, φ, hc⟩ := χ
  dsimp only at hn e2 e3 v hCl hI hSmA ⊢
  subst hn
  intro i t g
  obtain ⟨hcu, hsame, -⟩ := hCl
  obtain ⟨η', d1, d2, d3⟩ := (hchar k).1 ⟨1, pos, v, hcu⟩
  dsimp only at d2 d3
  obtain ⟨c, hcne, hφ1, hvφ⟩ := GeneralLinearForms.GodementJacquet.RankOneMultiplicityOne.core hwa φ v e1 d1 e2 d2 e3 d3 hsame hc.ne hcu.ne
  have hφa : ∀ h, φ h = η (GeneralLinearGroup.det h) * φ 1 := fun h => by
    have := e2 (GeneralLinearGroup.det h) 1
    rwa [GeneralLinearForms.GodementJacquet.RankOneMultiplicityOne.dia_one_det_eq_self₂, mul_one] at this
  let ξ : GL (Fin 1) 𝕜 → ℂ := fun t => η (GeneralLinearGroup.det (jA A i t))
  have hφ : ∀ t g, φ (g * jA A i t) = ξ t * φ g := fun t g => by
    rw [hφa, hφa g, map_mul, map_mul]; ring
  have hvv : ∀ y, v y = c * φ y := fun y => congrFun hvφ y
  have hv1 : ∀ t, v (jA A i t) = ξ t * (c * φ 1) := fun t => by
    rw [hvv, hφa]; ring
  have hξm : ∀ s t, ξ (s * t) = ξ s * ξ t := fun s t => by simp only [ξ, map_mul]
  have hξ1 : ξ 1 = 1 := by simp only [ξ, map_one]
  have hcc : c * φ 1 ≠ 0 := mul_ne_zero hcne hφ1
  have hA : InfAt (MonoidHom.id _) ξ {rA 𝕜 (x i)} := infAt_character_of_infAt (jA A i) v ξ _ hcc hv1 _ ((hI i).2 hSmA).1
  have hB : HasAntiholomorphicInfinitesimalCharacter (MonoidHom.id _) ξ {rB 𝕜 (x i)} := infB_character_of_infB (jA A i) v ξ _ hcc hv1 _ ((hI i).2 hSmA).2
  rcases hc1 𝕜 ξ (x i) hξm hξ1 hA hB with h | ⟨hd, h⟩
  · rw [hφ, h]
  · exfalso
    have hv' : ∀ (t : GL (Fin 1) 𝕜) (g : G k 1), v (g * jA A i t) = ch (x i + (1, 0)) (dt t) * v g := fun t g => by
      rw [hvv, hvv, hφ, h]; ring
    have G2 : GG μ (jA A i) [x i + (1, 0)] v :=
      ⟨LG_of_character_transform (jA A i) _ _ hv' (hgg 𝕜 μ hμ _ 1).1, fun i' k₀ hk => functional_equation_of_character_transform (jA A i) _ _ μ hv' _ _ fun c' => (hgg 𝕜 μ hμ _ c').2 i' k₀ hk⟩
    exact hc2 𝕜 (x i) hd (hrat 𝕜 μ hμ 1 _ (jA A i) v [x i] [x i + (1, 0)] hcu.ne (hI i).1 G2)

end GeneralLinearForms.Proofs₂.InfinitesimalCharacterPullback
