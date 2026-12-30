import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.CMComparison
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.PrincipalSeries
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.CapelliZetaIntegrals
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.MultiplicityOne.RankOne

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.RankOneLocalParameter
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters

section loc
variable {𝕜 : Type} [RCLike 𝕜]

theorem character_mul_conj_neg_conj_eq_one (hch : ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules) (e : CharacterEntry) (t : 𝕜ˣ) : ch e t * conj (ch (e.1, -conj e.2) t) = 1 := by
  have h1 := (((hch 𝕜).2.2.2.1 e).2.2 t t).2.2.2.2.2
  have h2 := (((hch 𝕜).2.2.2.1 (e.1, -conj e.2)).2.2 t t).2.2.2.2.2
  have h3 := (((hch 𝕜).2.2.2.1 (e.1, 0)).2.2 t t).2.2.2.2.1
  simp only [zero_re, Real.rpow_zero] at h3
  rw [h1, h2, map_mul, ← exp_conj, map_mul, map_neg, conj_conj, conj_ofReal]
  have h4 : ch (e.1, 0) t * conj (ch (e.1, 0) t) = 1 := by rw [mul_conj', h3]; simp
  calc _ = (ch (e.1, 0) t * conj (ch (e.1, 0) t)) * (exp (e.2 * Real.log (md t.val)) * exp (-e.2 * Real.log (md t.val))) := by ring
    _ = 1 := by rw [h4, ← exp_add]; simp

theorem conj_character₂ (hch : ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules) (x : CharacterEntry) (t : 𝕜ˣ) : conj (ch x t) = ch (-x.1, conj x.2) t := by
  have h1 := character_mul_conj_neg_conj_eq_one hch (x.1, -conj x.2) t
  simp only [map_neg, conj_conj, neg_neg] at h1
  have h2 : ch (-(x.1, -conj x.2) : CharacterEntry) t = (ch (x.1, -conj x.2) t)⁻¹ := (((hch 𝕜).2.2.2.1 (x.1, -conj x.2)).2.2 t t).2.2.2.1
  have h3 : (-(x.1, -conj x.2) : CharacterEntry) = (-x.1, conj x.2) := by simp
  rw [← h3, h2]
  exact eq_inv_of_mul_eq_one_right h1

variable {H : Type} [Group H] (j : GL (Fin 1) 𝕜 →* H) (v : H → ℂ) (x : CharacterEntry)

theorem lie_tr (hv : ∀ t g, v (g * j t) = ch x (dt t) * v g) (X : Matrix (Fin 1) (Fin 1) 𝕜) (g : H) :
    lie j X v g = lie (MonoidHom.id _) X (fun y : GL (Fin 1) 𝕜 => ch x (dt y)) 1 * v g := by
  unfold lie
  simp only [hv, one_mul, MonoidHom.id_apply]
  exact deriv_mul_const_field _

theorem dE_eq_mul_of_character_transform (hv : ∀ t g, v (g * j t) = ch x (dt t) * v g) (a b : Fin 1) (g : H) :
    elementaryLieDerivative j a b v g = elementaryLieDerivative (MonoidHom.id _) a b (fun y : GL (Fin 1) 𝕜 => ch x (dt y)) 1 * v g := by
  unfold elementaryLieDerivative
  rw [lie_tr j v x hv, lie_tr j v x hv]
  ring

theorem dE_det_character_one (hch : ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules) (hchd : ArchimedeanModels.DetCharacterShiftsDiagonalOperators) : elementaryLieDerivative (MonoidHom.id _) 0 0 (fun y : GL (Fin 1) 𝕜 => ch x (dt y)) 1 = rA 𝕜 x := by
  have h := (hchd 𝕜 1 x).2 (fun _ => 1) (fun _ => ⟨fun _ => 1, contDiffOn_const, fun _ => rfl⟩) 0 0 1
  have h0 : elementaryLieDerivative (MonoidHom.id _) 0 0 (fun _ : GL (Fin 1) 𝕜 => (1 : ℂ)) 1 = 0 := by
    unfold elementaryLieDerivative lie
    simp
  have h1 : dt (1 : GL (Fin 1) 𝕜) = 1 := map_one _
  simp only [mul_one] at h
  rw [h, h0, h1, ((hch 𝕜).2.2.2.1 x).2.1]
  simp

theorem inf_tr (hch : ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules) (hchd : ArchimedeanModels.DetCharacterShiftsDiagonalOperators) (hv : ∀ t g, v (g * j t) = ch x (dt t) * v g) : InfAt j v {rA 𝕜 x} := by
  refine ⟨Multiset.card_singleton _, fun g => ?_, fun u g => ?_⟩
  · obtain ⟨Φ, hΦ, hΦ'⟩ := (hchd 𝕜 1 x).1 1
    refine ⟨fun m => Φ m * v g, hΦ.mul contDiffOn_const, fun h => ?_⟩
    show v (g * j h) = Φ h.val * v g
    rw [hv, ← hΦ' h, one_mul, MonoidHom.id_apply]
  · rw [GeneralLinearForms.GodementJacquet.RankOneMultiplicityOne.capelli_rank_one_eq_dE_add_mul, dE_eq_mul_of_character_transform j v x hv, dE_det_character_one x hch hchd]
    simp
    ring

theorem infB_of_character_transform (hch : ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules) (hchd : ArchimedeanModels.DetCharacterShiftsDiagonalOperators) (hv : ∀ t g, v (g * j t) = ch x (dt t) * v g) : HasAntiholomorphicInfinitesimalCharacter j v {rB 𝕜 x} := by
  have h := inf_tr j (fun g => conj (v g)) (-x.1, conj x.2) hch hchd fun t g => by
    show conj (v (g * j t)) = _
    rw [hv, map_mul, conj_character₂ hch]
  have e : rA 𝕜 (-x.1, conj x.2) = conj (rB 𝕜 x) := by
    simp only [rA, rB, map_sub, map_mul, map_div₀, map_natCast, map_intCast, map_one, map_ofNat]
    push_cast
    ring
  unfold HasAntiholomorphicInfinitesimalCharacter
  rw [Multiset.map_singleton, ← e]
  exact h

variable [MeasurableSpace 𝕜] (μ : Measure 𝕜)

theorem functional_equation_of_character_transform (hv : ∀ t g, v (g * j t) = ch x (dt t) * v g) (kL kR : 𝕜ˣ → ℂ)
    (h : ∀ c : ℂ, FEk μ (MonoidHom.id _) kL kR fun t : GL (Fin 1) 𝕜 => c * ch x (dt t)) : FEk μ j kL kR v := by
  intro a Ψ g
  have h1 := h (v g) a Ψ 1
  simp only [one_mul, MonoidHom.id_apply] at h1
  simp only [hv, mul_comm (ch x _) (v g)]
  exact h1

theorem LG_of_character_transform (hv : ∀ t g, v (g * j t) = ch x (dt t) * v g)
    (h : LG (MonoidHom.id _) fun t : GL (Fin 1) 𝕜 => (1 : ℂ) * ch x (dt t)) : LG j v := by
  obtain ⟨r, hr⟩ := h
  refine ⟨r, fun g => ?_⟩
  obtain ⟨hc, B, hB⟩ := hr 1
  simp only [one_mul, MonoidHom.id_apply] at hc hB
  simp only [hv]
  refine ⟨hc.mul continuous_const, B * ‖v g‖, fun y C hC hy => ?_⟩
  rw [norm_mul]
  calc ‖ch x (dt y)‖ * ‖v g‖ ≤ (B * C ^ r) * ‖v g‖ := mul_le_mul_of_nonneg_right (hB y C hC hy) (norm_nonneg _)
    _ = B * ‖v g‖ * C ^ r := by ring

end loc

theorem main : ArchimedeanRankinSelberg.RankOneCharacterWeakEquation → ArchimedeanModels.DetCharacterShiftsDiagonalOperators → ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules → AdelicAnalysis.St_char → AdelicAnalysis.CharacterWeakApproximation → RankOneArchimedeanLists := by
  intro hgg hchd hch hchar hwa k _ _ _ _ 𝕜 _ _ _ ι _ A μ χ x hμ hn hχ
  obtain ⟨η, c1, c2, c3⟩ := (hchar k).1 χ
  obtain ⟨n, pos, φ, hc⟩ := χ
  dsimp only at hn hχ c2 c3
  subst hn
  refine ⟨fun i => rfl, fun v hCl i => ?_⟩
  obtain ⟨hcu, hsame, -⟩ := hCl
  obtain ⟨η', d1, d2, d3⟩ := (hchar k).1 ⟨1, pos, v, hcu⟩
  dsimp only at d2 d3
  obtain ⟨c, -, -, rfl⟩ := GeneralLinearForms.GodementJacquet.RankOneMultiplicityOne.core hwa φ v c1 d1 c2 d2 c3 d3 hsame hc.ne hcu.ne
  have hv : ∀ (t : GL (Fin 1) 𝕜) (g : G k 1), c * φ (g * jA A i t) = ch (x i) (dt t) * (c * φ g) := fun t g => by
    rw [hχ i t g]
    ring
  refine ⟨⟨LG_of_character_transform (jA A i) _ (x i) hv (hgg 𝕜 μ hμ (x i) 1).1, fun i' k₀ hk => functional_equation_of_character_transform (jA A i) _ (x i) μ hv _ _ fun c' => (hgg 𝕜 μ hμ (x i) c').2 i' k₀ hk⟩, fun _ => ?_⟩
  exact ⟨inf_tr (jA A i) _ (x i) hch hchd hv, infB_of_character_transform (jA A i) _ (x i) hch hchd hv⟩

end GeneralLinearForms.Proofs₂.RankOneLocalParameter
