import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.BigCell.EntrySizes
import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.CongruenceSubgroups
import Gln.AutomorphicForms.GeneralLinear.RecurrencesAndSeparation.WhittakerCutoff

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TranslatesOfBigCell
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.LocalZetaFunction GeneralLinearForms.WhittakerRays
open GeneralLinearForms.Proofs₂.LocalIwasawaDecomposition (uni_mul uni_inv diagonalGL_map_mul diagonal_inv_mul_mul_diagonal_apply)
open GeneralLinearForms.Proofs₂.LongWeylElement (conj_apply longWeylElement_mul_self uni_one)

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

theorem core {χ : ℕ → (v.adicCompletion k)ˣ → ℂ} (hχ : ChM v χ) {U U₁ : Subgroup (GL (Fin n) (v.adicCompletion k))} {F : GL (Fin n) (v.adicCompletion k) → ℂ} (hF : OpenCellSection v χ U F)
    {t₁ : v.adicCompletion k} (ht₁ : t₁ ≠ 0) (hU₁ : IsUnipotentCongruenceSubgroup v t₁ U₁) (hc₁ : IsCompact (U₁ : Set (GL (Fin n) (v.adicCompletion k)))) :
    ∃ m : GL (Fin n) (v.adicCompletion k) →₀ ℂ, OpenCellSection v χ U₁ (act m F) := by
  obtain ⟨hu, hc, t, ht, ho⟩ := hF.uni
  obtain ⟨s, ε, hε, hsub, hop⟩ := sandwich ht₁ hU₁ hu hc ht ho
  let U₂ : Subgroup (GL (Fin n) (v.adicCompletion k)) := U.comap (MulAut.conj (dg s)⁻¹).toMonoidHom
  have hU₂ : ∀ u, u ∈ U₂ ↔ cj s u ∈ U := fun u => by
    show (dg s)⁻¹ * u * ((dg s)⁻¹)⁻¹ ∈ U ↔ _
    rw [inv_inv]; rfl
  obtain ⟨ι, _, r, hr, hq⟩ := cosets U₁ U₂ hc₁ (O := {y | sz y < ε}) (isOpen_lt sz_cont continuous_const) (by show sz 1 < ε; rw [sz_one]; exact hε)
    (fun y hy h => (hU₂ y).2 (hop y hy h))
  set c : ℂ := ∏ i : Fin n, χ i (s (Fin.rev i)) * ((‖((s (Fin.rev i) : (v.adicCompletion k)ˣ) : v.adicCompletion k)‖ ^ (((n : ℝ) - 1) / 2 - i.val) : ℝ) : ℂ) with hcd
  have hc0 : c ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => mul_ne_zero (hχ.2 _ _) (by
    exact_mod_cast (Real.rpow_pos_of_pos (norm_pos_iff.2 (Units.ne_zero _)) _).ne')
  have key : ∀ u, Uni u → F (wl n * u * dg s) = c * (if u ∈ U₂ then 1 else 0) := fun u hu' => by
    rw [longestWeyl_mul_mul_diagonal, hF.ind 1 _ _ uni_one]
    congr 1
    split_ifs with h
    · exact hF.one _ ((hU₂ u).1 h)
    · by_contra hne
      obtain ⟨y, t', y', hy', hy, e⟩ := hF.sup _ hne
      exact h ((hU₂ u).2 (by rw [cell_u (torusConj_unipotent s hu') hy (hu _ hy') e]; exact hy'))
  refine ⟨∑ q, Finsupp.single (r q * dg s) c⁻¹, ?_, ⟨fun y hy => ((hU₁ y).1 hy).1, hc₁, t₁, ht₁, fun y hy h => (hU₁ y).2 ⟨hy, h⟩⟩, fun y hy => ?_, fun g hg => ?_⟩
  · intro y t' g hy
    rw [act_sum, act_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [mul_assoc (y * dg t'), hF.ind y t' _ hy]; ring
  · rw [act_sum]
    obtain ⟨q₀, hq₀⟩ := hq y hy
    have : ∀ q, c⁻¹ * F (wl n * y * (r q * dg s)) = if q = q₀ then 1 else 0 := fun q => by
      rw [show wl n * y * (r q * dg s) = wl n * (y * r q) * dg s by group, key _ (uni_mul ((hU₁ y).1 hy).1 ((hU₁ _).1 (hr q)).1), inv_mul_cancel_left₀ hc0]
      simp only [hq₀]
    simp only [this]
    simp
  · rw [act_sum] at hg
    obtain ⟨q, -, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hg
    obtain ⟨y, t', y', hy', hy, e⟩ := hF.sup _ (right_ne_zero_of_mul hne)
    have h2 : cj s⁻¹ y' ∈ U₁ := hsub _ (by
      have := torusConj_inv_torusConj s⁻¹ y'
      rw [inv_inv] at this
      rw [this]; exact hy')
    refine ⟨y, t' * fun i => s⁻¹ (Fin.rev i), cj s⁻¹ y' * (r q)⁻¹, U₁.mul_mem h2 (U₁.inv_mem (hr q)), hy, ?_⟩
    have e1 : g = g * (r q * dg s) * (dg s)⁻¹ * (r q)⁻¹ := by group
    have e2 : dg (fun i => s⁻¹ (Fin.rev i)) = wl n * dg s⁻¹ * (wl n)⁻¹ := by rw [longestElement_mul_diagonal, mul_inv_cancel_right]
    rw [e1, e, diagonalGL_map_mul, e2, cj, ← diagonal_inv_eq_diagonal_inv]; group

theorem main : AdelicAnalysis.St_bas → ReductionTheory.St_mat → UnipotentSubgroupsCompact → St_e0 → AdelicAnalysis.St_cmp → NumberFieldPlaces.St_q1 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → GodementJacquet.ZetaIntegrandIntegrable → LocalZetaFunction.St_mod → ModulusWithGivenComponent → LevelIffLocalLevel → CongruenceSubgroupConjugate → LocallyConstantOfHasLevel → RecurrencesAndSeparation.CoefficientTranslationLinearity → GenerationByOpenCellTranslates := by
  intro _ _ hE he0 _ _ _ _ _ _ _ _ _ _ _ _ k _ _ v n t₁ χ U F ht₁ hlt hχ _ hF
  obtain ⟨U₁, hU₁, hc₁⟩ := (hE k v n).2 t₁ hlt.le
  obtain ⟨m, hm⟩ := core hχ hF ht₁ hU₁ hc₁
  have hex : ∃ F', ∃ U', IsUnipotentCongruenceSubgroup v t₁ U' ∧ OpenCellSection v χ U' F' := ⟨_, U₁, hU₁, hm⟩
  obtain ⟨U', hU', hCT⟩ : ∃ U', IsUnipotentCongruenceSubgroup v t₁ U' ∧ OpenCellSection v χ U' (E0 v t₁ χ) := Classical.epsilon_spec hex
  have : U' = U₁ := SetLike.ext fun y => (hU' y).trans (hU₁ y).symm
  rw [this] at hCT
  exact ⟨m, (he0 k v n χ U₁ hχ hm.uni.1).2.1 _ _ hCT hm⟩
end GeneralLinearForms.Proofs₂.TranslatesOfBigCell
