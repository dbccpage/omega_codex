import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.CongruenceSubgroups
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.RayIntegrals.DomainDecomposition
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.BigCell.TorusConjugation
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalSphericalIntegrals.ZonalFunction
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.Matrices.LongElementIntegral

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LevelFunctionsGenerated
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.LocalZetaFunction GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_kl GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_klS

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

theorem near_kl (Bs : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) {t : v.adicCompletion k} (ht : ‖t‖ < 1) {g : GL (Fin n) (v.adicCompletion k)}
    (h : ∀ a b, ‖(g.val - 1) a b‖ ≤ ‖t‖) : g ∈ PrincipalCongruenceSubgroup₉ v n t := by
  refine ⟨(C.ko v g).2 fun a b => ⟨?_, GeneralLinearForms.Proofs₂.RayIntegralEvaluation.inv_bd Bs g ‖t‖ ht h a b⟩, h⟩
  have := GeneralLinearForms.Proofs₂.RayIntegralEvaluation.norm_add_le_max_adic Bs ((g.val - 1) a b) ((1 : Matrix (Fin n) (Fin n) (v.adicCompletion k)) a b)
  rw [← Matrix.add_apply, sub_add_cancel] at this
  exact this.trans (max_le ((h a b).trans ht.le) (GeneralLinearForms.Proofs₂.RayIntegralEvaluation.one_bd a b))

theorem mem_congruence_of_isUnipotentCongruenceSubgroup (Bs : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) {t : v.adicCompletion k} (ht : ‖t‖ < 1) {U : Subgroup (GL (Fin n) (v.adicCompletion k))}
    (hU : IsUnipotentCongruenceSubgroup v t U) {y} (hy : y ∈ U) : y ∈ PrincipalCongruenceSubgroup₉ v n t := by
  obtain ⟨h1, h2⟩ := (hU y).1 hy
  refine near_kl Bs C ht fun a b => ?_
  rw [Matrix.sub_apply]
  by_cases hab : a = b
  · subst hab
    rw [h1 a a le_rfl, if_pos rfl, Matrix.one_apply_eq, sub_self, norm_zero]; exact norm_nonneg _
  · rw [Matrix.one_apply_ne hab, sub_zero]; exact h2 a b hab

theorem act_add' {H : Type} [Group H] (μ ν : H →₀ ℂ) (φ : H → ℂ) (g : H) : act (μ + ν) φ g = act μ φ g + act ν φ g := by
  unfold act
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by ring)

theorem act_single {H : Type} [Group H] (a : H) (c : ℂ) (φ : H → ℂ) (g : H) : act (Finsupp.single a c) φ g = c * φ (g * a) := by
  unfold act
  exact Finsupp.sum_single_index (by simp)

theorem core (Bs : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) {t₁ : v.adicCompletion k} (h1 : ‖t₁‖ < 1) {χ : ℕ → (v.adicCompletion k)ˣ → ℂ}
    {E : GL (Fin n) (v.adicCompletion k) → ℂ} {U} (hU : IsUnipotentCongruenceSubgroup v t₁ U) (hCT : OpenCellSection v χ U E) (hLE : HasLevelAlong v (MonoidHom.id _) t₁ E)
    {ι : Type} [Fintype ι] (ρ : ι → GL (Fin n) (v.adicCompletion k)) (hρ : ∀ q, ρ q ∈ KO v n)
    (Z : ∀ F, Ind χ F → HasLevelAlong v (MonoidHom.id _) t₁ F → (∀ q, F (ρ q) = 0) → F = 0) :
    ∀ (N : ℕ) (F : GL (Fin n) (v.adicCompletion k) → ℂ), Ind χ F → HasLevelAlong v (MonoidHom.id _) t₁ F →
      (Finset.univ.filter fun q => F (ρ q) ≠ 0).card ≤ N → ∃ μ : GL (Fin n) (v.adicCompletion k) →₀ ℂ, F = act μ E := by
  intro N
  induction N with
  | zero =>
    intro F hI hL hc
    refine ⟨0, ?_⟩
    rw [Z F hI hL fun q => by
      by_contra h
      have : q ∈ Finset.univ.filter fun q => F (ρ q) ≠ 0 := Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩
      rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hc)] at this
      simp at this]
    funext g; simp [act]
  | succ N ih =>
    intro F hI hL hc
    by_cases hz : ∀ q, F (ρ q) = 0
    · exact ⟨0, by rw [Z F hI hL hz]; funext g; simp [act]⟩
    push Not at hz
    obtain ⟨q₀, hq₀⟩ := hz
    set κ := ρ q₀ with hκd
    set w : GL (Fin n) (v.adicCompletion k) := κ⁻¹ * wl n with hw
    have hwK : w ∈ KO v n := (KO v n).mul_mem ((KO v n).inv_mem (hρ q₀)) (GeneralLinearForms.Proofs₂.TriangularSubgroupsLongWeyl.wl_mem_KO v)
    have key : ∀ x, E (x * w) ≠ 0 → F x = F κ * E (x * w) := by
      intro x hx
      obtain ⟨y, t, y', hy'U, hy, e⟩ := hCT.sup _ hx
      have hk : (w⁻¹)⁻¹ * y' * w⁻¹ ∈ PrincipalCongruenceSubgroup₉ v n t₁ := kl_normal Bs C ((KO v n).inv_mem hwK) (mem_congruence_of_isUnipotentCongruenceSubgroup Bs C h1 hU hy'U)
      have ex : x = y * dg t * (κ * ((w⁻¹)⁻¹ * y' * w⁻¹)) := by
        rw [eq_mul_inv_of_mul_eq e, hw]; group
      rw [e, mul_assoc (y * dg t), hCT.ind y t _ hy, hCT.one y' hy'U, mul_one]
      conv_lhs => rw [ex, hI y t _ hy]
      rw [show F (κ * ((w⁻¹)⁻¹ * y' * w⁻¹)) = F κ from hL _ hk κ, mul_comm]
    have he1 : E (κ * w) = 1 := by
      rw [hw, mul_inv_cancel_left]
      have := hCT.one 1 U.one_mem
      rwa [mul_one] at this
    obtain ⟨μ', hμ'⟩ := ih (fun x => F x - F κ * E (x * w)) (fun y t g hy => by
        show F (y * dg t * g) - F κ * E (y * dg t * g * w) = _ * (F g - F κ * E (g * w))
        rw [hI y t g hy, mul_assoc (y * dg t), hCT.ind y t _ hy]; ring)
      (fun κ' hκ' g => by
        show F (g * κ') - F κ * E (g * κ' * w) = F g - F κ * E (g * w)
        have e : g * κ' * w = g * w * (w⁻¹ * κ' * w) := by group
        rw [show F (g * κ') = F g from hL κ' hκ' g, e, show E (g * w * (w⁻¹ * κ' * w)) = E (g * w) from hLE _ (kl_normal Bs C hwK hκ') _])
      (by
        have hsub : (Finset.univ.filter fun q => F (ρ q) - F κ * E (ρ q * w) ≠ 0) ⊆ (Finset.univ.filter fun q => F (ρ q) ≠ 0).erase q₀ := by
          intro q hq
          have hq' := (Finset.mem_filter.1 hq).2
          have h0 : E (ρ q * w) = 0 := by
            by_contra h
            exact hq' (by rw [key _ h, sub_self])
          refine Finset.mem_erase.2 ⟨fun h => ?_, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
          · rw [h, ← hκd, he1] at h0; exact one_ne_zero h0
          · rwa [h0, mul_zero, sub_zero] at hq'
        have := Finset.card_le_card hsub
        have hmem : q₀ ∈ Finset.univ.filter fun q => F (ρ q) ≠ 0 := Finset.mem_filter.2 ⟨Finset.mem_univ _, hq₀⟩
        rw [Finset.card_erase_of_mem hmem] at this
        omega)
    refine ⟨μ' + Finsupp.single w (F κ), ?_⟩
    funext x
    rw [act_add', act_single, ← hμ']
    ring

theorem main : AdelicAnalysis.St_bas → SymmetricFunctions.LocalIwasawaDecomposition₃ → UnipotentSubgroupsCompact → St_e0 → AdelicAnalysis.St_cmp → NumberFieldPlaces.St_q1 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → GodementJacquet.ZetaIntegrandIntegrable → LocalZetaFunction.St_mod →
    ModulusWithGivenComponent → LevelIffLocalLevel → CongruenceSubgroupConjugate → LocallyConstantOfHasLevel → RecurrencesAndSeparation.CoefficientTranslationLinearity → PrincipalSeriesLevelGeneration := by
  intro hb hiwa hnrE he0 hc _ lcF _ _ _ _ _ _ _ _ _ k _ _ v n t₁ χ F ht₁ ht₁1 hM h1 hInd hLj
  have Bs := hb k
  have C := hc k n
  have pr : ProperSpace (v.adicCompletion k) := (lcF k v).1
  have spec : ∃ U : Subgroup (GL (Fin n) (v.adicCompletion k)), IsUnipotentCongruenceSubgroup v t₁ U ∧ OpenCellSection v χ U (E0 v t₁ χ) := by
    obtain ⟨U, hU, hUc⟩ := (hnrE k v n).2 t₁ ht₁1.le
    obtain ⟨F₀, hsup, hind, hone⟩ := (he0 k v n χ U hM fun y hy => ((hU y).1 hy).1).1
    have : ∃ F : GL (Fin n) (v.adicCompletion k) → ℂ, ∃ U, IsUnipotentCongruenceSubgroup v t₁ U ∧ OpenCellSection v χ U F :=
      ⟨F₀, U, hU, ⟨hind, ⟨fun y hy => ((hU y).1 hy).1, hUc, t₁, ht₁, fun y hy h => (hU y).2 ⟨hy, h⟩⟩, hone, hsup⟩⟩
    exact Classical.epsilon_spec this
  obtain ⟨U, hU, hCT⟩ := spec
  have hLE := (he0 k v n χ U hM fun y hy => ((hU y).1 hy).1).2.2 t₁ ht₁ ht₁1 h1 hU _ hCT
  obtain ⟨ι, _, r, hr, hcov⟩ := GeneralLinearForms.Proofs₂.TranslatesOfBigCell.cosets (KO v n) (KlS Bs C v t₁) (GeneralLinearForms.Proofs₂.ZonalSphericalFunction.isCompact_integralGL₈ C v)
    (isOpen_congruenceSubgroup₄ Bs C v ht₁) (KlS Bs C v t₁).one_mem (fun y _ h => h)
  obtain ⟨ϖ, hϖ⟩ := GeneralLinearForms.Proofs₂.UniformiserCompatibilityProof.unif_exists v
  refine core Bs C ht₁1 hU hCT hLE (fun q => (r q)⁻¹) (fun q => (KO v n).inv_mem (hr q)) (fun F hI hL h0 => ?_) _ F hInd hLj le_rfl
  funext g
  obtain ⟨l, ⟨y, x, hy, hx, e⟩, -⟩ := hiwa k v n ϖ hϖ g
  obtain ⟨q, hq⟩ := hcov x hx
  have hk : x * r q ∈ PrincipalCongruenceSubgroup₉ v n t₁ := (hq q).2 rfl
  have hk2 := kl_normal Bs C ((KO v n).inv_mem (hr q)) hk
  have ex : x = (r q)⁻¹ * (((r q)⁻¹)⁻¹ * (x * r q) * (r q)⁻¹) := by group
  rw [e, hI y _ x hy, ex, show F ((r q)⁻¹ * (((r q)⁻¹)⁻¹ * (x * r q) * (r q)⁻¹)) = F (r q)⁻¹ from hL _ hk2 _, h0 q, mul_zero]
  rfl

end GeneralLinearForms.Proofs₂.LevelFunctionsGenerated
