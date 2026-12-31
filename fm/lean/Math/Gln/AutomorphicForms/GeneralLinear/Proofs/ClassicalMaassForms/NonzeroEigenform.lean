import Gln.AutomorphicForms.GeneralLinear.ClassicalMaassForms.EigenformAdelic
import Gln.AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.LocalGroups.CongruenceSubgroup

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.MaassNonvanishing
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ClassicalMaassForms GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SmoothVectors₃

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem scalarMatrix_mul_comm₈ {A : Type} [CommRing A] {n : ℕ} (t : Aˣ) (g : GL (Fin n) A) : blockScalarDiagonal n t * g = g * blockScalarDiagonal n t := by
  apply Units.ext
  rw [Units.val_mul, Units.val_mul]
  ext a b
  simp [blockScalarDiagonal, diagonal_mul, mul_diagonal, mul_comm]

def cL : AdelicBoundedContinuous k n →ₗ[ℂ] (G k n → ℂ) where
  toFun := fun φ => ⇑φ
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

theorem mem_cL (P : Submodule ℂ (AdelicBoundedContinuous k n)) (φ : AdelicBoundedContinuous k n) : (⇑φ : G k n → ℂ) ∈ P.map cL ↔ φ ∈ P :=
  ⟨fun ⟨ψ, hψ, h⟩ => (DFunLike.coe_injective (show ⇑ψ = ⇑φ from h)) ▸ hψ, fun h => ⟨φ, h, rfl⟩⟩

theorem hecke_smul {v : Pl k} (t : GL (Fin n) (v.adicCompletion k)) (c : ℂ) (F : G k n → ℂ) :
    hecke v t (c • F) = c • hecke v t F := by
  funext g
  simp only [hecke, Pi.smul_apply]
  rw [smul_finsum]
  refine finsum_congr fun h => ?_
  rw [smul_finsum]

section ipl
variable [AdeleTopologyProperties k] [IsFiniteMeasure (mu0 k n)]
theorem int_mul (f g : AdelicBoundedContinuous k n) : Integrable (fun x => f x * conj (g x)) (mu0 k n) := (f * star g).integrable _
theorem innerProduct_add_right₂ (f g h : AdelicBoundedContinuous k n) : ip ⇑f ⇑(g + h) = ip ⇑f ⇑g + ip ⇑f ⇑h := by
  simp only [ip, BoundedContinuousFunction.coe_add, Pi.add_apply, map_add, mul_add]
  exact integral_add (int_mul f g) (int_mul f h)
theorem innerProduct_smul_right (a : ℂ) (f h : AdelicBoundedContinuous k n) : ip ⇑f ⇑(a • h) = conj a * ip ⇑f ⇑h := by
  simp only [ip, BoundedContinuousFunction.coe_smul, smul_eq_mul, map_mul]
  rw [← integral_const_mul]
  congr 1; funext x; ring
end ipl

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → ConverseTheoremPreliminaries.St_base → SmoothVectors₃.AllRightTranslationProperties → ConverseTheoremPreliminaries.SliceMeasureIntegration → KernelsHeckeCharacters.KernelConvolutionProperties → BoundedLevelSubspaceStable → ClassicalHecke.HeckeEigenformsSpanFiniteDim → EigenfunctionOfConvolutionCube → GoodSpaceContainsCuspForm := by
  intro hb hcmp _ hrt hslz hcv hspc heig hEnE k _ _ _ n P w M α hn hG hw hCu hZi hMd hK hne
  obtain ⟨c, E, hc, hfd, hE, e, heE, hip⟩ := hEnE k n P w M α hn hG hw hCu hZi hMd hK hne
  have R := hrt k n
  have C := hcmp k n
  have hst : IsStableUnderCentreAndUnramified M (P.map cL) := by
    rintro _ ⟨φ, hφ, rfl⟩
    exact ⟨fun z => ⟨RankinSelbergDefinitions.RightTranslationOperator₂ (blockScalarDiagonal n z) φ, hG.2.1 φ hφ _, funext fun g => R.app _ g φ⟩,
      fun v y _ => ⟨RankinSelbergDefinitions.RightTranslationOperator₂ (finitePlaceEmbedding v y) φ, hG.2.1 φ hφ _, funext fun g => R.app _ g φ⟩⟩
  obtain ⟨E₁, hE₁, hk₁⟩ := hspc k n M _ hMd hst
  have kv : ∀ v, ‖pv v M.val‖ = 1 → ∀ κ ∈ KO v n, Near Set.univ 0 M (finitePlaceEmbedding v κ : G k n) := fun v hv κ hκ =>
    ⟨by rw [(C.jF v κ).1]; simp, fun u hu => absurd (Set.mem_univ u) hu, fun u => by
      by_cases e : u = v
      · subst e
        rw [(C.jF u κ).2.1, hv]
        refine ⟨hκ, fun a b => ?_⟩
        rw [Matrix.sub_apply, sub_eq_add_neg]
        refine GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_klS.norm_add_le_of_le_adicCompletion (hb k) _ _ ((C.ko u κ).1 hκ a b).1 ?_
        rw [norm_neg, Matrix.one_apply]; split_ifs <;> simp
      · rw [(C.jF v κ).2.2 u e]; exact ⟨one_mem _, fun a b => by simp⟩⟩
  have hkeep : ∀ φ ∈ E, (∀ z, RankinSelbergDefinitions.RightTranslationOperator₂ (blockScalarDiagonal n z) φ ∈ E) ∧ ∀ v ϖ, ‖pv v M.val‖ = 1 → Unif v ϖ → ∀ i ≤ n,
      ∃ ψ ∈ E, ⇑ψ = hecke v (blockScalarDiagonal i ϖ) φ := by
    intro φ hφ
    obtain ⟨hP, hV, hcφ⟩ := (hE φ).1 hφ
    have h1 : φ ∈ E₁ := (hE₁ φ).2 ⟨hV, (mem_cL P φ).2 hP⟩
    obtain ⟨ha, hb'⟩ := hk₁ φ h1
    refine ⟨fun z => ?_, fun v ϖ hv hϖ i hi => ?_⟩
    · obtain ⟨hV', hP'⟩ := (hE₁ _).1 (ha z)
      refine (hE _).2 ⟨(mem_cL P _).1 hP', hV', funext fun g => ?_⟩
      have h2 := congrFun hcφ (g * blockScalarDiagonal n z)
      simp only [Pi.smul_apply, R.app] at h2 ⊢
      rw [← h2]
      simp only [cv, R.app]
      congr 1; funext y
      rw [mul_assoc g y, ← scalarMatrix_mul_comm₈, ← mul_assoc]
    · obtain ⟨ψ, hψ, hψe⟩ := hb' v ϖ hv hϖ i hi
      obtain ⟨hV', hP'⟩ := (hE₁ _).1 hψ
      refine ⟨ψ, (hE _).2 ⟨(mem_cL P _).1 hP', hV', ?_⟩, hψe⟩
      rw [hψe, (hcv k n M α φ hK φ.continuous).2.2.2.2.2 v ϖ hϖ i hi
        (fun x hx g => hV.2.2 _ g (kv v hv x hx)), hcφ, hecke_smul]
  have hsp := heig k n hn M E hfd hMd (fun φ hφ => ((hE φ).1 hφ).2.1) hkeep heE
  by_contra hcon
  have hcon' : ∀ g₀ ∈ P, IsBoundedCuspidalOfLevel M g₀ → IsCuspForm (⇑g₀ : G k n → ℂ) →
      (∀ u, ‖pv u M.val‖ = 1 → ∃ b, Sat u (⇑g₀ : G k n → ℂ) b) → ip w g₀ = 0 :=
    fun g h1 h2 h3 h4 => by_contra fun h5 => hcon ⟨g, h1, h2, h3, h4, h5⟩
  apply hip
  haveI := (hslz k n hn).1
  refine Submodule.span_induction (p := fun (x : AdelicBoundedContinuous k n) _ => ip (⇑w) (⇑x) = 0) ?_ ?_ ?_ ?_ hsp
  · rintro x ⟨hx, hcu, hs⟩
    exact hcon' x ((hE x).1 hx).1 ((hE x).1 hx).2.1 hcu hs
  · simp [ip]
  · intro x y _ _ hx hy
    rw [innerProduct_add_right₂, hx, hy, add_zero]
  · intro a x _ hx
    rw [innerProduct_smul_right, hx, mul_zero]

end GeneralLinearForms.Proofs₂.MaassNonvanishing
