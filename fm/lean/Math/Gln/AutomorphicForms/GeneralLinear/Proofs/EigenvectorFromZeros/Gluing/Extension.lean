import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.Gluing.ExtensionHeckeEigenvalues

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.GluingExtension
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem sat (hcos : St_cos) (A : AdelicGLComponentProperties k (m + 1)) (Am : AdelicGLComponentProperties k m) (X : Dat k m) (hw : CongruenceSubgroupWeakApproximation) {Φ' : G k (m + 1) → ℂ}
    (hΦ : ∀ g γ, Cong X.S X.M (rat γ * g) → Φ' g = X.B (off A X.S (rat γ * g)))
    (hb : X.Bas) (hI : ∀ x : G k (m + 1), gv X.v x = 1 → (∀ g, X.Φ (g * x) = X.Φ g) → ∀ g, X.B (g * x) = X.B g)
    (hsm : ∀ g ∈ SmallerGroupLocus X.S, Summable fun j : ℕ => X.α⁻¹ ^ j * hp (ep' X.v X.ϖ) m j X.Φ (g * uh (finitePlaceEmbedding X.v (blockScalarDiagonal m X.ϖ))))
    (hR : ∀ j, ∃ μ : GL (Fin m) (X.v.adicCompletion k) →₀ ℂ, ∀ g, hp (ep' X.v X.ϖ) m j X.Φ g = μ.sum fun x c => c * X.Φ (g * uh (finitePlaceEmbedding X.v x)))
    (u : Pl k) (hu : u ∉ X.S) (a : Multiset ℂ) (hS : Sat u X.Φ a) : Sat u Φ' a := by
  obtain ⟨h1, h2, h3⟩ := hS
  have huv : u ≠ X.v := fun e => hu (e ▸ hb.mem)
  have hof : ∀ y, Ofs X.S (finitePlaceEmbedding u y : G k (m + 1)) := fun y w hw' => (A.jF u y).2.2 w fun e => hu (e ▸ hw')
  refine ⟨h1, fun κ hκ g => ?_, fun ϖ hϖ i hi g => ?_⟩
  · obtain ⟨o, ho, e0, h⟩ := tr0 A X hw hΦ g
    rw [h _ (congruent_of_trivial_on (hof κ)), offPart_finEmbed A hu, hI _ ((A.jF u κ).2.2 _ huv.symm) (fun g => h2 κ hκ g), e0]
  · obtain ⟨o, ho, e0, h⟩ := tr0 A X hw hΦ g
    have fin := orbit_fin hcos u i ϖ hϖ hi
    have hs : ∀ g, ∑ h ∈ fin.toFinset, X.Φ (g * finitePlaceEmbedding u h.out) = √(q u) ^ (i * (m + 1 - i)) * a.esymm i * X.Φ g := fun g => by
      rw [← h3 ϖ hϖ i hi g, hecke, finsum_mem_eq_finite_toFinset_sum _ fin]
    rw [hecke, finsum_mem_eq_finite_toFinset_sum _ fin, e0]
    simp only [h _ (congruent_of_trivial_on (hof _)), offPart_finEmbed A hu]
    refine hk A Am X huv _ _ _ hs hsm hR o fun h _ => mem_YH_of_ofs fun w hw' => ?_
    rw [map_mul, ho w hw', hof _ w hw', mul_one]

theorem main : EigenvectorFromZeros.AdelicBasicFactsHold → AdelicAnalysis.St_cmp → SymmetricFunctions.St_cos → ConverseTheoremPreliminaries.CongruenceSubgroupWeakApproximation → GodementJacquet.ModerateGrowthHeightBound → EigenvectorFromZeros.St_Bcv → EigenvectorFromZeros.St_Bsm → EigenvectorFromZeros.St_inv → EigenvectorFromZeros.St_inv2 → EigenvectorFromZeros.St_hpR → EigenvectorFromZeros.St_ext := by
  intro _ hc hcos hw hmg hBcv hBsm _ hi2 hR k _ _ _ _ m X a hb hd H hS
  have A := hc k (m + 1)
  have Am := hc k m
  obtain ⟨Φ', hΦ⟩ := GeneralLinearForms.Proofs₂.PoincareSumExpansion.phi_ex (T := X.S) (M := X.M) hw (fun x => X.B (off A X.S x))
    (fun δ hδ x => u_inv A X H δ hδ x)
  have hI : ∀ x : G k (m + 1), gv X.v x = 1 → (∀ g, X.Φ (g * x) = X.Φ g) → ∀ g, X.B (g * x) = X.B g :=
    fun x hx hx' g => (hi2 k m X x hx hx' g).2
  obtain ⟨hBc, hBg⟩ := hBcv k m X hb hd
  have hcont := cont A X hw hΦ hb hI hBc
  have hinv : IsInvariantRationalUnipotentFromRow (m + 1) Φ' := GeneralLinearForms.Proofs₂.PoincareSumExpansion.phi_inv (u := fun x => X.B (off A X.S x)) hw hΦ
  have hlev := lev A X hw hΦ hb hI
  obtain ⟨C, hC⟩ := hR k m X.v X.ϖ hb.unif
  have hR' : ∀ j, ∃ μ : GL (Fin m) (X.v.adicCompletion k) →₀ ℂ, ∀ g,
      hp (ep' X.v X.ϖ) m j X.Φ g = μ.sum fun x c => c * X.Φ (g * uh (finitePlaceEmbedding X.v x)) := fun j => by
    obtain ⟨μ, μ', -, -, -, -, h⟩ := hC j
    exact ⟨μ', fun g => ((h X.Φ hb.kH).2.2 g).2⟩
  exact ⟨Φ', hmg k (m + 1) Φ' X.M hcont hinv hlev (growth_bound A X hw hΦ hBg), hinv, hlev,
    fun u hu => sat hcos A Am X hw hΦ hb hI (hBsm k m X hb hd) hR' u hu _ (hS u hu), extension_eq_of_trivial_on A X hw hΦ⟩

end GeneralLinearForms.Proofs₂.GluingExtension
