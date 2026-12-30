import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergGL2.CuspidalAndEisenstein
import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.Part04
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Finset
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.GlobalIntegralRelations
open SymplecticTransfer LocalHarmonicAnalysis AutomorphicRepresentationsGL LocalHarmonicAnalysis.StrongMultiplicityOne₂ RankinSelbergTheory.C4 Polynomial
open LocalHarmonicAnalysis.MirabolicRankinSelberg (lR ev_lR Xs residueCardNegPow_ne_zero poly_ev qc0 La quot_iff)
open AutomorphicComparison (GLv Rp)
variable {K : Type} [Field K] [NumberField K]
theorem eis_side22 (hF : FacEx) (hCr : CrudeSatakeBound) (hL : LocalTestVectorGLTwoGLTwo) {ρ : Cusp K (Fin 2)}
    {χ : Cusp K (Fin 1)} (uρ : ρ.Unitary) (uχ : χ.Unitary) {u₁ u₂ : ℂ} (hu : |(u₁ - u₂).re| < 1) {w : ArchimedeanGL₃ K 2 → ℂ}
    {φE : G K 2 → ℂ} {WE : ∀ v : Pl K, GLv (Fin 2) v → ℂ} (au : Au φE) {r : ℕ} {B : ℝ} (mg : HasModerateGrowth₃ r B φE) {z : ℂ}
    (cen : ∀ (τ : ℝ) g, φE (scA (aI τ) * g) = Complex.exp (z * τ) * φE g)
    (wk : PartialWhittakerCoefficient (χb K false) 1 φE = pW w WE)
    (loc : ∀ v, WE v ∈ Wh (Ich χ u₁ u₂ v) (psi v)⁻¹ ∧ WE v 1 = 1 ∧ Continuous (WE v) ∧
      ∀ u, SymplecticTransfer.UniT u → ∀ g, WE v (u * g) = ((psi v)⁻¹ (SymplecticTransfer.supA u.val) : ℂ) * WE v g)
    (cs : ∀ β : Pl K → Fin 1 → ℂ, (∀ᶠ v in cofinite, HeckeM (χ.loc v) (β v)) →
      ∀ᶠ v in cofinite, SymplecticTransfer.IsCasselmanShalika (psi v)⁻¹ (bt2 v (β v 0) u₁ u₂) (WE v))
    (x0 : ArchimedeanGL₃ K 2) {Ψ Ψd : ℂ → ℂ} (d : Differentiable ℂ Ψd)
    (hd : ∀ W φ' W' Φ (z : ℂ), Adm true ρ W → Aut' 0 φ' (fun h => w (h * x0)) W' →
      (∀ (τ : ℝ) g, φ' (scA (aI τ) * g) = Complex.exp (z * τ) * φ' g) → AdmΦ Φ → ∃ c : ℂ,
        HasDualCommonContinuation (fun s => (s - 1 - c) * (s - c)) Ψ Ψd (fun v => PsiE (W v) (W' v) (Φ v))
          fun v => PsiE (tilde (W v)) (tilde (W' v)) (hat (psi v) (Φ v)))
    {a₁ b₁ : ℂ → ℂ} (hG : ∀ P Pd ε, IsLocalFactorData ρ χ P Pd ε → ∃ f g Q : ℂ → ℂ, Differentiable ℂ f ∧ Differentiable ℂ g ∧
      Differentiable ℂ Q ∧ Q ≠ 0 ∧ LfK P Q f ∧ LfK Pd (fun s => Q (1 - s)) g ∧
        ∀ s, f s * b₁ s = a₁ s * (∏ᶠ v, ε v s) * g (1 - s)) :
    ∃ C : ℂ → ℂ, Differentiable ℂ C ∧ C ≠ 0 ∧ ∀ᶠ s in lR,
      C s * (a₁ (s + u₁) * a₁ (s + u₂) * Ψ s - 1 * Ψd (1 - s) * (b₁ (s + u₁) * b₁ (s + u₂))) = 0 := by
  classical
  obtain ⟨D0⟩ := exDat hF hCr two_pos one_pos uρ uχ
  have hcs := cs D0.β (D0.S.finite_toSet.compl_mem_cofinite |> Filter.Eventually.mono <| fun v hv => D0.h' v hv)
  set T := (Filter.eventually_cofinite.1 hcs).toFinset
  set D := RankinSelbergTheory.GlobalIntegralRelations.CuspidalEisensteinData.ext D0 T
  obtain ⟨P₁, Pd₁, ε₁, J₁⟩ := exJ D two_pos one_pos
  obtain ⟨f₁, g₁, Q₁, hf₁, hg₁, hQ₁, Q₁0, lf₁, lg₁, fe₁⟩ := hG P₁ Pd₁ ε₁ J₁
  have nT : ∀ v ∉ D.S, SymplecticTransfer.IsCasselmanShalika (psi v)⁻¹ (bt2 v (D.β v 0) u₁ u₂) (WE v) := fun v hv => by
    have h2 := (Finset.notMem_union.1 hv).2
    have h3 : SymplecticTransfer.IsCasselmanShalika (psi v)⁻¹ (bt2 v (D0.β v 0) u₁ u₂) (WE v) := by simpa [T] using h2
    exact h3
  have aes : AeS WE := RankinSelbergTheory.C4.ae_spherical_of_isCasselmanShalika (S := D.S) nT
  have pk := euler_data_glTwo_eisenstein D J₁ u₁ u₂ (Ψ := Ψ) (Ψd := Ψd) hQ₁ Q₁0 hf₁ lf₁ (fun v => by
      obtain ⟨W, hW, Φ, hΦ, h1, e', q, r⟩ := hL K ρ χ u₁ u₂ v (P₁ v) (Pd₁ v) (ε₁ v) (WE v) uρ uχ hu (J₁ v) (loc v).1
        (loc v).2.1
      exact ⟨W, hW, Φ, hΦ, h1, e', q, fun s => r s⟩)
    nT fun W Φ hW hΦ => hd W _ WE Φ z hW
      (automorphicDatum_zero_arch_rightTranslate au mg wk aes (fun v => (loc v).2.2.1) (fun v => (loc v).2.2.2) x0) (central_exp_rightTranslate cen _) hΦ
  have lg2 : LfK (P2 Pd₁ (-u₁) (-u₂)) (fun s => Q₁ (1 - s + u₁) * Q₁ (1 - s + u₂))
      fun s => g₁ (s + -u₁) * g₁ (s + -u₂) := by
    convert isFinitePart_mul_shift lg₁ (-u₁) (-u₂) using 2
    ring_nf
  have dG : Differentiable ℂ fun s => g₁ (s + -u₁) * g₁ (s + -u₂) := by fun_prop
  have dQ : Differentiable ℂ fun s => Q₁ (s + u₁) * Q₁ (s + u₂) := by fun_prop
  have dQ1 : Differentiable ℂ fun s => Q₁ (s + u₁) := by fun_prop
  have dQ2 : Differentiable ℂ fun s => Q₁ (s + u₂) := by fun_prop
  refine rel (Q := fun s => Q₁ (s + u₁) * Q₁ (s + u₂)) pk d dG dQ (mul_ne dQ1 dQ2 (shift_ne Q₁0 u₁) (shift_ne Q₁0 u₂))
    (isFinitePart_mul_shift lf₁ u₁ u₂) lg2 one_ne_zero fun s => ?_
  have h1 := fe₁ (s + u₁)
  have h2 := fe₁ (s + u₂)
  have fin : ∀ c, (Function.mulSupport fun v => ε₁ v c).Finite := fun c =>
    D.S.finite_toSet.subset fun v h => by_contra fun l => h (by show ε₁ v c = 1; rw [(D.unr two_pos one_pos J₁ v l).2.2]; rfl)
  rw [finprod_mul_distrib (fin _) (fin _)]
  have e1 : 1 - s + -u₁ = 1 - (s + u₁) := by ring
  have e2 : 1 - s + -u₂ = 1 - (s + u₂) := by ring
  show f₁ (s + u₁) * f₁ (s + u₂) * (b₁ (s + u₁) * b₁ (s + u₂)) =
    a₁ (s + u₁) * a₁ (s + u₂) * ((∏ᶠ v, ε₁ v (s + u₁)) * ∏ᶠ v, ε₁ v (s + u₂)) * (g₁ (1 - s + -u₁) * g₁ (1 - s + -u₂))
  rw [e1, e2]
  linear_combination (f₁ (s + u₂) * b₁ (s + u₂)) * h1 + (a₁ (s + u₁) * (∏ᶠ v, ε₁ v (s + u₁)) * g₁ (1 - (s + u₁))) * h2
theorem multiplicativityGL2GL2_of_localTestVector (hGD : GenDualE) (hBes : MaassWhittakerBesselFactorisation) (hF : FacEx) (hCr : CrudeSatakeBound) (hEnt : ConjugateRankinSelbergEntire) (hE : EisensteinWithArchWhittaker)
    (hL : LocalTestVectorGLTwoGLTwo) : BaseChangeAndInduction.Mul22 := by
  intro k _ ρ π χ e u₁ u₂ a b a₁ b₁ uρ uπ uχ hDu hMI hu hS hG hG₁ s
  obtain ⟨w, hwg, hfac⟩ := hBes k π e u₁ u₂ uπ hMI hu
  obtain ⟨x0, hx0, hz⟩ := archWhittaker_ne_zero_and_neg_one_invariant hwg
  obtain ⟨Ψ, Ψd, d, d0, hd⟩ := hGD k ρ (fun h => w (h * x0)) uρ
    (hwg.1.comp (continuous_mul_right x0)) (fun u hu g => by simp only [mul_assoc]; exact archWhittaker_unipotent_mul hwg hu _)
    (by simpa using hx0)
  obtain ⟨D⟩ := exDat hF hCr two_pos two_pos uρ uπ
  obtain ⟨P, Pd, ε, J⟩ := exJ D two_pos two_pos
  have pk := cusp_side22 hF hEnt uρ uπ D J hfac hx0 hz hd
  rw [gam_iff'] at hG hG₁
  obtain ⟨ha, hb, a0, b0, hG⟩ := hG
  obtain ⟨f, g, Q, hf, hg, hQ, Q0, lf, lg, fe⟩ := hG P Pd ε J
  obtain ⟨C₁, dC₁, C₁0, h1⟩ := rel pk d hg hQ Q0 lf lg one_ne_zero fe
  obtain ⟨φE, WE, au, ⟨r, B, mg⟩, ⟨z, cen⟩, wk, loc, cs⟩ := hE k χ e u₁ u₂ w uχ hS hu hwg
  obtain ⟨ha₁, hb₁, -, -, hG₁⟩ := hG₁
  obtain ⟨C₂, dC₂, C₂0, h2⟩ := eis_side22 hF hCr hL uρ uχ hu au mg cen wk loc cs x0 d hd hG₁
  exact combine d d0 dC₁ dC₂ C₁0 C₂0 ha hb (A := fun s => a₁ (s + u₁) * a₁ (s + u₂))
    (B := fun s => b₁ (s + u₁) * b₁ (s + u₂)) (by fun_prop) (by fun_prop) h1 h2 s
theorem multiplicativityGL2GL2_of_global (hGD : GenDualE) (hBes : MaassWhittakerBesselFactorisation) (hF : FacEx) (hCr : CrudeSatakeBound) (hEnt : ConjugateRankinSelbergEntire) (hE : EisensteinWithArchWhittaker) : BaseChangeAndInduction.Mul22 :=
  multiplicativityGL2GL2_of_localTestVector hGD hBes hF hCr hEnt hE (RankinSelbergTheory.LocalTestVectors.localTestVectorGLTwoGLTwo_of_facEx hF)
end RankinSelbergTheory.GlobalIntegralRelations
