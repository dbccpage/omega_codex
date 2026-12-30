import Gln.ArtinConjecture.GaloisFields.Statements.GammaFactors.FunctionalEquationHypotheses
import Gln.ArtinConjecture.GaloisFields.LFunctions.EpsilonGammaBounds.GammaFactor
set_option autoImplicit false
open NumberField Filter Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ArchimedeanGammaIdentity
open ArtinGalois.Par ArtinGalois.FieldTowers DworkFamily.St ArtinGalois.PW

theorem co_shape (M : Multiset (ℤ × ℂ)) (l l' : Multiset ℤ)
    (h1 : M.map (fun c => c.2 + (c.1 : ℂ) / 2) = l.map fun m : ℤ => (m : ℂ))
    (h2 : M.map (fun c => c.2 - (c.1 : ℂ) / 2) = l'.map fun m : ℤ => (m : ℂ))
    (hb : ∀ c ∈ M, |c.2.re| < 1 / 2) : M = l.map fun m : ℤ => (2 * m, (0 : ℂ)) := by
  have key : ∀ c ∈ M, c = ((2 * ⌊(c.2 + (c.1 : ℂ) / 2).re⌋ : ℤ), (0 : ℂ)) := by
    intro c hc
    obtain ⟨x, -, ex⟩ := Multiset.mem_map.1
      (by rw [← h1]; exact Multiset.mem_map_of_mem (fun c : ℤ × ℂ => c.2 + (c.1 : ℂ) / 2) hc)
    obtain ⟨y, -, ey⟩ := Multiset.mem_map.1
      (by rw [← h2]; exact Multiset.mem_map_of_mem (fun c : ℤ × ℂ => c.2 - (c.1 : ℂ) / 2) hc)
    have e2 : c.2 = ((x + y : ℤ) : ℂ) / 2 := by push_cast; rw [ex, ey]; ring
    have hre := hb c hc
    rw [e2] at hre
    have h5 : (((x + y : ℤ) : ℂ) / 2).re = ((x + y : ℤ) : ℝ) / 2 := by simp
    rw [h5, abs_div] at hre
    have h6 : |((x + y : ℤ) : ℝ)| < 1 := by
      have : |(2 : ℝ)| = 2 := abs_two
      rw [this] at hre; linarith
    have h7 : |x + y| < 1 := by exact_mod_cast h6
    have hxy : x + y = 0 := by
      obtain ⟨h8, h9⟩ := abs_lt.1 h7
      omega
    have hc2 : c.2 = 0 := by rw [e2, hxy]; simp
    have hc1 : ((c.1 : ℤ) : ℂ) = ((2 * x : ℤ) : ℂ) := by
      push_cast
      have := ex
      rw [hc2, zero_add] at this
      linear_combination -2 * this
    have hc1' : c.1 = 2 * x := by exact_mod_cast hc1
    have hfl : ⌊(c.2 + (c.1 : ℂ) / 2).re⌋ = x := by rw [← ex]; simp
    rw [hfl]
    ext
    · exact hc1'
    · exact hc2
  calc M = M.map (fun c : ℤ × ℂ => ((2 * ⌊(c.2 + (c.1 : ℂ) / 2).re⌋ : ℤ), (0 : ℂ))) := by
        conv_lhs => rw [← Multiset.map_id M]
        exact Multiset.map_congr rfl key
    _ = (M.map fun c => c.2 + (c.1 : ℂ) / 2).map (fun z : ℂ => ((2 * ⌊z.re⌋ : ℤ), (0 : ℂ))) := by
        rw [Multiset.map_map]; rfl
    _ = _ := by
        rw [h1, Multiset.map_map]
        refine Multiset.map_congr rfl fun m _ => ?_
        simp

variable {k : Fld} [NumberField k] [IsCMField k]

omit [IsCMField k] in
theorem infinitesimalCharacter_eq_map_intCast (hT : ArtinGalois.AutomorphicAnalyticInputs.Tree) (f : RamanujanSelberg.Form k) (hf : ArtinGalois.Aut.Sph f.φ) (τ : k →+* ℂ) (l : Multiset ℤ)
    (hl : RamanujanSelberg.HasInfinitesimalCharacter τ f.φ (l.map fun m : ℤ => (m : ℂ))) : ArtinGalois.AutomorphicAnalyticInputs.formInfinitesimalCharacter f τ = l.map fun m : ℤ => (m : ℂ) := by
  obtain ⟨-, h1, -⟩ := hT.conductorInfCharCompat₂ k f hf
  have hS : ArtinGalois.AutomorphicAnalyticInputs.HasFormInfinitesimalCharacter f τ (l.map fun m : ℤ => (m : ℂ)) :=
    ⟨f.φ, Submodule.subset_span ⟨hf, f.cusp, Eventually.of_forall fun _ _ h => h⟩, f.cusp.ne, hl⟩
  have hex : ∃ l', ArtinGalois.AutomorphicAnalyticInputs.HasFormInfinitesimalCharacter f τ l' := ⟨_, hS⟩
  unfold ArtinGalois.AutomorphicAnalyticInputs.formInfinitesimalCharacter
  rw [dif_pos hex]
  exact (h1 τ).unique hex.choose_spec hS

theorem member_co (hT : ArtinGalois.AutomorphicAnalyticInputs.Tree) {f : RamanujanSelberg.Form k} (hf : ArtinGalois.Aut.Sph f.φ) (l : (k →+* ℂ) → Multiset ℤ)
    (hw : HasWeight l f) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (h : LocalCorrespondence.IsLocalLanglandsData a ε r) {φ : Fam k} (hφ : OfForm r f φ)
    (w : InfinitePlace k) (hw' : w.IsComplex) : φ.co w hw' = (l w.embedding).map fun m : ℤ => (2 * m, (0 : ℂ)) := by
  obtain ⟨-, -, h2⟩ := hT.conductorInfCharCompat₂ k f hf
  obtain ⟨e1, e2⟩ := h2 a ε r h φ hφ w hw'
  rw [infinitesimalCharacter_eq_map_intCast hT f hf _ _ (hw _)] at e1 e2
  refine co_shape _ _ _ e1.symm e2.symm fun c hc => ?_
  have h3 := (hT.ms a ε r h k f φ hf hφ).2.2 w hw' c hc
  have h4 : 0 < 1 / ((f.n : ℝ) ^ 2 + 1) := by positivity
  linarith

theorem gam_eq (hT : ArtinGalois.AutomorphicAnalyticInputs.Tree) (Tw : Tower2 k) (π : Form k) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec}
    (h : LocalCorrespondence.IsLocalLanglandsData a ε r) {ψ : Fam k} (hψ : OfForm r π.out.1 ψ) (u : ℂ) :
    ArtinGalois.AsaiFamilyMasses.gam Tw π u = gamInf Tw (fun w => ψ.co w (IsTotallyComplex.isComplex w)) u := by
  rw [ArtinGalois.AsaiFamilyMasses.gam]
  congr 1
  funext w
  obtain ⟨P, hP, -⟩ := ArtinGaloisProofs.EpsilonGammaBounds.inf_par hT (f := π.out.1) π.out.2.1
  have ex : ∃ Q, ∀ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r → ∀ φ, OfForm r π.out.1 φ → φ.co w (IsTotallyComplex.isComplex w) = Q :=
    ⟨P w, hP w⟩
  rw [dif_pos ex]
  exact (ex.choose_spec a ε r h ψ hψ).symm

theorem quot_eq (Q : ComplexParameter₅) (u : ℂ) : epsilonComplex Q * invLFactorComplex Q (1 / 2 + u) / invLFactorComplex (dualComplex Q) (1 / 2 - u) =
    (Q.map fun c => I ^ c.1.natAbs * ComplexGammaFactor (1 / 2 - u - c.2 + (c.1.natAbs : ℂ) / 2) /
      ComplexGammaFactor (1 / 2 + u + c.2 + (c.1.natAbs : ℂ) / 2)).prod := by
  have hG : ∀ z, ComplexGammaFactor z = Gammaℂ z := fun z => by unfold ComplexGammaFactor Gammaℂ; ring
  unfold epsilonComplex invLFactorComplex dualComplex
  simp only [Multiset.map_map]
  rw [← Multiset.prod_map_mul, ← Multiset.prod_map_div]
  refine congrArg Multiset.prod (Multiset.map_congr rfl fun c _ => ?_)
  simp only [Function.comp_apply, Int.natAbs_neg, hG]
  have e : (1 / 2 - u + -c.2 + (c.1.natAbs : ℂ) / 2) = 1 / 2 - u - c.2 + (c.1.natAbs : ℂ) / 2 := by ring
  rw [e]
  simp only [div_inv_eq_mul]
  ring

theorem fac_prod (L : Multiset ℤ) (P : Multiset (ℤ × ℂ)) (u : ℂ) :
    ((L ×ˢ P).map fun x =>
      let m : ℤ := |2 * x.1 + x.2.1|
      I ^ m.natAbs * ComplexGammaFactor (1 / 2 - u - x.2.2 + (m : ℂ) / 2) / ComplexGammaFactor (1 / 2 + u + x.2.2 + (m : ℂ) / 2)).prod =
    epsilonComplex (tensorComplex (L.map fun m : ℤ => (2 * m, (0 : ℂ))) P) * invLFactorComplex (tensorComplex (L.map fun m : ℤ => (2 * m, (0 : ℂ))) P) (1 / 2 + u) /
      invLFactorComplex (dualComplex (tensorComplex (L.map fun m : ℤ => (2 * m, (0 : ℂ))) P)) (1 / 2 - u) := by
  rw [quot_eq]
  refine congrArg Multiset.prod ?_
  simp only [tensorComplex, SProd.sprod, Multiset.product, Multiset.map_bind, Multiset.bind_map, Multiset.map_map]
  refine Multiset.bind_congr fun m _ => Multiset.map_congr rfl fun d _ => ?_
  simp only [Function.comp_apply, zero_add]
  have e : ((|2 * m + d.1| : ℤ) : ℂ) = (((2 * m + d.1).natAbs : ℕ) : ℂ) := by
    rw [← Int.natCast_natAbs, Int.cast_natCast]
  rw [e, Int.natAbs_abs]

end ArtinGaloisProofs.ArchimedeanGammaIdentity
