import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.Assembly.TestFormStatements
import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.TestVectors.KirillovConstruction
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.SupercuspidalConverse.HeckeLaurentPolynomials
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.SupercuspidalConverse.DeltaOperator
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.SupercuspidalConverse.AdelicDeltaMultiples

open NumberField IsDedekindDomain Filter Topology Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity
open GeneralLinearForms GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Main.Top WhittakerRestrictionsSpan
open GeneralLinearForms.ConverseTheoremPreliminaries (Eqv)

theorem testKernels_exist (L : St_local) (Hil : HilbertPeterssonConvolutionStatement) (Cl : St_class) : TestKernelsExist := by
  intro r hr h v₀ v₁ ne
  have H := Hil r hr
  have au (P : Probe r) (f) (hf : Au f) : Au (P.op f) := (keep H P.g₀.1 _).1 ((keep H P.g₁.1 _).1 hf)
  have K : IsCompactOpenType (KO v₁ r) fun _ => 1 := Ty_KO_one L
  by_cases h2 : 2 ≤ r
  swap
  · refine ⟨⟨v₀, v₁, ne, _, _, (Ty_KO_one L).generic_typeKernel L, K.generic_typeKernel L⟩, rfl, rfl, fun f hf => ⟨au _ f hf, ⟨(au _ f hf).inv, fun i _ _ => by omega⟩, fun t τ hτ => (hτ ?_).elim⟩⟩
    obtain ⟨φ, h0, hφ⟩ := τ.ex
    obtain ⟨pos, c, -⟩ := ((Cl r hr).1 τ).form φ h0 hφ
    exact ⟨φ, pos, c, hφ, rfl, fun k => absurd k h2⟩
  obtain ⟨δ, ϖ, l⟩ := existsLocalLevelsAndUniformisers_holds ℚ
  obtain ⟨J, χ, γ, A⟩ := converseParameterLists_ty_holds ℚ r v₀ (δ v₀) (ϖ v₀) h2 (l v₀).1 (l v₀).2
  have T : IsCompactOpenType J χ := ⟨A.mul, A.top.1, A.top.2, A.uni⟩
  have eqv (f : Fn r) : Eqv v₀ (δ v₀) (ϖ v₀) (convolutionAt v₀ (tk J χ) f) := fun u x g hx => by rw [T.eqv f ((A.mem x).2 ⟨u, hx⟩), A.val u x hx]
  obtain ⟨ν, D⟩ := Converse.s_delta ℚ (Converse.s_hecke ℚ) v₁ r h (L.un _)
  have g₁ := K.generic L ν fun W h1 h2 h3 h4 => by
    obtain ⟨ρ, h0, e⟩ := D.2
    rw [e W h1 (fun x hx g => (h2 x hx g).trans (mul_one _)) h4, h3, mul_one]
    exact ofReal_ne_zero.2 h0.ne'
  refine ⟨⟨v₀, v₁, ne, _, _, T.generic_typeKernel L, g₁⟩, rfl, rfl, fun f hf => ⟨au _ f hf,
    converseParameterLists_cu_holds ℚ r v₀ _ _ _ (l v₀).1 (l v₀).2 (au _ f hf).cont (au _ f hf).inv (eqv _), fun t τ hτ φ hφ => ?_⟩⟩
  refine ip_slice_op_eq_zero hr H _ T.norm_det_eq_one_of_typeKernel_ne_zero (K.norm_det_eq_one_of_translatedTypeKernel D.1.det) t hf hφ.toFa (by_contra fun c => hτ ?_)
  have api := (Cl r hr).1 τ
  have a : adj (adj (nk (KO v₁ r) (fun _ => 1) ν)) = nk (KO v₁ r) (fun _ => 1) ν := funext fun x => by simp [adj]
  have m₀ := (api.keep φ hφ).2.2.2 v₀ _ T.step
  have m₁ := (api.keep _ m₀).2.2.2 v₁ _ K.step
  simp only [a, T.adjoint_typeKernel, K.convolutionAt_nk_eq_act ν m₀.cont] at c
  have h0 : convolutionAt v₁ (tk (KO v₁ r) fun _ => 1) (convolutionAt v₀ (tk J χ) φ) ≠ 0 := fun z => c (by rw [z]; funext g; simp [WhittakerRays.act])
  have s := τ.sph v₁ _ h0 m₁ fun x hx g => (K.eqv _ hx g).trans (one_mul _)
  obtain ⟨pos, cf, -⟩ := api.form _ h0 m₁
  exact ⟨_, pos, cf, m₁, rfl, fun _ => ⟨⟨_, _, (l v₀).1, (l v₀).2, fun u x g hx => convolutionAt_eigen_other_place ne _ (fun g => eqv φ u x g hx) g⟩,
    _, s, (Converse.deltaMultipleProperties_of_delta D 1).gen _ _ s (by rwa [one_smul])⟩⟩

end UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity
