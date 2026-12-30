import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.SmoothingAverages
import Gln.Functoriality.SmallRank.EllipticCurves.RealJInvariant.WeierstrassTwists
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.PrescribedCompletion
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.WildCharacters
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter
open AutomorphicRepresentationsGL (Cusp Hecke incl)
open AutomorphicTensorProduct (twI)
noncomputable section
namespace TotallyRealModularity

namespace WeierstrassTwists
theorem good_F' (gm : GoodModelsExist) (tw2 : QuadraticTwistAlmostAllPlaces) (gs : GoodModelsStableSplitExtension) {F K F' K'' : Fld} [NumberField F] [NumberField K] [NumberField F']
    [NumberField K''] (hFK : F ≤ K) (hFF' : F ≤ F') (hKK : K ≤ K'') (hF'K : F' ≤ K'') (A B : F) (δ : K) (δ₀ : F')
    {y : Qb} (hyK : y ∈ K'') (hy : y ≠ 0) (hδ₀ : (δ₀ : Qb) = y ^ 2 * δ) (W : WeierstrassCurve K) [W.IsElliptic]
    (C : WeierstrassCurve.VariableChange K) (hC : C • W = tw (incl hFK A) (incl hFK B) δ) (P : Ideal Zb)
    (hP : P.IsMaximal) (hG : Good W (pl K P hP)) (l1 : loc K P ≤ Gal K'') (l2 : loc F' P ≤ Gal K'') :
    q (pl F' P hP) = q (pl K P hP) ∧ GoodM (tw (incl hFF' A) (incl hFF' B) δ₀) (pl F' P hP) (a W (pl K P hP)) := by
  obtain ⟨b, hb⟩ := ((gm K W).1 _).1.1 hG
  have hba := ((gm K W).1 _).2 b hb
  subst hba
  have h1 : GoodM (tw (incl hFK A) (incl hFK B) δ) (pl K P hP) (a W (pl K P hP)) := by
    rw [← hC]; exact ((tw2 K).1 W C _ _).2 hb
  obtain ⟨q1, g1⟩ := gs K K'' hKK _ P hP (a W (pl K P hP)) l1
  have h2 := g1.1 h1
  rw [tw_map] at h2
  set y' : K'' := ⟨y, hyK⟩
  have hy' : y' ≠ 0 := fun e => hy (congrArg Subtype.val e)
  have h3 : GoodM (tw (incl hF'K (incl hFF' A)) (incl hF'K (incl hFF' B)) (incl hF'K δ₀)) (pl K'' P hP) (a W (pl K P hP)) := by
    have e : incl hF'K δ₀ = y' ^ 2 * incl hKK δ := Subtype.ext (by rw [IntermediateField.coe_mul, IntermediateField.coe_pow]; exact hδ₀)
    rw [show incl hF'K (incl hFF' A) = incl hKK (incl hFK A) from rfl,
      show incl hF'K (incl hFF' B) = incl hKK (incl hFK B) from rfl, e]
    exact ((tw2 K'').1 _ ⟨Units.mk0 y' hy', 0, 0, 0⟩ _ _).1 (by rw [tw_vc]; exact h2)
  obtain ⟨q2, g2⟩ := gs F' K'' hF'K (tw (incl hFF' A) (incl hFF' B) δ₀) P hP (a W (pl K P hP)) l2
  refine ⟨q2.trans q1.symm, g2.2 ?_⟩
  rw [tw_map]; exact h3
end WeierstrassTwists

theorem realJInvariantModularityOfInputs_holds : RealJInvariantModularityOfInputs := by
  intro gm mf bc te tb bw tw1 gs tw2 ap qc ex K _ _ W _ hj h0 h1
  have hFK : AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.kp K ≤ K := AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.maximalRealSubfield_le₃ K
  have hjF : (W.j : Qb) ∈ AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.kp K := by rw [PolarisedDeformation.kb.maximalReal_eq_maximalReal]; exact hj
  obtain ⟨A, B, δ, C, hδ, hΔ, hC⟩ := tw1 (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.kp K) K (incl hFK) W ⟨W.j, hjF⟩ rfl h0 h1
  have : (tw A B 1).IsElliptic := ⟨hΔ.isUnit⟩
  obtain ⟨π₀, hW₀, hM₀⟩ := mf (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.kp K) (tw A B 1)
  obtain ⟨A₀, u₀, r₀, t₀, -, c₀, s₀⟩ := bc (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.kp K) K hFK π₀ hW₀
  obtain ⟨y₀, hy₀⟩ := IsAlgClosed.exists_pow_nat_eq (δ : Qb) two_pos
  have hδQ : (δ : Qb) ≠ 0 := fun e => hδ (Subtype.ext e)
  have hy₀0 : y₀ ≠ 0 := by rintro rfl; apply hδQ; rw [← hy₀]; ring
  obtain ⟨χ₀, hχ₀⟩ := qc K y₀ (by rw [hy₀]; exact δ.2) hy₀0
  have hq0 : WeierstrassTwists.QuadraticCharacterTwistProperty K χ₀ y₀ := hχ₀
  obtain ⟨uT, rT, cT, -⟩ := hq0 A₀ u₀
  refine ⟨twI χ₀ A₀, uT, rT.trans r₀, fun w => (cT w).trans (c₀ w), fun P hP hG => ?_⟩
  obtain ⟨F', δ₀, y, tF', hkpF', hloc, hδ₀F', hδ₀0, hδ₀, hyfix⟩ := ap K P (δ : Qb) hP δ.2 hδQ
  have : NumberField F' := { to_charZero := inferInstance, to_finiteDimensional := tF'.1 }
  have : IsTotallyReal F' := tF'.2
  have hFF' : AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.kp K ≤ F' := by rw [PolarisedDeformation.kb.maximalReal_eq_maximalReal]; exact hkpF'
  have : NumberField (F' ⊔ K : Fld) := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  have : IsCMField (F' ⊔ K : Fld) := LocalLanglandsCorrespondence.fx.isCM_sup_real F' K fun c hc => PolarisedDeformation.hf.tr_conj tF' hc
  have hKK' : K ≤ F' ⊔ K := le_sup_right
  have hF'K' : F' ≤ F' ⊔ K := le_sup_left
  have hy0 : y ≠ 0 := by rintro rfl; apply hδ₀0; rw [hδ₀]; ring
  have hyK' : y ^ 2 ∈ (F' ⊔ K : Fld) := by
    have e : y ^ 2 = δ₀ * (δ : Qb)⁻¹ := by rw [hδ₀]; field_simp
    rw [e]
    exact mul_mem (hF'K' hδ₀F') (inv_mem (hKK' δ.2))
  obtain ⟨χ, hχ⟩ := qc (F' ⊔ K) y hyK' hy0
  have hQ : WeierstrassTwists.QuadraticCharacterTwistProperty (F' ⊔ K) χ y := hχ
  set δ₀' : F' := ⟨δ₀, hδ₀F'⟩
  have : (tw (incl hFF' A) (incl hFF' B) δ₀').IsElliptic := ⟨by
    rw [WeierstrassTwists.tw_Δ, ← map_one (incl hFF'), ← WeierstrassTwists.tw_map, WeierstrassCurve.map_Δ]
    refine (mul_ne_zero (pow_ne_zero _ fun e => hδ₀0 (congrArg Subtype.val e)) ((map_ne_zero _).2 hΔ)).isUnit⟩
  obtain ⟨π₁, hW₁, hM₁⟩ := mf F' (tw (incl hFF' A) (incl hFF' B) δ₀')
  obtain ⟨A₁, u₁, -, t₁, -, -, s₁⟩ := bc F' (F' ⊔ K) hF'K' π₁ hW₁
  obtain ⟨A', uA', bA'⟩ := bw K (F' ⊔ K) hKK' (Or.inr inferInstance) (Or.inr inferInstance) (twI χ₀ A₀) uT
  have tA' := ((tb K _ hKK' _ _).1 bA').1 (WeierstrassTwists.temperedAE_quadratic_twist hq0 u₀ t₀)
  have hyy : (y * y₀) ^ 2 = (δ₀' : Qb) := by rw [mul_pow, hy₀]; exact hδ₀.symm
  have eq : A' = twI χ A₁ := te _ A' (twI χ A₁) uA' (hQ A₁ u₁).1 tA' (WeierstrassTwists.temperedAE_quadratic_twist hQ u₁ t₁)
    (WeierstrassTwists.glob gm tb tw2 gs hFK hFF' hKK' hF'K' A B δ₀' (fun e => hδ₀0 (congrArg Subtype.val e)) hΔ
      (by rw [hy₀]; exact δ.2) hyK' hy₀0 hy0 hyy π₀ hM₀ π₁ hM₁ A₀ u₀ s₀ A₁ u₁ s₁ hq0 hQ A' bA')
  have l1 : loc K P ≤ Gal (F' ⊔ K) := fun g hg => mem_Gal_sup.2 ⟨(hloc ▸ hg : g ∈ loc F' P).2, hg.2⟩
  have : NumberField (F' ⊔ K ⊔ IntermediateField.adjoin ℚ {y} : Fld) :=
    { to_charZero := inferInstance, to_finiteDimensional := by
        have := WeierstrassTwists.fd_adj y
        infer_instance }
  have l2 : loc K P ≤ Gal (F' ⊔ K ⊔ IntermediateField.adjoin ℚ {y}) := fun g hg =>
    mem_Gal_sup.2 ⟨l1 hg, WeierstrassTwists.fix_gal (hyfix g hg)⟩
  obtain ⟨qF', gF'⟩ := WeierstrassTwists.good_F' gm tw2 gs hFK hFF' (le_sup_right.trans le_sup_left) (le_sup_left.trans le_sup_left)
    A B δ δ₀' (y := y) (le_sup_right (α := Fld) (IntermediateField.mem_adjoin_simple_self ℚ y)) hy0 hδ₀ W C hC P hP hG
    l2 (hloc ▸ l2)
  have e1 := (gm F' (tw (incl hFF' A) (incl hFF' B) δ₀')).1 (pl F' P hP)
  have ha := e1.2 _ gF'
  obtain ⟨sph1, sat1⟩ := hM₁ _ (e1.1.2 ⟨_, gF'⟩)
  obtain ⟨sA₁, eA₁⟩ := s₁ P hP ⟨hP, sph1⟩ (hloc ▸ l1)
  have inert : ∀ g ∈ Ine P ⊓ Gal (F' ⊔ K), g y = y := fun g hg =>
    hyfix g ⟨Ine_le_Dec P hg.1, Gal_anti hKK' hg.2⟩
  obtain ⟨sT, eT⟩ := (hQ A₁ u₁).2.2.2 P hP inert sA₁
  have := hP
  obtain ⟨φ, hφ⟩ := exists_frob (F' ⊔ K) P
  have hfix : φ y = y := hyfix φ ⟨frob_Dec hφ, Gal_anti hKK' hφ.1⟩
  obtain ⟨x1, x2⟩ := ex K (F' ⊔ K) hKK' (twI χ₀ A₀) A' (Or.inr inferInstance) (Or.inr inferInstance) uT uA' bA' P hP l1
    (by rw [eq]; exact sT)
  refine ⟨x1, x2.trans ?_⟩
  rw [eq, eT φ hφ]
  simp only [hfix, ↓reduceIte, Multiset.map_id']
  rw [eA₁]
  exact sat1.trans (ModularityQuadraticParameters.sE_eq_of_q_eq_of_a_eq qF' ha.symm)

theorem realJOf : RealJOf := WeierstrassTwists.realJOf'

end TotallyRealModularity
