import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProducts.ClebschGordanDatum
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.WeakProductRanks
section
open NumberField Filter
open scoped Classical
noncomputable section
namespace CMBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct AutomorphicTensorProduct.TensorLocalData
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
variable {k : Fld} [NumberField k] [IsCMField k] {n : ℕ}
theorem gamma_family_eq_const_mul_shift [Fact CharCusp] (I : In) (T : Types k (2 * n + 1)) (l : ArithProgressionWeights k) {Z : Isob k}
    {A : Cusp k (Fin (2 * n + 1)) → Isob k} (hZ : Unit Z) (hF : IsWeakTensorFamily T l Z A) {w : AutomorphicTensorProduct.Pl k} {τ} (hτ : Tw T l τ)
    {b : Cl (ptV k w)} {z : ℂ} (hb : Cu b) (e : localComponentClass τ w = tw (nu _ z) b) :
    ∃ c : ℂ, MeromorphicEq (multisetGammaFactor (isobaricSupport (A τ) w) {ch 1} (ψv w)) fun s => c * multisetGammaFactor (isobaricSupport Z w) {b} (ψv w) (s + z) := by
  obtain ⟨-, -, hW⟩ := hF τ hτ
  have hu : Unit {cfT τ} := fun π m => by
    obtain ⟨z', h⟩ := hτ
    rw [Multiset.mem_singleton.1 m]; exact h.1
  obtain ⟨c, hc⟩ := I.weakProductFinitePlacesNonunitary₂ k Z {cfT τ} (A τ) hZ hu hW
  have h := (hc w).2 1 continuous_const
  have e1 : ∀ S : Multiset (Cl (ptV k w)), S.map (tw (1 : Chr (ptV k w))) = S := fun S => by
    rw [show (tw (1 : Chr (ptV k w))) = id from funext tw_one, Multiset.map_id]
  have e2 : isobaricSupport {cfT τ} w = {tw (nu _ z) b} := by
    simp only [isobaricSupport, Multiset.singleton_bind]
    show supp (localComponentClass τ w) = _
    rw [e]; exact (hb.tw (nu_cont z)).supp
  have G := BaseChangeAndInduction.CuspFormLocalComponents₂.psi_good w
  have hS := cus_supI_isobaric Z w
  have hb' : AllCuspidal ({b} : Multiset (Cl (ptV k w))) := fun a m => by rwa [Multiset.mem_singleton.1 m]
  have e3 : multisetGammaFactor (isobaricSupport Z w) {tw (nu _ z) b} (ψv w) = fun s => multisetGammaFactor (isobaricSupport Z w) {b} (ψv w) (s + z) := by
    rw [← multisetGamma_twist_absValuePow G z hS hb', multisetGamma_map_twist_comm G (nu_cont z) hS hb', Multiset.map_singleton]
  simp only [isobaricTwistedLocalGamma, e1, isobaricSupport_one, e2, e3] at h
  exact ⟨c w, h⟩
theorem local_gamma_stable_under_twist [Fact CharCusp] (I : In) (T : Types k (2 * n + 1)) (l : ArithProgressionWeights k) {X Z : Isob k}
    {A : Cusp k (Fin (2 * n + 1)) → Isob k} (hZ : Unit Z) (hX0 : X ≠ 0) (hF : IsWeakTensorFamily T l Z A) {w : AutomorphicTensorProduct.Pl k} (hw : w ∈ T.S) :
    ∃ N, ∀ ξ : Chr (ptV k w), Continuous ξ → Even (WeilDeligneTheory.cond (ptV k w) ξ) → N ≤ WeilDeligneTheory.cond (ptV k w) ξ → ∀ τ, Tw T l τ →
      MeromorphicEq (multisetGammaFactor ((isobaricSupport X w).map (tw ξ)) (isobaricSupport (A τ) w) (ψv w)) (multisetGammaFactor ((S0 X w).map (tw ξ)) (isobaricSupport (A τ) w) (ψv w)) ∧
        ∀ s, FF ((isobaricSupport X w).map (tw ξ)) (isobaricSupport (A τ) w) s = 0 := by
  obtain ⟨b, hb⟩ := ex_b I T l hw
  obtain ⟨N, hN⟩ := I.stab (ptV k w) (ψv w) (isobaricSupport X w) (S0 X w) (rank Z * (2 * n + 1))
    (multisetGammaFactor (isobaricSupport Z w) {b} (ψv w)) (BaseChangeAndInduction.CuspFormLocalComponents₂.psi_good w) (cus_supI_isobaric X w) (cus_S0_isobaric X w)
    ((AutomorphicTensorProduct.rk_isobaricSupport X w).trans (S0_rk hX0 w).symm) (S0_cc X w).symm
  refine ⟨N, fun ξ c ev le τ hτ => hN ξ c ev le _ (cus_supI_isobaric _ w) ?_ ?_⟩
  · rw [AutomorphicTensorProduct.rk_isobaricSupport, (hF τ hτ).2.1]
  · obtain ⟨cb, z, e⟩ := hb τ hτ
    obtain ⟨c', h⟩ := gamma_family_eq_const_mul_shift I T l hZ hF hτ cb e
    exact ⟨c', z, h⟩
theorem exists_isStableForAllTwists [Fact CharCusp] (I : In) (T : Types k (2 * n + 1)) (l : ArithProgressionWeights k) {X Z : Isob k}
    {A : Cusp k (Fin (2 * n + 1)) → Isob k} (hX : Unit X) (hZ : Unit Z) (hX0 : X ≠ 0) (hr : rank X * rank Z ≤ n)
    (hF : IsWeakTensorFamily T l Z A) : ∃ μ, Fin0 μ ∧ IsStableForAllTwists T l X A μ := by
  have hN : ∀ w : AutomorphicTensorProduct.Pl k, ∃ N, w ∈ T.S → ∀ ξ : Chr (ptV k w), Continuous ξ → Even (WeilDeligneTheory.cond (ptV k w) ξ) → N ≤ WeilDeligneTheory.cond (ptV k w) ξ →
      ∀ τ, Tw T l τ →
      MeromorphicEq (multisetGammaFactor ((isobaricSupport X w).map (tw ξ)) (isobaricSupport (A τ) w) (ψv w)) (multisetGammaFactor ((S0 X w).map (tw ξ)) (isobaricSupport (A τ) w) (ψv w)) ∧
        ∀ s, FF ((isobaricSupport X w).map (tw ξ)) (isobaricSupport (A τ) w) s = 0 := fun w => by
    by_cases hw : w ∈ T.S
    · obtain ⟨N, h⟩ := local_gamma_stable_under_twist I T l hZ hX0 hF hw
      exact ⟨N, fun _ => h⟩
    · exact ⟨0, fun a => absurd a hw⟩
  choose N hN using hN
  choose ξ c f e g using fun w : AutomorphicTensorProduct.Pl k => ex_even (ptV k w) (N w)
  obtain ⟨μ, hμ, h⟩ := glob_S T.S ξ c f
  refine ⟨μ, hμ, fun w hw τ hτ => ?_⟩
  rw [h w hw]
  exact hN w hw (ξ w) (c w) (e w) (g w) τ hτ
end CMBaseChange
end
end
section
open NumberField Filter Polynomial
open scoped Classical
noncomputable section
namespace CMBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct AutomorphicTensorProduct.TensorLocalData
theorem isobaric_tensor_of_local_poles (I : In) (hb : Comb) (he : SmallTensorExactness) (hL : LocLp) : TensorCharacterSupport := by
  intro k _ _ n T hk hp
  have hκ : ∀ N' : ℕ, ∃ κ : ℕ, 1 ≤ N' → N' ≤ n → ∀ l : ArithProgressionWeights k, (∀ f, κ ≤ l.st f) → ∀ φ : CD T.S N',
      φ.Bd (n + 1) → IsNiceConverseDatum T l φ 2 → ∃ A, rank A = N' ∧ φ.Concl A := fun N' => by
    by_cases h : 1 ≤ N' ∧ N' ≤ n
    · obtain ⟨κ, hκ⟩ := I.convC k n N' T (n + 1) 2 hk h.1 h.2 hp; exact ⟨κ, fun _ _ => hκ⟩
    · exact ⟨0, fun a b => absurd ⟨a, b⟩ h⟩
  choose κ hκ using hκ
  refine ⟨(Finset.range (n + 1)).sup κ, fun l hl X Z A hX hZ hX0 hZ0 hr hsX hFam hArch => ?_⟩
  have h1 : 1 ≤ rank X * rank Z := Nat.mul_le_mul (rank_ge_one hX0) (rank_ge_one hZ0)
  have hW : IsWeakTensorFamily T l Z A := fun τ hτ => let ⟨a, b, c, _⟩ := hFam τ hτ; ⟨a, b, c⟩
  have hEx : ∀ τ, Tw T l τ → ∀ v ∉ T.S, Exact2 (A τ) Z {cfT τ} v := fun τ hτ v hv =>
    let ⟨a, _, c, d⟩ := hFam τ hτ
    he k _ _ _ v a hZ (Ar.unit_one' hτ.choose_spec.1) c (d v hv)
  obtain ⟨μ, hμ, hst⟩ := exists_isStableForAllTwists I T l hX hZ hX0 hr hW
  obtain ⟨φ, hφ⟩ := exists_twistedClebschGordanDatum I hb hμ hX hZ hsX
  obtain ⟨B', hr', hc'⟩ := hκ _ h1 hr l
    (fun f => (Finset.le_sup (f := κ) (Finset.mem_range.2 (by omega))).trans (hl f)) φ
    (dat_bd2 I hb hμ hX hZ hX0 hZ0 hsX hr φ hφ) (twistedClebschGordanDatum_nice I hb hL T l hX hZ hX0 hr hsX hW hEx hArch hμ hst φ hφ)
  exact ⟨_, isClebschGordanTensor_of_datum I hb hμ hX hZ hsX φ hφ hc' hr'⟩
end CMBaseChange
end
end
