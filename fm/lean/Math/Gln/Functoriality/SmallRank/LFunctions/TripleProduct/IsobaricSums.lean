import Gln.Functoriality.SmallRank.LFunctions.TripleProduct.LocalLemmas
import Gln.Functoriality.SmallRank.LFunctions.TripleProduct.AnalyticLemmas
import Gln.Functoriality.SmallRank.LFunctions.UnitaryNonvanishing.DifferentRanks
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.FunctionalEquation
import Gln.Functoriality.SmallRank.LFunctions.TensorProduct.LocalGammaFactor
open NumberField Filter Topology Polynomial
open scoped Classical ComplexConjugate
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange.E.S.TripleLFunctionLocal
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open CyclicBaseChange.L (dF pt2 IsEntirePartialLFunction₂ AdditiveCharacterUnramifiedOutside PartialFunctionalEquation)
open CyclicBaseChange.L.GlobalFunctionalEquation (isobaricSatake_singleton_eq_local isobaricSupport_singleton₂)
variable {k : Fld} [NumberField k]
theorem isF (I : AutomorphicTensorProduct.In) (S : Finset (AutomorphicTensorProduct.Pl k)) (a b : CF k) (ua : a.f.Unitary) (ub : b.f.Unitary)
    (hs : ∀ v ∉ S, (a.f.loc v).Sph ∧ (b.f.loc v).Sph) (nd : ∀ t, ¬ RankinSelbergTheory.Du a.f b.f t) : ∃ f, IsEntirePartialLFunction₂ S (pt2 a b) 0 f := by
  obtain ⟨α, h1⟩ := CyclicBaseChange.L.TraceIntegralityDifferent.hecke_data I S a.2 a.f fun v hv => (hs v hv).1
  obtain ⟨β, h2⟩ := CyclicBaseChange.L.TraceIntegralityDifferent.hecke_data I S b.2 b.f fun v hv => (hs v hv).2
  obtain ⟨L, dL, pL, hL, -⟩ := (I.part k a.rk b.rk a.f b.f S α β a.2 b.2 ua ub h1 h2).1 nd
  refine ⟨L, dL, pL, fun s h => ⟨L s, ?_, by simp⟩⟩
  convert hL s h using 2 with v
  rw [CyclicBaseChange.L.TraceIntegralityDifferent.eul_eq, pt2, isobaricSatake_singleton_eq_local, isobaricSatake_singleton_eq_local, AutomorphicTensorProduct.sat_of_hecke (h1 v.1 v.2), AutomorphicTensorProduct.sat_of_hecke (h2 v.1 v.2)]
theorem dF_bind {ι : Type*} (B : Multiset ι) (t : ι → Multiset ℂ) (u : Multiset ℂ) (X : ℂ) :
    dF (CyclicBaseChange.L.tn (B.bind t) u) X = (B.map fun ρ => dF (CyclicBaseChange.L.tn (t ρ) u) X).prod := by
  simp only [dF, CyclicBaseChange.L.tn, Multiset.bind_assoc, Multiset.map_bind, Multiset.prod_bind]
theorem glob (I : AutomorphicTensorProduct.In) (fe : PartialFunctionalEquation) (S : Finset (AutomorphicTensorProduct.Pl k)) (B : Isob k) (b : CF k) (uB : AutomorphicTensorProduct.Unit B) (ub : b.f.Unitary) (hP : AdditiveCharacterUnramifiedOutside S)
    (hs : ∀ v ∉ S, SphI B v ∧ (b.f.loc v).Sph) (nd : ∀ ρ ∈ B, ∀ t, ¬ RankinSelbergTheory.Du ρ.f b.f t) :
    ∃ (F : ℂ → ℂ) (x y : CF k → ℂ → ℂ), (∀ ρ ∈ B, RankinSelbergTheory.Gam ρ.f b.f (x ρ) (y ρ)) ∧ Hol F ∧ Hol (fun s => conj (F (conj s))) ∧
      (∀ s : ℂ, 1 < s.re → HasProd (fun v : {v // v ∉ S} => (dF (CyclicBaseChange.L.tn (satI B v.1) (satI {b} v.1)) ((SymplecticTransfer.qv v.1 : ℂ) ^ (-s)))⁻¹) (F s)) ∧
      MeromorphicEq F fun s => (B.map fun ρ => x ρ s / y ρ s).prod * (∏ v ∈ S, multisetGammaFactor (isobaricSupport B v) (isobaricSupport {b} v) (ψv v) s) * conj (F (conj (1 - s))) := by
  have h1 : ∀ ρ : CF k, ∃ f x y, ρ ∈ B → IsEntirePartialLFunction₂ S (pt2 ρ b) 0 f ∧ RankinSelbergTheory.Gam ρ.f b.f x y := fun ρ => by
    by_cases m : ρ ∈ B
    · obtain ⟨f, hf⟩ := isF I S ρ b (uB ρ m) ub (fun v hv => ⟨(hs v hv).1 ρ m, (hs v hv).2⟩) (nd ρ m)
      obtain ⟨x, y, h⟩ := I.fe k _ _ ρ.f b.f ρ.2 b.2 (uB ρ m) ub
      exact ⟨f, x, y, fun _ => ⟨hf, h _ _ (uB ρ m) ub (BaseChangeAndInduction.SupportCharacterSeparation.same_self _) (BaseChangeAndInduction.SupportCharacterSeparation.same_self _)⟩⟩
    · exact ⟨0, 0, 0, fun h => absurd h m⟩
  choose f x y h using h1
  have cj : ∀ s, conj (B.map fun ρ => f ρ s).prod = (B.map fun ρ => conj (f ρ s)).prod := fun s => by
    rw [map_multiset_prod, Multiset.map_map]; rfl
  refine ⟨fun s => (B.map fun ρ => f ρ s).prod, x, y, fun ρ m => (h ρ m).2,
    hol_mprod B fun ρ m => hol_ent (h ρ m).1.1 (h ρ m).1.2.1, ?_, fun s hs' => ?_, ?_⟩
  · simp only [cj]
    exact hol_mprod B fun ρ m => hol_conj (h ρ m).1.1 (h ρ m).1.2.1
  · have := UnitaryConverseTheorem.N.B.hasProd_mprod B (fun ρ (v : {v // v ∉ S}) => (dF (pt2 ρ b v.1) ((SymplecticTransfer.qv v.1 : ℂ) ^ (-s)))⁻¹) (fun ρ => f ρ s) fun ρ m => by
      obtain ⟨L, p, e⟩ := (h ρ m).1.2.2 s hs'
      rw [e]; simpa using p
    convert this using 2 with v
    rw [Multiset.prod_map_inv, satI, dF_bind]
    simp only [pt2, isobaricSatake_singleton_eq_local]
  · refine (MeromorphicEq.mprod B (G := fun ρ s => x ρ s / y ρ s * (∏ v ∈ S, multisetGammaFactor (isobaricSupport {ρ} v) (isobaricSupport {b} v) (ψv v) s) * conj (f ρ (conj (1 - s))))
      fun ρ m => ?_).trans (MeromorphicEq.of_eq fun s => ?_)
    · have := fe k S ρ b 0 _ _ _ (uB ρ m) ub hP (fun v hv => ⟨(hs v hv).1 ρ m, (hs v hv).2⟩) (h ρ m).1 (h ρ m).2
      simpa using this
    · rw [cj, Multiset.prod_map_mul, Multiset.prod_map_mul, Multiset.prod_map_prod]
      congr 2
      refine Finset.prod_congr rfl fun v _ => ?_
      rw [show isobaricSupport B v = B.bind fun ρ => supp (localComponentClass ρ.f v) from rfl, AutomorphicTensorProduct.TensorLocalData.gamma_multiset_bind_left]
      simp only [isobaricSupport_singleton₂]
theorem character_uniformizer_eq_cpow {χ : IdeleGroup₃ k →* ℂˣ} {l t z} (h : IsCh χ l t z) (v : AutomorphicTensorProduct.Pl k) : (χ (localIdeleEmbedding₂ v (SymplecticTransfer.unif v)) : ℂ) = (SymplecticTransfer.qv v : ℂ) ^ (-z v) := by
  rw [(h.2.2 v).2, SymplecticTransfer.norm_unif, ← zpow_neg_one, LocalCoefficients.BaseChangeRankOne.residueCard_zpow_cpow, Complex.cpow_neg, zpow_neg_one]
theorem sup_sph (gl : Glob) (π : CF k) {v : AutomorphicTensorProduct.Pl k} (s : (π.f.loc v).Sph) {z₀ z₁ : ℂ}
    (e : satI {π} v = {(SymplecticTransfer.qv v : ℂ) ^ (-z₀), (SymplecticTransfer.qv v : ℂ) ^ (-z₁)}) : isobaricSupport {π} v = {ch (nu _ z₀), ch (nu _ z₁)} := by
  obtain ⟨Z, e1, e2⟩ := BaseChangeAndInduction.SupportCharacterSeparation.sat_ex gl π.f π.2 s
  have r : ∀ z, nu (ptV k v) (BaseChangeAndInduction.SupportCharacterSeparation.lq v ((SymplecticTransfer.qv v : ℂ) ^ (-z))) = nu _ z := fun z =>
    BaseChangeAndInduction.SupportCharacterSeparation.nu_eq (BaseChangeAndInduction.SupportCharacterSeparation.lq_spec v (BaseChangeAndInduction.SupportCharacterSeparation.qPow_ne_zero v _))
  have : supp (localComponentClass π.f v) = (sat (π.f.loc v)).map fun c => ch (nu (ptV k v) (BaseChangeAndInduction.SupportCharacterSeparation.lq v c)) := by
    rw [e1, e2, Multiset.map_map]
    exact Multiset.map_congr rfl fun z _ => by simp only [Function.comp, r]
  rw [isobaricSupport_singleton₂, this, ← isobaricSatake_singleton_eq_local, e]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, r]
theorem FF_eq_zero_of_MG (gl : Glob) {n : ℕ} (hn : 0 < n) {σ τ : Cusp k (Fin n)} {v : AutomorphicTensorProduct.Pl k} {z₀ z₁ : ℂ} (h : IsMonomialGammaProduct (σ.loc v) (τ.loc v) z₀ z₁) (s) :
    FF (isobaricSupport {cf σ hn} v) (isobaricSupport {cf τ hn} v) s = 0 := by
  obtain ⟨c, j, c0, e⟩ := h
  obtain ⟨g, ge, G, -⟩ := gl k n σ v hn
  obtain ⟨g', ge', -⟩ := gl k n τ v hn
  have m := (gamLE (ptV k v) n n _ _ _ hn hn G g g' ge ge').2.2
  rw [show LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi v = ψv v from (RankinSelbergTheory.standard_characters_eq (ptV k v)).symm] at e
  refine ff0 G (BaseChangeAndInduction.LocalBaseChange₃.allCuspidal_isobaricSupport_of_global gl _ v) (BaseChangeAndInduction.LocalBaseChange₃.allCuspidal_isobaricSupport_of_global gl _ v) (z₁ := z₀) (z₂ := z₁) (j := j) c0 ?_ s
  rw [isobaricSupport_singleton₂, isobaricSupport_singleton₂]
  exact ((m.shift z₀).mul (m.shift z₁)).symm.trans e
theorem gamM_eq_mul_shifts (gl : Glob) {a b : CF k} {B : Isob k} {v : AutomorphicTensorProduct.Pl k} {z₀ z₁ : ℂ}
    (e : isobaricSupport B v = (isobaricSupport {a} v).map (tw (nu _ z₀)) + (isobaricSupport {a} v).map (tw (nu _ z₁))) : multisetGammaFactor (isobaricSupport B v) (isobaricSupport {b} v) (ψv v) =
    fun s => multisetGammaFactor (isobaricSupport {a} v) (isobaricSupport {b} v) (ψv v) (s + z₀) * multisetGammaFactor (isobaricSupport {a} v) (isobaricSupport {b} v) (ψv v) (s + z₁) := by
  have G := (gl k _ a.f v a.2).2.2.1
  rw [e, multisetGamma_add_left, multisetGamma_twist_absValuePow G z₀ (BaseChangeAndInduction.LocalBaseChange₃.allCuspidal_isobaricSupport_of_global gl _ v) (BaseChangeAndInduction.LocalBaseChange₃.allCuspidal_isobaricSupport_of_global gl _ v),
    multisetGamma_twist_absValuePow G z₁ (BaseChangeAndInduction.LocalBaseChange₃.allCuspidal_isobaricSupport_of_global gl _ v) (BaseChangeAndInduction.LocalBaseChange₃.allCuspidal_isobaricSupport_of_global gl _ v)]
theorem dF_tn_tens_eq_mul_shifts (q z₀ z₁ s : ℂ) (q0 : q ≠ 0) (t u : Multiset ℂ) : dF (CyclicBaseChange.L.tn (tens {q ^ (-z₀), q ^ (-z₁)} t) u) (q ^ (-s)) =
    dF (CyclicBaseChange.L.tn t u) (q ^ (-(s + z₀))) * dF (CyclicBaseChange.L.tn t u) (q ^ (-(s + z₁))) := by
  simp only [neg_add, Complex.cpow_add _ _ q0, dF, CyclicBaseChange.L.tn, tens, Multiset.insert_eq_cons, Multiset.cons_bind, Multiset.singleton_bind,
    Multiset.add_bind, Multiset.bind_map, Multiset.map_add, Multiset.prod_add, Multiset.map_bind, Multiset.map_map, Function.comp_def]
  congr 2 <;> exact Multiset.bind_congr fun a _ => Multiset.map_congr rfl fun b _ => by ring
theorem unr (I : AutomorphicTensorProduct.In) {a b : CF k} (ua : a.f.Unitary) (ub : b.f.Unitary) {v : AutomorphicTensorProduct.Pl k} (s1 : (a.f.loc v).Sph) (s2 : (b.f.loc v).Sph)
    {P Pd ε} (J : HasPairLAndEpsilonFactors (a.f.loc v) (b.f.loc v) (ψv v) P Pd ε) : (∀ s, evq v P s = dF (pt2 a b v) ((SymplecticTransfer.qv v : ℂ) ^ (-s))) ∧
    (∀ s, evq v Pd s = conj (dF (pt2 a b v) ((SymplecticTransfer.qv v : ℂ) ^ (-(conj s))))) ∧ (nPsi _ (ψv v) = 0 → ε = 1) := by
  have gl := I.glob
  obtain ⟨α, ha⟩ := BaseChangeAndInduction.SupportCharacterSeparation.exists_heckeMatrix_satake gl a.f a.2
  obtain ⟨β, hb⟩ := BaseChangeAndInduction.SupportCharacterSeparation.exists_heckeMatrix_satake gl b.f b.2
  have j := BaseChangeAndInduction.SupportCharacterSeparation.lPolynomial_eq_eulerPolynomial_of_unramified gl a.2 b.2 (ha v s1).1 (hb v s2).1 J
  refine ⟨fun s => ?_, fun s => ?_, fun h => j.2.2 (CyclicBaseChange.L.GlobalFunctionalEquation.unram_of _ h)⟩
  · rw [evq, j.1, RankinSelbergTheory.rankinSelbergEulerPolynomial_eval, (BaseChangeAndInduction.SupportCharacterSeparation.eul_ev _ _ _).1, ← (ha v s1).2, ← (hb v s2).2, pt2, isobaricSatake_singleton_eq_local, isobaricSatake_singleton_eq_local]
    rfl
  · rw [evq, j.2.1, RankinSelbergTheory.rankinSelbergEulerPolynomial_eval, (BaseChangeAndInduction.SupportCharacterSeparation.eul_ev _ _ _).2, ← (ha v s1).2, ← (hb v s2).2, pt2, isobaricSatake_singleton_eq_local, isobaricSatake_singleton_eq_local,
      ← CyclicBaseChange.L.GlobalFunctionalEquation.tens_conj (BaseChangeAndInduction.UnitarityOfLifts.sat_conj I.exp a.f a.2 ua v s1) (BaseChangeAndInduction.UnitarityOfLifts.sat_conj I.exp b.f b.2 ub v s2),
      ← CyclicBaseChange.L.GlobalFunctionalEquation.conj_residueCard_cpow_neg_conj v s, ← CyclicBaseChange.L.GlobalFunctionalEquation.conj_ev]
    rfl
end CyclicBaseChange.E.S.TripleLFunctionLocal
