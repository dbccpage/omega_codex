import Gln.Functoriality.SmallRank.LFunctions.UnitaryNonvanishing.IsobaricNiceness
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitarityOfLifts.SatakeTwists
open NumberField Filter Topology Polynomial
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.IrreducibleSupportProducts
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct AutomorphicTensorProduct.TensorLocalData UnitaryConverseTheorem.N.B
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
open BaseChangeAndInduction.G (IsClassRankinSelbergData)
variable {x : Pt} {ψ : AddChar x.K Circle} {a b A B : Cl x}
def HasIrreducibleSupportProduct (ψ : AddChar x.K Circle) (b : Cl x) : Prop := BaseChangeAndInduction.IrrM ψ (supp b) ∧ BaseChangeAndInduction.IrrM ψ (supp (mirrorClass b))
theorem generic_support_of_dim_pos (G : GoodPsi x ψ) (hb : 0 < dm b) : AllClassesGenericPosDim ψ (supp b) := fun e m =>
  ⟨(allCuspidal_support hb e m).pos, (allCuspidal_support hb e m).gp G⟩
theorem irr_tw (hC : IrreducibleProductProperties) (G : GoodPsi x ψ) (hb : 0 < dm b) {μ : Chr x} (k : Continuous μ) (h : BaseChangeAndInduction.IrrM ψ (supp b)) :
    BaseChangeAndInduction.IrrM ψ (supp (tw μ b)) := by
  rw [supp_tw k hb]; exact (hC x ψ _ G (generic_support_of_dim_pos G hb)).2.2.1 h μ k
theorem hasIrreducibleSupportProduct_twist (hC : IrreducibleProductProperties) (G : GoodPsi x ψ) (hb : 0 < dm b) {μ : Chr x} (k : Continuous μ) (h : HasIrreducibleSupportProduct ψ b) : HasIrreducibleSupportProduct ψ (tw μ b) :=
  ⟨irr_tw hC G hb k h.1, by rw [classDual_twist]; exact irr_tw hC G ((rank_classDual _).symm ▸ hb) (cont_inv' k) h.2⟩
theorem irreducible_support_character (hA : GenericClassSegments) (hC : IrreducibleProductProperties) (G : GoodPsi x ψ) {μ : Chr x} (k : Continuous μ) : BaseChangeAndInduction.IrrM ψ (supp (ch μ)) := by
  have k1 : Continuous (1 : Chr x) := continuous_const
  have u : AllUnitaryChars (supp (ch (1 : Chr x))) := fun y hy => by
    rw [(cuspidal_charClass k1).supp, Multiset.mem_singleton] at hy
    exact ⟨1, k1, fun _ => by simp, hy⟩
  have := irr_tw hC G (cuspidal_charClass k1).pos k (generic_and_irreducible_of_allUnitaryChars hA hC G u).2
  rwa [twist_charClass, show μ * 1 = μ from MonoidHom.ext fun u => mul_one _] at this
theorem ir_ch_of_continuous (hA : GenericClassSegments) (hC : IrreducibleProductProperties) (G : GoodPsi x ψ) {μ : Chr x} (k : Continuous μ) : HasIrreducibleSupportProduct ψ (ch μ) :=
  ⟨irreducible_support_character hA hC G k, by rw [classDual_character]; exact irreducible_support_character hA hC G (cont_inv' k)⟩
theorem lp_irr (hC : IrreducibleProductProperties) (G : GoodPsi x ψ) (ha : 0 < dm a) (ga : IsGenericClass ψ a) (hb : 0 < dm b) (gb : IsGenericClass ψ b)
    (irr : BaseChangeAndInduction.IrrM ψ (supp b)) : InverseLocalLPolynomial ψ a b = ((supp b).map fun e => InverseLocalLPolynomial ψ a e).prod := by
  have g := generic_support_of_dim_pos G hb
  rw [lp_symm G ha hb ga gb, (hC x ψ _ G g).1 irr b a hb gb (bind_support_of_cuspidal (allCuspidal_support hb)).symm ha ga, lPolynomialMultiset_singleton_right]
  exact congrArg Multiset.prod (Multiset.map_congr rfl fun e m => lp_symm G (g e m).1 ha (g e m).2 ga)
section fam
variable {ι : Type*} (hC : IrreducibleProductProperties) (G : GoodPsi x ψ) (ha : 0 < dm A) (ga : IsGenericClass ψ A) (X : Multiset ι)
  (B : ι → Cl x) (p pd : ι → ℂ[X]) (ε : ι → ℂ → ℂ)
include hC G ha ga
theorem side (hX : ∀ i ∈ X, IsClassRankinSelbergData ψ A (B i) (p i) (pd i) (ε i)) (hU : ∀ i ∈ X, HasIrreducibleSupportProduct ψ (B i)) :
    (X.map p).prod = ((X.bind fun i => supp (B i)).map (InverseLocalLPolynomial ψ A)).prod ∧
    (X.map pd).prod = ((X.bind fun i => supp (B i)).map fun e => InverseLocalLPolynomial ψ (mirrorClass A) (mirrorClass e)).prod ∧
    MeromorphicEq (fun s => (X.map fun i => ε i s * evq x.v (p i) s / evq x.v (pd i) (1 - s)).prod)
      (multisetGammaFactor (supp A) (X.bind fun i => supp (B i)) ψ) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Multiset.map_bind, Multiset.prod_bind]
    refine congrArg Multiset.prod (Multiset.map_congr rfl fun i m => ?_)
    obtain ⟨-, hb, gb⟩ := (hX i m).pos
    rw [← lp_eq G (hX i m), lp_irr hC G ha ga hb gb (hU i m).1]
  · rw [Multiset.map_bind, Multiset.prod_bind]
    refine congrArg Multiset.prod (Multiset.map_congr rfl fun i m => ?_)
    obtain ⟨-, hb, gb⟩ := (hX i m).pos
    have hb' : 0 < dm (mirrorClass (B i)) := (rank_classDual _).symm ▸ hb
    have ha' : 0 < dm (mirrorClass A) := (rank_classDual _).symm ▸ ha
    rw [← Lp_thc_eq_of_GD G (hX i m), lp_irr hC G ha' (ga.dualClass_generic G) hb' (gb.dualClass_generic G) (hU i m).2, support_classDual hb, Multiset.map_map]
    rfl
  · refine MeromorphicEq.trans (MeromorphicEq.mprod X (G := fun i => multisetGammaFactor (supp A) (supp (B i)) ψ) fun i m => ?_) (.of_eq fun s => ?_)
    · refine MeromorphicEq.trans (.of_eq fun s => ?_) (gamma_eq_multisetGamma_supp G (hX i m))
      rw [(hX i m).gam G]
    · rw [multisetGamma_bind]
theorem two {κ : Type*} (Y : Multiset κ) (B' : κ → Cl x) (p' pd' : κ → ℂ[X]) (ε' : κ → ℂ → ℂ)
    (hX : ∀ i ∈ X, IsClassRankinSelbergData ψ A (B i) (p i) (pd i) (ε i)) (hU : ∀ i ∈ X, HasIrreducibleSupportProduct ψ (B i))
    (hY : ∀ i ∈ Y, IsClassRankinSelbergData ψ A (B' i) (p' i) (pd' i) (ε' i)) (hV : ∀ i ∈ Y, HasIrreducibleSupportProduct ψ (B' i))
    (hS : (X.bind fun i => supp (B i)) = Y.bind fun i => supp (B' i)) :
    (X.map p).prod = (Y.map p').prod ∧ (X.map pd).prod = (Y.map pd').prod ∧
      ∀ s, (X.map fun i => ε i s).prod = (Y.map fun i => ε' i s).prod := by
  obtain ⟨a1, a2, a3⟩ := side hC G ha ga X B p pd ε hX hU
  obtain ⟨b1, b2, b3⟩ := side hC G ha ga Y B' p' pd' ε' hY hV
  rw [← hS] at b1 b2 b3
  have e1 := a1.trans b1.symm
  have e2 := a2.trans b2.symm
  refine ⟨e1, e2, fun s => congrFun (MeromorphicEq.eq_of_cont (f := fun s => (X.map fun i => ε i s).prod)
    (g := fun s => (Y.map fun i => ε' i s).prod) ?_ ?_ ?_) s⟩
  · have h1 : ((X.map p).prod).eval 0 = 1 := by
      rw [Polynomial.eval_multiset_prod, Multiset.map_map]
      exact Multiset.prod_eq_one fun y m => by
        obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.1 m; exact (hX i hi).one.1
    have h2 : ((X.map pd).prod).eval 0 = 1 := by
      rw [Polynomial.eval_multiset_prod, Multiset.map_map]
      exact Multiset.prod_eq_one fun y m => by
        obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.1 m; exact (hX i hi).one.2
    have n1 := (BaseChangeAndInduction.G.isMeromorphicNowhereLocallyZero_evalQPow (x := x) h1).ne
    have n2 := ((BaseChangeAndInduction.G.isMeromorphicNowhereLocallyZero_evalQPow (x := x) h2).refl 1).ne
    filter_upwards [a3.trans b3.symm, n1, n2] with s h u1 u2
    rw [ev_prod, ev_prod, ← e1, ← e2] at h
    field_simp at h
    exact h
  · exact continuous_multiset_prod _ fun i hi => (BaseChangeAndInduction.G.mono_diff ((hX i hi).mono G)).continuous
  · exact continuous_multiset_prod _ fun i hi => (BaseChangeAndInduction.G.mono_diff ((hY i hi).mono G)).continuous
end fam
theorem gammaData_shift {P Pd ε} (h : IsClassRankinSelbergData ψ A B P Pd ε) (z : ℂ) :
    IsClassRankinSelbergData ψ A (tw (nu x z) B) (Ld.sh x.v z P) (Ld.sh x.v (-z) Pd) fun s => ε (s + z) := by
  have H : 1 * nu x z = nu x z := by ext u; simp
  have := BaseChangeAndInduction.G.IsClassRankinSelbergData.tw H (continuous_const : Continuous (1 : Chr x)) (nu_cont z) h
  rwa [tw_one] at this
variable {k : Fld} [NumberField k] {N : ℕ}
theorem hasIrreducibleSupportProduct_of_spherical (I : In) (hC : IrreducibleProductProperties) (π : CF k) (u : π.f.Unitary) {v : AutomorphicTensorProduct.Pl k} (s : (π.f.loc v).Sph) :
    HasIrreducibleSupportProduct (ψv v) (localComponentClass π.f v) := by
  have H := (hC _ (ψv v) 0 (standardAddChar_good v) (fun a m => absurd m (Multiset.notMem_zero _))).2.2.2.2
  obtain ⟨g, gn, -, -, -, e, -⟩ := I.glob k _ π.f v π.2
  obtain ⟨g', gn', -⟩ := I.glob k _ π.f.dual v π.2
  exact ⟨H _ _ π.2 g gn s, e ▸ H _ _ π.2 g' gn' (BaseChangeAndInduction.UnitarityOfLifts.sat_dual I.glob I.exp π.f π.2 u v s).1⟩
theorem out_loc (I : In) (hA : GenericClassSegments) (hC : IrreducibleProductProperties) (τ : Cusp k (Fin N)) (hN : 0 < N) (X : Multiset (CF k × ℝ)) (v : AutomorphicTensorProduct.Pl k)
    (P Pd : CF k → ℂ[X]) (ε : CF k → ℂ → ℂ)
    (hX : ∀ π ∈ X, AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (τ.loc v) (π.1.f.loc v) (ψv v) (P π.1) (Pd π.1) (ε π.1))
    {n : ℕ} (c : Fin n → Chr (ptV k v)) (z : Fin n → ℂ) (p pd : Fin n → ℂ[X]) (e : Fin n → ℂ → ℂ)
    (hc : ∀ i, Continuous (c i)) (hI : ∀ π ∈ X, HasIrreducibleSupportProduct (ψv v) (localComponentClass π.1.f v))
    (hY : ∀ i, IsClassRankinSelbergData (ψv v) (localComponentClass τ v) (ch (c i)) (p i) (pd i) (e i))
    (hS : (X.bind fun π => (supp (localComponentClass π.1.f v)).map (tw (nu _ (π.2 : ℂ)))) =
      Finset.univ.val.map fun i => BaseChangeAndInduction.ch (nu _ (z i) * c i)) (s : ℂ) :
    ∏ i, evq v (p i) (s + z i) = (X.map fun π => evq v (P π.1) (s + π.2)).prod ∧
    ∏ i, evq v (pd i) (s - z i) = (X.map fun π => evq v (Pd π.1) (s - π.2)).prod ∧
    ∏ i, e i (s + z i) = (X.map fun π => ε π.1 (s + π.2)).prod := by
  obtain ⟨-, -, -, d, g, -⟩ := I.glob k N τ v hN
  have dp : ∀ π : CF k, 0 < dm (localComponentClass π.f v) := fun π => by rw [(I.glob k _ π.f v π.2).2.2.2.1]; exact π.2
  obtain ⟨h1, h2, h3⟩ := two hC (standardAddChar_good v) (d.symm ▸ hN) g X (fun π => tw (nu _ (π.2 : ℂ)) (localComponentClass π.1.f v)) _ _ _
    Finset.univ.val (fun i => tw (nu _ (z i)) (ch (c i))) _ _ _
    (fun π m => gammaData_shift (gammaData_localComponentClass I τ π.1.f hN π.1.2 (hX π m)) π.2)
    (fun π m => hasIrreducibleSupportProduct_twist hC (standardAddChar_good v) (dp π.1) (nu_cont _) (hI π m)) (fun i _ => gammaData_shift (hY i) (z i))
    (fun i _ => hasIrreducibleSupportProduct_twist hC (standardAddChar_good v) (cuspidal_charClass (hc i)).pos (nu_cont _) (ir_ch_of_continuous hA hC (standardAddChar_good v) (hc i))) (by
      have e0 : (X.bind fun π => supp (tw (nu (ptV k v) (π.2 : ℂ)) (localComponentClass π.1.f v))) =
          X.bind fun π => (supp (localComponentClass π.1.f v)).map (tw (nu _ (π.2 : ℂ))) :=
        Multiset.bind_congr fun π _ => supp_tw (x := ptV k v) (nu_cont (π.2 : ℂ)) (dp π.1)
      rw [e0, hS, ← Multiset.bind_singleton]
      refine Multiset.bind_congr fun i _ => ?_
      rw [twist_charClass, (cuspidal_charClass (cont_mul (nu_cont _) (hc i))).supp])
  have a1 := congrArg (fun Q => evq v Q s) h1
  have a2 := congrArg (fun Q => evq v Q s) h2
  simp only [eval_residueCard_multiset_prod] at a1 a2
  have sh : ∀ (c : ℂ) (Q : ℂ[X]), evq v (Ld.sh (ptV k v).v c Q) s = evq v Q (s + c) := fun c Q => Ld.evalQPowNeg_shift c Q s
  simp only [sh, ← sub_eq_add_neg] at a1 a2
  exact ⟨a1.symm, a2.symm, (h3 s).symm⟩
end CyclicBaseChange.IrreducibleSupportProducts
