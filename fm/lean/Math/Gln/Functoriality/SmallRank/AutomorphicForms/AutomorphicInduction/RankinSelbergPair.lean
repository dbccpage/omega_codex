import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.ConverseTheorem
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.EulerProduct
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergLocal.UnramifiedFactors
import Gln.Functoriality.SmallRank.Analysis.IntegralTransforms.GammaVerticalStrips
open NumberField Filter Topology
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
namespace Ai
variable {K : Fld} [NumberField K] {n m : ℕ}
theorem eps_ne (glob : Glob) {π : Cusp K (Fin n)} {π' : Cusp K (Fin m)} {P Pd ε} (hn : 0 < n) (hm : 0 < m)
    (J : RankinSelbergTheory.AreFiniteLocalFactors π π' P Pd ε) (w : AutomorphicTensorProduct.Pl K) (s : ℂ) : ε w s ≠ 0 := by
  obtain ⟨g, ge, G, -⟩ := glob K n π w hn
  obtain ⟨g', ge', -⟩ := glob K m π' w hm
  exact (LocalHarmonicAnalysis.Ja.mono_LE g g' G.1 G.2 ge ge' (J w)).ne s
theorem sat_mono {π : Cusp K (Fin n)} {S S' : Finset (AutomorphicTensorProduct.Pl K)} {α : AutomorphicTensorProduct.Pl K → Fin n → ℂ} (h : RankinSelbergTheory.Sat π S α)
    (hS : S ⊆ S') : RankinSelbergTheory.Sat π S' α := fun v hv => h v fun h' => hv (hS h')
theorem fd_ne (glob : Glob) (hS : RankinSelbergTheory.Sha) (hP : RankinSelbergTheory.Part) (hN : RankinSelbergTheory.LocalFactorsHaveNoPoles₂) {π : Cusp K (Fin n)} {π' : Cusp K (Fin m)}
    (hn : 0 < n) (hm : 0 < m) (hnm : n ≠ m) (u : π.Unitary) (u' : π'.Unitary) {P Pd ε} (J : RankinSelbergTheory.AreFiniteLocalFactors π π' P Pd ε)
    {fd : ℂ → ℂ} (s : ℂ) (hs : 1 < s.re) (hfd : HasProd (fun w => (evq w (Pd w) s)⁻¹) (fd s)) : fd s ≠ 0 := by
  obtain ⟨Pd', ε', J'⟩ := BaseChangeAndInduction.CuspFormLocalComponents₂.exists_rankinSelbergData_dual hS hn hm J
  obtain ⟨S1, α, hα⟩ := RankinSelbergTheory.GammaVerticalStrips.ex_sat π.dual
  obtain ⟨S2, β, hβ⟩ := RankinSelbergTheory.GammaVerticalStrips.ex_sat π'.dual
  set S := S1 ∪ S2
  have hα' : RankinSelbergTheory.Sat π.dual S α := sat_mono hα Finset.subset_union_left
  have hβ' : RankinSelbergTheory.Sat π'.dual S β := sat_mono hβ Finset.subset_union_right
  obtain ⟨L, -, -, hL, hL0⟩ := (hP K n m π.dual π'.dual S α β hn hm u.dual u'.dual hα' hβ').1
    fun t ⟨e, _⟩ => hnm e
  have hnz : ∀ v, evq v (Pd v) s ≠ 0 := fun v => hN K n m π.dual π'.dual Pd Pd' ε' hn hm u.dual u'.dual J' v s hs.le
  have e1 := hasProd_compl S (fun v _ => inv_ne_zero (hnz v)) hfd
  have e2 := hL s hs
  have e3 : (fun v : {v // v ∉ S} => (evq v.1 (Pd v.1) s)⁻¹) =
      fun v => (RankinSelbergTheory.eul (α v.1) (β v.1) ((SymplecticTransfer.qv v.1 : ℂ) ^ (-s)))⁻¹ := by
    funext v
    obtain ⟨g, ge, G, -⟩ := glob K n π.dual v.1 hn
    obtain ⟨g', ge', -⟩ := glob K m π'.dual v.1 hm
    have := (RankinSelbergTheory.le_unr hn hm g g' (hα' v.1 v.2) (hβ' v.1 v.2) G.1 G.2 ge ge' (J' v.1)).1
    rw [this]
    simp [evq, RankinSelbergTheory.rankinSelbergEulerPolynomial, RankinSelbergTheory.eul, Polynomial.eval_prod]
  rw [e3] at e1
  have e4 := e1.unique e2
  intro h0
  rw [h0, zero_mul] at e4
  exact hL0 s hs.le e4.symm
theorem rankinSelberg_pair_functional_equation (glob : Glob) (hS : RankinSelbergTheory.Sha) (hP : RankinSelbergTheory.Part) (hE : RankinSelbergTheory.Ent) (hN : RankinSelbergTheory.LocalFactorsHaveNoPoles₂) {π : Cusp K (Fin n)}
    {π' : Cusp K (Fin m)} (hn : 0 < n) (hm : 0 < m) (hnm : n ≠ m) (u : π.Unitary) (u' : π'.Unitary) {a b : ℂ → ℂ}
    (hG : RankinSelbergTheory.Gam π π' a b) {P Pd ε} (J : RankinSelbergTheory.AreFiniteLocalFactors π π' P Pd ε) :
    ∃ (f fd : ℂ → ℂ) (F : Finset (AutomorphicTensorProduct.Pl K)), Differentiable ℂ f ∧ RankinSelbergTheory.Poly f ∧ Differentiable ℂ fd ∧
      (∀ s : ℂ, 2 ≤ s.re → HasProd (fun w => (evq w (P w) s)⁻¹) (f s) ∧
        HasProd (fun w => (evq w (Pd w) s)⁻¹) (fd s) ∧ fd s ≠ 0 ∧ ∀ w, evq w (P w) s ≠ 0 ∧ evq w (Pd w) s ≠ 0) ∧
      (∀ᶠ s in codiscrete ℂ, f (1 - s) * b (1 - s) = a (1 - s) * (∏ᶠ w, ε w (1 - s)) * fd s) ∧
      (∀ w ∉ F, ∀ s, ε w s = 1) ∧ (∀ w, Continuous (ε w) ∧ ∀ s, ε w s ≠ 0) := by
  obtain ⟨f, fd, d1, p1, d2, -, h1, h2, fe⟩ := BaseChangeAndInduction.CuspFormLocalComponents₂.fe2 hS hP hE hN hn hm u u' J (fun t ⟨e, _⟩ => hnm e) hG
  obtain ⟨F, hF, hc⟩ := BaseChangeAndInduction.CuspFormLocalComponents₂.eps_fin hS hn hm J
  obtain ⟨Pd', ε', J'⟩ := BaseChangeAndInduction.CuspFormLocalComponents₂.exists_rankinSelbergData_dual hS hn hm J
  refine ⟨f, fd, F, d1, p1, d2, fun s hs => ⟨h1 s (by linarith), h2 s (by linarith),
    fd_ne glob hS hP hN hn hm hnm u u' J s (by linarith) (h2 s (by linarith)), fun w => ⟨?_, ?_⟩⟩,
    Eventually.of_forall fe, fun w hw s => by rw [hF w hw]; rfl, fun w => ⟨hc w, eps_ne glob hn hm J w⟩⟩
  · exact hN K n m π π' P Pd ε hn hm u u' J w s (by linarith)
  · exact hN K n m π.dual π'.dual Pd Pd' ε' hn hm u.dual u'.dual J' w s (by linarith)
end Ai
end BaseChangeAndInduction
