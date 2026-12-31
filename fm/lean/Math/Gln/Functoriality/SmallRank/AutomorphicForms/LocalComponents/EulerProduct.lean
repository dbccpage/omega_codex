import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.Basic
import Gln.Functoriality.SmallRank.Analysis.IntegralTransforms.GammaVerticalStrips
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.UnitaryTwists
import Gln.Functoriality.SmallRank.LFunctions.GammaFactors.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.SphericalComponents
section
open NumberField Filter Topology Polynomial
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction.CuspFormLocalComponents₂
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (lR ev_lR Xs poly_ev qc0)
variable {k : Fld} [NumberField k] {n m : ℕ}
theorem exists_rankinSelbergData_dual (hS : RankinSelbergTheory.Sha) {π : Cusp k (Fin n)} {π' : Cusp k (Fin m)} {P Pd ε} (hn : 0 < n) (hm : 0 < m)
    (J : RankinSelbergTheory.AreFiniteLocalFactors π π' P Pd ε) : ∃ Pd' ε', RankinSelbergTheory.AreFiniteLocalFactors π.dual π'.dual Pd Pd' ε' := by
  have key : ∀ v : AutomorphicTensorProduct.Pl k, ∃ Q : Polynomial ℂ × (ℂ → ℂ),
      AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (π.dual.loc v) (π'.dual.loc v) (AutomorphicTensorProduct.ψv v) (Pd v) Q.1 Q.2 := fun v => by
    obtain ⟨c, c1⟩ := psi_good v
    have i : LocalHarmonicAnalysis.RankinSelbergGammaFactors.IsIrreducibleGeneric (AutomorphicTensorProduct.ψv v) (π.loc v) := ⟨hn, loc_good π v, loc_gen hS π v hn⟩
    have i' : LocalHarmonicAnalysis.RankinSelbergGammaFactors.IsIrreducibleGeneric (AutomorphicTensorProduct.ψv v) (π'.loc v) := ⟨hm, loc_good π' v, loc_gen hS π' v hm⟩
    have t := BaseChangeAndInduction.G.irreducibleGeneric_dual i
    have t' := BaseChangeAndInduction.G.irreducibleGeneric_dual i'
    obtain ⟨P1, Pd1, ε1, L1⟩ := LocalHarmonicAnalysis.MirabolicRankinSelberg.exists_LE _ _ (AutomorphicTensorProduct.ψv v) hn hm t.2.1 t'.2.1 c c1 t.2.2 t'.2.2
    have e : P1 = Pd v := (LocalHarmonicAnalysis.WhittakerTypeLFactors.lPolynomial_of_lEpsilonFactors c c1 t.2.1.1 t'.2.1.1 L1).1.uniq (LocalHarmonicAnalysis.WhittakerTypeLFactors.lPolynomial_of_lEpsilonFactors c c1 i.2.1.1 i'.2.1.1 (J v)).2
    subst e
    have gd : BaseChangeAndInduction.G.IsClassRankinSelbergData (AutomorphicTensorProduct.ψv v) (AutomorphicTensorProduct.localComponentClass π.dual v) (AutomorphicTensorProduct.localComponentClass π'.dual v) (Pd v) Pd1 ε1 := by
      have e1 : AutomorphicTensorProduct.localComponentClass π.dual v = cl (x := ptV k v) (AutomorphicRepresentationsGL.Red.th (π.loc v)) :=
        (localComponent_dual π v).trans (BaseChangeAndInduction.G.cl_th (x := ptV k v) (π.loc v)).symm
      have e2 : AutomorphicTensorProduct.localComponentClass π'.dual v = cl (x := ptV k v) (AutomorphicRepresentationsGL.Red.th (π'.loc v)) :=
        (localComponent_dual π' v).trans (BaseChangeAndInduction.G.cl_th (x := ptV k v) (π'.loc v)).symm
      rw [e1, e2]
      exact ⟨_, _, _, _, t, t', rfl, rfl, L1⟩
    exact ⟨(Pd1, ε1), BaseChangeAndInduction.G.IsClassRankinSelbergData.any (loc_good _ v) (loc_good _ v) gd⟩
  choose Q hQ using key
  exact ⟨fun v => (Q v).1, fun v => (Q v).2, hQ⟩
theorem ent_core (hS : RankinSelbergTheory.Sha) (hP : RankinSelbergTheory.Part) (hE : RankinSelbergTheory.Ent) (hN : RankinSelbergTheory.LocalFactorsHaveNoPoles₂) {π : Cusp k (Fin n)}
    {π' : Cusp k (Fin m)} {P Pd ε} (hn : 0 < n) (hm : 0 < m) (u : π.Unitary) (u' : π'.Unitary)
    (J : RankinSelbergTheory.AreFiniteLocalFactors π π' P Pd ε) (hD : ∀ t, ¬ RankinSelbergTheory.Du π π' t) :
    ∃ f, Differentiable ℂ f ∧ RankinSelbergTheory.Poly f ∧ RankinSelbergTheory.HasEulerProductFarRight P 1 f ∧ ∀ s : ℂ, 1 < s.re →
      HasProd (fun v => ((P v).eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)))⁻¹) (f s) := by
  obtain ⟨S1, α, hα⟩ := RankinSelbergTheory.GammaVerticalStrips.ex_sat π
  obtain ⟨S2, β, hβ⟩ := RankinSelbergTheory.GammaVerticalStrips.ex_sat π'
  set S : Finset (RankinSelbergTheory.Pl k) := S1 ∪ S2 with hSdef
  have sα : RankinSelbergTheory.Sat π S α := RankinSelbergTheory.GammaVerticalStrips.sat_mono hα (fun x hx => by simp [S, hx])
  have sβ : RankinSelbergTheory.Sat π' S β := RankinSelbergTheory.GammaVerticalStrips.sat_mono hβ (fun x hx => by simp [S, hx])
  have hPe : ∀ w ∉ S, P w = RankinSelbergTheory.rankinSelbergEulerPolynomial (α w) (β w) := fun w hw => by
    obtain ⟨c, c1⟩ := RankinSelbergTheory.LocalZetaIntegrals₂.localAdditiveCharacter_continuous_ne_one k w
    obtain ⟨g, gn⟩ := hS k n π w _ hn c c1
    obtain ⟨g', gn'⟩ := hS k m π' w _ hm c c1
    exact (RankinSelbergTheory.le_unr hn hm g g' (sα w hw) (sβ w hw) c c1 gn gn' (J w)).1
  have P0 : ∀ w, P w ≠ 0 := fun w e => by simpa [e] using RankinSelbergTheory.LocalZetaIntegrals₂.le_P0 (J w)
  obtain ⟨f, fd, fp, hf⟩ := (hE k n m π π' P Pd ε hn hm u u' J).1 hD
  obtain ⟨L, Ld, -, hL, -⟩ := (hP k n m π π' S α β hn hm u u' sα sβ).1 hD
  have hl : ∀ s : ℂ, 1 < s.re →
      HasProd (fun w : {w // w ∉ S} => ((P w).eval ((SymplecticTransfer.qv w.1 : ℂ) ^ (-s)))⁻¹) (L s) := fun s hs => by
    convert hL s hs using 2 with w
    rw [hPe w.1 w.2, RankinSelbergTheory.rankinSelbergEulerPolynomial_eval]
  have key : ∀ᶠ s in lR, f s * ∏ w ∈ S, (P w).eval ((SymplecticTransfer.qv w : ℂ) ^ (-s)) = L s := by
    obtain ⟨x₀, hf'⟩ := hf
    have e1 : ∀ᶠ s : ℂ in lR, x₀ < s.re ∧ 1 < s.re := ev_lR.2 ⟨max x₀ 1, fun s hs =>
      ⟨(le_max_left _ _).trans_lt hs, (le_max_right _ _).trans_lt hs⟩⟩
    filter_upwards [e1, (Filter.eventually_all_finset S).2 fun w _ => poly_ev (v := w) (P0 w)] with s a hne
    obtain ⟨b, hb, hfb⟩ := hf' s a.1
    have h1 : (∏ w ∈ S, ((P w).eval ((SymplecticTransfer.qv w : ℂ) ^ (-s)))⁻¹) * ∏ w ∈ S, (P w).eval ((SymplecticTransfer.qv w : ℂ) ^ (-s)) = 1 := by
      rw [← Finset.prod_mul_distrib]; exact Finset.prod_eq_one fun w hw => inv_mul_cancel₀ (hne w hw)
    rw [hfb, RankinSelbergTheory.LocalZetaIntegrals₂.split hb (hl s a.2)]
    simp only [Pi.one_apply, one_mul]
    linear_combination (L s) * h1
  have Fd : Differentiable ℂ fun s => f s * ∏ w ∈ S, (P w).eval ((SymplecticTransfer.qv w : ℂ) ^ (-s)) :=
    fd.mul (by
      have := Differentiable.finsetProd (u := S) fun w _ => RankinSelbergTheory.LocalZetaIntegrals₂.dXs w (P w)
      rw [Finset.prod_fn] at this; exact this)
  have e := RankinSelbergTheory.C4.ext_lR Fd Ld key
  refine ⟨f, fd, fp, hf, fun s hs => ?_⟩
  have hne : ∀ w, (P w).eval ((SymplecticTransfer.qv w : ℂ) ^ (-s)) ≠ 0 := fun w =>
    hN k n m π π' P Pd ε hn hm u u' J w s hs.le
  have h2 := (S.hasProd fun w => ((P w).eval ((SymplecticTransfer.qv w : ℂ) ^ (-s)))⁻¹).mul_compl (hl s hs)
  have e3 : (∏ w ∈ S, ((P w).eval ((SymplecticTransfer.qv w : ℂ) ^ (-s)))⁻¹) * L s = f s := by
    rw [← congrFun e s, mul_comm (f s), ← mul_assoc, ← Finset.prod_mul_distrib,
      Finset.prod_eq_one fun w _ => inv_mul_cancel₀ (hne w), one_mul]
  rw [e3] at h2
  exact h2
end BaseChangeAndInduction.CuspFormLocalComponents₂
end
end
section
open NumberField Filter Topology Polynomial
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction.CuspFormLocalComponents₂
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (lR ev_lR)
variable {k : Fld} [NumberField k] {n m : ℕ}
theorem eventually_finitePart_eq_mul {P : RankinSelbergTheory.Pl k → Polynomial ℂ} {Q f f' : ℂ → ℂ} (h : RankinSelbergTheory.HasEulerProductFarRight P Q f) (h' : RankinSelbergTheory.HasEulerProductFarRight P 1 f') :
    ∀ᶠ s in lR, f s = Q s * f' s := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨x', hx'⟩ := h'
  refine ev_lR.2 ⟨max x x', fun s hs => ?_⟩
  obtain ⟨a1, ha1, e1⟩ := hx s ((le_max_left _ _).trans_lt hs)
  obtain ⟨a2, ha2, e2⟩ := hx' s ((le_max_right _ _).trans_lt hs)
  rw [e1, e2, ha1.unique ha2, Pi.one_apply, one_mul]
theorem eps_fin (hS : RankinSelbergTheory.Sha) {π : Cusp k (Fin n)} {π' : Cusp k (Fin m)} {P Pd ε} (hn : 0 < n) (hm : 0 < m)
    (J : RankinSelbergTheory.AreFiniteLocalFactors π π' P Pd ε) : ∃ S' : Finset (AutomorphicTensorProduct.Pl k), (∀ v ∉ S', ε v = 1) ∧ ∀ v, Continuous (ε v) := by
  obtain ⟨S1, α, hα⟩ := RankinSelbergTheory.GammaVerticalStrips.ex_sat π
  obtain ⟨S2, β, hβ⟩ := RankinSelbergTheory.GammaVerticalStrips.ex_sat π'
  have hT := Filter.eventually_cofinite.1 (RankinSelbergTheory.psi_unr k)
  refine ⟨S1 ∪ S2 ∪ hT.toFinset, fun v hv => ?_, fun v => ?_⟩
  · simp only [Finset.mem_union, not_or, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at hv
    obtain ⟨c, c1⟩ := RankinSelbergTheory.LocalZetaIntegrals₂.localAdditiveCharacter_continuous_ne_one k v
    exact (RankinSelbergTheory.le_unr hn hm (loc_good π v) (loc_good π' v) (hα v hv.1.1) (hβ v hv.1.2) c c1 (loc_gen hS π v hn)
      (loc_gen hS π' v hm) (J v)).2.2 hv.2
  · have i : LocalHarmonicAnalysis.RankinSelbergGammaFactors.IsIrreducibleGeneric (AutomorphicTensorProduct.ψv v) (π.loc v) := ⟨hn, loc_good π v, loc_gen hS π v hn⟩
    have i' : LocalHarmonicAnalysis.RankinSelbergGammaFactors.IsIrreducibleGeneric (AutomorphicTensorProduct.ψv v) (π'.loc v) := ⟨hm, loc_good π' v, loc_gen hS π' v hm⟩
    have gd : BaseChangeAndInduction.G.IsClassRankinSelbergData (AutomorphicTensorProduct.ψv v) (AutomorphicTensorProduct.localComponentClass π v) (AutomorphicTensorProduct.localComponentClass π' v) (P v) (Pd v) (ε v) := ⟨_, _, _, _, i, i', rfl, rfl, J v⟩
    exact (BaseChangeAndInduction.G.mono_diff (BaseChangeAndInduction.G.IsClassRankinSelbergData.mono (psi_good v) gd)).continuous
theorem fe2 (hS : RankinSelbergTheory.Sha) (hP : RankinSelbergTheory.Part) (hE : RankinSelbergTheory.Ent) (hN : RankinSelbergTheory.LocalFactorsHaveNoPoles₂) {π : Cusp k (Fin n)} {π' : Cusp k (Fin m)}
    {P Pd ε} (hn : 0 < n) (hm : 0 < m) (u : π.Unitary) (u' : π'.Unitary) (J : RankinSelbergTheory.AreFiniteLocalFactors π π' P Pd ε)
    (hD : ∀ t, ¬ RankinSelbergTheory.Du π π' t) {a b : ℂ → ℂ} (hG : RankinSelbergTheory.Gam π π' a b) :
    ∃ f fd : ℂ → ℂ, Differentiable ℂ f ∧ RankinSelbergTheory.Poly f ∧ Differentiable ℂ fd ∧ RankinSelbergTheory.Poly fd ∧
      (∀ s : ℂ, 1 < s.re → HasProd (fun v => ((P v).eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)))⁻¹) (f s)) ∧
      (∀ s : ℂ, 1 < s.re → HasProd (fun v => ((Pd v).eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)))⁻¹) (fd s)) ∧
      ∀ s, f (1 - s) * b (1 - s) = a (1 - s) * (∏ᶠ v, ε v (1 - s)) * fd s := by
  obtain ⟨f, df, pf, lf, hf⟩ := ent_core hS hP hE hN hn hm u u' J hD
  obtain ⟨Pd', ε', J'⟩ := exists_rankinSelbergData_dual hS hn hm J
  obtain ⟨fd, dfd, pfd, lfd, hfd⟩ := ent_core hS hP hE hN hn hm u.dual u'.dual J' (not_twistDual_dual hD)
  obtain ⟨da, db, -, -, hG5⟩ := hG
  obtain ⟨fG, g, Q, dfG, dg, dQ, Q0, lG, lg, feq⟩ := hG5 P Pd ε J
  have d1 : Differentiable ℂ fun s : ℂ => 1 - s := (differentiable_const 1).sub differentiable_id
  have e1 : fG = fun s => Q s * f s := RankinSelbergTheory.C4.ext_lR dfG (dQ.mul df) (eventually_finitePart_eq_mul lG lf)
  have e2 : g = fun s => Q (1 - s) * fd s := RankinSelbergTheory.C4.ext_lR dg ((dQ.comp d1).mul dfd) (eventually_finitePart_eq_mul lg lfd)
  have key : ∀ s, Q s * (f s * b s) = Q s * (a s * (∏ᶠ v, ε v s) * fd (1 - s)) := fun s => by
    have := feq s
    rw [e1, e2] at this
    simp only [sub_sub_cancel] at this
    linear_combination this
  obtain ⟨S', h1, hc⟩ := eps_fin hS hn hm J
  have hE' : (fun s => ∏ᶠ v, ε v s) = fun s => ∏ v ∈ S', ε v s := funext fun s =>
    finprod_eq_prod_of_mulSupport_subset _ fun v hv => by
      by_contra h; exact hv (by show ε v s = 1; rw [h1 v h]; rfl)
  obtain ⟨z0, hz0⟩ : ∃ z, Q z ≠ 0 := by
    by_contra h; push Not at h; exact Q0 (funext h)
  have mQ := BaseChangeAndInduction.isMeromorphicNowhereLocallyZero_of_entire dQ hz0
  have eqm : MeromorphicEq (fun s => f s * b s) (fun s => a s * (∏ᶠ v, ε v s) * fd (1 - s)) :=
    mQ.ne.mono fun s h => mul_left_cancel₀ h (key s)
  have cE : Continuous fun s => ∏ᶠ v, ε v s := by
    rw [hE']; exact continuous_finsetProd S' fun v _ => hc v
  have := eqm.eq_of_cont (df.continuous.mul db.continuous)
    ((da.continuous.mul cE).mul (dfd.continuous.comp d1.continuous))
  refine ⟨f, fd, df, pf, dfd, pfd, hf, hfd, fun s => ?_⟩
  have := congrFun this (1 - s)
  simpa only [sub_sub_cancel] using this
theorem exists_entire_hasProd_dual_lPolynomial (hS : RankinSelbergTheory.Sha) (hP : RankinSelbergTheory.Part) (hE : RankinSelbergTheory.Ent) (hN : RankinSelbergTheory.LocalFactorsHaveNoPoles₂) {π : Cusp k (Fin n)}
    {π' : Cusp k (Fin m)} {P Pd ε} (hn : 0 < n) (hm : 0 < m) (u : π.Unitary) (u' : π'.Unitary)
    (J : RankinSelbergTheory.AreFiniteLocalFactors π π' P Pd ε) (hD : ∀ t, ¬ RankinSelbergTheory.Du π π' t) :
    ∃ fd, Differentiable ℂ fd ∧ RankinSelbergTheory.Poly fd ∧ RankinSelbergTheory.HasEulerProductFarRight Pd 1 fd ∧ ∀ s : ℂ, 1 < s.re →
      HasProd (fun v => ((Pd v).eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)))⁻¹) (fd s) :=
  let ⟨_, _, J'⟩ := exists_rankinSelbergData_dual hS hn hm J
  ent_core hS hP hE hN hn hm u.dual u'.dual J' (not_twistDual_dual hD)
end BaseChangeAndInduction.CuspFormLocalComponents₂
end
end
section
open NumberField Filter Topology Polynomial
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction.CuspFormLocalComponents₂
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions
open AutomorphicComparison (Rp GLv)
variable {k : Fld} [NumberField k] {n m : ℕ}
theorem exists_rankinSelbergData_eq_at_place (hS : RankinSelbergTheory.Sha) {π : Cusp k (Fin n)} {π' : Cusp k (Fin m)} (hn : 0 < n) (hm : 0 < m) (v : AutomorphicTensorProduct.Pl k)
    {P Pd ε} (L : AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (π.loc v) (π'.loc v) (AutomorphicTensorProduct.ψv v) P Pd ε) :
    ∃ P' Pd' ε', RankinSelbergTheory.AreFiniteLocalFactors π π' P' Pd' ε' ∧ P' v = P ∧ Pd' v = Pd := by
  have h : ∀ w : AutomorphicTensorProduct.Pl k, ∃ Q : Polynomial ℂ × Polynomial ℂ × (ℂ → ℂ),
      AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (π.loc w) (π'.loc w) (AutomorphicTensorProduct.ψv w) Q.1 Q.2.1 Q.2.2 := fun w => by
    obtain ⟨c, c1⟩ := psi_good w
    obtain ⟨a, b, e, l⟩ := LocalHarmonicAnalysis.MirabolicRankinSelberg.exists_LE _ _ (AutomorphicTensorProduct.ψv w) hn hm (loc_good π w) (loc_good π' w) c c1
      (loc_gen hS π w hn) (loc_gen hS π' w hm)
    exact ⟨(a, b, e), l⟩
  choose Q hQ using h
  classical
  refine ⟨Function.update (fun w => (Q w).1) v P, Function.update (fun w => (Q w).2.1) v Pd,
    Function.update (fun w => (Q w).2.2) v ε, fun w => ?_, by simp, by simp⟩
  by_cases hw : w = v
  · subst hw; simpa using L
  · simpa [Function.update_of_ne hw] using hQ w
theorem evalQPow_ne_zero_of_one_le_re (hS : RankinSelbergTheory.Sha) (hN : RankinSelbergTheory.LocalFactorsHaveNoPoles₂) {π : Cusp k (Fin n)} {π' : Cusp k (Fin m)} (v : AutomorphicTensorProduct.Pl k) (hn : 0 < n)
    (hm : 0 < m) (u : π.Unitary) (u' : π'.Unitary) {P Pd ε} (L : AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (π.loc v) (π'.loc v) (AutomorphicTensorProduct.ψv v) P Pd ε)
    (s : ℂ) (hs : 1 ≤ s.re) : evq v P s ≠ 0 ∧ evq v Pd s ≠ 0 := by
  obtain ⟨P', Pd', ε', J, e1, e2⟩ := exists_rankinSelbergData_eq_at_place hS hn hm v L
  obtain ⟨Pd'', ε'', J'⟩ := exists_rankinSelbergData_dual hS hn hm J
  refine ⟨?_, ?_⟩
  · have := hN k n m π π' P' Pd' ε' hn hm u u' J v s hs
    rwa [e1] at this
  · have := hN k n m π.dual π'.dual Pd' Pd'' ε'' hn hm u.dual u'.dual J' v s hs
    rwa [e2] at this
def SatakeConjEqInverse : Prop := ∀ (k : Fld) [NumberField k] (n : ℕ) (π : Cusp k (Fin n)) (v : AutomorphicTensorProduct.Pl k), 0 < n → π.Unitary →
  (π.loc v).Sph → (AutomorphicTensorProduct.sat (π.loc v)).map (starRingEnd ℂ) = (AutomorphicTensorProduct.sat (π.loc v)).map (·⁻¹)
def TwistedFactorsNonvanishingRightOfHalf : Prop := ∀ (k : Fld) [NumberField k] (n : ℕ) (π : Cusp k (Fin n)) (v : AutomorphicTensorProduct.Pl k), 0 < n → π.Unitary →
  ∀ (χ : Chr (ptV k v)) P Pd ε, Continuous χ → (∀ a, ‖(χ a : ℂ)‖ = 1) →
    AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (π.loc v) (LocalCoefficients.chr (ptV k v) χ) (AutomorphicTensorProduct.ψv v) P Pd ε → ∀ s : ℂ, 1 / 2 ≤ s.re → evq v P s ≠ 0 ∧ evq v Pd s ≠ 0
theorem sat_lt (hJ : RankinSelbergTheory.JacquetShalikaBound₂) {π : Cusp k (Fin n)} (v : AutomorphicTensorProduct.Pl k) (hn : 0 < n) (u : π.Unitary) (hs : (π.loc v).Sph) :
    ∀ α ∈ AutomorphicTensorProduct.sat (π.loc v), ‖α‖ ^ 2 < SymplecticTransfer.qv v := by
  have hT := Filter.eventually_cofinite.1 (sph_ae π)
  let α' : AutomorphicTensorProduct.Pl k → Fin n → ℂ := fun w =>
    if h : (π.loc w).Sph then (sph_clause π w h).1.choose else 0
  have sα : RankinSelbergTheory.Sat π hT.toFinset α' := fun w hw => by
    have h : (π.loc w).Sph := by simpa using hw
    simp only [α', dif_pos h]; exact (sph_clause π w h).1.choose_spec.1
  have hv : v ∉ hT.toFinset := by simpa using hs
  have e : AutomorphicTensorProduct.sat (π.loc v) = ms (α' v) := by
    simp only [α', dif_pos hs]; exact (sph_clause π v hs).1.choose_spec.2
  intro a ha
  rw [e] at ha
  obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 ha
  exact (hJ k n π _ α' hn u sα).1 v hv i
theorem exponentBounds_of_satakeConj_of_nonvanishing (hS : RankinSelbergTheory.Sha) (hJ : RankinSelbergTheory.JacquetShalikaBound₂) (hN : RankinSelbergTheory.LocalFactorsHaveNoPoles₂) (h1 : SatakeConjEqInverse) (h3 : TwistedFactorsNonvanishingRightOfHalf) : LocalExponentBounds := by
  intro k _ n π v hn u
  refine ⟨fun hs => ⟨fun a ha => ⟨sat_lt hJ v hn u hs a ha, ?_⟩, h1 k n π v hn u hs⟩,
    fun m π' P Pd ε hm u' L s hs => evalQPow_ne_zero_of_one_le_re hS hN v hn hm u u' L s hs, h3 k n π v hn u⟩
  have : a⁻¹ ∈ (AutomorphicTensorProduct.sat (π.loc v)).map (starRingEnd ℂ) := by
    rw [h1 k n π v hn u hs]; exact Multiset.mem_map_of_mem _ ha
  obtain ⟨b, hb, e⟩ := Multiset.mem_map.1 this
  rw [← e, Complex.norm_conj]
  exact sat_lt hJ v hn u hs b hb
end BaseChangeAndInduction.CuspFormLocalComponents₂
end
end
