import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.FrobeniusKernel.PointEnumeration
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.FrobeniusLifts.ActionOnDiscPoints
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.FrobeniusLifts.ExistenceStatement
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

theorem frobenius_on_kernel_galois_of (hAb : AbelForDiscDivisors) (hFr : ExistsTiltFrobeniusLift) (hPq : FrobeniusLiftPushPlace) (hV : FrobeniusQuotientValueOne) (hOff : DiscPointNotOverBad) : FrobeniusOnKernelGalois := by
  intro l f r _ k ρ R Ω κ F B _ _ _ _ _ _ _ P b a ε E Y M τ S X U σ hσ hσq
  obtain ⟨c, hc⟩ := hAb l f r k ρ R Ω κ F B P b a ε E Y M τ S X U
  obtain ⟨s, hs⟩ := hFr l f r k ρ R Ω κ F B P b a ε E Y M τ S X U σ hσ hσq
  refine ⟨c, fun N y hy hm => ?_⟩
  have hq0 : l ^ (2 * f) ≠ 0 := pow_ne_zero _ (Fact.out : l.Prime).ne_zero
  let Xd : Fin (r + 1) → B → (∀ i, HDiv B (U.L i)) := fun j z =>
    Pi.single (X.w j).1 (Finsupp.single (U.Q j z) 1 - Finsupp.single (U.Q j 0) 1)
  let Dall : ∀ i, HDiv B (U.L i) := ∑ j, ∑ i', Xd j (y j i')
  have hDall : ∀ i0, ∃ g : U.L i0, IsPrincipalDivisorOf g (Dall i0) := by
    intro i0
    have h0 := congrFun hm i0
    have e1 : (∑ j, ∑ i', Pi.single (X.w j).1 (df (U.Q j (y j i')) (U.Q j 0)) : ∀ i, Pic B (U.L i)) i0 =
        QuotientAddGroup.mk (Dall i0) := by
      simp only [Dall, Xd, Finset.sum_apply]
      rw [QuotientAddGroup.mk_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [QuotientAddGroup.mk_sum]
      refine Finset.sum_congr rfl fun i' _ => ?_
      exact pi_single_quotient_mk (fun i => Prin B (U.L i)) _ _ i0
    rw [e1] at h0
    obtain ⟨g, hg0, hgD⟩ := (QuotientAddGroup.eq_zero_iff _).1 h0
    exact ⟨g, hg0, hgD⟩
  choose g hg using hDall
  set q := l ^ (2 * f) with hqdef
  let h : ∀ i, U.L i := fun i => (s i).σ (g i) / g i ^ q
  have hdiv : ∀ i, IsPrincipalDivisorOf (h i) (HDiv.push (s i) (Dall i) - q • Dall i) := fun i => divisor_aut_div_pow (s i) q (hg i)
  have hp1 : ∀ j (z : B), ‖z‖ < 1 → HDiv.push (s (X.w j).1) (Finsupp.single (U.Q j z) 1 - Finsupp.single (U.Q j 0) 1) =
      Finsupp.single (U.Q j (z ^ q)) 1 - Finsupp.single (U.Q j 0) 1 := by
    intro j z hz
    have h1 := hPq l f r k ρ R Ω κ F B P b a ε E Y M τ S X U σ hσ hσq s hs j z hz
    have h2 := hPq l f r k ρ R Ω κ F B P b a ε E Y M τ S X U σ hσ hσq s hs j 0 (by simp)
    rw [zero_pow hq0] at h2
    simp only [HDiv.push, map_sub, Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain_single, h1, h2, ← hqdef]
  have hpush : ∀ i, HDiv.push (s i) (Dall i) = (∑ j, ∑ i', Xd j (y j i' ^ q)) i := by
    intro i
    simp only [Dall, Finset.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i' _ => ?_
    rw [← pi_single_map_apply (fun i => HDiv.push (s i)) _ _ i]
    simp only [Xd]
    rw [hp1 j _ (hy j i')]
  have hdiv' : ∀ i, IsPrincipalDivisorOf (h i) ((∑ t, EnumeratedMultiplicity (n := r + 1) (N := N) q t • Xd (EnumeratedDiscIndex t) (EnumeratedPoint y q t)) i) := by
    intro i
    rw [sum_enumeratedMultiplicity_smul Xd y q]
    have e : (∑ j, ∑ i', (Xd j (y j i' ^ q) - q • Xd j (y j i'))) = (∑ j, ∑ i', Xd j (y j i' ^ q)) - q • Dall := by
      simp only [Dall, Finset.smul_sum, ← Finset.sum_sub_distrib]
    rw [e, Pi.sub_apply, Pi.smul_apply, ← hpush i]
    exact hdiv i
  have hbad : ∀ i (W' : HPlace B (U.L i)) (W : HPlace κ (M.Fb i)), ¬ M.Gd ⟨i, W⟩ →
      W'.1.comap (algebraMap (M.Fb i) (U.L i)) = W.1 → Val W' (h i) 1 := by
    intro i W' W hW hW'
    refine hV l f r k ρ R Ω κ F B P b a ε E Y M τ S X U σ hσ hσq s hs i W' W hW hW' (g i) (Dall i) (hg i) ?_
    simp only [Dall, Finset.sum_apply, Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun i' _ => ?_
    show ((Pi.single (X.w j).1 (Finsupp.single (U.Q j (y j i')) 1 - Finsupp.single (U.Q j 0) 1) : ∀ i, HDiv B (U.L i)) i) W' = 0
    by_cases hji : i = (X.w j).1
    · subst hji
      have n1 : U.Q j (y j i') ≠ W' := fun he => hOff l f r k ρ R Ω κ F B P b a ε E Y M τ S X U j (y j i') (hy j i') W hW (by rw [he]; exact hW')
      have n2 : U.Q j 0 ≠ W' := fun he => hOff l f r k ρ R Ω κ F B P b a ε E Y M τ S X U j 0 (by simp) W hW (by rw [he]; exact hW')
      rw [Pi.single_eq_same, Finsupp.sub_apply, Finsupp.single_apply, Finsupp.single_apply, if_neg n1, if_neg n2, sub_zero]
    · rw [Pi.single_eq_of_ne hji, Finsupp.coe_zero, Pi.zero_apply]
  have hfin := hc _ EnumeratedDiscIndex (EnumeratedPoint y q) (EnumeratedMultiplicity q) h (norm_enumeratedPoint_lt_one y q hq0 hy) hbad hdiv'
  rw [sum_enumeratedMultiplicity_smul (fun j z => U.C.toCe.cl (U.C.pt j z)) y q] at hfin
  exact hfin
end PadicSections.G.LocalCurveModels
