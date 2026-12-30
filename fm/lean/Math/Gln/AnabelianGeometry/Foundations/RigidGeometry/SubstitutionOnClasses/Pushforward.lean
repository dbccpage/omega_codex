import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.SubstitutionOnClasses.Defs
noncomputable section
open Classical Filter Topology
set_option linter.unusedSectionVars false
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
section O6eH
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F}
  {k : FinitePadicSubfield l} {r : ℕ} {D : PolarGapData r (IntegerSubring₃ k)} {K : Type} [NormedCommRing K] {τ : Au l → ConstantPreservingAut₃ Ω F} {C : PolarGapLaurentChart D ℂ_[l] K}
  (X : ModelInDiscsAtInfinity M τ C)

theorem substitutionPlace_tau (ζ : K →+* K) (π : Equiv.Perm (Fin (r + 1))) (U : Kˣ) (hU : IsSubstitutionDatum (C := C) ζ π U)
    {i j : Fin (r + 1)} (hij : π i = j) (x : K) (hx : C.co x j = Pi.single 1 1) : C.co (ζ x) i = C.co (U : K) i := by
  funext m
  refine (hU.2.2.2 x i m).unique ?_
  rw [hij, hx]
  rw [show C.co (U : K) i m = (Pi.single (1 : ℤ) (1 : ℂ_[l]) : ℤ → ℂ_[l]) 1 * C.co ((U ^ (1 : ℤ) : Kˣ) : K) i m by simp]
  exact hasSum_single 1 (fun n hn => by simp [Pi.single_apply, hn])

theorem substitutionPlace_push (s : ConstantPreservingAut₃ Ω F) (hs : OnK s 1) (ht : s.σ M.t = M.t) (ζ : K →+* K)
    (hex : ∀ x, X.ex (s.σ x) = ζ (X.ex x)) (π : Equiv.Perm (Fin (r + 1))) (U : Kˣ) (hU : IsSubstitutionDatum (C := C) ζ π U)
    (j : Fin (r + 1)) (z : Ω) (hz : ‖b.j z‖ < 1) :
    ∃ z' : Ω, ‖b.j z'‖ < 1 ∧ HPlace.push s (X.Q j z) = X.Q (ImageDisc X (preservesIntegralConstants_of_OnK_one hs ht) j) z' ∧
      C.ev (U : K) (ImageDisc X (preservesIntegralConstants_of_OnK_one hs ht) j) (b.j z') = b.j z := by
  have he := preservesIntegralConstants_of_OnK_one hs ht
  have hpi : π (ImageDisc X he j) = j := substitutionPerm_pi X s hs ht ζ hex π U hU j
  obtain ⟨hQov, hQval⟩ := ((X.pt j z hz).1 (X.Q j z)).1 rfl
  have hOv : M.PlaceReducesTo₂ (HPlace.push s (X.Q j z)) (X.w (ImageDisc X he j)) := push_place_over_imageDisc X s he j _ hQov
  have hta : X.ta (ImageDisc X he j) ∈ IntegralOverChart b (M.ch (X.w (ImageDisc X he j))) := by
    rw [chart_discCentre_eq_inv X]; exact (X.pl.2.2.2.2 _).2.1
  obtain ⟨c, hVc, hvc⟩ := hOv _ hta
  have hc1 : ‖b.j c‖ < 1 := by
    have := ((((X.xp.2.2 (X.ta (ImageDisc X he j))).2.2.2 (ImageDisc X he j)).2.2 (discParameter_mem_valuationRing X _) c).1 hvc).1
    rwa [coeff_expansion_discParameter X, Pi.single_eq_of_ne (by norm_num : (0 : ℤ) ≠ 1), zero_sub, norm_neg] at this
  have hPQ : HPlace.push s (X.Q j z) = X.Q (ImageDisc X he j) c := ((X.pt _ c hc1).1 _).2 ⟨hOv, hVc⟩
  refine ⟨c, hc1, hPQ, ?_⟩
  have hv2 : Val (HPlace.push s (X.Q j z)) (s.σ (X.ta j)) z :=
    PadicSections.G.LtL_Tr_val s.σ (X.Q j z).1 (HPlace.push s (X.Q j z)).1 (fun _ => Iff.rfl) (X.ta j) z z
      (by simpa using hs z) hQval
  rw [hPQ] at hv2
  have hco : C.co (X.ex (s.σ (X.ta j))) (ImageDisc X he j) = C.co (U : K) (ImageDisc X he j) := by
    rw [hex]; exact substitutionPlace_tau ζ π U hU hpi _ (coeff_expansion_discParameter X j)
  have hreg : ∀ n, n < (0 : ℤ) → C.co (X.ex (s.σ (X.ta j))) (ImageDisc X he j) n = 0 := fun n hn => by
    rw [hco]; exact hU.1 _ _ hn
  have hval := (X.pt _ c hc1).2.2.1 (s.σ (X.ta j)) z hreg hv2
  rw [hval]
  simp only [Lr.ev, hco]

end O6eH
end PadicSections.G.LocalCurveModels
