import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.RootCharacterSum.ClosureArgument
import Gln.AnabelianGeometry.Foundations.FieldTheory.RootCharacterSum.Statements
import Gln.AnabelianGeometry.Foundations.FieldTheory.RootCharacterSum.CharacterDifferences
import Gln.AnabelianGeometry.Foundations.FieldTheory.RootCharacterSum.ExponentsAndIndices
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FrobeniusCharacters.Evaluation
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FrobeniusCharacters.FiniteLevel

noncomputable section

namespace PadicSections
namespace G

def Rc2Split2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (D : HE.Datum K), HE.EvAx p D →
  ∀ (k : ℕ) (Pf : Fin k → Polynomial D.Om) (P : Polynomial D.Om), (∏ j, Pf j) = P → P.Separable →
  ∀ i, (∀ j n, (Pf j).coeff n ∈ D.R i) →
  HE.AA D fun u => ∀ N', 1 ≤ N' → (∀ j, HE.EvaluatedRootsInFiniteField p D i u (Pf j) N' ⊆ HE.EvaluatedRootsInFiniteField p D i u P N') ∧
    ∀ f : HE.Cl K → ℂ, ∑ j, ∑ᶠ y ∈ HE.EvaluatedRootsInFiniteField p D i u (Pf j) N', f y = ∑ᶠ y ∈ HE.EvaluatedRootsInFiniteField p D i u P N', f y

theorem rootsField_subset_levelConstants {p l : ℕ} [hp : Fact p.Prime] {ka K : Type} [Field ka] [CharP ka p] [Field K]
    [Algebra ka K] (hl : l.Prime) (hpl : p ≠ l) (D : HE.Datum K) (hR : HE.DensityEvaluationRootConditions p l D) (m' b : ℕ) :
    ∀ x ∈ HE.rootsField D.Om l b, x ∈ HE.LevelConstants p l D m' b := by
  have : CharP (HE.Cl K) p := HE.charP_algClosure_of_algebra (ka := ka) p
  have : CharP D.Om p := HE.charP_of_evaluation hp.out hR.1 hR.2.2.1
  obtain ⟨N, hN, hfix⟩ := HE.exists_pow_eq_self_on_rootsField p l hp.out hl hpl b (F := D.Om)
  intro x hx
  exact ⟨(le_sup_right : HE.rootsField D.Om l b ≤ HE.LevelCompositumField l D m' b) hx, N, hN, hfix x hx⟩

theorem rc2Part_of (hF : Rc2Fac) (hRd : Rc2Red) (hSp : Rc2Split2) : Rc2Part := by
  intro p l _ hl hpl ka K _ _ _ _ _ hK D hR io ch hKo m t ht htc e1 he1 m' b hm hb P₀ Bp hP₀
    hco hsep hBne om
  have hOm := hR.2.1
  have hEv := hR.2.2.1
  have hRii := hR.2.2.2.2
  have hGopen := isOpen_GLa l D m' b (hOm.2.2.2.2.2.2.2.1 m').1 hl.one_lt.le
  by_cases hex : ∃ g u n x, HE.CPartner p D e1 t (HE.LevelConstants p l D m' b) g u n x
  · obtain ⟨g0, u0, n0, x0, hp0⟩ := hex
    obtain ⟨i0, hti0, hki0, -⟩ := hp0.2
    obtain ⟨hsep0, k, Pf, hgood, hprod, hcop, hdeg⟩ :=
      hF p l hl hpl ka K hK D hR io ch hKo m t ht htc e1 he1 m' b hm hb P₀ Bp hP₀ hco hsep hBne
    classical
    obtain ⟨i, hi0, hs⟩ := exists_index_ge_forall_mem D hEv.1 hEv.2.1
      (Finset.univ.biUnion (fun j => (Pf j).support.image (Pf j).coeff)) i0
    have hPfi : ∀ j n, (Pf j).coeff n ∈ D.R i := by
      intro j n
      by_cases hn : n ∈ (Pf j).support
      · exact hs _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_image_of_mem _ hn⟩)
      · rw [Polynomial.notMem_support_iff.mp hn]; exact (D.R i).zero_mem
    have hti : t ∈ D.R i := hEv.1 hi0 hti0
    have hki : ∀ z ∈ HE.LevelConstants p l D m' b, z ∈ D.R i := fun z hz => hEv.1 hi0 (hki0 z hz)
    have hroots : ∀ x ∈ HE.rootsField D.Om l b, x ∈ D.R i := fun x hx =>
      hki x (rootsField_subset_levelConstants (ka := ka) hl hpl D hR m' b x hx)
    have hBi : ∀ n, (specializeCoeffsAt t Bp).coeff n ∈ D.R i := by
      intro n
      simp only [specializeCoeffsAt, Polynomial.coeff_map, Polynomial.coe_evalRingHom]
      exact eval_mem_subring_of_coeff_mem₃ (D.R i) _ t (fun k => hki _ (hco n k).2) hti
    have hRiij := fun j => hRii m' b hb (Pf j) (specializeCoeffsAt t Bp) (hgood j) (hcop j) i
      (fun n => ⟨hPfi j n, hBi n⟩) hroots om
    choose N hN Th hTh hAA using hRiij
    unfold HE.AA at hAA
    choose S hSf hSu using hAA
    obtain ⟨Sr, hSrf, hred⟩ :=
      hRd p l hl hpl ka K hK D hR io ch hKo m t ht htc e1 he1 m' b hm hb P₀ Bp hP₀ hco hsep hBne om
        i hti hki
    obtain ⟨Ss, hSsf, hsplit⟩ := hSp p K D hEv k Pf (specializeCoeffsAt t P₀) hprod hsep0 i hPfi
    refine ⟨HE.GLa l D m' b ⊓ ⨅ j, N j, ⟨inf_le_left, ?_, ?_⟩, fun g => ∑ j, Th j g, ?_,
      Sr ∪ Ss ∪ ⋃ j, S j, (hSrf.union hSsf).union (Set.finite_iUnion hSf), ?_⟩
    · rw [Subgroup.coe_inf, Subgroup.coe_iInf]
      exact hGopen.inter (isOpen_iInter_of_finite fun j => (hN j).2.1)
    · intro g hg x hx
      rw [Subgroup.mem_inf, Subgroup.mem_iInf] at hx ⊢
      refine ⟨(HE.GLa l D m' b).mul_mem ((HE.GLa l D m' b).mul_mem hg hx.1)
        ((HE.GLa l D m' b).inv_mem hg), fun j => (hN j).2.2 g hg x (hx.2 j)⟩
    · exact diffChar_sum fun j => diffChar_mono (le_trans inf_le_right (iInf_le _ j)) (hTh j)
    · intro g x hg hx u hu huS n hpt e he
      have huSr : HE.below u ∉ Sr := fun h => huS (Or.inl (Or.inl h))
      have huSs : HE.below u ∉ Ss := fun h => huS (Or.inl (Or.inr h))
      have huSj : ∀ j, HE.below u ∉ S j := fun j h => huS (Or.inr (Set.mem_iUnion.mpr ⟨j, h⟩))
      obtain ⟨z, hz, hT⟩ := hred g x hg hx u hu huSr n hpt e he.1
      have hne : 1 ≤ n * e := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by have := hpt.1.1; omega)
        (by have := he.1; omega))
      obtain ⟨hsub, hsum⟩ := hsplit u hu huSs (n * e) hne
      rw [hT, ← hsum (fun y => ((om (z y) : ℂˣ) : ℂ))]
      refine Finset.sum_congr rfl fun j _ => ?_
      exact hSu j u hu (huSj j) g hg n hpt.1 e (goodExponent_of_degree_le he (hdeg j)) z
        (fun y hy => hz y (hsub j hy))
  · refine ⟨HE.GLa l D m' b, ⟨le_rfl, hGopen, fun g hg x hx =>
      (HE.GLa l D m' b).mul_mem ((HE.GLa l D m' b).mul_mem hg hx) ((HE.GLa l D m' b).inv_mem hg)⟩,
      fun _ => 0, diffChar_zero _ _, ∅, Set.finite_empty, ?_⟩
    intro g x _ _ u _ _ n hpt
    exact absurd ⟨g, u, n, x, hpt⟩ hex

theorem rootC2_of_leaves (h1 : Rc2Indep) (h2 : Rc2Loc) (h4 : Rc2Sub) (hF : Rc2Fac) (hRd : Rc2Red)
    (hSp : Rc2Split2) : RootC2 :=
  rootC2_of_parts h1 h2 (rc2Part_of hF hRd hSp) h4

end G
end PadicSections

end
