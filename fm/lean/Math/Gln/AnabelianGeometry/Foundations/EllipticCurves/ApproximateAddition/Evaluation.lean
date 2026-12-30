import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ApproximateAddition.Statements
import Gln.AnabelianGeometry.Foundations.FunctionFields.Genus.DivisorExistence
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.FunctionFields.UniformizerExistence
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
namespace APEv
variable {K F : Type} [Field K] [Field F] [Algebra K F]
theorem mem_of_val {Q : HPlace K F} {f : F} {c : K} (h : ArtinSchreierPicard.Val Q f c) : f ∈ Q.1 := by
  have h1 : f - algebraMap K F c ∈ Q.1 := (ValuationSubring.valuation_le_one_iff _ _).1 h.le
  simpa using Q.1.add_mem _ _ h1 (Q.2.1 c)
theorem val_const (Q : HPlace K F) (c : K) : ArtinSchreierPicard.Val Q (algebraMap K F c) c := by
  show Q.1.valuation _ < 1
  simp
theorem val_unique {Q : HPlace K F} {f : F} {c d : K} (hc : ArtinSchreierPicard.Val Q f c) (hd : ArtinSchreierPicard.Val Q f d) : c = d := by
  by_contra hne
  have hs := sub_ne_zero.2 hne
  have e : algebraMap K F (c - d) = (f - algebraMap K F d) - (f - algebraMap K F c) := by
    rw [map_sub]; ring
  have h1 : Q.1.valuation (algebraMap K F (c - d)) < 1 := by
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hd hc)
  have h2 : Q.1.valuation (algebraMap K F (c - d)⁻¹) ≤ 1 := (Q.1.valuation_le_one_iff _).2 (Q.2.1 _)
  have h3 : Q.1.valuation (algebraMap K F (c - d)) * Q.1.valuation (algebraMap K F (c - d)⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hs, map_one, map_one]
  have h4 : Q.1.valuation (algebraMap K F (c - d)) * Q.1.valuation (algebraMap K F (c - d)⁻¹) < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_right' h2) h1
  exact absurd h3 (ne_of_lt h4)
theorem val_add {Q : HPlace K F} {f g : F} {c d : K} (hf : ArtinSchreierPicard.Val Q f c) (hg : ArtinSchreierPicard.Val Q g d) : ArtinSchreierPicard.Val Q (f + g) (c + d) := by
  show Q.1.valuation _ < 1
  have e : f + g - algebraMap K F (c + d) = (f - algebraMap K F c) + (g - algebraMap K F d) := by
    rw [map_add]; ring
  rw [e]
  exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hf hg)
theorem val_neg {Q : HPlace K F} {f : F} {c : K} (hf : ArtinSchreierPicard.Val Q f c) : ArtinSchreierPicard.Val Q (-f) (-c) := by
  show Q.1.valuation _ < 1
  have e : -f - algebraMap K F (-c) = -(f - algebraMap K F c) := by rw [map_neg]; ring
  rw [e, Valuation.map_neg]; exact hf
theorem val_sub {Q : HPlace K F} {f g : F} {c d : K} (hf : ArtinSchreierPicard.Val Q f c) (hg : ArtinSchreierPicard.Val Q g d) : ArtinSchreierPicard.Val Q (f - g) (c - d) := by
  simpa [sub_eq_add_neg] using val_add hf (val_neg hg)
theorem val_mul {Q : HPlace K F} {f g : F} {c d : K} (hf : ArtinSchreierPicard.Val Q f c) (hg : ArtinSchreierPicard.Val Q g d) : ArtinSchreierPicard.Val Q (f * g) (c * d) := by
  show Q.1.valuation _ < 1
  have e : f * g - algebraMap K F (c * d) = (f - algebraMap K F c) * g + algebraMap K F c * (g - algebraMap K F d) := by
    rw [map_mul]; ring
  rw [e]
  have hg1 : Q.1.valuation g ≤ 1 := (Q.1.valuation_le_one_iff _).2 (mem_of_val hg)
  have hc1 : Q.1.valuation (algebraMap K F c) ≤ 1 := (Q.1.valuation_le_one_iff _).2 (Q.2.1 c)
  refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
  · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' hg1) hf
  · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' hc1) hg
theorem pole_fin (hF : IsFunField K F) (h : F) : {Q : HPlace K F | h ∉ Q.1}.Finite := by
  by_cases h0 : h = 0
  · subst h0; exact Set.finite_empty.subset fun Q hQ => hQ Q.1.zero_mem
  obtain ⟨D, hD⟩ := PadicSections.H.exists_divisor_of_ne_zero K F hF h h0
  refine D.support.finite_toSet.subset (fun Q hQ => ?_)
  obtain ⟨s, hs⟩ := PadicSections.V.Sec4RUnifB_unif.{0} K F hF Q
  rw [Finset.mem_coe, Finsupp.mem_support_iff]
  intro hz
  have h1 := hD Q s hs
  rw [hz, zpow_zero] at h1
  exact hQ ((ValuationSubring.valuation_le_one_iff _ _).1 h1.le)
end APEv
theorem discValues_of (h2 : M2) (h3 : M3) : DiscValuesOffFinite := by
  intro l _ Ω κ F _ _ _ _ b M i h hh
  obtain ⟨hbad, -⟩ := h3 l Ω κ F b M
  obtain ⟨hEq, -, hw⟩ := h2 l Ω κ F b M
  have hP : {Q : HPlace Ω F | h ∉ Q.1}.Finite := APEv.pole_fin M.ff.1 h
  have hbadi : {W : HPlace κ (M.Fb i) | ¬ M.Gd ⟨i, W⟩}.Finite :=
    hbad.preimage (fun _ _ _ _ e => sigma_mk_injective e)
  have hsub : ∀ Q ∈ {Q : HPlace Ω F | h ∉ Q.1}, {W : HPlace κ (M.Fb i) | M.Gd ⟨i, W⟩ ∧ M.PlaceReducesTo₂ Q ⟨i, W⟩}.Subsingleton := by
    intro Q _ W1 hW1 W2 hW2
    have hs : M.SameChartValues ⟨i, W1⟩ ⟨i, W2⟩ := ((hw ⟨i, W1⟩).2.1 Q ⟨i, W2⟩ hW1.2).1 hW2.2
    have e := hW1.1.1 _ hs
    exact (eq_of_heq (Sigma.mk.inj_iff.1 e).2).symm
  have hfin := hbadi.union (hP.biUnion fun Q hQ => (hsub Q hQ).finite)
  refine Filter.eventually_cofinite.2 (hfin.subset fun W hW => ?_)
  by_contra hn
  apply hW
  have hGd : M.Gd ⟨i, W⟩ := by
    by_contra hg; exact hn (Or.inl hg)
  have hall : ∀ Q', M.PlaceReducesTo₂ Q' ⟨i, W⟩ → h ∈ Q'.1 := fun Q' hQ' => by
    by_contra hm
    exact hn (Or.inr (Set.mem_biUnion (x := Q') hm ⟨hGd, hQ'⟩))
  intro Q hQ
  obtain ⟨c, hc1, hc2⟩ := (hw ⟨i, W⟩).2.2 h hall (fun w' hw' => by
    have e := hGd.1 w' hw'
    subst e; exact hh)
  obtain ⟨c', hv, hr⟩ := hc2 Q hQ
  refine ⟨c', hv, ?_⟩
  rw [hr]
  exact hc1 ⟨i, W⟩ (hEq.refl _)
end PadicSections.G.LocalCurveModels
