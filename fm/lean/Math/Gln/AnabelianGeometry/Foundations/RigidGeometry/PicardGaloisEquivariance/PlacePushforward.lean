import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.PicardGaloisEquivariance.ChartFixed
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
section Pl
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
  {M : GaussModel b F} {k : FinitePadicSubfield l} {r : ℕ} {D : PolarGapData r (IntegerSubring₃ k)} {K : Type} [NormedCommRing K] {τ : Au l → ConstantPreservingAut₃ Ω F}
  {C : PolarGapLaurentChart D ℂ_[l] K}

theorem push_discPlace_eq (X : ModelInDiscsAtInfinity M τ C) (σ : Au l) (hσ : IsIsometryFixingField k σ) (j : Fin (r + 1)) (w w' : Ω) (hw : ‖b.j w‖ < 1)
    (hw' : (τ σ).σ (algebraMap Ω F w) = algebraMap Ω F w') (hj : b.j w' = σ (b.j w)) :
    HPlace.push (τ σ) (X.Q j w) = X.Q j w' := by
  have hw1 : ‖b.j w'‖ < 1 := by rw [hj, hσ.1]; exact hw
  let g : Ω → Ω := fun c => (X.pl.1.1.cst σ hσ c).choose
  have hg : ∀ c, (τ σ).σ (algebraMap Ω F c) = algebraMap Ω F (g c) := fun c => (X.pl.1.1.cst σ hσ c).choose_spec.1
  have hgj : ∀ c, b.j (g c) = σ (b.j c) := fun c => (X.pl.1.1.cst σ hσ c).choose_spec.2
  have hgw : g w = w' := (algebraMap Ω F).injective (by rw [← hg, hw'])
  have hgal : ∀ a n, C.co (X.ex ((τ σ).σ a)) j n = σ (C.co (X.ex a) j n) := fun a n => (X.xp.2.2 a).2.2.1 σ hσ j n
  have hOvQ : M.PlaceReducesTo₂ (X.Q j w) (X.w j) := (((X.pt j w hw).1 (X.Q j w)).1 rfl).1
  refine ((X.pt j w' hw1).1 (HPlace.push (τ σ) (X.Q j w))).2 ⟨?_, ?_⟩
  · intro a ha
    obtain ⟨x, rfl⟩ : ∃ x, (τ σ).σ x = a := ⟨(τ σ).σ.symm a, by simp⟩
    have hxI : x ∈ IntegralOverChart b (M.ch (X.w j)) := by
      have h := map_mem_It_of_fixed (e := (τ σ).σ.symm) (exists_symm_algebraMap_eq_mem_iff X σ hσ) _ (symm_ch_eq_self X σ hσ _) _ ha
      rwa [RingEquiv.symm_apply_apply] at h
    obtain ⟨c, hc1, hc2⟩ := hOvQ x hxI
    have hgO : g c.1 ∈ b.O := by rw [b.ok.2.2.1, hgj, hσ.1]; exact (b.ok.2.2.1 c.1).1 c.2
    refine ⟨⟨g c.1, hgO⟩, val_push₂ (τ σ) g hg hc1, ?_⟩
    have hxV := mem_V_of_mem_integralOverChart M (X.w j) (X.w j).1 x hxI
    have haV := mem_V_of_mem_integralOverChart M (X.w j) (X.w j).1 _ ha
    have e1 := ((X.xp.2.2 x).2.2.2 j).2.2 hxV c
    have e2 := ((X.xp.2.2 ((τ σ).σ x)).2.2.2 j).2.2 haV ⟨g c.1, hgO⟩
    refine e2.2 ?_
    obtain ⟨h1, h2⟩ := e1.1 hc2
    refine ⟨?_, fun n hn => ?_⟩
    · rw [hgal]
      show ‖σ (C.co (X.ex x) j 0) - b.j (g c.1)‖ < 1
      rw [hgj, ← map_sub, hσ.1]; exact h1
    · rw [hgal, hσ.1]; exact h2 n hn
  · obtain ⟨x, hxt⟩ : ∃ x, (τ σ).σ x = X.ta j := ⟨(τ σ).σ.symm (X.ta j), by simp⟩
    have hta := (X.pl.2.2.2.2 j).2.2.2
    have hcx : ∀ n, C.co (X.ex x) j n = (Pi.single 1 1 : ℤ → ℂ_[l]) n := fun n => by
      have h1 := hgal x n
      rw [hxt, hta] at h1
      apply σ.injective
      rw [← h1]
      by_cases hn : n = 1
      · subst hn; simp
      · simp [Pi.single_apply, hn]
    have hU := (X.pt j w hw).2.1
    have hu0 : X.ta j - algebraMap Ω F w ≠ 0 := fun h => Voc_unif_ne_zero _ hU (by rw [h, map_zero])
    have hcd : ∀ n, C.co (X.ex (x - X.ta j)) j n = 0 := fun n => by
      simp only [map_sub, Pi.sub_apply, hcx, hta, sub_self]
    have hce : ∀ n, C.co (X.ex ((x - X.ta j) * (X.ta j - algebraMap Ω F w)⁻¹)) j n = 0 := fun n => by
      have h1 := C.mu (X.ex (x - X.ta j)) (X.ex (X.ta j - algebraMap Ω F w)⁻¹) j n
      rw [← map_mul] at h1
      simp only [hcd, zero_mul] at h1
      exact h1.unique hasSum_zero
    have heP := ((X.xp.2.2 ((x - X.ta j) * (X.ta j - algebraMap Ω F w)⁻¹)).2.2.2 j).2.1.2 (fun n _ => hce n) _ hOvQ
    have hval : (X.Q j w).1.valuation (x - algebraMap Ω F w) < 1 := by
      have e1 : x - algebraMap Ω F w = (x - X.ta j) * (X.ta j - algebraMap Ω F w)⁻¹ * (X.ta j - algebraMap Ω F w) +
          (X.ta j - algebraMap Ω F w) := by
        rw [inv_mul_cancel_right₀ hu0]; ring
      rw [e1]
      refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ hU.1)
      rw [Valuation.map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' ((ValuationSubring.valuation_le_one_iff _ _).2 heP)) hU.1
    have h := val_push₂ (τ σ) g hg (Q := X.Q j w) (x := x) (c := w) hval
    rwa [hxt, hgw] at h
end Pl
end PadicSections.G.LocalCurveModels
