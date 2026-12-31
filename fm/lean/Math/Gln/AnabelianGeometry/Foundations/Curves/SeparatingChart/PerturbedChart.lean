import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.SeparatingChart.SimpleZero
import Gln.AnabelianGeometry.Foundations.FieldTheory.SeparatingUniformizer.Main
noncomputable section
open Classical IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
namespace ComponentReductionValues
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}

theorem ne_algebraMap_of_isUnif_sub (M : GaussModel b F) (i : Fin M.n) {y : M.Fb i} {p : HPlace κ (M.Fb i)} {γ : κ}
    (h : IsUnif p (y - algebraMap κ (M.Fb i) γ)) (c : κ) : y ≠ algebraMap κ (M.Fb i) c := by
  intro hy
  rw [hy, ← map_sub] at h
  by_cases hc : c - γ = 0
  · rw [hc, map_zero] at h; exact valuation_ne_zero_of_isUnif₄ h (by simp)
  · exact absurd h.1 (by rw [valuation_const_eq_one_of_ne_zero₃ p hc]; exact lt_irrefl 1)

theorem LtL_Cnb_F_key (h0 : M0) (h1 : M1) (N : GaussModel b F) (i0 : Fin N.n) {s : F} (hs : s ∈ IntegralOverChart b N.t) {D n : ℕ}
    (hD : ∀ U : ValuationSubring F, (∀ c ∈ b.O, algebraMap Ω F c ∈ U) → N.t ∉ U → U.valuation s ≤ U.valuation N.t ^ D)
    (hDr : ∀ i (x : HPlace κ (N.Fb i)), N.red i N.t ∉ x.1 → x.1.valuation (N.red i s) ≤ x.1.valuation (N.red i N.t) ^ D)
    (hn : D < n) (hp : ∀ i, ∃ (p : HPlace κ (N.Fb i)) (γ : κ), IsUnif p (N.red i (N.t ^ n + s) - algebraMap κ (N.Fb i) γ)) :
    ∃ h : IsFunField Ω F ∧ Transcendental Ω (N.t ^ n + s) ∧ Function.Injective N.V ∧
        ∀ U, LiesOverGaussPoint₂ b (N.t ^ n + s) U ↔ ∃ i, N.V i = U,
      IntegralOverChart b (N.t ^ n + s) = IntegralOverChart b N.t ∧ (∀ P : HPlace Ω F, N.t ∈ P.1 ↔ N.t ^ n + s ∈ P.1) ∧
      (∀ i, Algebra.IsSeparable κ⟮N.red i (N.t ^ n + s)⟯ (N.Fb i)) ∧
      (∀ x : N.SpecialFibrePlace, N.red x.1 N.t ∈ x.2.1 ↔ N.red x.1 (N.t ^ n + s) ∈ x.2.1) := by
  have hΩ : IsAlgClosed Ω := b.ok.1.1
  have hκ : IsAlgClosed κ := b.ok.1.2.1
  have hch : CharP κ l := ((h0 l Ω F).2 κ b).1
  have hnc : ∀ i (c : b.O), N.red i (N.t ^ n + s) ≠ algebraMap κ (N.Fb i) (b.r c) := fun i c => by
    obtain ⟨p, γ, hu⟩ := hp i; exact ne_algebraMap_of_isUnif_sub N i hu _
  have hgs := liesOverGaussPoint_pow_add_iff N hs hD hn hnc
  have hOV : ∀ i, ∀ c ∈ b.O, algebraMap Ω F c ∈ N.V i := fun i c hc => ((Gs_t_V N i).1 c).2 hc
  have htV : ∀ i, N.t ∈ N.V i := fun i =>
    ((N.V i).valuation_le_one_iff _).1 (by simpa using ((Gs_t_V N i).2 0 b.O.zero_mem).le)
  have hsV : ∀ i, s ∈ N.V i := fun i => mem_valuationSubring_of_integralOverChart b hs (N.V i) (hOV i) (htV i)
  have htr : Transcendental Ω (N.t ^ n + s) := by
    intro halg
    obtain ⟨z, hz⟩ := exists_eq_algebraMap_of_isAlgebraic₃ halg
    have hG := (hgs (N.V i0)).2 (Gs_t_V N i0)
    have hmem : N.t ^ n + s ∈ N.V i0 := add_mem (pow_mem (htV i0) n) (hsV i0)
    rw [hz] at hmem
    have hzO := (hG.1 z).1 hmem
    have := hG.2 z hzO
    rw [hz, sub_self, map_zero] at this
    exact zero_ne_one this
  have hff : IsFunField Ω F ∧ Transcendental Ω (N.t ^ n + s) ∧ Function.Injective N.V ∧
      ∀ U, LiesOverGaussPoint₂ b (N.t ^ n + s) U ↔ ∃ i, N.V i = U := ⟨N.ff.1, htr, N.ff.2.2.1, fun U => (hgs U).trans (N.ff.2.2.2 U)⟩
  have polarization_condition : ∀ P : HPlace Ω F, N.t ∈ P.1 ↔ N.t ^ n + s ∈ P.1 := by
    intro P
    constructor
    · intro hu; exact add_mem (pow_mem hu n) (mem_valuationSubring_of_integralOverChart b hs P.1 (fun c _ => P.2.1 c) hu)
    · intro hu'
      by_contra hu
      exact (valuation_pow_add_eq_and_not_mem P.1 hu (hD P.1 (fun c _ => P.2.1 c) hu) hn).2 hu'
  refine ⟨hff, ?_, polarization_condition, fun i => ?_, fun x => ?_⟩
  · let N' : GaussModel b F := {N with t := N.t ^ n + s, ff := hff}
    ext a
    rw [(h1 l Ω κ F b N' (N.t ^ n + s) (Or.inl rfl)).1 a, (h1 l Ω κ F b N N.t (Or.inl rfl)).1 a]
    exact and_congr Iff.rfl (forall_congr' fun P => imp_congr (polarization_condition P).symm Iff.rfl)
  · obtain ⟨p, γ, hu⟩ := hp i
    have := PadicSections.G.uniformiserSeparating_holds l κ (N.Fb i) (Fact.out) hch hκ (N.rd i).1 p _ hu
    rwa [adjoin_simple_sub_algebraMap₂] at this
  · have hred : N.red x.1 (N.t ^ n + s) = N.red x.1 N.t ^ n + N.red x.1 s := by
      rw [gaussModel_red_add N x.1 (pow_mem (htV _) n) (hsV _), gaussModel_red_pow N x.1 (htV _)]
    rw [hred]
    constructor
    · intro hx
      exact add_mem (pow_mem hx n) (red_mem_place_of_integralOverChart N x.1 (htV _) hs x.2 hx)
    · intro hx
      by_contra hx'
      exact (valuation_pow_add_eq_and_not_mem x.2.1 hx' (hDr x.1 x.2 hx') hn).2 hx

end ComponentReductionValues
end PadicSections.G.LocalCurveModels
