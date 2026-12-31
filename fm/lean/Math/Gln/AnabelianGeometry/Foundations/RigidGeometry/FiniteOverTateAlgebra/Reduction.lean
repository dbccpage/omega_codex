import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.FiniteOverTateAlgebra.CoordinateDescent
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

section
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
  {M : GaussModel b F} {k : FinitePadicSubfield l} {r : ℕ} {D : PolarGapData r (IntegerSubring₃ k)} {K : Type} [NormedCommRing K] {τ : Au l → ConstantPreservingAut₃ Ω F}
  {C : PolarGapLaurentChart D ℂ_[l] K} (X : ModelInDiscsAtInfinity M τ C)

theorem self_mem_integralOverChart₂ (u : F) : u ∈ IntegralOverChart b u := by
  unfold IntegralOverChart
  simp only [Set.mem_setOf_eq]
  have hm : u ∈ Subring.closure (insert u (algebraMap Ω F '' (b.O : Set Ω))) :=
    Subring.subset_closure (Set.mem_insert _ _)
  exact isIntegral_algebraMap (R := Subring.closure (insert u (algebraMap Ω F '' (b.O : Set Ω)))) (x := ⟨_, hm⟩)

theorem exists_over_disc_of_pole (hM2 : M2) (P : HPlace Ω F) (hP : M.t ∉ P.1) : ∃ j, M.PlaceReducesTo₂ P (X.w j) := by
  obtain ⟨w, hw⟩ := (hM2 l Ω κ F b M).2.1 P
  have hred : M.red w.1 M.t ∉ w.2.1 := by
    intro h
    have hch : M.ch w = M.t := by unfold GaussModel.ch; rw [if_pos h]
    obtain ⟨c, hc, -⟩ := hw M.t (by rw [hch]; exact self_mem_integralOverChart₂ M.t)
    exact hP (LtL_D1_PtA.mem_of_val hc)
  obtain ⟨j, hj⟩ := (X.pl.2.2.2.1 w).1 hred
  exact ⟨j, hj ▸ hw⟩

theorem ex_mem_A_of_mem_integralOverChart (hM1 : M1) (hM2 : M2) {a : F} (ha : a ∈ IntegralOverChart b M.t) : X.ex a ∈ C.A := by
  rw [(X.xp.2.2 a).1]
  intro P hP
  refine exists_over_disc_of_pole X hM2 P fun ht => hP ?_
  exact (((hM1 l Ω κ F b M M.t (Or.inl rfl)).1 a).1 ha).2 P ht

theorem mem_field_of_hasSum (k₂ : FinitePadicSubfield l) {f : ℤ → ℂ_[l]} {a : ℂ_[l]} (h : HasSum f a) (hf : ∀ i, f i ∈ k₂.1) : a ∈ k₂.1 :=
  (isClosed_finite_extension_padicComplex k₂).mem_of_tendsto h (Eventually.of_forall fun s => sum_mem fun i _ => hf i)

theorem finiteOverTateAlgebra_of_parts (hM1 : M1) (hM2 : M2) (hL1 : L1) (hD : IntegralAfterDenominator) (hU : IndependentOverTateAlgebra) : FiniteOverTateAlgebra := by
  intro l _ Ω κ F _ _ _ _ b M k r D K _ τ C X k' x hk' hx
  obtain ⟨-, -, N, e, he, hrep, hind⟩ := hM1 l Ω κ F b M M.t (Or.inl rfl)
  have hac := X.pl.1.1
  choose kf hkf using fun s => hac.smooth₅ (e s)
  choose ke hke using fun s => (X.xp.2.2 (e s)).2.1
  haveI := k.2
  haveI := k'.2
  haveI : ∀ s, FiniteDimensional ℚ_[l] (kf s).1 := fun s => (kf s).2
  haveI : ∀ s, FiniteDimensional ℚ_[l] (ke s).1 := fun s => (ke s).2
  set k₂ : FinitePadicSubfield l := ⟨k.1 ⊔ k'.1 ⊔ (⨆ s, (kf s).1) ⊔ (⨆ s, (ke s).1), inferInstance⟩ with hk₂
  have hkk : k.1 ≤ k₂.1 := le_sup_left.trans (le_sup_left.trans le_sup_left)
  have hk'k : k'.1 ≤ k₂.1 := le_sup_right.trans (le_sup_left.trans le_sup_left)
  have hfk : ∀ s, (kf s).1 ≤ k₂.1 := fun s => (le_iSup (fun s => (kf s).1) s).trans (le_sup_right.trans le_sup_left)
  have hek : ∀ s, (ke s).1 ≤ k₂.1 := fun s => (le_iSup (fun s => (ke s).1) s).trans le_sup_right
  have hfix : ∀ σ, IsIsometryFixingField k₂ σ → ∀ s, (τ σ).σ (e s) = e s := fun σ hσ s =>
    hkf s σ ⟨hσ.1, fun a ha => hσ.2 a (hfk s ha)⟩
  have hEA : ∀ s, X.ex (e s) ∈ C.A := fun s => ex_mem_A_of_mem_integralOverChart X hM1 hM2 (he s)
  obtain ⟨c, hct, hc⟩ := exists_eq_sum_tateSeriesEval_mul_of_regular X hD hrep (C.A.one_mem)
  have hck := coordinates_mem_field X hL1 hU he hind k₂ hkk hfix (fun j n => by
    rw [laurent_co_one C.toLr]; split_ifs
    · exact one_mem _
    · exact zero_mem _) hct hc
  have hxe : ∀ s, ∃ μ : Fin N → ℕ → ℂ_[l], (∀ s', Tendsto (μ s') atTop (nhds 0)) ∧ (∀ s' n, μ s' n ∈ k₂.1) ∧
      x * X.ex (e s) = ∑ s', TateSeriesEval C.toLr (X.ex M.t) (μ s') * X.ex (e s') := by
    intro s
    obtain ⟨μ, hμt, hμ⟩ := exists_eq_sum_tateSeriesEval_mul_of_regular X hD hrep (C.A.mul_mem hx (hEA s))
    refine ⟨μ, hμt, coordinates_mem_field X hL1 hU he hind k₂ hkk hfix (fun j n => ?_) hμt hμ, hμ⟩
    exact mem_field_of_hasSum k₂ (C.mu x (X.ex (e s)) j n) fun i =>
      mul_mem (hk'k (hk' j i)) (hek s (hke s j (n - i)))
  choose μ hμt hμk hμ using hxe
  refine ⟨k₂, N, fun s => X.ex (e s), c, μ, ex_mem_A_of_mem_integralOverChart X hM1 hM2 (self_mem_integralOverChart₂ M.t), hck, hct,
    hμk, hμt, hc.symm, hμ⟩
end
end PadicSections.G.LocalCurveModels
