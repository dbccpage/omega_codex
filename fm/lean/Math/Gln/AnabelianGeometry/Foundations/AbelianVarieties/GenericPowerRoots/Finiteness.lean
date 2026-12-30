import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.GenericPowerRoots.StatementModuloLattice
import Gln.AnabelianGeometry.Foundations.Assembly.ThetaFunctions.Products

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem galois_smul_nsmul_comm {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (T : ThetaVarietyData K Ω) (σ : Ω ≃ₐ[K] Ω)
    (n : ℕ) (x : T.M) : σ • (n • x) = n • (σ • x) := by
  simpa using map_nsmul (DistribSMul.toAddMonoidHom T.M σ) n x

theorem morphismAlongMultiple_holds : MorphismAlongMultiple := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC h T hT π hπ n V y hy
  have h0 : π V = ZarhinThetaJacobians.cl T (Quotient.out (π V)) := (Quotient.out_eq' (π V)).symm
  set y₀ := Quotient.out (π V) with hy₀
  have hl : y - n • y₀ ∈ T.Λ := by
    have : ZarhinThetaJacobians.cl T y = ZarhinThetaJacobians.cl T (n • y₀) := by
      rw [← hy]
      show n • π V = _
      rw [h0]
      rfl
    exact QuotientAddGroup.eq_iff_sub_mem.1 this
  obtain ⟨hfl, hσ, hred⟩ := hπ V y₀ h0
  refine ⟨?_, ?_, ?_⟩
  · have e : y = n • y₀ + (y - n • y₀) := by abel
    calc T.fl y = T.fl (n • y₀ + (y - n • y₀)) := by rw [← e]
      _ ≤ T.fl (n • y₀) ⊔ T.fl (y - n • y₀) := PointFieldGenericSum.pointField_add_le hT _ _
      _ ≤ C.ptF (k0 K k Ω) V := sup_le ((PointFieldGenericSum.pointField_nsmul_le₂ hT y₀ n).trans hfl)
          (by rw [hT.o5c _ hl]; exact bot_le)
  · intro σ hσk
    show n • π (C.gp σ V) = _
    rw [hσ σ hσk]
    show ZarhinThetaJacobians.cl T (n • (σ • y₀)) = _
    apply QuotientAddGroup.eq_iff_sub_mem.2
    have hσl := (hT.o4 σ).1 _ hl
    have : n • σ • y₀ - σ • y = -(σ • (y - n • y₀)) := by
      rw [smul_sub, galois_smul_nsmul_comm]; abel
    rw [this]
    exact T.Λ.neg_mem hσl
  · intro s u rd rp hs hRj
    show n • π (rp V) = _
    rw [hred s u rd rp hs hRj]
    show ZarhinThetaJacobians.cl T (n • T.red s y₀) = _
    apply QuotientAddGroup.eq_iff_sub_mem.2
    have hrl := (hT.o8 s hs).1 _ hl
    have : n • T.red s y₀ - T.red s y = -(T.red s (y - n • y₀)) := by
      rw [map_sub, map_nsmul]; abel
    rw [this]
    exact T.Λ.neg_mem hrl

theorem divisionPointsFinite_holds : DivisionPointsFinite := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT m hm z
  obtain ⟨L, hL, -⟩ := hT.o5h 0
  have hJ : Finite (T.TorsionQuotient m) := DivisionPointConjugates.finite_torsionQuotient hT hm L hL
  by_cases hne : {x : ZarhinThetaJacobians.ThetaQuotientGroup T | m • x = z}.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    have hmem : ∀ x : {x : ZarhinThetaJacobians.ThetaQuotientGroup T | m • x = z},
        Quotient.out x.1 - Quotient.out x₀ ∈ T.TorsionPreimageSubgroup m := by
      intro x
      show m • (Quotient.out x.1 - Quotient.out x₀) ∈ T.Λ
      have hx := x.2
      simp only [Set.mem_ofPred_eq] at hx hx₀
      rw [← QuotientAddGroup.eq_zero_iff]
      rw [QuotientAddGroup.mk_nsmul, QuotientAddGroup.mk_sub]
      have e1 : (QuotientAddGroup.mk (Quotient.out x.1) : ZarhinThetaJacobians.ThetaQuotientGroup T) = x.1 := Quotient.out_eq' _
      have e2 : (QuotientAddGroup.mk (Quotient.out x₀) : ZarhinThetaJacobians.ThetaQuotientGroup T) = x₀ := Quotient.out_eq' _
      rw [e1, e2, smul_sub, hx, hx₀, sub_self]
    let f : {x : ZarhinThetaJacobians.ThetaQuotientGroup T | m • x = z} → T.TorsionQuotient m := fun x =>
      QuotientAddGroup.mk (⟨Quotient.out x.1 - Quotient.out x₀, hmem x⟩ : T.TorsionPreimageSubgroup m)
    have hf : Function.Injective f := by
      intro x x' hxx
      have := QuotientAddGroup.eq.1 hxx
      rw [AddSubgroup.mem_addSubgroupOf] at this
      simp only [AddSubgroup.coe_add, AddSubgroup.coe_neg] at this
      have h2 : Quotient.out x'.1 - Quotient.out x.1 ∈ T.Λ := by
        have e : -(Quotient.out x.1 - Quotient.out x₀) + (Quotient.out x'.1 - Quotient.out x₀) =
            Quotient.out x'.1 - Quotient.out x.1 := by abel
        rw [← e]; exact this
      apply Subtype.ext
      have h3 : (QuotientAddGroup.mk (Quotient.out x'.1) : ZarhinThetaJacobians.ThetaQuotientGroup T) = QuotientAddGroup.mk (Quotient.out x.1) :=
        QuotientAddGroup.eq_iff_sub_mem.2 h2
      rw [QuotientAddGroup.out_eq', QuotientAddGroup.out_eq'] at h3
      exact h3.symm
    have : Finite {x : ZarhinThetaJacobians.ThetaQuotientGroup T | m • x = z} := Finite.of_injective f hf
    exact Set.toFinite _
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne]
    exact Set.finite_empty

end PadicSections.G.Mv
