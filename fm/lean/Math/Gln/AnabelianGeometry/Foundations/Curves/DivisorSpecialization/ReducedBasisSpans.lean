import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorSpecialization.IndependentReductionBasis
import Gln.AnabelianGeometry.Foundations.Curves.ChowRigidity.ReducedDivisor

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem span_reduced_basis_eq_LSp {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    (C : Cv K Ω) (hC : C.IsCurveModel) (s : Sp Ω) (u : ValuationSubring C.F) (rd : u →+* C.F)
    (rp : C.CurvePlace₂ → C.CurvePlace₂) (hs : s.IsSpecializationOver (k0 K k Ω)) (hR : C.IsCurveReductionAlong (k0 K k Ω) s u rd rp) (X : C.Dv)
    (hX0 : X ∈ B.DegreeZeroDivisors Ω C.F) (N : ℕ) (hN : 2 * C.g ≤ N) {n : ℕ} (φ : Fin n → C.F)
    (hφu : ∀ j, φ j ∈ u) (hφL : ∀ j, φ j ∈ B.LSp (X + C.nInf N))
    (hli : LinearIndependent Ω (fun j => rd ⟨φ j, hφu j⟩)) (hn : n = C.ℓ (X + C.nInf N)) :
    Submodule.span Ω (Set.range fun j => rd ⟨φ j, hφu j⟩) =
      B.LSp (Finsupp.mapDomain rp X + C.nInf N) := by
  haveI : IsAlgClosed Ω := hU.2.2.1
  have hF : B.IsFunField Ω C.F := hC.1
  have hbase := PadicSections.V.CBaseT_base Ω C.F hF
  set X₂ := Finsupp.mapDomain rp X with hX₂
  have hPtk : C.IsRationalPointOver (k0 K k Ω) C.inf :=
    (placeDivisorSecondStatement_holds p K k Ω hp hU C hC (k0 K k Ω) C.inf).2 fun f hf hfV =>
      (bot_le : (⊥ : IntermediateField K Ω) ≤ _) ((placeDivisorSecondStatement_holds p K k Ω hp hU C hC ⊥ C.inf).1
        hC.2.2.2.2.2.2.2.1 f hf hfV)
  have hrpi : rp C.inf = C.inf := by
    refine ((JacobianConstruction.j8 p K k Ω hp hU C hC s u rd rp hs hR).1 C.inf C.inf).2 fun f hf hfV =>
      ⟨hfV, ?_⟩
    obtain ⟨c, hc, hcv⟩ := hPtk.2 f hf hfV
    rw [PlaceValueLinearity.value_eq_of_valuation_sub_lt_one₃ C C.inf f c hcv]
    exact hs c hc
  have hnInf : Finsupp.mapDomain rp (C.nInf (N : ℤ)) = C.nInf (N : ℤ) := by
    unfold Cv.nInf
    rw [Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.mapDomain_single, hrpi]
  have hrdL : ∀ j, rd ⟨φ j, hφu j⟩ ∈ B.LSp (X₂ + C.nInf N) := by
    intro j
    have hr0 : rd ⟨φ j, hφu j⟩ ≠ 0 := hli.ne_zero j
    have hφ0 : φ j ≠ 0 := by
      intro h0
      apply hr0
      have : (⟨φ j, hφu j⟩ : u) = 0 := Subtype.ext h0
      rw [this, map_zero]
    obtain ⟨Dφ, hDφ⟩ := hbase.2.2.1 _ hφ0
    obtain ⟨Dr, hDr⟩ := hbase.2.2.1 _ hr0
    have hc7 : Dr = Finsupp.mapDomain rp Dφ := hR.2.2.2.2.2.2.1 ⟨φ j, hφu j⟩ Dφ Dr hr0 hDφ hDr
    have hin := mem_riemannRochSpace_iff_inL₃.1 (hφL j)
    have hA : ∀ V, 0 ≤ (Dφ + (X + C.nInf N)) V := by
      intro V
      obtain ⟨t, ht⟩ := hbase.2.1 V
      have h1 := hin V t ht
      rw [hDφ V t ht] at h1
      have h2 := (zpow_le_zpow_iff_right_of_lt_one₀ (zero_lt_iff.2 (valuation_ne_zero_of_isUnif₆ V ht)) ht.1).1 h1
      rw [Finsupp.add_apply]; omega
    refine mem_riemannRochSpace_iff_inL₃.2 fun V t ht => ?_
    rw [hDr V t ht]
    refine (zpow_le_zpow_iff_right_of_lt_one₀ (zero_lt_iff.2 (valuation_ne_zero_of_isUnif₆ V ht)) ht.1).2 ?_
    have h3 := mapDomain_apply_nonneg rp _ hA V
    rw [Finsupp.mapDomain_add, Finsupp.mapDomain_add, hnInf, ← hc7] at h3
    simp only [Finsupp.add_apply] at h3 ⊢
    rw [hX₂]
    omega
  have hX₂0 : X₂ ∈ B.DegreeZeroDivisors Ω C.F :=
    (AddMonoidHom.mem_ker).2 ((deg_mapDomain_places hC.1 rp X).trans ((AddMonoidHom.mem_ker).1 hX0))
  have hdegN : ∀ Z ∈ B.DegreeZeroDivisors Ω C.F, B.HDiv.deg (Z + C.nInf (N : ℤ)) = N := by
    intro Z hZ
    have hZ0 : B.HDiv.deg Z = 0 := hZ
    have hadd : B.HDiv.deg (Z + C.nInf (N : ℤ)) = B.HDiv.deg Z + B.HDiv.deg (C.nInf (N : ℤ)) :=
      (B.degHom Ω C.F).map_add Z _
    rw [hadd, hZ0, zero_add]
    unfold Cv.nInf
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    unfold B.HDiv.deg
    rw [Finsupp.sum_single_index (by simp), hbase.2.2.2.2.2.1 C.inf]
    simp
  have hℓ1 := LargeDegreeRiemannRoch.riemann_roch_of_large_degree hU C hC (X + C.nInf N) (by rw [hdegN _ hX0]; push_cast; omega)
  have hℓ2 := LargeDegreeRiemannRoch.riemann_roch_of_large_degree hU C hC (X₂ + C.nInf N) (by rw [hdegN _ hX₂0]; push_cast; omega)
  rw [hdegN _ hX0] at hℓ1
  rw [hdegN _ hX₂0] at hℓ2
  have hℓeq : C.ℓ (X₂ + C.nInf N) = n := by rw [hn]; omega
  set W := B.LSp (X₂ + C.nInf (N : ℤ)) with hW
  have hspan_le : Submodule.span Ω (Set.range fun j => rd ⟨φ j, hφu j⟩) ≤ W :=
    Submodule.span_le.2 (Set.range_subset_iff.2 hrdL)
  have hfin : Module.finrank Ω (Submodule.span Ω (Set.range fun j => rd ⟨φ j, hφu j⟩)) = n := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hWpos : 0 < Module.finrank Ω W := by
    have : C.ℓ (X₂ + C.nInf N) = Module.finrank Ω W := rfl
    have hg1 : 1 ≤ C.g := hC.2.2.1
    omega
  haveI : FiniteDimensional Ω W := Module.finite_of_finrank_pos hWpos
  exact Submodule.eq_of_le_of_finrank_eq hspan_le (by rw [hfin]; exact hℓeq.symm)

end PadicSections.G.Mv
