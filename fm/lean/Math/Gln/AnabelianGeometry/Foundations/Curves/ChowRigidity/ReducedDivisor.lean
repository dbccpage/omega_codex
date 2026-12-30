import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ChowRigidity.IntegralBasisStatement
import Gln.AnabelianGeometry.Foundations.Curves.ChowRigidity.ReductionCommutes
import Gln.AnabelianGeometry.Foundations.Curves.ChowRigidity.Uniformizers
import Gln.AnabelianGeometry.Foundations.Curves.DerivationProperties.RiemannRochLargeDegree
import Gln.AnabelianGeometry.Foundations.Curves.ReducedDivisors.Main02
import Gln.AnabelianGeometry.Foundations.Assembly.ThetaFunctions.Jacobian

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem mapDomain_apply_nonneg {α β : Type} (f : α → β) (v : α →₀ ℤ) (hv : ∀ a, 0 ≤ v a) (b : β) :
    0 ≤ Finsupp.mapDomain f v b := by
  unfold Finsupp.mapDomain
  rw [Finsupp.sum_apply]
  refine Finset.sum_nonneg fun a _ => ?_
  beta_reduce
  rw [Finsupp.single_apply]
  split_ifs
  · exact hv a
  · exact le_refl 0

theorem reducedRiemannRochSpanned_of (hGlB : RiemannRochBasisIndepReduction) (hGlK : PrincipalRiemannRochSpanDescent) (hKa0 : KodairaSpencerStatement) (hDe : DerivationStatement) :
    ReducedRiemannRochSpanned := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Δ C' hC' Δ' P hP hK X hGX hred L₁ b hL₁ hbk hbp hbL D δ y γ
    hDer hD0 hD1 hLf hKp hδ0 hy hXyG hγ s u rd rp u' rd' rp' hs hR hR' hPi
  haveI : IsAlgClosed Ω := hU.2.2.1
  have hF : B.IsFunField Ω C.F := hC.1
  have hbase := PadicSections.V.CBaseT_base Ω C.F hF
  set E₂ := C'.ptF L₁ P ⊔ IntermediateField.adjoin K {b} with hE₂
  set X₂ := Finsupp.mapDomain rp (X + y) with hX₂
  have hprin : X₂ ∈ B.Prin Ω C.F := by
    rw [hX₂, Finsupp.mapDomain_add]
    refine add_mem (hred s u rd rp u' rd' rp' hs hR hR' hPi) ?_
    obtain ⟨fy, hfy0, hfy⟩ := hy
    obtain ⟨c, hc⟩ := hR.2.2.2.2.1 fy
    have hc0 : c ≠ 0 := by
      intro h0; rw [h0, map_zero, map_zero, Valuation.zero_iff] at hc; exact hfy0 hc
    set f' := fy / algebraMap Ω C.F c
    have hcu : u.valuation (algebraMap Ω C.F c) ≠ 0 := by
      rw [Ne, Valuation.zero_iff]; exact (map_ne_zero _).2 hc0
    have hf'1 : u.valuation f' = 1 := by
      rw [map_div₀, hc, div_self hcu]
    have hf'm : f' ∈ u := (u.valuation_le_one_iff _).1 (le_of_eq hf'1)
    have hf'i : f'⁻¹ ∈ u := by rw [← u.valuation_le_one_iff, map_inv₀, hf'1, inv_one]
    have hf'0 : f' ≠ 0 := div_ne_zero hfy0 ((map_ne_zero _).2 hc0)
    have hrf0 : rd ⟨f', hf'm⟩ ≠ 0 := by
      intro h0
      have e : (⟨f', hf'm⟩ : u) * ⟨f'⁻¹, hf'i⟩ = 1 := Subtype.ext (mul_inv_cancel₀ hf'0)
      have := congrArg rd e
      rw [map_mul, map_one, h0, zero_mul] at this
      exact zero_ne_one this
    have hdf' : B.IsDivOf Ω C.F f' y := by
      intro V t ht
      rw [map_div₀, PlaceValuationUnits.const_val p K k Ω hp hU C hC V hc0, div_one]
      exact hfy V t ht
    obtain ⟨Dr, hDr⟩ := hbase.2.2.1 _ hrf0
    have := hR.2.2.2.2.2.2.1 ⟨f', hf'm⟩ y Dr hrf0 hdf' hDr
    exact ⟨_, hrf0, this ▸ hDr⟩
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
  set N : ℕ := 2 * C.g with hN
  obtain ⟨n, φ, hφu, hφL, hφE, hli, hn⟩ := hGlB p K k Ω hp hU C hC Δ C' hC' Δ' P hP hK X hGX hred
    L₁ b hL₁ hbk hbp hbL D δ y γ hDer hD0 hD1 hLf hKp hδ0 hy hXyG hγ s u rd rp u' rd' rp' hs hR hR'
    hPi N
  have hcomm := derivationCommutesWithReduction_of hKa0 hDe p K k Ω hp hU C hC Δ C' hC' Δ' P hP hK X hGX hred L₁ b hL₁
    hbk hbp hbL D δ y γ hDer hD0 hD1 hLf hKp hδ0 hy hXyG hγ s u rd rp u' rd' rp' hs hR hR' hPi
  have hrdE : ∀ j, rd ⟨φ j, hφu j⟩ ∈ C.FunctionSubfieldOver E₂ := fun j => (hcomm (φ j) (hφE j) (hφu j)).2.2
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
    have hA : ∀ V, 0 ≤ (Dφ + (X + y + C.nInf N)) V := by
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
  have hy0 : y ∈ B.DegreeZeroDivisors Ω C.F := PadicSections.G.PrincipalDegreeZero.mem_Div0_of_mem_Prin hF hy
  have hX0 : X + y ∈ B.DegreeZeroDivisors Ω C.F := add_mem hGX.2 hy0
  have hX₂0 : X₂ ∈ B.DegreeZeroDivisors Ω C.F := PadicSections.G.PrincipalDegreeZero.mem_Div0_of_mem_Prin hF hprin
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
  have hg1 : 1 ≤ C.g := hC.2.2.1
  have hℓ1 := LargeDegreeRiemannRoch.riemann_roch_of_large_degree hU C hC (X + y + C.nInf N) (by rw [hdegN _ hX0]; push_cast; omega)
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
    omega
  haveI : FiniteDimensional Ω W := Module.finite_of_finrank_pos hWpos
  have hspan_eq : Submodule.span Ω (Set.range fun j => rd ⟨φ j, hφu j⟩) = W :=
    Submodule.eq_of_le_of_finrank_eq hspan_le (by rw [hfin]; exact hℓeq.symm)
  have hOvr : C.IsSpannedOverSubfield E₂ W := by
    unfold Cv.IsSpannedOverSubfield
    apply le_antisymm
    · refine le_trans hspan_eq.ge (Submodule.span_mono ?_)
      rintro _ ⟨j, rfl⟩
      exact ⟨hrdL j, hrdE j⟩
    · exact Submodule.span_le.2 fun x hx => hx.1
  exact hGlK p K k Ω hp hU C hC E₂ X₂ N hprin hOvr

end PadicSections.G.Mv
