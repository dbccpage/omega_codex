import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaRestriction.FirstClause

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

namespace FixedDivisorSupport

open CoefficientProduct

theorem fx_of_support_pt {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω}
    (L : IntermediateField K Ω)
    (hfix : ∀ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ L, σ c = c) → ∀ W, C.IsRationalPointOver L W → C.gp σ W = W)
    (X : C.Dv) (hX : ∀ W ∈ X.support, C.IsRationalPointOver L W) : C.IsGaloisFixedDivisor L X := by
  intro σ hσ
  show B.HDiv.push (C.lift σ) X = X
  simp only [B.HDiv.push, Finsupp.mapDomain.addMonoidHom_apply]
  change Finsupp.mapDomain (C.gp σ) X = X
  rw [Finsupp.mapDomain_congr (g := id) (fun W hW => hfix σ hσ W (hX W hW)), Finsupp.mapDomain_id]

theorem supp_add {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω} (P : C.CurvePlace₂ → Prop)
    (X X' : C.Dv) (h : ∀ W ∈ X.support, P W) (h' : ∀ W ∈ X'.support, P W) :
    ∀ W ∈ (X + X').support, P W := by
  intro W hW
  rcases Finset.mem_union.1 (Finsupp.support_add hW) with h1 | h1
  exacts [h W h1, h' W h1]

theorem pa2 (hJh : PlaceDivisorSeventhStatement) (hLd : PlaceDivisorFourthStatement) (hJhL : JhL) {p : ℕ} {K k Ω : Type} [Field K] [Field k]
    [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime)
    (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω) (hC : C.IsCurveModelWithThetaCharacteristic) (T : ThetaVarietyData K Ω) (Φ : C.Frm) (d : C.Dv → Ω)
    (η : ↥(B.DegreeZeroDivisors Ω C.F) →+ Additive Ωˣ) (i : T.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F)) (n : ℕ) (A : T.M)
    (e : C.CurvePlace₂ → T.M) (hJ : C.IsJacobianData (k0 K k Ω) T Φ d η i)
    (he : ∀ V : C.CurvePlace₂, (i (e V) : C.Dv) = C.pnt C.inf - C.pnt V) (Y : T.M) (Bs : Fin n → T.M)
    (hsum : ∑ j, Bs j = A) (L' : IntermediateField K Ω) (hL' : IsAlgClosedFiniteTrdeg L')
    (hfix : ∀ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ L', σ c = c) → ∀ W, C.IsRationalPointOver L' W → C.gp σ W = W)
    (hpt : ∀ j, ∀ W ∈ (zj C T i Y Bs j).support, C.IsRationalPointOver L' W)
    (hptY : ∀ j, ∀ W ∈ ((i Y : C.Dv) + (i (Bs j) : C.Dv)).support, C.IsRationalPointOver L' W) :
    ∃ c : Ωˣ, (c : Ω) ∈ L' ∧ ∃ H ∈ B.LSp (Clauses₂.zZ C T i n A Y), H ∈ C.FunctionSubfieldOver L' ∧
      ∀ V : C.CurvePlace₂, T.ThetaTranslateProduct Bs (Y + e V) = ((Additive.toMul (η (i (e V))) : Ωˣ) : Ω) ^ n * (c : Ω) *
        Cv.sg Φ (Clauses₂.zZ C T i n A Y) V * C.cf V (Φ.t V) (Clauses₂.zZ C T i n A Y V) H := by
  have : IsAlgClosed Ω := hU.2.2.1
  obtain ⟨hF, -, -, -, -, -, -, -, -, hκ, -⟩ := hC.1
  obtain ⟨-, -, hZ⟩ := hJh p K k Ω hp hU C hC.1 Φ d hJ.2.1
  have h3 : B.degHom Ω C.F (C.pnt C.inf) = 1 :=
    Cv.deg_single_one_of_place_deg_one₂ (fun V => PadicSections.V.CPDeg1_main Ω C.F hF V) C.inf
  have hdeg : ∀ j, (zj C T i Y Bs j).deg = (C.g : ℤ) := by
    intro j
    have h1 : B.degHom Ω C.F (i (Bs j) : C.Dv) = 0 := (i (Bs j)).2
    have h2 : B.degHom Ω C.F (i Y : C.Dv) = 0 := (i Y).2
    change B.degHom Ω C.F (C.κ + (i Y : C.Dv) + C.pnt C.inf + (i (Bs j) : C.Dv)) = _
    rw [map_add, map_add, map_add, h1, h2, h3]
    change C.κ.deg + 0 + 1 + 0 = _
    rw [hκ]; ring
  choose h hh using fun j => hZ (zj C T i Y Bs j) (hdeg j)
  have hInL : ∀ j, B.InL (zj C T i Y Bs j) (h j) := fun j => Cv.curveDivisor_inL_of_mem_riemannRochSpace (hh j).1
  have hhL : ∀ j, h j ∈ C.FunctionSubfieldOver L' := fun j =>
    hJhL p K k Ω hp hU C hC.1 Φ d L' _ (h j) hJ.1 hJ.2.1 hL' (hdeg j) (hpt j) (hh j)
  obtain ⟨ε, hηL, -⟩ := hJ.2.2.1
  refine ⟨∏ j, Additive.toMul (η (i Y + i (Bs j))), ?_, ∏ j, h j, ?_, prod_mem fun j _ => hhL j,
    fun V => ?_⟩
  · rw [Units.coe_prod]
    refine prod_mem fun j _ => hηL L' _ hL' ?_
    exact fx_of_support_pt L' hfix _ (by simpa using hptY j)
  · rw [← sum_restrictionDivisor_eq C T i A Y Bs hsum]
    exact Submodule.subset_span (RiemannRochSpaceProducts.mem_riemannRochSpace_prod _ _ hInL)
  · have ht := Φ.ht V
    obtain ⟨-, hcf⟩ := laurentCoeff_prod V (Φ.t V)
      (fun f f' m m' h1 h2 => hLd p K k Ω hp hU C hC.1 V (Φ.t V) f f' m m' ht h1 h2) ht
      (fun j => zj C T i Y Bs j V) h (fun j => hInL j V (Φ.t V) ht)
    have hsV : ∑ j, zj C T i Y Bs j V = Clauses₂.zZ C T i n A Y V := by
      rw [← Finsupp.finsetSum_apply, sum_restrictionDivisor_eq C T i A Y Bs hsum]
    have hval : ∀ j, T.ϑ (Y + e V + Bs j) =
        ((Additive.toMul (η (i (e V))) : Ωˣ) : Ω) * ((Additive.toMul (η (i Y + i (Bs j))) : Ωˣ) : Ω) *
          (Cv.sg Φ (zj C T i Y Bs j) V * C.cf V (Φ.t V) (zj C T i Y Bs j V) (h j)) := by
      intro j
      rw [hJ.2.2.2.1]
      have hi : i (Y + e V + Bs j) = i (e V) + (i Y + i (Bs j)) := by
        rw [map_add, map_add]; abel
      have hd : d (C.κ + (i (Y + e V + Bs j) : C.Dv)) = d (zj C T i Y Bs j - C.pnt V) := by
        congr 1
        rw [hi, AddSubgroup.coe_add, AddSubgroup.coe_add, he V]
        unfold zj; abel
      rw [hd, (hh j).2 V, hi, map_add, toMul_add, Units.val_mul]
    unfold ThetaVarietyData.ThetaTranslateProduct
    simp only [hval, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← RiemannRochSpaceProducts.frameSign_sum, sum_restrictionDivisor_eq C T i A Y Bs hsum, ← hcf, hsV, Units.coe_prod]
    ring

end FixedDivisorSupport

end PadicSections.G.ThetaVarieties
