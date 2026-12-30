import Gln.Functoriality.SmallRank.TraceFormula.EigenspaceSeparation.GeneralisedEigenspaces
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V SemilocalCompletion Ov OddUnitaryIndex OddFormMatrix cP Split LocalOddUnitary chosenPlaceAbove₂ ixE)
open AutomorphicComparison (Rp)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange
open UnitaryBaseChange.InertHeckeOperators UnitaryBaseChange.HeckeInvolutiveTwist

theorem trace_identity_on_genEigenspaces : GenEigenspaceTraceIdentity := by
  intro hS hAM hLM hM E _ _ _ n 𝔅 _ _ _ _ _ A Z hE hn hn' W u c MG MH I a hId μG μH hμG hμH L Λ χ hΛ hχ τ hok
  obtain ⟨-, hstar, hLGH, hLGG, -, -, -, hUH, hUG, -⟩ := hS E 𝔅 (2 * n + 1) A (by omega)
  have := hLGH; have := hLGG
  have : SimpleTraceFormula.IsTwoSidedHaarMeasure μG := hUG μG hμG (hId.uG μG hμG)
  have : SimpleTraceFormula.IsTwoSidedHaarMeasure μH := (hUH μH hμH (hId.uH μH hμH)).1
  have hcl : IsClosed (UnitarySubgroupOfUnits (FiniteAdelicAlgebra E 𝔅) : Set (FiniteAdelicUnits₃ E 𝔅)) := AdelicMatching.isClosed_unitary_of_continuous_star hstar
  have hsG : SymplecticTransfer.Smooth MG.π := hId.hG.1
  have hsH : SymplecticTransfer.Smooth MH.π := hId.hH.1
  let S : Subsemigroup (FiniteAdelicUnits₃ E 𝔅) := ⟨Λ, fun ha hb => hΛ.mul _ ha _ hb⟩
  have ok : ∀ k : S, Ok L k.1 := fun k => hΛ.ok k.2
  have famG : BlockTraceLinearAlgebra.Fam (fx MG L.U) (fun k : S => hk MG L.U (nF k.1)) :=
    ⟨fun k y hy => hecke_mem_fx MG hy (finG hcl _), fun k y _ z _ => hecke_add_of_finite MG (finG hcl _) y z,
      fun k c y _ => hecke_smul_of_finite MG (finG hcl _) c y, fun k l y hy => hecke_unitary_mul hM hLM hE hn' hcl MG (ok k) (ok l) hy,
      fun k l => Subtype.ext (Ok.comm (ok k) (ok l)).eq⟩
  have famH : BlockTraceLinearAlgebra.Fam (fx MH L.J) (fun k : S => hk MH L.J k.1) :=
    ⟨fun k y hy => hecke_mem_fx MH hy (finite_dc_level _), fun k y _ z _ => hecke_add_of_finite MH (finite_dc_level _) y z,
      fun k c y _ => hecke_smul_of_finite MH (finite_dc_level _) c y, fun k l y hy => hecke_units_mul hM hLM hE hn' MH (ok k) (ok l) hy,
      fun k l => Subtype.ext (Ok.comm (ok k) (ok l)).eq⟩
  have : FiniteDimensional ℂ (fx MG L.U) := finiteDimensional_fixed_of_admissible MG hId.hG.2.1 ((AdelicMatching.level_isOpen_and_isCompact L).1.preimage continuous_subtype_val)
  have : FiniteDimensional ℂ (fx MH L.J) := finiteDimensional_fixed_of_admissible MH hId.hH.2.1 (AdelicMatching.level_isOpen_and_isCompact L).1
  let θH : FiniteAdelicUnits₃ E 𝔅 →* FiniteAdelicUnits₃ E 𝔅 :=
    { toFun := fun g => (star g)⁻¹, map_one' := by simp, map_mul' := fun g h => by simp [star_mul, mul_inv_rev] }
  have hθH : ∀ g, θH (θH g) = g := fun g => by simp [θH]
  let θ : S → S := fun k => ⟨(star k.1)⁻¹, hΛ.st _ k.2⟩
  have hθ : ∀ k, θ (θ k) = k := fun k => Subtype.ext (hθH k.1)
  have tw := fun y (hy : y ∈ fx MH L.J) => twist MH θH hθH (fun j hj => J_star L hj) I hId.int hy
  have hAXG : ∀ y, SimpleTraceFormula.opR μG MG τ.f₀ y ∈ fx MG L.U := fun y =>
    (mem_fixedVectors_iff₄ MG).2 fun k hk => (SimpleTraceFormula.SmoothConvolutionOperator.op_fix hsG (locConstCompact_f₀ τ hcl) (bi_f₀ τ) hk y).1
  have hAXH : ∀ y, SimpleTraceFormula.opR μH MH τ.φ₀ y ∈ fx MH L.J := fun y =>
    (mem_fixedVectors_iff₄ MH).2 fun k hk => (SimpleTraceFormula.SmoothConvolutionOperator.op_fix hsH (locConstCompact_φ₀ τ) (bi_φ₀ τ) hk y).1
  obtain ⟨sG, mG, bG, tG⟩ := BlockTraceLinearAlgebra.side famG id (fun _ => rfl) 1 (SimpleTraceFormula.opR μG MG τ.f₀) (fun y hy => hy)
    (fun k y hy => rfl) hAXG (fun k y hy => comm_f₀ τ hcl μG MG hsG (nF_mem_trivialAtSplitPlaces hM hE hn' (ok k)) hy)
  obtain ⟨sH, mH, bH, tH⟩ := BlockTraceLinearAlgebra.side famH θ hθ I (SimpleTraceFormula.opR μH MH τ.φ₀) (fun y hy => (tw y hy).1)
    (fun k y hy => (tw y hy).2 _ (finite_dc_level _)) hAXH (fun k y hy => comm_φ₀ τ μH MH hsH (ok k).1 hy)
  let τx : S → LevelTestFunction L W := fun k =>
    { τ with t := fun v => if hv : Split v then τ.t v else Z.prI hv k.1,
             kind := fun v hv => by simp only [dif_neg hv]; exact hΛ.kind k.1 k.2 v hv }
  let cG : (S → ℂ) → ℂ := fun ψ =>
    trOn (BlockTraceLinearAlgebra.genEigenvectorSpan (fx MG L.U) (fun k : S => hk MG L.U (nF k.1)) ψ) (SimpleTraceFormula.opR μG MG τ.f₀)
  let cH : (S → ℂ) → ℂ := fun ψ =>
    trOn (BlockTraceLinearAlgebra.genEigenvectorSpan (fx MH L.J) (fun k : S => hk MH L.J k.1) ψ) (I * SimpleTraceFormula.opR μH MH τ.φ₀)
  have key : ∀ k : S, a * μH.real L.J * ∑ ψ ∈ sG, ψ k * cG ψ = μG.real L.U * ∑ ψ ∈ sH, ψ k * cH ψ := by
    intro k
    have e := hId.eq μG μH hμG hμH L (τx k) hok
    have fG : ∀ y, SimpleTraceFormula.opR μG MG (fun g => (τx k).f g.1) y = hk MG L.U (nF k.1) (SimpleTraceFormula.opR μG MG τ.f₀ y) := fun y =>
      (opR_eq_hecke_opR μG MG hsG (finG hcl (nF k.1)) (locConstCompact_f₀ τ hcl) (f_sum (τx k) (nF_mem_trivialAtSplitPlaces hM hE hn' (ok k)) (fun v hv => by
          simp only [τx, dif_neg hv]; rw [coe_nF hM hE hn' (ok k), prI_nrmT]) (finG hcl _)) y).2
    have fH : ∀ y, SimpleTraceFormula.opR μH MH (τx k).φ y = hk MH L.J k.1 (SimpleTraceFormula.opR μH MH τ.φ₀ y) := fun y =>
      (opR_eq_hecke_opR μH MH hsH (finite_dc_level k.1) (locConstCompact_φ₀ τ) (φ_sum (τx k) (ok k).1 (fun v hv => by simp only [τx, dif_neg hv])
        (finite_dc_level _)) y).2
    have hg := tG k _ fG
    have hh := tH k _ fH
    rw [one_mul] at hg
    simp only [one_mul] at hg
    rw [SimpleTraceFormula.trR, hg, hh] at e
    exact e
  set s := sG ∪ sH with hs_def
  have eG : ∀ k : S, ∑ ψ ∈ sG, ψ k * cG ψ = ∑ ψ ∈ s, ψ k * cG ψ := fun k =>
    Finset.sum_subset Finset.subset_union_left fun ψ _ hψ => by simp only [cG, bG ψ hψ, trOn_bot, mul_zero]
  have eH : ∀ k : S, ∑ ψ ∈ sH, ψ k * cH ψ = ∑ ψ ∈ s, ψ k * cH ψ := fun k =>
    Finset.sum_subset Finset.subset_union_right fun ψ _ hψ => by simp only [cH, bH ψ hψ, trOn_bot, mul_zero]
  have hd := BlockTraceLinearAlgebra.dedekind_independence_magma s (fun ψ hψ => (Finset.mem_union.1 hψ).elim (mG ψ) (mH ψ))
    (fun ψ => a * μH.real L.J * cG ψ - μG.real L.U * cH ψ) (fun k => by
      have h1 : ∑ ψ ∈ s, (a * μH.real L.J * cG ψ - μG.real L.U * cH ψ) * ψ k =
          a * μH.real L.J * ∑ ψ ∈ s, ψ k * cG ψ - μG.real L.U * ∑ ψ ∈ s, ψ k * cH ψ := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun ψ _ => by ring
      rw [h1, ← eG, ← eH]
      exact sub_eq_zero.2 (key k))
  obtain ⟨x0, hx0⟩ := hΛ.ne
  let χ' : S → ℂ := fun k => χ k.1
  have hfin : a * μH.real L.J * cG χ' = μG.real L.U * cH χ' := by
    by_cases hs : χ' ∈ s
    · have := hd χ' hs ⟨x0, hx0⟩
      have hne : χ' ⟨x0, hx0⟩ ≠ 0 := (hχ x0 hx0).1
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hne)
    · rw [Finset.mem_union, not_or] at hs
      simp only [cG, cH, bG _ hs.1, bH _ hs.2, trOn_bot, mul_zero]
  have g1 := gen_eq MG L.U S nF χ
  have g2 := gen_eq MH L.J S id χ
  change a * _ * trOn (gen MG L.U (S : Set (FiniteAdelicUnits₃ E 𝔅)) nF χ) _ = _ * trOn (gen MH L.J (S : Set (FiniteAdelicUnits₃ E 𝔅)) id χ) _
  rw [g1, g2]
  exact hfin

end UnitaryBaseChange
