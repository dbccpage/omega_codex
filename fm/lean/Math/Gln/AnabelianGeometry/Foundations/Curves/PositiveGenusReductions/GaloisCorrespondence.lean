import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PositiveGenusReductions.GaloisOpenNormalSubgroup
import Gln.AnabelianGeometry.Foundations.Curves.PositiveGenusReductions.GaloisRestrictionHom
import Gln.AnabelianGeometry.Foundations.Curves.PositiveGenusReductions.HomCount
import Gln.AnabelianGeometry.Foundations.Curves.PositiveGenusReductions.Statements
import Gln.AnabelianGeometry.Foundations.Curves.PositiveGenusReductions.FreeAction
import Gln.AnabelianGeometry.Foundations.Curves.ReductionGenusBound.LayerFunctionField

noncomputable section

namespace PadicSections
namespace G

open B GrdOne2R4HeartGalB

theorem grdOne2R4HeartGalC {k₁ L A : Type} [Field k₁] [Field L] [Algebra k₁ L] [Field A] [Algebra L A]
    {l n : ℕ} (hl : l.Prime) {S : Fin n → HPlace k₁ L} (O : ValuationSubring k₁)
    (N : IntermediateField L (twT k₁ L A l (Set.range S))) [FiniteDimensional L N]
    (h0 : grdOneH0 (l := l) N ≤ grdOneH N) (hfin : (grdOneH0 (l := l) N).relIndex (grdOneH N) ≠ 0)
    (m : ℕ) (hm : (grdOne2R4HeartStmts_K (l := l) O N).relIndex (grdOneH N) = l ^ m) :
    ∃ h : N ≤ IntermediateField.fixedField (grdOne2R4HeartStmts_K (l := l) O N),
      FiniteDimensional N (IntermediateField.extendScalars h) ∧
      IsGalois N (IntermediateField.extendScalars h) ∧
      Nat.card ((IntermediateField.extendScalars h ≃ₐ[N] IntermediateField.extendScalars h) →*
        Multiplicative (ZMod l)) = l ^ m := by
  have hKH := grdOne2R4HeartGalA_le O N h0
  have hop := grdOne2R4HeartGalA_open O N h0 hfin
  have hcl := Subgroup.isClosed_of_isOpen _ hop
  have hcomm := ringOverBase_comm (A := A) (k₁ := k₁) (S := S) (l := l) N
  have hn : ∀ σ ∈ grdOneH N, ∀ k ∈ grdOne2R4HeartStmts_K (l := l) O N,
      σ * k * σ⁻¹ ∈ grdOne2R4HeartStmts_K (l := l) O N :=
    fun σ hσ k hk => grdOne2R4HeartGalA_normal O N h0 hcomm σ hσ k hk
  have h : N ≤ IntermediateField.fixedField (grdOne2R4HeartStmts_K (l := l) O N) := fun x hx =>
    (IntermediateField.mem_fixedField_iff _ _).2 fun k hk =>
      (IntermediateField.mem_fixingSubgroup_iff _ _).1 (hKH hk) x hx
  haveI hfd := finDim h hop
  refine ⟨h, hfd, isGalois h hn, ?_⟩
  have hker : ∀ σ : grdOneH N, resHom h hn σ = 1 ↔
      (σ : towerGaloisGroup₂ k₁ L A l (Set.range S)) ∈ grdOne2R4HeartStmts_K (l := l) O N := by
    intro σ
    rw [← MonoidHom.mem_ker, resHom_ker h hn hcl, Subgroup.mem_subgroupOf]
  have hsurj := resHom_surj h hn
  have hmc : ∀ a b : IntermediateField.extendScalars h ≃ₐ[N] IntermediateField.extendScalars h,
      a * b = b * a := by
    intro a b
    obtain ⟨σ, rfl⟩ := hsurj a
    obtain ⟨τ, rfl⟩ := hsurj b
    have hc : resHom h hn (σ * τ * σ⁻¹ * τ⁻¹) = 1 := by
      rw [hker]
      exact le_sup_left (a := grdOneH0 (l := l) N) (hcomm _ σ.2 _ τ.2)
    simp only [map_mul, map_inv] at hc
    calc resHom h hn σ * resHom h hn τ
        = (resHom h hn σ * resHom h hn τ * (resHom h hn σ)⁻¹ * (resHom h hn τ)⁻¹) *
            (resHom h hn τ * resHom h hn σ) := by group
      _ = resHom h hn τ * resHom h hn σ := by rw [hc, one_mul]
  letI : CommGroup (IntermediateField.extendScalars h ≃ₐ[N] IntermediateField.extendScalars h) :=
    { (inferInstance : Group (IntermediateField.extendScalars h ≃ₐ[N] IntermediateField.extendScalars h)) with
      mul_comm := hmc }
  have hexp : ∀ a : IntermediateField.extendScalars h ≃ₐ[N] IntermediateField.extendScalars h,
      a ^ l = 1 := by
    intro a
    obtain ⟨σ, rfl⟩ := hsurj a
    rw [← map_pow, hker]
    apply le_sup_left (a := grdOneH0 (l := l) N)
    apply Subgroup.le_topologicalClosure
    apply Subgroup.subset_closure
    exact Or.inl (Or.inl ⟨σ, σ.2, rfl⟩)
  have hcard : Nat.card (IntermediateField.extendScalars h ≃ₐ[N] IntermediateField.extendScalars h) = l ^ m := by
    rw [card_aut h hn hcl, hm]
  exact grdOne2R4HeartHom_card hl _ hexp hcard

theorem layerTwoFieldBound_of_freeAction_of_index (hT : FreeActionTwoFieldBound) (hCnt : UnramifiedKernelIndex)
    (hR : MovesRingsOffDecompositionClosure) : LayerTwoFieldBound := by
  intro hPic p l n g hp hl hpl k₁ L A _ _ _ _ _ _ _ hs S hC hG O hO hIn N hN gN hgN m w gs hw hgood _
  letI := (grdOneIota (k₁ := k₁) N).toAlgebra
  have hF : IsFunField k₁ N := grdOne2D2Fun_holds k₁ L _ hC.1 N hN
  obtain ⟨h0, hidx⟩ := hCnt hPic p l n g hp hl hpl k₁ L A hs S hC hG O hO hIn N hN gN hgN
  have hfin : (grdOneH0 (l := l) N).relIndex (grdOneH N) ≠ 0 := by
    rw [hidx]; exact pow_ne_zero _ hl.ne_zero
  have hdvd : (grdOne2R4HeartStmts_K (l := l) O N).relIndex (grdOneH N) ∣
      (grdOneH0 (l := l) N).relIndex (grdOneH N) :=
    Subgroup.relIndex_dvd_of_le_left (grdOneH N) le_sup_left
  rw [hidx] at hdvd
  obtain ⟨e, -, he⟩ := (Nat.dvd_prime_pow hl).1 hdvd
  obtain ⟨h, hfd, hgal, hcard⟩ := grdOne2R4HeartGalC hl O N h0 hfin e he
  have h2 := hT p l hp hl k₁ N (IntermediateField.extendScalars h) hs hF hfd hgal O hO
    (grdOne2R4HeartFree_of hR hPic p l n g hp hl hpl k₁ L A hs S hC hG O hO hIn N hN h) e hcard gN hgN
    m w gs hw hgood
  exact ⟨e, by linarith, le_of_eq he⟩

end G
end PadicSections
