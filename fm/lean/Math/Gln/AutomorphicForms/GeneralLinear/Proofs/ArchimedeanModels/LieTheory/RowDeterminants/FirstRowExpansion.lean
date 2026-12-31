import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.LieTheory.RowDeterminants.ShiftedDiagonal

open Complex Matrix Set

noncomputable section
namespace GeneralLinearForms.Proofs₂.FirstRowExpansion
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanModels GeneralLinearForms.GodementJacquet RamanujanSelberg GeneralLinearForms.Proofs₂.MatrixDerivatives

variable {𝕜 : Type} [RCLike 𝕜] {l : ℕ}

def tt (l : ℕ) (a : Fin (1 + l)) : ℂ := -((l : ℂ) / 2) + a.val
def cs (l : ℕ) (a : Fin (l + 1)) : Fin (1 + l) := Fin.cast (Nat.add_comm l 1) a
theorem cs0 : cs l 0 = i0 := Fin.ext (by simp [cs, i0])
theorem css (a : Fin l) : cs l a.succ = lw a := Fin.ext (by simp [cs, lw, Nat.add_comm])
theorem i0_ne (b : Fin l) : (i0 : Fin (1 + l)) ≠ lw b := fun h => by
  have := congrArg Fin.val h
  simp [i0, lw] at this
  omega
theorem lowerIndex_eq_iff {a b : Fin l} : lw a = lw b ↔ a = b :=
  ⟨fun h => Fin.ext (by have := congrArg Fin.val h; simpa [lw] using this), fun h => h ▸ rfl⟩

def LL (u : ℂ) : W 𝕜 (1 + l) := rdt (G lw lw (fun a : Fin l => tt l (lw a)) u)
def NN (b : Fin l) (u : ℂ) : W 𝕜 (1 + l) := rdt (G lw (fun c : Fin l => cs l (b.succ.succAbove c)) (fun a : Fin l => tt l (lw a)) u)

theorem expand (hr : St_row) (u : ℂ) : rdt (G id id (tt l) u : _ → _ → W 𝕜 (1 + l)) =
    (ComplexifiedBasisField i0 i0 + al (u - (l : ℂ) / 2)) * LL u + ∑ b : Fin l, ComplexifiedBasisField i0 (lw b) * (((-1 : ℤ) ^ (b.val + 1)) • (NN b u : W 𝕜 (1 + l))) := by
  rw [rowDet_finCast (Nat.add_comm l 1), hr, Fin.sum_univ_succ]
  congr 1
  · have e : (G id id (tt l) u (cs l 0) (cs l 0) : W 𝕜 (1 + l)) = ComplexifiedBasisField i0 i0 + al (u - (l : ℂ) / 2) := by
      rw [cs0]
      simp only [G, id, if_true]
      congr 2
      simp [tt, i0]; ring
    change G id id (tt l) u (cs l 0) (cs l 0) * _ = _
    rw [e]
    congr 1
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.succAbove_zero]
    change rdt (fun a c : Fin l => G id id (tt l) u (cs l a.succ) (cs l c.succ)) = _
    simp only [css]
    rfl
  · refine Finset.sum_congr rfl fun b _ => ?_
    change G id id (tt l) u (cs l 0) (cs l b.succ) * ((-1 : ℤ) ^ (b.succ.val) • (rdt (fun a c : Fin l => G id id (tt l) u (cs l a.succ) (cs l (b.succ.succAbove c))) : W 𝕜 (1 + l))) = _
    simp only [css, cs0, Fin.val_succ]
    congr 1
    simp [G, i0_ne]

theorem cap_val (hc : CapelliOperatorRowDeterminant) (u : ℂ) (f : V 𝕜 (1 + l)) (g : GL (Fin (1 + l)) 𝕜) :
    capelli (MonoidHom.id _) u f.1 g = evalOperator f g (rdt (G id id (tt l) u)) := by
  rw [hc 𝕜 (1 + l) f.1 u g f.2, G_val]
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 1
  refine congrFun (congrArg (fun op => List.foldr op f.1 (List.finRange _)) ?_) g
  funext a h y
  simp only [id, tt, eq_comm (a := a)]
  congr 2
  push_cast; ring

theorem Lc_val (u : ℂ) (f : V 𝕜 (1 + l)) (g : GL (Fin (1 + l)) 𝕜) : ArchimedeanModels.Lc u f.1 g = evalOperator f g (LL u) := by
  rw [LL, G_val, ArchimedeanModels.Lc]
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 1
  refine congrFun (congrArg (fun op => List.foldr op f.1 (List.finRange _)) ?_) g
  funext a h y
  simp only [tt, lowerIndex_eq_iff, eq_comm (a := a)]
  congr 3
  simp [lw]; ring

theorem main : PartialDerivativeRulesOnGroup → CapelliOperatorRowDeterminant → St_row → St_pol → CapelliFirstRowExpansion := by
  intro _ hc hr _ 𝕜 _ l
  obtain ⟨C0, hC0⟩ := exists_rowDet_eq_polynomial (𝕜 := 𝕜) lw lw (fun a : Fin l => tt l (lw a))
  have hN := fun b : Fin l => exists_rowDet_eq_polynomial (𝕜 := 𝕜) lw (fun c : Fin l => cs l (b.succ.succAbove c)) (fun a : Fin l => tt l (lw a))
  choose CN hCN using hN
  let Q : ℕ → Fin l → W 𝕜 (1 + l) := fun j b => ((-1 : ℤ) ^ (b.val + 1)) • CN b j
  have h0 := fun j => act (C0 j)
  have h1 := fun j b => act (Q j b)
  choose q0 hq0 using h0
  choose qq hqq using h1
  let S : Finset (List (VectorFieldIndex (1 + l))) := (Finset.range (l + 1)).biUnion fun j => (q0 j).support ∪ Finset.univ.biUnion fun b => (qq j b).support
  have hS0 : ∀ j ∈ Finset.range (l + 1), (q0 j).support ⊆ S := fun j hj w hw =>
    Finset.mem_biUnion.2 ⟨j, hj, Finset.mem_union_left _ hw⟩
  have hS1 : ∀ j ∈ Finset.range (l + 1), ∀ b, (qq j b).support ⊆ S := fun j hj b w hw =>
    Finset.mem_biUnion.2 ⟨j, hj, Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨b, Finset.mem_univ _, hw⟩)⟩
  refine ⟨S, fun j b w => qq j b w, fun j w => q0 j w, fun F hF u g => ?_⟩
  let f : V 𝕜 (1 + l) := ⟨F, hF⟩
  refine ⟨?_, ?_⟩
  · rw [Lc_val u f g, LL, hC0, map_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [map_smul, smul_eq_mul, evalOperator_apply, hq0 j S (hS0 j hj)]
  · have eL : ((LL u).1 f).1 = ArchimedeanModels.Lc u F := funext fun y => (Lc_val u f y).symm
    rw [cap_val hc u f g, expand hr, map_add, evl_mul_eq_evl_apply, map_add, evl_Ed_eq_dE, evl_al_eq_mul, eL, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    have e : ComplexifiedBasisField i0 (lw b) * (((-1 : ℤ) ^ (b.val + 1)) • (NN b u : W 𝕜 (1 + l))) = ∑ j ∈ Finset.range (l + 1), u ^ j • (ComplexifiedBasisField i0 (lw b) * Q j b) := by
      rw [NN, hCN, Finset.smul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_comm, mul_smul_comm]
    rw [e, map_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [map_smul, smul_eq_mul, evl_mul_eq_evl_apply, evl_Ed_eq_dE]
    congr 2
    funext y
    exact hqq j b S (hS1 j hj b) f y

end GeneralLinearForms.Proofs₂.FirstRowExpansion
