import Gln.ArtinConjecture.GaloisFields.Families.GenericTrace.ReadingsExtensionStatement
import Gln.ArtinConjecture.GaloisFields.Families.GenericTrace.UnobstructedExtension
import Gln.ArtinConjecture.GaloisFields.Families.GenericTrace.GeneralizedEigenspaceTrace
set_option autoImplicit false
open NumberField Filter Matrix Topology
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGaloisProofs.BoundaryPreservingTrace
open ArtinGalois.Fam ArtinGalois.Fam.F8t_gen ArtinGaloisProofs.F8F_rec ArtinGaloisProofs.f7_74

variable {B : Base} {D : Datum B} {c : Coef B} {H : Type} (C : Cx D c H)

theorem bd_comp {k L : Type} [Field k] [Field L] [Algebra k L] (z : bT D c →+* k) (i : ℕ) {R : ℕ → Type}
    [∀ n, CommRing (R n)] (l : (∀ n, R n) →+* k) (U : ∀ n, Matrix (Fin (C.rk n i)) (Fin (C.rk n i)) (R n)) :
    (∀ x ∈ C.Bc ((algebraMap k L).comp z) i,
        matrixFamilyImage ((algebraMap k L).comp l) _ _ U *ᵥ x ∈ C.Bc ((algebraMap k L).comp z) i) ↔
      ∀ x ∈ C.Bc z i, matrixFamilyImage l _ _ U *ᵥ x ∈ C.Bc z i := by
  rw [← boundaries_rankAtPoint_eq, ← boundaries_rankAtPoint_eq, rankAtPoint_comp_fieldHom₂, BR_algebraMap_comp_eq_ext]
  exact stable_map _ (matrixFamilyImage l _ _ U)

theorem hR_of_rank_bounded {L : Type} [Field L] (y : bT D c →+* L) (h : ∃ R : ℕ → ℕ, ∀ n i, C.rk n i ≤ R i) : RanksAttained y C := by
  intro i
  obtain ⟨R, hR⟩ := h
  by_contra hn
  have hzero : ∀ m, y (ind {n | C.rk n i ≤ m}) = 0 := by
    have hz : ∀ m, y (ind {n | C.rk n i = m}) = 0 := by
      intro m
      by_contra hne
      refine hn ?_
      have hid : y (ind {n | C.rk n i = m}) * y (ind {n | C.rk n i = m}) = y (ind {n | C.rk n i = m}) := by
        rw [← map_mul]
        congr 1
        refine ext_at fun n => ?_
        rw [map_mul, ind_at]
        split_ifs <;> simp
      have h1 := (hasAttainedRank_of_ind_eq_one y (mul_left_cancel₀ hne (hid.trans (mul_one _).symm))).1
      have h2 : y (ind {n | C.rk n i = rankAtPoint y fun n => C.rk n i}) = 1 := h1
      exact h2
    intro m
    induction m with
    | zero => simpa only [Nat.le_zero] using hz 0
    | succ m ih =>
      have e : ind (D := D) (c := c) {n | C.rk n i ≤ m + 1} = ind {n | C.rk n i ≤ m} + ind {n | C.rk n i = m + 1} := by
        refine ext_at fun n => ?_
        rw [map_add, ind_at, ind_at, ind_at]
        simp only [Set.mem_ofPred_eq]
        split_ifs <;> first | (exfalso; omega) | simp
      rw [e, map_add, ih, hz, add_zero]
  have e : ind (D := D) (c := c) {n | C.rk n i ≤ R i} = 1 := by
    refine ext_at fun n => ?_
    rw [ind_at, if_pos (show n ∈ {n | C.rk n i ≤ R i} from hR n i), map_one]
  have := hzero (R i)
  rw [e, map_one] at this
  exact one_ne_zero this

variable {L : Type} [Field L] {y : bT D c →+* L}

theorem sys_of (hR : RanksAttained y C) (i : ℕ) :
    lin.Sys (fun t : bT D c => matrixFamilyAtPoint y fun n => C.opT n (t.at n) i) (fun t => y t) (C.CyclesAtPoint y i) (C.Bc y i) (GeneralisedEigenvectorSubspace C y i) where
  bz _ hx := mem_Zc_of_mem_Bc hR hx
  tz t _ hx := chainMap_mulVec_mem_cocycles (T := fun n i => C.opT n (t.at n) i) hR (fun n => C.opT_isChain n (t.at n)) hx
  tb t _ hx := chainMap_mulVec_mem_coboundaries (T := fun n i => C.opT n (t.at n) i) hR (fun n => C.opT_isChain n (t.at n)) hx
  comm s t _ hx := opT_comm_on_cohomology hR s t hx
  mem _ := Iff.rfl

end ArtinGaloisProofs.BoundaryPreservingTrace

open ArtinGalois.Fam ArtinGaloisProofs.BoundaryPreservingTrace

theorem ArtinGalois.Fam.F8t_gen.unobstructedFieldExtension_holds : ArtinGalois.Fam.F8t_gen.UnobstructedFieldExtension := by
  intro B D c H C k L _ _ _ ι y i
  let _ : Algebra k L := ι.toAlgebra
  exact ⟨unobstructed_comp_algebraMap_iff C y i, fun R _ l U => chain_comp C y i l U⟩

theorem ArtinGalois.Fam.F8t_gen.unobstructedFieldExtensionCharZero_holds : ArtinGalois.Fam.F8t_gen.UnobstructedFieldExtensionCharZero := by
  intro B D c H C k L _ _ _ ι y i
  let _ : Algebra k L := ι.toAlgebra
  exact ⟨unobstructed_comp_algebraMap_iff C y i, fun R _ l U => ⟨chain_comp C y i l U, bd_comp C y i l U⟩⟩

theorem ArtinGalois.Fam.F8t_gen.traceAtFieldPoint_holds : ArtinGalois.Fam.F8t_gen.TraceAtFieldPoint := by
  intro B D c H C hC i L _ y M hMZ hMB
  have hR : ArtinGaloisProofs.f7_74.RanksAttained y C := hR_of_rank_bounded C y hC.rankBounded
  have S := sys_of C hR i
  have hGZ : ∀ x ∈ C.GeneralizedEigenvectorsAtPoint y i, x ∈ C.CyclesAtPoint y i := fun x hx => hx.1
  have kill : ∀ (v : _) (z : _), v ∈ C.GeneralizedEigenvectorsAtPoint y i → z ∈ C.CyclesAtPoint y i →
      (∃ e : List (bT D c × L), (e.map fun p => p.2 * y p.1).sum ≠ 0 ∧
        ArtinGalois.Fam.F8t_gen.heckeTensorActionAt C i y e *ᵥ (M *ᵥ v - z) ∈ C.Bc y i) →
      lin.Kill (fun t : bT D c => matrixFamilyAtPoint y fun n => C.opT n (t.at n) i) (fun t => y t) (C.CyclesAtPoint y i) (C.Bc y i)
        (M *ᵥ v - z) := fun v z hv hz he => ⟨Submodule.sub_mem _ (hMZ v (hGZ v hv)) hz, he⟩
  refine ⟨fun h h' a a' eh eh' hF hF' => ?_, fun w h a _ hF hw => ?_⟩
  · obtain ⟨x, hxG, hxi, hxa⟩ := hF
    obtain ⟨x', hxG', hxi', hxa'⟩ := hF'
    obtain rfl : h' = h := eh'.trans eh.symm
    unfold Cx.hdim at eh
    rw [span_GE] at eh
    exact lin.trace_eq S hMB hxG hxi (lin.spans (fun v hv => lin.b_g S hv) eh hxG hxi) hxG' hxi'
      (fun j => kill _ _ (hxG j) (Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hGZ _ (hxG k))) (hxa j))
      (fun j => kill _ _ (hxG' j) (Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hGZ _ (hxG' k))) (hxa' j))
  · obtain ⟨x, hxG, hxi, hxa⟩ := hF
    rw [lin.scalar S (M := M) (w := w) hxG hxi
      (fun j => kill _ _ (hxG j) (Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hGZ _ (hxG k))) (hxa j))
      (fun j => kill _ _ (hxG j) (Submodule.smul_mem _ _ (hGZ _ (hxG j))) (hw _ (hxG j)))]
    simp [Matrix.trace_smul, Matrix.trace_one, mul_comm]
