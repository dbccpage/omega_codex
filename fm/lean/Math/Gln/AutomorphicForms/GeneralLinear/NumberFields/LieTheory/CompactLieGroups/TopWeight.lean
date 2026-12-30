import Gln.AutomorphicForms.GeneralLinear.NumberFields.LieTheory.CompactLieGroups.Words
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LieTheory.CompactLieGroups.Weights

open Matrix Function Complex Module
open scoped Classical ComplexOrder

noncomputable section
namespace GeneralLinearForms.Unique.TopP
attribute [local instance 100] LieRing.ofAssociativeRing
open CompactLieGroupWeights SimpleP WordsP
open ModelCorollaries.Statement (Rep)
open GaussianFoundations.Lie (IsLie Exp)

theorem exists_selfAdjoint_projection {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (C : InnerProductSpace.Core ℂ V) (U : Submodule ℂ V) :
    ∃ p : V →ₗ[ℂ] V, (∀ x, p x ∈ U) ∧ (∀ x ∈ U, p x = x) ∧ ∀ x y, C.inner (p x) y = C.inner x (p y) := by
  let := C.toNormedAddCommGroup
  let : InnerProductSpace ℂ V := .ofCore C.toCore
  exact ⟨U.starProjection.toLinearMap, U.starProjection_apply_mem, fun x m => Submodule.starProjection_eq_self_iff.2 m, U.starProjection_isSymmetric⟩
theorem ext_mulVec {d : ℕ} {A B : Mat d} (h : ∀ x, A *ᵥ x = B *ᵥ x) : A = B := toLin'.injective (LinearMap.ext h)
theorem exists_proj {d : ℕ} (U : Submodule ℂ (Fin d → ℂ)) : ∃ P : Mat d, Pᴴ = P ∧ (∀ x, P *ᵥ x ∈ U) ∧ (∀ x ∈ U, P *ᵥ x = x) ∧
    ∀ M : Mat d, (∀ x ∈ U, M *ᵥ x ∈ U ∧ Mᴴ *ᵥ x ∈ U) → Commute P M := by
  obtain ⟨p, a, b, c⟩ := exists_selfAdjoint_projection (vectorInnerCore d) U
  obtain ⟨P, rfl⟩ := toLin'.surjective p
  have h : Pᴴ = P := ext_mulVec fun y => sub_eq_zero.1 (dotProduct_star_self_eq_zero.1 (by
    rw [dotProduct_sub, ← dot_adj]; exact sub_eq_zero.2 (c _ y)))
  have k : ∀ M : Mat d, (∀ x ∈ U, M *ᵥ x ∈ U) → P * M * P = M * P := fun M m => ext_mulVec fun x => by
    simp only [← mulVec_mulVec]; exact b _ (m _ (a x))
  refine ⟨P, h, a, b, fun M m => .trans ?_ (k M fun x u => (m x u).1)⟩
  simpa [h, mul_assoc] using congrArg conjTranspose (k Mᴴ fun x u => (m x u).2).symm

variable {d r : ℕ} {G : Cpt} [IsLie G] {j : RealCoordinateSpace₂ r →ₗ[ℝ] CompactLieAlgebra G} {H : RealCoordinateSpace₂ r} (P : Pin j H) (ρ : Rep G d)
theorem e_adj (i) : (P.e ρ i)ᴴ = HermitianGenerator ρ (P.X i) + I • HermitianGenerator ρ (P.Y i) := by
  simp [Pin.e, (isHermitian_Hm ρ _).eq]
theorem ladder : Ladder (HermitianGenerator ρ ∘ j) P.a P.h (P.e ρ) := by
  refine ⟨toral_hermitianGenerator_comp ρ j P.reg.1.lie, fun i Z => ?_, fun i k => ?_⟩
  · simp only [Pin.e, Function.comp, lie_sub, lie_smul, lie_Hm_Hm_eq_neg_I_smul, P.root i Z, hermitianGenerator_smul, ← coe_smul]
    match_scalars <;> simp [Complex.ext_iff]
  · have a := congrArg (HermitianGenerator ρ) (P.cross i k).1
    have b := congrArg (HermitianGenerator ρ) (P.cross i k).2
    rw [hermitianGenerator_add, hermitianGenerator_zero] at a
    rw [Hm_map_sub, apply_ite (HermitianGenerator ρ), hermitianGenerator_zero] at b
    rw [e_adj, Function.comp, ← b]
    simp only [Pin.e, lie_add, sub_lie, lie_smul, smul_lie, lie_Hm_Hm_eq_neg_I_smul, eq_neg_of_add_eq_zero_left a]
    match_scalars <;> simp [Complex.ext_iff]
theorem comm_G0 {M : Mat d} (h : ∀ W, Commute M (HermitianGenerator ρ W)) : ∀ g ∈ G0 G, Commute M (ρ g).1 := by
  let S : Subgroup G := ⟨⟨⟨{g | Commute M (ρ g).1}, fun a b => by simpa [val_mul] using a.mul_right b⟩, by simp⟩, fun {g} a =>
    Commute.units_inv_right (u := (mats ρ).toHomUnits g) a⟩
  have o : IsOpen (S : Set G) := GaussianFoundations.Lie.isOpen_of_Exp_mem fun X => by
    show Commute M _
    rw [rep_Exp]; exact ((h X).smul_right I).exp_right
  exact IsClopen.connectedComponent_subset ⟨S.isClosed_of_isOpen o, o⟩ S.one_mem
theorem comm_all {M : Mat d} (t : ∀ Z, Commute M (HermitianGenerator ρ (j Z))) (e : ∀ i, Commute M (P.e ρ i) ∧ Commute M (P.e ρ i)ᴴ) (W) : Commute M (HermitianGenerator ρ W) := by
  have : W ∈ LieSubalgebra.lieSpan ℝ (CompactLieAlgebra G) (Set.range j ∪ Set.range P.X ∪ Set.range P.Y) := P.span ▸ trivial
  induction this using LieSubalgebra.lieSpan_induction with
  | mem _ k =>
    rcases k with (⟨Z, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩
    · exact t Z
    · convert ((e i).1.add_right (e i).2).smul_right (1 / 2 : ℂ) using 1
      rw [e_adj, Pin.e]; module
    · convert ((e i).1.sub_right (e i).2).smul_right (I / 2 : ℂ) using 1
      rw [e_adj, Pin.e]; match_scalars <;> simp [Complex.ext_iff]; norm_num
  | zero => rw [hermitianGenerator_zero]; exact .zero_right _
  | add _ _ _ _ a b => rw [hermitianGenerator_add]; exact a.add_right b
  | smul _ _ _ a => rw [hermitianGenerator_smul]; exact a.smul_right _
  | lie x y _ _ a b =>
    convert ((a.mul_right b).sub_right (b.mul_right a)).smul_right I using 1
    rw [← Ring.lie_def, lie_Hm_Hm_eq_neg_I_smul, smul_smul]; simp
theorem sum_pos (w : List (Fin P.l)) (n : w ≠ []) : 0 < (w.map P.a).sum H := by
  induction w with
  | nil => exact (n rfl).elim
  | cons i w ih =>
    rw [List.map_cons, List.sum_cons, LinearMap.add_apply]
    by_cases e : w = []
    · simpa [e] using (P.pos i).1
    · exact add_pos (P.pos i).1 (ih e)

end TopP
open CompactLieGroupWeights WordsP TopP
theorem s_top (h17 : St_words) : St_top := by
  intro G _ r j H P d ρ
  have L := ladder P ρ
  refine ⟨L, fun p => ?_, fun μ v hv => ?_⟩
  · obtain ⟨μ, n, mx⟩ := Set.exists_max_image _ (fun μ : RealWeightSpace r => μ H) (fin_wt L.1) (by
      by_contra k
      have : Nonempty (Fin d) := ⟨⟨0, p⟩⟩
      exact top_ne_bot ((internal L.1).submodule_iSup_eq_top.symm.trans (iSup_eq_bot.2 fun μ => by_contra fun n => k ⟨μ, n⟩)))
    obtain ⟨v, m, v0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot n
    refine ⟨μ, v, v0, m, fun i => by_contra fun z => (P.pos i).1.not_ge ?_⟩
    simpa using mx _ ((Submodule.ne_bot_iff _).2 ⟨_, shift (L.2.1 i) m, z⟩)
  obtain ⟨ww, inv, -⟩ := h17 d r _ _ _ _ _ μ v L hv
  obtain ⟨Q, -, q1, q2, q3⟩ := exists_proj (gen (P.e ρ) v)
  have c := comm_G0 ρ (comm_all P ρ (fun Z => q3 _ fun x m => by rw [(isHermitian_Hm ρ _).eq, and_self]; exact (inv x m).1 Z)
    fun i => ⟨q3 _ fun x m => (inv x m).2 i, q3 _ fun x m => by rw [conjTranspose_conjTranspose]; exact ((inv x m).2 i).symm⟩)
  refine ⟨fun g o x m => by rw [← q2 x m, mulVec_mulVec, ← (c g o).eq, ← mulVec_mulVec]; exact q1 _, fun ir => ?_⟩
  have top : gen (P.e ρ) v = ⊤ := by
    obtain ⟨s, rfl⟩ := ir.2 Q c
    have s0 : s ≠ 0 := fun z => hv.1 (by simpa [z] using (q2 v (Submodule.subset_span ⟨[], word_nil⟩)).symm)
    exact top_le_iff.1 fun x _ => (Submodule.smul_mem_iff _ s0).1 (by simpa [smul_mulVec] using q1 x)
  have all : ∀ x, x ∈ Submodule.span ℂ (Set.range (word (P.e ρ) v)) := fun x => top.ge trivial
  refine ⟨top, ⟨hv.1, mem_weightSpace_iff_forall.1 hv.2.1 H, fun c' x le hx => ?_⟩, fun ν n => ?_⟩
  · let A : RealCoordinateSpace₂ 1 → End ℂ (Fin d → ℂ) := fun Z => (Z 0 : ℂ) • toLin' (HermitianGenerator ρ (j H))
    have mA : ∀ (t : ℝ) y, y ∈ ws A (t • LinearMap.proj 0) ↔ HermitianGenerator ρ (j H) *ᵥ y = (t : ℂ) • y := fun t y =>
      (mem_ws_iff_apply_eq_smul A).trans ⟨fun k => by simpa [A] using k 1, fun k Z => by simp [A, k, smul_smul, mul_comm, -coe_smul]⟩
    refine (Submodule.span_le (p := ℂ ∙ v)).2 ?_ (extract A (fun Z Z' => ((Commute.refl _).smul_left _).smul_right _)
      (by rintro _ ⟨w, rfl⟩; exact ⟨_, (mA _ _).2 (mem_weightSpace_iff_forall.1 (ww w) H)⟩) ((mA c' x).2 hx) (all x))
    rintro _ ⟨⟨w, rfl⟩, k⟩
    by_cases e : w = []
    · rw [e, word_nil]; exact Submodule.mem_span_singleton_self v
    by_cases z : word (P.e ρ) v w = 0
    · rw [z]; exact zero_mem _
    have := ofReal_injective (smul_left_injective ℂ z (((mA _ _).1 k).symm.trans (mem_weightSpace_iff_forall.1 (ww w) H)))
    rw [LinearMap.sub_apply] at this
    linarith [sum_pos P w e]
  · obtain ⟨x, m, x0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot n
    obtain ⟨_, ⟨w, rfl⟩, z, k⟩ := extract' _ (comm_lin L.1) (by rintro _ ⟨w, rfl⟩; exact ⟨_, ww w⟩) m (all x) x0
    rw [wt_eq _ k (ww w) z, sub_sub_cancel]
    exact list_sum_mem fun y m => by obtain ⟨i, -, rfl⟩ := List.mem_map.1 m; exact AddSubmonoid.subset_closure ⟨i, rfl⟩

end GeneralLinearForms.Unique
