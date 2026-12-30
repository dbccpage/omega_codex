import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.RankOne.LocalProduct
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical Matrix
noncomputable section
namespace ArtinGaloisProofs.e_r1
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.BaseChangeIntermediate ArtinGalois.ConverseMainTheoremsReduction ArtinGalois.EL
open LocalCorrespondence (lf WD)

def monoidHomKernel {G M : Type} [Group G] [Monoid M] (f : G →* M) : Subgroup G where
  carrier := {w | f w = 1}
  one_mem' := map_one f
  mul_mem' := fun {a b} ha hb => by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢; rw [map_mul, ha, hb, mul_one]
  inv_mem' := fun {a} ha => by
    have h : f a⁻¹ * f a = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    simp only [Set.mem_ofPred_eq] at ha ⊢; rwa [ha, mul_one] at h

section loc
variable {x : LocalCorrespondence.LF} {n : ℕ}

def twρ (V : WD x n) (C : WD x 1) : x.W →* LocalCorrespondence.Mat n where
  toFun w := (C.ρ w).det • V.ρ w
  map_one' := by simp
  map_mul' w w' := by
    show (C.ρ (w * w')).det • V.ρ (w * w') = ((C.ρ w).det • V.ρ w) * ((C.ρ w').det • V.ρ w')
    rw [map_mul, map_mul, Matrix.det_mul, smul_mul_smul_comm]

def tw1 (V : WD x n) (C : WD x 1) : WD x n where
  ρ := twρ V C
  N := V.N
  smooth := by
    have h : monoidHomKernel V.ρ ⊓ monoidHomKernel C.ρ ≤ monoidHomKernel (twρ V C) := fun w hw => by
      obtain ⟨hv, hc⟩ := hw
      change V.ρ w = 1 at hv; change C.ρ w = 1 at hc
      change (C.ρ w).det • V.ρ w = 1
      rw [hv, hc, Matrix.det_one, one_smul]
    exact Subgroup.isOpen_mono h (V.smooth.inter C.smooth)
  nil := V.nil
  rel w := by
    show ((C.ρ w).det • V.ρ w) * V.N = LocalCorrespondence.LF.nrm 1 w • (V.N * ((C.ρ w).det • V.ρ w))
    rw [smul_mul_assoc, V.rel w, mul_smul_comm, smul_comm]
  ss w := by
    show Module.End.IsSemisimple (((C.ρ w).det • V.ρ w).mulVecLin)
    have e : ((C.ρ w).det • V.ρ w).mulVecLin = (C.ρ w).det • (V.ρ w).mulVecLin :=
      LinearMap.ext fun y => by simp
    rw [e]; exact Module.End.IsSemisimple_smul _ (V.ss w)

theorem isTensor_character_twist (V : WD x n) (C : WD x 1) : V.IsTensorProductWD C (tw1 V C) := by
  refine ⟨(mul_one n).symm, LinearMap.mk₂ ℂ (fun a b => b 0 • a) ?_ ?_ ?_ ?_, ?_, fun a b => ⟨?_, fun w => ?_⟩⟩
  · intro a1 a2 b; exact smul_add _ _ _
  · intro c a b; exact smul_comm _ _ _
  · intro a b1 b2; simp [add_smul]
  · intro c a b; simp [mul_smul]
  · refine eq_top_iff.2 fun y _ => Submodule.subset_span ⟨y, fun _ => 1, by simp⟩
  · simp only [LinearMap.mk₂_apply, monodromy_rank_one_eq_zero C, Matrix.zero_mulVec, Pi.zero_apply, zero_smul, add_zero]
    exact Matrix.mulVec_smul _ _ _
  · simp only [LinearMap.mk₂_apply]
    show ((C.ρ w).det • V.ρ w) *ᵥ (b 0 • a) = (C.ρ w *ᵥ b) 0 • (V.ρ w *ᵥ a)
    rw [Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul]
    congr 1
    simp [Matrix.mulVec, dotProduct, Matrix.det_unique, mul_comm]

theorem character_twist_unramified {V : WD x n} {C : WD x 1} (hV : V.Unr) (hC : C.Unr) : (tw1 V C).Unr := by
  refine ⟨hV.1, (inv_top_iff _).2 fun w hw => ?_⟩
  change (C.ρ w).det • V.ρ w = 1
  rw [(inv_top_iff V).1 hV.2 w hw, (unramified_rank_one_iff_det C).1 hC w hw, one_smul]

theorem character_twist_unramified_iff {V : WD x n} (C : WD x 1) (hV : V.Unr) (hn : 0 < n) : (tw1 V C).Unr ↔ C.Unr := by
  rw [unramified_rank_one_iff_det]
  constructor
  · intro h w hw
    have e := (inv_top_iff _).1 h.2 w hw
    change (C.ρ w).det • V.ρ w = 1 at e
    rw [(inv_top_iff V).1 hV.2 w hw] at e
    have := congrArg (fun M : LocalCorrespondence.Mat n => M ⟨0, hn⟩ ⟨0, hn⟩) e
    simpa using this
  · intro h
    exact character_twist_unramified hV ((unramified_rank_one_iff_det C).2 h)
end loc

theorem single_of_dim (Q : RealParameter₄) (h : (Q.map fun c => SymmetricPowerDeduction.RI.dim c.1).sum = 1) :
    ∃ (b : Bool × ℝ) (t : ℝ), Q = {(Sum.inl b, t)} := by
  induction Q using Multiset.induction_on with
  | empty => simp at h
  | cons a Q _ =>
    rw [Multiset.map_cons, Multiset.sum_cons] at h
    have h0 : (Q.map fun c => SymmetricPowerDeduction.RI.dim c.1).sum = 0 := by
      rcases a with ⟨a | a, t⟩ <;> simp [SymmetricPowerDeduction.RI.dim] at h ⊢ <;> omega
    have hQ : Q = 0 := by
      refine Multiset.eq_zero_of_forall_notMem fun c hc => ?_
      have := (Multiset.sum_eq_zero_iff.1 h0) _ (Multiset.mem_map_of_mem _ hc)
      rcases c with ⟨c | c, t⟩ <;> simp [SymmetricPowerDeduction.RI.dim] at this
    subst hQ
    rcases a with ⟨a | a, t⟩
    · exact ⟨a, t, rfl⟩
    · simp [SymmetricPowerDeduction.RI.dim] at h

theorem dim_real_tensor_character (P : RealParameter₄) (b : Bool × ℝ) (t : ℝ) :
    ((tensorReal P {(Sum.inl b, t)}).map fun c => SymmetricPowerDeduction.RI.dim c.1).sum = (P.map fun c => SymmetricPowerDeduction.RI.dim c.1).sum := by
  induction P using Multiset.induction_on with
  | empty => rfl
  | cons a P ih =>
    rcases a with ⟨a | a, s⟩ <;>
    simp_all [tensorReal, SymmetricPowerDeduction.Loc.tenP, WeilDeligneTheory.locR, SymmetricPowerDeduction.RI.realWeilTensorDecomposition, SymmetricPowerDeduction.RI.dim]

theorem card_tensor_complex_eq_mul (P Q : ComplexParameter₅) : (tensorComplex P Q).card = P.card * Q.card := by
  simp [tensorComplex, Multiset.card_bind]

end ArtinGaloisProofs.e_r1
