import Gln.ArtinConjecture.GaloisFields.Statements.Families.GoodPoints
import Gln.ArtinConjecture.GaloisFields.Families.InvariantForms.BurnsideSymmetricFunctions
import Gln.ArtinConjecture.GaloisFields.Families.InvariantForms.GaloisAction
import Gln.ArtinConjecture.GaloisFields.Families.InvariantForms.CohomologyAtPoint
import Gln.ArtinConjecture.GaloisFields.Families.InvariantForms.InvariantPoints
set_option autoImplicit false
open scoped Classical Matrix
open ArtinGaloisProofs.ComplexRankBound (Bd dL)
noncomputable section
namespace ArtinGaloisProofs.f7_71
open ArtinGalois.Fam
open DworkFamily.St (AbsGaloisRat Qb Ql)
variable {B : Base} {D : Datum B} {c : Coef B} {H : Type}

section point
variable (C : Cx D c H) (n : ℕ) (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p)

def GEs (i : ℕ) : Submodule (Ql B.p) (Fin (rankAtPoint (f.comp (prT D c n)) fun m => C.rk m i) → Ql B.p) :=
  (GEn C n (g0 n f) i f).comap (eP C n f i).toLinearMap

theorem mem_genEigenspace_iff {i : ℕ} (x) : x ∈ GEs C n f i ↔ x ∈ C.GeneralizedEigenvectorsAtPoint (f.comp (prT D c n)) i := (mem_GE_iff_eP_mem_GEn C n f x).symm

theorem eP_hY_mulVec {i : ℕ} (h : H) (x) : eP C n f i (C.hY (f.comp (prT D c n)) h i *ᵥ x) =
    (C.opH n h i).map (g0 n f) *ᵥ eP C n f i x := eP_matY_mulVec C n f (fun m => C.opH m h i) x

theorem eP_gY_mulVec {i : ℕ} (g : AbsGaloisRat) (x) : eP C n f i (C.galoisMatrixAtPoint (f.comp (prT D c n)) g i *ᵥ x) =
    (C.opG n g i).map (g0 n f) *ᵥ eP C n f i x := eP_matY_mulVec C n f (fun m => C.opG m g i) x

theorem hY_mulVec_mem_GEs {i : ℕ} (h : H) {x} (hx : x ∈ GEs C n f i) : C.hY (f.comp (prT D c n)) h i *ᵥ x ∈ GEs C n f i := by
  show eP C n f i _ ∈ GEn C n (g0 n f) i f
  rw [eP_hY_mulVec]
  exact opH_mulVec_mem_genEigenvectors C n _ i f h hx

theorem hY_mulVec_mem_Bc {i : ℕ} (h : H) {x} (hx : x ∈ C.Bc (f.comp (prT D c n)) i) :
    C.hY (f.comp (prT D c n)) h i *ᵥ x ∈ C.Bc (f.comp (prT D c n)) i := by
  rw [mem_Bc_iff_eP_mem_Bd, eP_hY_mulVec]
  exact chain_bd C n _ i (C.opHc n h) ((mem_Bc_iff_eP_mem_Bd C n f x).1 hx)

theorem gY_mulVec_mem_Bc {i : ℕ} (g : AbsGaloisRat) {x} (hx : x ∈ C.Bc (f.comp (prT D c n)) i) :
    C.galoisMatrixAtPoint (f.comp (prT D c n)) g i *ᵥ x ∈ C.Bc (f.comp (prT D c n)) i := by
  rw [mem_Bc_iff_eP_mem_Bd, eP_gY_mulVec]
  exact chain_bd C n _ i (C.opGc n g) ((mem_Bc_iff_eP_mem_Bd C n f x).1 hx)

theorem coboundaries_le_genEigenspace {i : ℕ} : C.Bc (f.comp (prT D c n)) i ≤ GEs C n f i := fun _ hx =>
  bd_ge C n _ i f ((mem_Bc_iff_eP_mem_Bd C n f _).1 hx)

variable (hC : C.FamilyComplexHypotheses)
include hC

theorem gY_mulVec_mem_genEigenspace {i : ℕ} {g : AbsGaloisRat} (hg : GalK D g) (hfix : f.comp (heckeGaloisAction n (galK_inv hg)) = f) {x}
    (hx : x ∈ GEs C n f i) : C.galoisMatrixAtPoint (f.comp (prT D c n)) g i *ᵥ x ∈ GEs C n f i := by
  show eP C n f i _ ∈ GEn C n (g0 n f) i f
  rw [eP_gY_mulVec]
  have := g_ge C hC n (g0 n f) i f hg hx
  rwa [show (fun t => f (heckeGaloisAction n (galK_inv hg) t)) = f from funext fun t => RingHom.congr_fun hfix t] at this

theorem gY_inv_mulVec_gY_sub_mem_Bc {i : ℕ} {g : AbsGaloisRat} (hg : GalK D g) {x} (hx : x ∈ GEs C n f i) :
    C.galoisMatrixAtPoint (f.comp (prT D c n)) g⁻¹ i *ᵥ (C.galoisMatrixAtPoint (f.comp (prT D c n)) g i *ᵥ x) - x ∈ C.Bc (f.comp (prT D c n)) i := by
  rw [mem_Bc_iff_eP_mem_Bd, map_sub, eP_gY_mulVec, eP_gY_mulVec]
  exact g_inv' C hC n _ i hg hx.1

theorem simple_form {χ : Arith D} {φ : RamanujanSelberg.G D.K D.N → ℂ} (hμ : IsOfFinOrder χ.μ) (hF : IsForm n χ φ)
    (hS : ArtinGalois.Aut.Sph φ) (hE : EvF n χ φ f) : C.Simple D.β (f.comp (prT D c n)) := by
  obtain ⟨h1, h2, h3⟩ := hC.form n χ φ f _ hμ hF hS hE rfl
  refine ⟨h1, h2, fun u hu hu' => ?_⟩
  obtain ⟨M, hM, hM'⟩ := burnside_mat (GEs C n f D.β) (C.Bc (f.comp (prT D c n)) D.β) (coboundaries_le_genEigenspace C n f)
    (fun h => C.hY (f.comp (prT D c n)) h D.β) (fun h _ hx => hY_mulVec_mem_GEs C n f h hx) (fun h _ hx => hY_mulVec_mem_Bc C n f h hx)
    (by
      obtain ⟨h, hh⟩ := hC.hone
      refine ⟨h, fun x hx => ?_⟩
      rw [mem_Bc_iff_eP_mem_Bd, map_sub, eP_hY_mulVec]
      simpa [Matrix.map_one] using ArtinGaloisProofs.ComplexRankBound.sub_mem_boundaries_of_chainHomotopic C n (g0 n f) D.β (hh n) _ hx.1)
    (fun a b => by
      obtain ⟨h, hh⟩ := hC.hmul a b
      refine ⟨h, fun x hx => ?_⟩
      rw [mem_Bc_iff_eP_mem_Bd, map_sub, eP_hY_mulVec, eP_hY_mulVec, eP_hY_mulVec]
      have := ArtinGaloisProofs.ComplexRankBound.sub_mem_boundaries_of_chainHomotopic C n (g0 n f) D.β (hh n) _ hx.1
      simp only [Matrix.map_mul, ← Matrix.mulVec_mulVec] at this
      simpa using Submodule.neg_mem _ this)
    (fun W hB hG hW => by
      rcases h3 W (fun x hx => hB hx) (fun x hx => (mem_genEigenspace_iff C n f x).1 (hG hx)) hW with h | h
      · exact Or.inl (le_antisymm h hB)
      · exact Or.inr (le_antisymm hG fun x hx => h x ((mem_genEigenspace_iff C n f x).1 hx)))
    u (fun x hx => (mem_genEigenspace_iff C n f _).2 (hu x ((mem_genEigenspace_iff C n f x).1 hx))) hu'
  exact ⟨M, hM, fun x hx => hM' x ((mem_genEigenspace_iff C n f x).2 hx)⟩

theorem unobstructed_of_invariant_form (hL : ArtinGalois.CuspidalCohomologyInputs.L1b) (hG : D.IsGal) {χ : Arith D} {φ : RamanujanSelberg.G D.K D.N → ℂ} (hμ : IsOfFinOrder χ.μ)
    (hF : IsForm n χ φ) (hS : ArtinGalois.Aut.Sph φ) (hE : EvF n χ φ f) (hI : IsInv φ) :
    C.IsUnobstructed₂ D.β (f.comp (prT D c n)) := by
  have hsim := simple_form C n f hC hμ hF hS hE
  refine ⟨hsim, fun g hg => invAt_point C hC hL hμ hF hS hE hI hg, ?_⟩
  obtain ⟨m, ρ, hρ1, hρ2, hρ3, hι⟩ := hC.sign hG
  obtain ⟨ι, hι1, hι2, hι3, hι4, hι5⟩ := hι n χ φ f _ hμ hF hS hI hE rfl
  have hfix : ∀ g (hg : GalK D g), f.comp (heckeGaloisAction n hg) = f := fun g hg => act_fix C hC hL hμ hF hS hE hI hg
  have hgG : ∀ {i : ℕ} (g : {g : AbsGaloisRat // GalK D g}) {x}, x ∈ GEs C n f i →
      C.galoisMatrixAtPoint (f.comp (prT D c n)) g.1 i *ᵥ x ∈ GEs C n f i := fun g _ hx => gY_mulVec_mem_genEigenspace C n f hC g.2 (hfix _ _) hx
  have := D.nK
  let res : {g : AbsGaloisRat // GalK D g} → (D.K →ₐ[ℚ] Qb) := fun g => g.1.toAlgHom.comp D.K.val
  let T := Set.range res
  have : Finite T := Subtype.finite
  let _ : Fintype T := Fintype.ofFinite T
  let s : T → {g : AbsGaloisRat // GalK D g} := fun t => Classical.choose t.2
  have hs : ∀ t, res (s t) = t.1 := fun t => Classical.choose_spec t.2
  have hρres : ∀ a b, res a = res b → ρ a.1 = ρ b.1 := by
    intro a b e
    have hk : b.1⁻¹ * a.1 ∈ DworkFamily.St.Gal D.K := (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => by
      have := DFunLike.congr_fun e ⟨x, hx⟩
      show b.1.symm (a.1 x) = x
      rw [show a.1 x = b.1 x from this, AlgEquiv.symm_apply_apply]
    have := hρ2 b.1 (b.1⁻¹ * a.1) b.2 (galK_mul (galK_inv b.2) a.2)
    rw [mul_inv_cancel_left, hρ1 _ hk, mul_one] at this
    exact this
  have hM0 : ∑ t, ρ (s t).1 = 0 := by
    have hfixed : ∀ g, GalK D g → ρ g * ∑ t, ρ (s t).1 = ∑ t, ρ (s t).1 := fun g hg => by
      let σ : T → T := fun t => ⟨_, ⟨⟨g * (s t).1, galK_mul hg (s t).2⟩, rfl⟩⟩
      have hσ : Function.Bijective σ := Finite.injective_iff_bijective.1 fun a b e => by
        refine Subtype.ext ((hs a).symm.trans (Eq.trans ?_ (hs b)))
        refine AlgHom.ext fun x => g.injective ?_
        exact DFunLike.congr_fun (congrArg Subtype.val e) x
      rw [Finset.mul_sum]
      refine Fintype.sum_bijective σ hσ _ _ fun t => ?_
      rw [← hρ2 g _ hg (s t).2]
      exact (hρres ⟨_, galK_mul hg (s t).2⟩ _ (hs (σ t)).symm)
    ext a b
    have h0 := hρ3 (fun a => (∑ t, ρ (s t).1) a b) fun g hg => funext fun a => by
      conv_rhs => rw [← hfixed g hg, Matrix.mul_apply]
      rfl
    exact congrFun h0 a
  have hne : 0 < Fintype.card T := Fintype.card_pos_iff.2 ⟨⟨_, ⟨⟨1, galK_one⟩, rfl⟩⟩⟩
  have hQ : ∀ t, ∃ Q : FreeAlgebra (Ql B.p) (H ⊕ {g : AbsGaloisRat // GalK D g}),
      (∀ x ∈ GEs C n f D.β, (FreeAlgebra.lift (Ql B.p) (Sum.elim (fun h => C.hY (f.comp (prT D c n)) h D.β)
          (fun g => C.galoisMatrixAtPoint (f.comp (prT D c n)) g.1 D.β)) Q) *ᵥ x -
          C.galoisMatrixAtPoint (f.comp (prT D c n)) (s t).1⁻¹ D.β *ᵥ x ∈ C.Bc (f.comp (prT D c n)) D.β) ∧
      ∀ i, FreeAlgebra.lift (Ql B.p) (Sum.elim (fun h => C.hY (f.comp (prT D c n)) h i)
          (fun g => C.galoisMatrixAtPoint (f.comp (prT D c n)) g.1 i)) Q ∈
        Submodule.span (Ql B.p) (Set.range fun h => C.hY (f.comp (prT D c n)) h i) ∧
        (i = D.β + 1 → ∀ x ∈ GEs C n f (D.β + 1), ∀ j,
          ι ((FreeAlgebra.lift (Ql B.p) (Sum.elim (fun h => C.hY (f.comp (prT D c n)) h (D.β + 1))
              (fun g => C.galoisMatrixAtPoint (f.comp (prT D c n)) g.1 (D.β + 1))) Q) *ᵥ x) j -
            (FreeAlgebra.lift (Ql B.p) (Sum.elim (fun h => C.hY (f.comp (prT D c n)) h D.β)
              (fun g => C.galoisMatrixAtPoint (f.comp (prT D c n)) g.1 D.β)) Q) *ᵥ ι x j ∈ C.Bc (f.comp (prT D c n)) D.β) := by
    intro t
    have hi := galK_inv (s t).2
    obtain ⟨M, hM, hM'⟩ := hsim.2.2 (Matrix.mulVecLin (C.galoisMatrixAtPoint (f.comp (prT D c n)) (s t).1⁻¹ D.β))
      (fun x hx => (mem_genEigenspace_iff C n f _).1 (hgG ⟨_, hi⟩ ((mem_genEigenspace_iff C n f x).2 hx))) (fun x hx => gY_mulVec_mem_Bc C n f _ hx)
    obtain ⟨a, ha⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hM
    refine ⟨∑ h ∈ a.support, a h • FreeAlgebra.ι (Ql B.p) (Sum.inl h), fun x hx => ?_, fun i => ⟨?_, ?_⟩⟩
    · simp only [map_sum, map_smul, FreeAlgebra.lift_ι_apply, Sum.elim_inl]
      rw [Finsupp.sum] at ha
      rw [ha]
      exact hM' x ((mem_genEigenspace_iff C n f x).1 hx)
    · simp only [map_sum, map_smul, FreeAlgebra.lift_ι_apply, Sum.elim_inl]
      exact Submodule.sum_mem _ fun h _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨h, rfl⟩)
    · rintro - x hx j
      simp only [map_sum, map_smul, FreeAlgebra.lift_ι_apply, Sum.elim_inl, Matrix.sum_mulVec, Matrix.smul_mulVec,
        Finset.sum_apply, Pi.smul_apply, ← Finset.sum_sub_distrib, ← smul_sub]
      exact Submodule.sum_mem _ fun h _ => Submodule.smul_mem _ _ (hι4 h x ((mem_genEigenspace_iff C n f x).1 hx) j)
  choose Q hQ1 hQ2 using hQ
  refine ⟨∑ t, Q t * FreeAlgebra.ι (Ql B.p) (Sum.inr (s t)), ?_, ?_⟩
  · intro x hx hxB h
    apply hxB
    have hx' := (mem_genEigenspace_iff C n f x).2 hx
    simp only [map_sum, map_mul, FreeAlgebra.lift_ι_apply, Sum.elim_inr, Matrix.sum_mulVec,
      ← Matrix.mulVec_mulVec] at h
    have h' := Submodule.sub_mem _ h (Submodule.sum_mem _ fun t (_ : t ∈ Finset.univ) =>
      add_mem (hQ1 t _ (hgG (s t) hx')) (gY_inv_mulVec_gY_sub_mem_Bc C n f hC (s t).2 hx'))
    rw [← Finset.sum_sub_distrib] at h'
    have : (Fintype.card T : Ql B.p) • x ∈ C.Bc (f.comp (prT D c n)) D.β := by
      rw [Nat.cast_smul_eq_nsmul, ← Finset.card_univ, ← Finset.sum_const]
      convert h' using 1
      exact Finset.sum_congr rfl fun t _ => by abel
    exact (Submodule.smul_mem_iff _ (by exact_mod_cast hne.ne')).1 this
  · intro x hx
    have hx' := (mem_genEigenspace_iff C n f x).2 hx
    simp only [map_sum, map_mul, FreeAlgebra.lift_ι_apply, Sum.elim_inr, Matrix.sum_mulVec, ← Matrix.mulVec_mulVec]
    refine hι3 _ ((mem_genEigenspace_iff C n f _).1 (Submodule.sum_mem _ fun t _ => ?_)) fun j => ?_
    · have hmem := (hQ2 t (D.β + 1)).1
      generalize FreeAlgebra.lift (Ql B.p) (Sum.elim (fun h => C.hY (f.comp (prT D c n)) h (D.β + 1))
          (fun g => C.galoisMatrixAtPoint (f.comp (prT D c n)) g.1 (D.β + 1))) (Q t) = M at hmem
      induction hmem using Submodule.span_induction with
      | mem M hM => obtain ⟨h, rfl⟩ := hM; exact hY_mulVec_mem_GEs C n f h (hgG (s t) hx')
      | zero => simp
      | add a b _ _ ha hb => rw [Matrix.add_mulVec]; exact add_mem ha hb
      | smul a b _ hb => rw [Matrix.smul_mulVec]; exact Submodule.smul_mem _ _ hb
    rw [map_sum, Finset.sum_apply]
    have hterm : ∀ t, ι ((FreeAlgebra.lift (Ql B.p) (Sum.elim (fun h => C.hY (f.comp (prT D c n)) h (D.β + 1))
          (fun g => C.galoisMatrixAtPoint (f.comp (prT D c n)) g.1 (D.β + 1))) (Q t)) *ᵥ
            (C.galoisMatrixAtPoint (f.comp (prT D c n)) (s t).1 (D.β + 1) *ᵥ x)) j - ∑ k, ρ (s t).1 j k • ι x k ∈
          C.Bc (f.comp (prT D c n)) D.β := by
      intro t
      have hgx := hgG (s t) hx'
      have hιk : ∀ k, ι x k ∈ GEs C n f D.β := fun k => (mem_genEigenspace_iff C n f _).2 (hι1 x hx k)
      have h1 := (hQ2 t (D.β + 1)).2 rfl _ hgx j
      have h2 := hQ1 t _ ((mem_genEigenspace_iff C n f _).2 (hι1 _ ((mem_genEigenspace_iff C n f _).1 hgx) j))
      have h3 := gY_mulVec_mem_Bc C n f (s t).1⁻¹ (hι5 (s t).1 (s t).2 x hx j)
      rw [Matrix.mulVec_sub, Matrix.mulVec_sum] at h3
      simp only [Matrix.mulVec_smul] at h3
      have h4 : ∑ k, ρ (s t).1 j k • (C.galoisMatrixAtPoint (f.comp (prT D c n)) (s t).1⁻¹ D.β *ᵥ
          (C.galoisMatrixAtPoint (f.comp (prT D c n)) (s t).1 D.β *ᵥ ι x k)) - ∑ k, ρ (s t).1 j k • ι x k ∈ C.Bc (f.comp (prT D c n)) D.β := by
        rw [← Finset.sum_sub_distrib]
        simp only [← smul_sub]
        exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (gY_inv_mulVec_gY_sub_mem_Bc C n f hC (s t).2 (hιk k))
      convert add_mem (add_mem h1 h2) (add_mem h3 h4) using 1
      abel
    have hz : ∑ t, ∑ k, ρ (s t).1 j k • ι x k = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [← Finset.sum_smul, ← Matrix.sum_apply, hM0, Matrix.zero_apply, zero_smul]
    have := Submodule.sum_mem _ fun t (_ : t ∈ Finset.univ) => hterm t
    rwa [Finset.sum_sub_distrib, hz, sub_zero] at this

end point
end ArtinGaloisProofs.f7_71
