import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.InertiaCoinvariants.ResidueFieldLift
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
set_option autoImplicit false
open DworkFamily.St ArtinGalois.Data Matrix Module

noncomputable section
namespace ArtinGaloisProofs.ArtinianInertiaCoinvariants
variable {p : ℕ} [Fact p.Prime]

def gens (H : Subgroup (Γ p)) {A : Type} [CommRing A] {m : ℕ} (W : Γ p → GL (Fin m) A) : Set (Fin m → A) :=
  {v | ∃ g ∈ H, PadicHodge.Deg g 0 0 ∧ ∃ y, v = (W g).val *ᵥ y - y}

theorem injective_rl (F : LocalLiftingRing.Cf p) {A : Type} [CommRing A] [Algebra F A] {m ℓ : ℕ} (b : Basis (Fin ℓ) F A) :
    Function.Injective (rl F b : Matrix (Fin m) (Fin m) A → _) := by
  intro M M' h
  have h1 : blk b M = blk b M' := by
    have h2 : reindex finProdFinEquiv finProdFinEquiv (blk b M) = reindex finProdFinEquiv finProdFinEquiv (blk b M') :=
      Matrix.map_injective (FaithfulSMul.algebraMap_injective F (PadicAlgClosure p)) h
    exact (reindex finProdFinEquiv finProdFinEquiv).injective h2
  ext i j
  apply Algebra.leftMulMatrix_injective b
  ext a c
  have := congrFun (congrFun h1 (i, a)) (j, c)
  simp only [blk] at this
  rw [this]

theorem W_mul (F : LocalLiftingRing.Cf p) {A : Type} [CommRing A] [Algebra F A] {m ℓ : ℕ} (b : Basis (Fin ℓ) F A)
    (H : Subgroup (Γ p)) (W : Γ p → GL (Fin m) A) (σ : LocalGaloisMatrixFunction p (m * ℓ)) (hσ : ∀ g ∈ H, (σ g).val = rl F b (W g).val)
    (hc : IsCrystallineRep H σ) : ∀ a ∈ H, ∀ c ∈ H, W (a * c) = W a * W c := by
  intro a ha c hc'
  have h := congrArg Units.val (hc.1.2.1 a ha c hc')
  rw [Units.val_mul, hσ _ (H.mul_mem ha hc'), hσ a ha, hσ c hc', ← map_mul] at h
  exact Units.ext (injective_rl F b h)

theorem span_stable (H : Subgroup (Γ p)) {A : Type} [CommRing A] {m : ℕ} (W : Γ p → GL (Fin m) A)
    (hW : ∀ a ∈ H, ∀ c ∈ H, W (a * c) = W a * W c) :
    ∀ g ∈ H, ∀ v ∈ Submodule.span A (gens H W), (W g).val *ᵥ v ∈ Submodule.span A (gens H W) := by
  intro g hg v hv
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨h, hh, hd, y, rfl⟩ := hx
    apply Submodule.subset_span
    refine ⟨g * h * g⁻¹, H.mul_mem (H.mul_mem hg hh) (H.inv_mem hg), deg_conj g hd, (W g).val *ᵥ y, ?_⟩
    have e : W (g * h * g⁻¹) * W g = W g * W h := by
      rw [← hW _ (H.mul_mem (H.mul_mem hg hh) (H.inv_mem hg)) _ hg, inv_mul_cancel_right, hW _ hg _ hh]
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Units.val_mul, ← Units.val_mul, e]
  | zero => simp
  | add x y _ _ hx hy => rw [Matrix.mulVec_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [Matrix.mulVec_smul]; exact Submodule.smul_mem _ a hx

theorem fib_bound (H : Subgroup (Γ p)) {A : Type} [CommRing A] {m r : ℕ} (π : A →+* PadicAlgClosure p)
    (W : Γ p → GL (Fin m) A) (hW : ∀ a ∈ H, ∀ c ∈ H, W (a * c) = W a * W c)
    (hr : r + UnrQuot H (fun g => Matrix.GeneralLinearGroup.map π (W g)) = m) :
    r ≤ finrank (PadicAlgClosure p) (Submodule.span (PadicAlgClosure p)
      (Set.range fun v : Submodule.span A (gens H W) => fun i => π ((v : Fin m → A) i))) := by
  set N := Submodule.span A (gens H W)
  set Vf := Submodule.span (PadicAlgClosure p) (Set.range fun v : N => fun i => π ((v : Fin m → A) i))
  have hmv : ∀ (M : Matrix (Fin m) (Fin m) A) (v : Fin m → A),
      M.map π *ᵥ (fun i => π (v i)) = fun i => π ((M *ᵥ v) i) := fun M v => by
    ext i; rw [RingHom.map_mulVec]; rfl
  have stab : ∀ g ∈ H, ∀ v ∈ Vf, (Matrix.GeneralLinearGroup.map π (W g)).val *ᵥ v ∈ Vf := by
    intro g hg v hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨⟨n, hn⟩, rfl⟩ := hx
      change (W g).val.map π *ᵥ _ ∈ Vf
      rw [hmv]
      exact Submodule.subset_span ⟨⟨_, span_stable H W hW g hg n hn⟩, rfl⟩
    | zero => simp
    | add x y _ _ hx hy => rw [Matrix.mulVec_add]; exact Submodule.add_mem _ hx hy
    | smul a x _ hx => rw [Matrix.mulVec_smul]; exact Submodule.smul_mem _ a hx
  have cont : ∀ g ∈ H, PadicHodge.Deg g 0 0 → ∀ x, (Matrix.GeneralLinearGroup.map π (W g)).val *ᵥ x - x ∈ Vf := by
    intro g hg hd x
    let d : Fin m → Fin m → A := fun j => (W g).val *ᵥ Pi.single j (1 : A) - Pi.single j (1 : A)
    have e : (Matrix.GeneralLinearGroup.map π (W g)).val *ᵥ x - x = ∑ j, x j • fun i => π (d j i) := by
      change (W g).val.map π *ᵥ x - x = _
      ext i
      simp [d, Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.single_apply, mul_sub, Finset.sum_sub_distrib, mul_comm]
    rw [e]
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨_,
      Submodule.subset_span ⟨g, hg, hd, Pi.single j 1, rfl⟩⟩, rfl⟩)
  have hle : finrank (PadicAlgClosure p) ((Fin m → PadicAlgClosure p) ⧸ Vf) ≤ UnrQuot H (fun g => Matrix.GeneralLinearGroup.map π (W g)) := by
    unfold UnrQuot
    refine le_csSup ⟨m, ?_⟩ ⟨Vf, stab, cont, rfl⟩
    rintro e ⟨V, -, -, rfl⟩
    exact (Submodule.finrank_quotient_le V).trans (by simp)
  have hq := Submodule.finrank_quotient_add_finrank Vf
  simp only [Module.finrank_fin_fun] at hq
  omega

end ArtinGaloisProofs.ArtinianInertiaCoinvariants
