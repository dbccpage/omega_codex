import Gln.ArtinConjecture.GaloisFields.Statements.AutomorphyLifting.Part01
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.WittIdempotents
set_option autoImplicit false
set_option maxHeartbeats 800000
open PadicHodge PadicHodge.Z PadicHodge.W PadicHodge.G
open scoped Matrix TensorProduct
noncomputable section
namespace ArtinGaloisProofs.SlopeZeroCount
variable {p : ℕ} [Fact p.Prime] {n m : ℕ}

theorem rank_bound {H : Subgroup (Γ p)} {ρ : LRep p n} (hW : ∀ a ∈ H, ∀ b ∈ H, ρ (a * b) = ρ a * ρ b)
    (X : Matrix (Fin m) (Fin n) (TT p)) (Z : Matrix (Fin n) (Fin m) (TT p)) (hXZ : X * Z = 1)
    (hX : ∀ g ∈ H, Deg g 0 0 → X * (ρ g).val.map (algebraMap (Qp p) (TT p)) = X) : m ≤ ArtinGalois.Data.UnrQuot H ρ := by
  let G : Set (Fin n → Qp p) := {v | ∃ g ∈ H, Deg g 0 0 ∧ ∃ x, v = (ρ g).val *ᵥ x - x}
  let V := Submodule.span (Qp p) G
  have hstab : ∀ g ∈ H, ∀ v ∈ V, (ρ g).val *ᵥ v ∈ V := fun g hg v hv => by
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨h, hh, hd, x, rfl⟩ := hv
      refine Submodule.subset_span ⟨g * h * g⁻¹, mul_mem (mul_mem hg hh) (inv_mem hg),
        by simpa using PadicHodge.W.deg_conj (g := h) g⁻¹ hd, (ρ g).val *ᵥ x, ?_⟩
      have e : ρ (g * h) = ρ (g * h * g⁻¹) * ρ g := by
        rw [← hW _ (mul_mem (mul_mem hg hh) (inv_mem hg)) _ hg]; congr 1; group
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Units.val_mul, ← Units.val_mul,
        ← hW g hg h hh, e]
    | zero => simp
    | add x y _ _ hx hy => rw [Matrix.mulVec_add]; exact add_mem hx hy
    | smul a x _ hx => rw [Matrix.mulVec_smul]; exact Submodule.smul_mem _ _ hx
  have hin : ∀ g ∈ H, Deg g 0 0 → ∀ x, (ρ g).val *ᵥ x - x ∈ V := fun g hg hd x =>
    Submodule.subset_span ⟨g, hg, hd, x, rfl⟩
  have hkill : ∀ v ∈ V, X *ᵥ (algebraMap (Qp p) (TT p) ∘ v) = 0 := fun v hv => by
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨g, hg, hd, x, rfl⟩ := hv
      have e : (algebraMap (Qp p) (TT p) ∘ ((ρ g).val *ᵥ x - x)) =
          (ρ g).val.map (algebraMap (Qp p) (TT p)) *ᵥ (algebraMap (Qp p) (TT p) ∘ x) - algebraMap (Qp p) (TT p) ∘ x := by
        funext i
        simp only [Function.comp_apply, Pi.sub_apply, map_sub, RingHom.map_mulVec]
      rw [e, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hX g hg hd, sub_self]
    | zero => funext i; simp
    | add x y _ _ hx hy =>
      have e : algebraMap (Qp p) (TT p) ∘ (x + y) = algebraMap (Qp p) (TT p) ∘ x + algebraMap (Qp p) (TT p) ∘ y := by
        funext i; simp only [Function.comp_apply, Pi.add_apply, map_add]
      rw [e, Matrix.mulVec_add, hx, hy, add_zero]
    | smul a x _ hx =>
      have e : algebraMap (Qp p) (TT p) ∘ (a • x) = algebraMap (Qp p) (TT p) a • (algebraMap (Qp p) (TT p) ∘ x) := by
        funext i; simp [Algebra.smul_def]
      rw [e, Matrix.mulVec_smul, hx, smul_zero]
  set d := Module.finrank (Qp p) ((Fin n → Qp p) ⧸ V) with hd
  let b := Module.finBasisOfFinrankEq (Qp p) ((Fin n → Qp p) ⧸ V) hd.symm
  choose w hw using fun j => Submodule.Quotient.mk_surjective V (b j)
  let c : Matrix (Fin d) (Fin n) (Qp p) := fun j k => b.repr (Submodule.Quotient.mk (Pi.single k 1)) j
  let W' : Matrix (Fin n) (Fin d) (Qp p) := fun k j => w j k
  have hcol : ∀ k, (Pi.single k 1 : Fin n → Qp p) - W' *ᵥ (fun j => c j k) ∈ V := fun k => by
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub]
    have e : W' *ᵥ (fun j => c j k) = ∑ j, c j k • w j := by
      funext i
      simp [W', Matrix.mulVec, dotProduct, mul_comm]
    rw [e, sub_eq_zero]
    rw [show (Submodule.Quotient.mk (∑ j, c j k • w j) : (Fin n → Qp p) ⧸ V) = ∑ j, c j k • b j from by
      simp only [← Submodule.mkQ_apply, map_sum, map_smul]; simp only [Submodule.mkQ_apply, hw]]
    exact (b.sum_repr _).symm
  have hsingle : ∀ k, algebraMap (Qp p) (TT p) ∘ (Pi.single k 1 : Fin n → Qp p) = Pi.single k 1 := fun k => by
    funext i
    by_cases h : i = k
    · subst h; simp only [Function.comp_apply, Pi.single_eq_same, map_one]
    · simp only [Function.comp_apply, Pi.single_eq_of_ne h, map_zero]
  have hfac : X = X * W'.map (algebraMap (Qp p) (TT p)) * c.map (algebraMap (Qp p) (TT p)) := by
    refine Matrix.ext fun i k => ?_
    have h1 := hkill _ (hcol k)
    have e : algebraMap (Qp p) (TT p) ∘ ((Pi.single k 1 : Fin n → Qp p) - W' *ᵥ (fun j => c j k)) =
        Pi.single k 1 - W'.map (algebraMap (Qp p) (TT p)) *ᵥ (c.map (algebraMap (Qp p) (TT p)) *ᵥ Pi.single k 1) := by
      rw [Matrix.mulVec_single_one, ← hsingle k]
      funext l
      simp only [Function.comp_apply, Pi.sub_apply, map_sub, RingHom.map_mulVec]
      rfl
    rw [e, Matrix.mulVec_sub, sub_eq_zero, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_single_one,
      Matrix.mulVec_single_one] at h1
    exact congrFun h1 i
  have hm : m ≤ d := by
    have h1 : (1 : Matrix (Fin m) (Fin m) (TT p)).rank = m := by simp [Matrix.rank_one]
    rw [← hXZ, hfac, Matrix.mul_assoc (X * _)] at h1
    calc m = _ := h1.symm
      _ ≤ (X * W'.map (algebraMap (Qp p) (TT p))).rank := Matrix.rank_mul_le_left _ _
      _ ≤ d := Matrix.rank_le_width _
  unfold ArtinGalois.Data.UnrQuot
  refine le_trans hm (le_csSup ⟨n, fun e he => ?_⟩ ⟨V, hstab, hin, rfl⟩)
  obtain ⟨V', -, -, rfl⟩ := he
  exact (Submodule.finrank_quotient_le V').trans (by simp)

end ArtinGaloisProofs.SlopeZeroCount
