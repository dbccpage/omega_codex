import Gln.AnabelianGeometry.ReciprocityLaw.LObject.Determinant
import Gln.AnabelianGeometry.ReciprocityLaw.LObject.ShapiroLemma

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LObject
open Function Set

namespace Induced
variable {K : Type} [Field K] {X : Extension K} {Y : X.Level} {ι : Type} {e : X.E} {f : ι → ℕ}
  {r : ι → Y.R}

theorem exists_transversal (h : AreCycles Y (X.proj e) f r) :
    ∃ (hf : ∀ i, 0 < f i) (g : (Σ i, Fin (f i)) → X.E), Nonempty (Transversal Y g) ∧
      ∀ {V : Type} (u : X.E → V) (F : Y.R → V → V), (∀ (d : X.Δ) x, u (d * x) = u x) →
        (∀ x (y : Y.R), u (x * y) = F y (u x)) → ∀ s, u (e * g s) =
          if h : s.2.1 + 1 < f s.1 then u (g ⟨s.1, s.2 + 1, h⟩)
          else F (r s.1) (u (g ⟨s.1, 0, hf s.1⟩)) := by
  obtain ⟨t, ht, hb⟩ := h
  obtain ⟨t, rfl⟩ := X.surjective.comp_left t
  refine ⟨fun i => (ht i).1, fun s => e ^ s.2.1 * t s.1,
    nonempty_transversal (by simpa only [map_mul, map_pow, comp_apply] using hb), ?_⟩
  rintro V u F hΔ hR ⟨i, j⟩
  simp only [← mul_assoc, ← pow_succ', pow_zero, one_mul]
  split_ifs with h
  · rfl
  · rw [show j.1 + 1 = f i by omega, ← hR,
      ← hΔ ⟨t i * r i * (e ^ f i * t i)⁻¹, by simp [(ht i).2, mul_assoc]⟩, inv_mul_cancel_right]

theorem onInvariants (ℓ : ℕ) [Fact ℓ.Prime] [Fintype ι] (h : AreCycles Y (X.proj e) f r) :
    OnInvariants ℓ Y e (∏ i, (1 - .X ^ f i)) := by
  obtain ⟨hf, g, ⟨T⟩, hg⟩ := exists_transversal h
  have hc := HasDeterminant.cycles (fun _ => HasDeterminant.scalar (1 : ℚ_[ℓ]))
    (fun _ => (LinearMap.mulLeft ℚ_[ℓ] (1 : ℚ_[ℓ])).isLinear) hf
  simp only [one_smul, one_mul, Polynomial.sub_comp, Polynomial.one_comp, Polynomial.X_comp] at hc
  refine hc.comap (φ := fun u j => u (g j)) (invariants ℓ Y) (fun u hu d hd s => ?_)
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩ (by simpa using T.bijOn_invariants ℓ) fun u hu => funext ?_
  · simpa only [mul_smul, inv_smul_smul] using hu _ (X.proj.normal_ker.conj_mem d hd e) (e • s)
  · exact hg (fun x => u x) (fun _ => id) (fun d x => hu d d.2 x)
      fun x y => congrArg u (QuotientGroup.mk_mul_of_mem _ y.2)

theorem mapsTo_cocycles (ℓ : ℕ) [Fact ℓ.Prime] (Y : X.Level) (e : X.E) :
    MapsTo (fun u x s => u (MulAut.conjNormal e x) (e • s)) (cocycles ℓ Y) (cocycles ℓ Y) := by
  have h : Continuous (MulAut.conjNormal e : X.Δ → X.Δ) :=
    ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _
  exact fun u hu => ⟨continuous_pi fun s => (continuous_apply _).comp (hu.1.comp h),
    fun x y s => by simp only [map_mul, hu.2, MulAut.conjNormal_apply, mul_smul, inv_smul_smul]⟩

end Induced

open Induced in
theorem shapiro : Shapiro := by
  intro K _ _ X _ ℓ _ Y e ι _ f r Q h hQ
  obtain ⟨hf, g, ⟨T⟩, hg⟩ := exists_transversal h
  obtain ⟨M, hM⟩ : ∃ M, OnFunctions ℓ Y e M :=
    HasDeterminant.exists_of_mapsTo ⊤ ⟨fun _ _ => rfl, fun _ _ => rfl⟩ (mapsTo_univ _ _)
  obtain ⟨I, B, hI, hB, rfl⟩ := HasDeterminant.exists_ker_image hM
    (F' := fun u (x : X.Δ) s => u (MulAut.conjNormal e x) (e • s)) ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩ (coboundary ℓ Y).isLinear
    fun u _ => by simp [coboundary, mul_smul]
  simp only [mem_univ, true_and, coboundary_eq_zero] at hI
  obtain rfl := hI.unique (onInvariants ℓ h) ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  rw [image_univ, ← T.ker_restriction ℓ] at hB
  have hH := HasDeterminant.cycles hQ (fun _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩) hf
  simp only [mem_ofPred_eq] at hH
  rw [← T.image_restriction ℓ] at hH
  refine ⟨_, _, .of_ker_of_image (cocycleSpace ℓ Y) (mapsTo_cocycles ℓ Y e) (LinearMap.isLinear _)
    (fun u hu => funext fun s => ?_) hB hH, hM, hI, by ring⟩
  exact (restriction_conjNormal ℓ Y u e (g s)).trans (hg (restriction ℓ Y · u)
    (fun y v x => v (MulAut.conjNormal y x)) (restriction_mul_left ℓ Y hu)
    (restriction_mul_right ℓ Y u) s)

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LObject
