import Mathlib
import Gln.AnabelianGeometry.Foundations.LocalFields.WittRing.Basis

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

variable {p : ℕ} [Fact p.Prime]

theorem padicIntAdjoin_eq_of_generates_residue_nakayama (ζ : PadicAlgCl p) (N : ℕ) (hN : 0 < N) (hζ : ζ ^ N = 1)
    {k : Type} [Ring k] (φ : PadicIntAdjoin ζ →+* k)
    (hker : RingHom.ker φ = Ideal.span {(p : PadicIntAdjoin ζ)}) (ρ : PadicIntAdjoin ζ)
    (hρ : Subring.closure {φ ρ} = ⊤) :
    Subring.closure ((fun x : ℤ_[p] => ((x : ℚ_[p]) : PadicAlgCl p)) '' Set.univ ∪
      {(ρ : PadicAlgCl p)}) = PadicIntAdjoin ζ := by
  set R' := Subring.closure ((fun x : ℤ_[p] => ((x : ℚ_[p]) : PadicAlgCl p)) '' Set.univ ∪
      {(ρ : PadicAlgCl p)}) with hR'
  have hιR' : ∀ x : ℤ_[p], ((x : ℚ_[p]) : PadicAlgCl p) ∈ R' := fun x =>
    Subring.subset_closure (Or.inl ⟨x, Set.mem_univ _, rfl⟩)
  have hρR' : (ρ : PadicAlgCl p) ∈ R' := Subring.subset_closure (Or.inr rfl)
  apply le_antisymm
  · rw [hR', Subring.closure_le]
    rintro x (⟨a, -, rfl⟩ | hx)
    · exact Subring.subset_closure (Or.inl ⟨a, Set.mem_univ _, rfl⟩)
    · rw [Set.mem_singleton_iff] at hx
      rw [hx]; exact ρ.2
  set A := Subalgebra.toSubmodule (Algebra.adjoin ℤ_[p] {ζ})
  have hWA : ∀ x, x ∈ PadicIntAdjoin ζ ↔ x ∈ A := by
    intro x; rw [← adjoin_toSubring_eq_padicIntAdjoin]; rfl
  set Nm := PadicSubringSubmodule R' hιR'
  have hcl : Subring.closure ({ρ} : Set (PadicIntAdjoin ζ)) ≤ R'.comap (PadicIntAdjoin ζ).subtype := by
    rw [Subring.closure_le]
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact hρR'
  have hJ : IsLocalRing.maximalIdeal ℤ_[p] ≤ (⊥ : Ideal ℤ_[p]).jacobson := by
    rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
  have hpm : (p : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
    rw [PadicInt.maximalIdeal_eq_span_p]; exact Ideal.mem_span_singleton_self _
  have key : A ≤ Nm ⊔ IsLocalRing.maximalIdeal ℤ_[p] • A := by
    intro w hw
    have hw' : w ∈ PadicIntAdjoin ζ := (hWA w).mpr hw
    set w' : PadicIntAdjoin ζ := ⟨w, hw'⟩
    have h1 : φ w' ∈ (Subring.closure ({ρ} : Set (PadicIntAdjoin ζ))).map φ := by
      rw [RingHom.map_closure, Set.image_singleton, hρ]; exact Subring.mem_top _
    obtain ⟨r, hr, hrw⟩ := h1
    have h2 : w' - r ∈ RingHom.ker φ := by
      rw [RingHom.mem_ker, map_sub, hrw, sub_self]
    rw [hker, Ideal.mem_span_singleton'] at h2
    obtain ⟨c, hc⟩ := h2
    have hw2 : w = (r : PadicAlgCl p) + (p : ℤ_[p]) • (c : PadicAlgCl p) := by
      have := congrArg (fun y : PadicIntAdjoin ζ => (y : PadicAlgCl p)) hc
      push_cast at this
      rw [Algebra.smul_def, map_natCast, mul_comm, this]
      simp [w']
    rw [hw2]
    refine Submodule.add_mem_sup (hcl hr) ?_
    exact Submodule.smul_mem_smul hpm ((hWA _).mp c.2)
  have := Submodule.le_of_le_smul_of_le_jacobson_bot (fg_adjoin_padicInt_of_pow_eq_one ζ N hN hζ) hJ key
  intro x hx
  exact this ((hWA x).mp hx)

end Hzk
end G
end PadicSections
