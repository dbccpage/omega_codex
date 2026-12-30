import Mathlib
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.CliffordTheory.Statements
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.CliffordTheory.CommonEigenvector
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.CliffordTheory.JointEigenspaces

namespace PadicSections
namespace G
namespace GreenBrauerCharacters

open Matrix

theorem cliffordImprimitivitySystem_holds : CliffordImprimitivitySystem := by
  intro k _ _ G _ _ m U hirr A hAn hAc hU
  classical
  obtain ⟨a0, ha0, g0, hne⟩ := hU
  have hm : 0 < m := by
    by_contra h
    obtain rfl : m = 0 := by omega
    exact hne (Units.ext (Subsingleton.elim _ _))
  obtain ⟨χ, v, hv0, hv⟩ := exists_common_eigenvector_of_commutative U A hAc hm
  set Ws := JointEigenspace U A χ with hWsdef
  have hvW : v ∈ Ws := by
    rw [mem_jointEigenspace_iff]
    intro a
    rw [Matrix.toLin'_apply]
    exact hv a a.2
  have hsubmoduleNeBot : Ws ≠ ⊥ := by
    intro h
    rw [h, Submodule.mem_bot] at hvW
    exact hv0 hvW
  let K : Subgroup G :=
    { carrier := {g | RepSubspaceImage U Ws g = Ws}
      one_mem' := repSubspaceImage_one U Ws
      mul_mem' := by
        intro x y hx hy
        simp only [Set.mem_ofPred_eq] at hx hy ⊢
        rw [repSubspaceImage_mul, hy]
        exact hx
      inv_mem' := by
        intro x hx
        simp only [Set.mem_ofPred_eq] at hx ⊢
        calc RepSubspaceImage U Ws x⁻¹ = (RepSubspaceImage U Ws x).map (Matrix.toLin' ((U x⁻¹).1 : Matrix (Fin m) (Fin m) k)) := by
              rw [hx]; rfl
          _ = RepSubspaceImage U Ws (x⁻¹ * x) := (repSubspaceImage_mul U Ws x⁻¹ x).symm
          _ = Ws := by rw [inv_mul_cancel, repSubspaceImage_one] }
  have hK : ∀ g, g ∈ K ↔ RepSubspaceImage U Ws g = Ws := fun g => Iff.rfl
  have hS : (⨆ g, RepSubspaceImage U Ws g) = ⊤ := by
    have hinv : IsRepInvariantSubspace U (⨆ g, RepSubspaceImage U Ws g) := by
      intro h w hw
      rw [← Matrix.toLin'_apply]
      have hle : (⨆ g, RepSubspaceImage U Ws g).map (Matrix.toLin' ((U h).1 : Matrix (Fin m) (Fin m) k)) ≤
          ⨆ g, RepSubspaceImage U Ws g := by
        rw [Submodule.map_iSup]
        exact iSup_le fun g => by rw [← repSubspaceImage_mul]; exact le_iSup (fun g => RepSubspaceImage U Ws g) (h * g)
      exact hle (Submodule.mem_map_of_mem hw)
    rcases hirr _ hinv with h | h
    · exfalso
      apply hsubmoduleNeBot
      have : RepSubspaceImage U Ws 1 ≤ ⨆ g, RepSubspaceImage U Ws g := le_iSup (fun g => RepSubspaceImage U Ws g) 1
      rw [repSubspaceImage_one, h] at this
      exact le_bot_iff.1 this
    · exact h
  have hind : iSupIndep (fun q : G ⧸ K => RepSubspaceImage U Ws (Quotient.out q)) := by
    let f : A → Module.End k (Fin m → k) := fun a => Matrix.toLin' ((U a).1 : Matrix (Fin m) (Fin m) k)
    have hcomm : ∀ i j : A, Commute (f j) (f i) := by
      intro i j
      apply LinearMap.ext
      intro w
      show f j (f i w) = f i (f j w)
      simp only [f]
      rw [toLin_rep_apply_toLin_rep_eq_mul, toLin_rep_apply_toLin_rep_eq_mul, hAc _ j.2 _ i.2]
    have hD := Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo f
      (fun i j φ => Module.End.mapsTo_maxGenEigenspace_of_comm (hcomm i j) φ)
    let c : G ⧸ K → (A → k) := fun q a => χ ((Quotient.out q)⁻¹ * a * Quotient.out q)
    have hc : Function.Injective c := by
      intro q₁ q₂ h12
      have hE : ∀ q : G ⧸ K, RepSubspaceImage U Ws (Quotient.out q) = ⨅ a : A,
          Module.End.eigenspace (f a) (c q a) := by
        intro q
        rw [hWsdef, img_E U A hAn]
        rfl
      have himg : RepSubspaceImage U Ws (Quotient.out q₁) = RepSubspaceImage U Ws (Quotient.out q₂) := by
        rw [hE, hE, h12]
      have hmem : (Quotient.out q₁)⁻¹ * Quotient.out q₂ ∈ K := by
        rw [hK, repSubspaceImage_mul, ← himg, ← repSubspaceImage_mul, inv_mul_cancel, repSubspaceImage_one]
      have := (QuotientGroup.eq (s := K)).2 hmem
      rw [QuotientGroup.out_eq', QuotientGroup.out_eq'] at this
      exact this
    refine (hD.comp hc).mono ?_
    intro q
    simp only [Function.comp]
    rw [hWsdef, img_E U A hAn]
    exact iInf_mono fun a => Module.End.eigenspace_le_maxGenEigenspace
  have hKtop : K ≠ ⊤ := by
    intro hKt
    have hinvW : IsRepInvariantSubspace U Ws := by
      intro g w hw
      have hg : RepSubspaceImage U Ws g = Ws := (hK g).1 (hKt ▸ Subgroup.mem_top g)
      rw [← Matrix.toLin'_apply, ← hg]
      exact Submodule.mem_map_of_mem hw
    have htop : Ws = ⊤ := (hirr Ws hinvW).resolve_left hsubmoduleNeBot
    have hsc : ((U a0).1 : Matrix (Fin m) (Fin m) k) = χ a0 • (1 : Matrix (Fin m) (Fin m) k) := by
      apply Matrix.toLin'.injective
      apply LinearMap.ext
      intro w
      have hw : w ∈ Ws := by rw [htop]; exact Submodule.mem_top
      rw [mem_jointEigenspace_iff] at hw
      rw [hw ⟨a0, ha0⟩]
      simp
    apply hne
    apply Units.ext
    rw [Units.val_mul, Units.val_mul, hsc, smul_mul_assoc, one_mul, mul_smul_comm, mul_one]
  exact ⟨K, hKtop, Ws, hsubmoduleNeBot, hK, hS, hind⟩

end GreenBrauerCharacters
end G
end PadicSections
