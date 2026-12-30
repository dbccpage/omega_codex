import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.DecompositionGroup.FrobeniusInertiaGenerate
import Gln.AnabelianGeometry.Foundations.LFunctions.PlacesAbove.Transitivity

noncomputable section

namespace PadicSections
namespace G
namespace DecompositionGroupQuotient

theorem dec_mk {p : ℕ} {ka K : Type} [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (hp : p.Prime) (hK : B.IsFunField ka K) (N : Subgroup (HE.GK K)) [N.Normal]
    (hNo : IsOpen (N : Set (HE.GK K))) [Finite (HE.GK K ⧸ N)] (u : ValuationSubring (HE.Cl K))
    (hu : u ≠ ⊤) (hI : ∀ i, HE.InertAt i u → i ∈ N) (d : ℕ) (F : HE.GK K) (hd : HE.DegIs p u d)
    (hF : HE.Fr p F u d) (ρ : HE.GK K) (hρ : HE.act ρ u = u) :
    ∃ n : ℕ, (QuotientGroup.mk ρ : HE.GK K ⧸ N) = (QuotientGroup.mk F) ^ n := by
  have h := FamCut.decomposition_le_closure_frobenius_inertia p ka K hp hK u d F hu hd hF ρ hρ
  let T : Subgroup (HE.GK K) := N ⊔ Subgroup.zpowers F
  have hTo : IsOpen (T : Set (HE.GK K)) := Subgroup.isOpen_mono le_sup_left hNo
  have hTc : IsClosed (T : Set (HE.GK K)) := Subgroup.isClosed_of_isOpen T hTo
  have hS : Subgroup.closure (insert F {i | HE.InertAt i u}) ≤ T := by
    rw [Subgroup.closure_le]
    rintro i (rfl | hi)
    · exact (le_sup_right : Subgroup.zpowers i ≤ T) (Subgroup.mem_zpowers i)
    · exact (le_sup_left : N ≤ T) (hI i hi)
  have hρT : ρ ∈ T := closure_minimal (fun z hz => hS hz) hTc h
  have hm : (QuotientGroup.mk' N ρ) ∈ T.map (QuotientGroup.mk' N) := Subgroup.mem_map_of_mem _ hρT
  rw [Subgroup.map_sup, QuotientGroup.map_mk'_self, bot_sup_eq, MonoidHom.map_zpowers] at hm
  obtain ⟨n, hn⟩ := (mem_powers_iff_mem_zpowers).2 hm
  exact ⟨n, hn.symm⟩

end DecompositionGroupQuotient
end G
end PadicSections
