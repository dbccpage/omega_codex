import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LeadingForms.Main
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.AnticyclotomicTori
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.SliceData.KuriharaHypotheses
namespace ArtinSoluble.L.Lead
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {w : Place p}

theorem goodElt_of_ell {g : 𝔾 p} (h : g ∈ D.K) (n : D.B.ell g ≠ 0) : D.IsNontrivialInGamma g := ⟨h, fun e => n <|
  ((LagrangianBundles.Lev.hasEll (⊥ : LagrangianBundles.Lev D)).1 ⟨g, h⟩).symm.trans (by rw [show D.toT (⊥ : LagrangianBundles.Lev D).S ⟨g, h⟩ = 1 from e]; exact map_one _)⟩

theorem good_of_gen (h : w ∈ gen D.K D.B) (n : w ∉ pPlaces p) : D.Good w ∧ w.IsDeep D.K := by
  obtain ⟨q, d, ⟨g, hg, rfl⟩, l⟩ := h
  exact ⟨(D.good_smul (D.K_le_F hg)).2 ⟨fun m => n ((isLevel_pPlaces _).stable g hg _ m), _, d.isFrob.mem_D, goodElt_of_ell d.isFrob.1 l⟩, d.deep.smul hg⟩

theorem branch_frob (A : Type) [CommRing A] (b) {φ ψ : D.GK} {g} (hg : g ∈ D.K) (h : w.IsFrob D.K φ) (k : (g • w).IsFrob D.K ψ) :
    D.branch A b ψ = D.branch A b φ := by
  have m := (h.smul hg).isFrob_iff.1 k
  have := (D.mem_Kω.1 (D.K1_le_Kω (D.K1_unram _ ⟨m.1, D.K_le_F m.2⟩))).2
  simp only [map_mul, map_inv, mul_inv_cancel_comm, inv_mul_eq_one] at this
  cases b <;> simp [R.Setting.ωK, this]

end ArtinSoluble.L.Lead
