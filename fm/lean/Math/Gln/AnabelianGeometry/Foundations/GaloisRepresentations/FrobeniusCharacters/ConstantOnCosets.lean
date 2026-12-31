import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FrobeniusCharacters.PowerResidueValue

noncomputable section

namespace PadicSections
namespace G
namespace HE

variable {K : Type} [Field K]

theorem exists_open_normal_le (N : Subgroup (GK K)) (hN : IsOpen (N : Set (GK K))) :
    ∃ M : Subgroup (GK K), IsOpen (M : Set (GK K)) ∧ M.Normal ∧ M ≤ N := by
  obtain ⟨E, hfin, hnorm, hE⟩ :=
    (krullTopology_mem_nhds_one_iff_of_normal K (Cl K) (N : Set (GK K))).mp
      (hN.mem_nhds N.one_mem)
  refine ⟨E.fixingSubgroup, E.fixingSubgroup_isOpen, ⟨?_⟩, fun x hx => hE hx⟩
  intro g hg s
  rw [IntermediateField.mem_fixingSubgroup_iff] at hg ⊢
  intro x hx
  have h1 : s⁻¹ x ∈ E :=
    (IntermediateField.normal_iff_forall_map_le'.mp hnorm s⁻¹) ⟨x, hx, rfl⟩
  show s (g (s⁻¹ x)) = x
  rw [hg _ h1]
  show (s * s⁻¹) x = x
  rw [mul_inv_cancel]; rfl

variable (p : ℕ) {D : Datum K}

theorem exists_frobenius_mem_coset_open_subgroup (hD : Den p D) {P : ValuationSubring (Cl K) → Prop} (hP : AA D P)
    (N : Subgroup (GK K)) (hN : IsOpen (N : Set (GK K))) (g : GK K) :
    ∃ u ∈ D.PL, P u ∧ ∃ (ph : GK K) (n : ℕ), Fr p ph u n ∧ g⁻¹ * ph ∈ N := by
  obtain ⟨M, hM, hMn, hMN⟩ := exists_open_normal_le N hN
  obtain ⟨u, hu, hPu, ph, n, -, hF, hg⟩ := exists_frobenius_mem_coset_open_normal p hD hP M hM hMn g
  exact ⟨u, hu, hPu, ph, n, hF, hMN hg⟩

theorem eq_of_inv_mul_mem_of_multiplicative {H N : Subgroup (GK K)} (hNH : N ≤ H) {f : GK K → Cl K}
    (hm : ∀ g ∈ H, ∀ h ∈ H, f (g * h) = f g * f h) (h1 : ∀ g ∈ N, f g = 1) {g ph : GK K}
    (hg : g ∈ H) (hgp : g⁻¹ * ph ∈ N) : f ph = f g := by
  have e : ph = g * (g⁻¹ * ph) := by group
  rw [e, hm g hg _ (hNH hgp), h1 _ hgp, mul_one]

theorem mem_of_inv_mul_mem_of_le {H N : Subgroup (GK K)} (hNH : N ≤ H) {g ph : GK K}
    (hg : g ∈ H) (hgp : g⁻¹ * ph ∈ N) : ph ∈ H := by
  have e : ph = g * (g⁻¹ * ph) := by group
  rw [e]; exact H.mul_mem hg (hNH hgp)

end HE
end G
end PadicSections
