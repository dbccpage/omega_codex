import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.FreeProL.IndexIntersection

namespace PadicSections
namespace G

theorem cgA1Final_holds : OpenSubgroupKerOfFactorization := by
  intro G F P _ _ _ _ _ π hd ψ H hH hK
  have hcl : IsClosed (H : Set G) := H.isClosed_of_isOpen hH
  have hconjw : ∀ w : F, ∀ h ∈ H, π w * h * (π w)⁻¹ ∈ H := by
    intro w h hh
    have hmem : h ∈ closure ((H : Set G) ∩ Set.range π) := hd.open_subset_closure_inter hH hh
    have hc : Continuous (fun y : G => π w * y * (π w)⁻¹) := by fun_prop
    have hsub : (H : Set G) ∩ Set.range π ⊆ (fun y : G => π w * y * (π w)⁻¹) ⁻¹' (H : Set G) := by
      rintro _ ⟨hv, v, rfl⟩
      have hv' : v ∈ ψ.ker := hK ▸ (show v ∈ H.comap π from hv)
      have h2 : w * v * w⁻¹ ∈ ψ.ker := (ψ.normal_ker).conj_mem v hv' w
      rw [← hK, Subgroup.mem_comap] at h2
      simpa [map_mul, map_inv] using h2
    exact (closure_minimal hsub (hcl.preimage hc)) hmem
  have hnorm : H.Normal := ⟨fun h hh g => by
    obtain ⟨w, hw⟩ := cgA1Idx_meet π hd H hH g
    have hk : (π w)⁻¹ * g ∈ H := by simpa using H.inv_mem hw
    have e1 : g * h * g⁻¹ = π w * (((π w)⁻¹ * g) * h * ((π w)⁻¹ * g)⁻¹) * (π w)⁻¹ := by group
    rw [e1]
    exact hconjw w _ (H.mul_mem (H.mul_mem hk hh) (H.inv_mem hk))⟩
  let q : F →* G ⧸ H := (QuotientGroup.mk' H).comp π
  have hq : Function.Surjective q := by
    intro y
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨w, hw⟩ := cgA1Idx_meet π hd H hH g
    exact ⟨w, by simp only [q, MonoidHom.comp_apply, QuotientGroup.mk'_apply]; exact QuotientGroup.eq.mpr (by simpa using H.inv_mem hw)⟩
  have hqk : q.ker = ψ.ker := by
    ext w
    simp [q, ← hK, QuotientGroup.eq_one_iff]
  let e := QuotientGroup.quotientKerEquivOfSurjective q hq
  let φ : G →* P := ((QuotientGroup.lift q.ker ψ (le_of_eq hqk)).comp e.symm.toMonoidHom).comp
    (QuotientGroup.mk' H)
  have hφπ : ∀ w, φ (π w) = ψ w := by
    intro w
    have : e.symm (QuotientGroup.mk' H (π w)) = (w : F ⧸ q.ker) := by
      rw [MulEquiv.symm_apply_eq]; rfl
    simp only [φ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, this]
    rfl
  refine ⟨φ, ?_, hφπ⟩
  ext g
  obtain ⟨w, hw⟩ := cgA1Idx_meet π hd H hH g
  have hk : (π w)⁻¹ * g ∈ H := by simpa using H.inv_mem hw
  have hφk : φ ((π w)⁻¹ * g) = 1 := by
    simp only [φ, MonoidHom.comp_apply, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff _).mpr hk, map_one]
  have hg : g = π w * ((π w)⁻¹ * g) := by group
  rw [MonoidHom.mem_ker, hg, map_mul, hφk, mul_one, hφπ, ← MonoidHom.mem_ker, ← hK, Subgroup.mem_comap]
  constructor
  · intro h; simpa using H.mul_mem h hk
  · intro h; have := H.mul_mem h (H.inv_mem hk); simpa using this

end G
end PadicSections
