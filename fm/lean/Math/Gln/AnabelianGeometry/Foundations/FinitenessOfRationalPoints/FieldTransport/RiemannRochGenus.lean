import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.FieldTransport.Places
import Gln.ForMathlib.Compatibility.MemLp

universe u v

namespace PadicSections
namespace B
namespace UnivC

open UnivA UnivB

variable {K F : Type u} {K' F' : Type v} [Field K] [Field F] [Algebra K F]
  [Field K'] [Field F'] [Algebra K' F']
  (eK : K ≃+* K') (eF : F ≃+* F') (h : ∀ c, eF (algebraMap K F c) = algebraMap K' F' (eK c))

theorem deg_map (D : HDiv K F) : HDiv.deg (D.mapDomain (pmap eK eF h)) = D.deg := by
  unfold HDiv.deg
  rw [Finsupp.sum_mapDomain_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
  simp only [deg_pmap]

theorem inL_mapDomain_pmap_iff (D : HDiv K F) (f : F') :
    InL (D.mapDomain (pmap eK eF h)) f ↔ InL D (eF.symm f) := by
  constructor
  · intro H V t ht
    have ht' : IsUnif (pmap eK eF h V) (eF t) := by
      rw [isUnif_iff eK eF h, RingEquiv.symm_apply_apply]; exact ht
    have := H (pmap eK eF h V) (eF t) ht'
    rw [Finsupp.mapDomain_apply_of_injective (pmap_inj eK eF h), ← map_zpow₀ (pmap eK eF h V).1.valuation,
      vle_iff eK eF h, map_zpow₀ eF.symm, RingEquiv.symm_apply_apply,
      map_zpow₀ V.1.valuation] at this
    exact this
  · intro H W t ht
    obtain ⟨V, rfl⟩ := pmap_surj eK eF h W
    rw [Finsupp.mapDomain_apply_of_injective (pmap_inj eK eF h), ← map_zpow₀ (pmap eK eF h V).1.valuation,
      vle_iff eK eF h, map_zpow₀ eF.symm, map_zpow₀ V.1.valuation]
    exact H V _ ((isUnif_iff eK eF h V t).1 ht)

def lmap : F →ₛₗ[(eK : K →+* K')] F' where
  toFun := eF
  map_add' := map_add eF
  map_smul' := ringEquiv_map_smul_of_algebraMap_comm eK eF h

theorem riemannRochSpace_map_lmap (D : HDiv K F) :
    (LSp D).map (lmap eK eF h) = LSp (D.mapDomain (pmap eK eF h)) := by
  unfold LSp
  rw [Submodule.map_span]
  congr 1
  ext f
  constructor
  · rintro ⟨g, hg, rfl⟩
    show InL _ (eF g)
    rw [inL_mapDomain_pmap_iff eK eF h, RingEquiv.symm_apply_apply]
    exact hg
  · intro hf
    refine ⟨eF.symm f, (inL_mapDomain_pmap_iff eK eF h D f).1 hf, eF.apply_symm_apply f⟩

def lequiv (D : HDiv K F) : LSp D ≃+ LSp (D.mapDomain (pmap eK eF h)) where
  toFun x := ⟨eF x, by rw [← riemannRochSpace_map_lmap eK eF h]; exact Submodule.mem_map_of_mem x.2⟩
  invFun y := ⟨eF.symm y, by
    have hy : (y : F') ∈ (LSp D).map (lmap eK eF h) := by rw [riemannRochSpace_map_lmap eK eF h]; exact y.2
    obtain ⟨x, hx, hxy⟩ := hy
    have hxy' : eF x = (y : F') := hxy
    rw [← hxy', RingEquiv.symm_apply_apply]
    exact hx⟩
  left_inv x := Subtype.ext (eF.symm_apply_apply (x : F))
  right_inv y := Subtype.ext (eF.apply_symm_apply (y : F'))
  map_add' x y := Subtype.ext (map_add eF (x : F) (y : F))

include eK eF h in
theorem genus_transfer (hg : GenusGeTwo K F) : GenusGeTwo K' F' := by
  obtain ⟨D, hfin, hD⟩ := hg
  have hc : ∀ (r : K) (m : LSp D), lequiv eK eF h D (r • m) = eK r • lequiv eK eF h D m :=
    fun r m => Subtype.ext (ringEquiv_map_smul_of_algebraMap_comm eK eF h r (m : F))
  refine ⟨D.mapDomain (pmap eK eF h), finite_semi eK (lequiv eK eF h D) hc, ?_⟩
  rw [deg_map eK eF h, ← finrank_semi eK (lequiv eK eF h D) hc]
  exact hD

end UnivC
end B
end PadicSections
