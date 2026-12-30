import Gln.AnabelianGeometry.HilbertianFields.GroupStatements
import Gln.AnabelianGeometry.HilbertianFields.Proofs.ElementaryAbelianDisplacement
set_option autoImplicit false
namespace HilbertianFields.HilbertianProofs
theorem torsion_filtration_index_bound : HilbertianFields.TorsionFiltrationIndexBound := by
  intro G A _ _ _ p n i H hp hn i0 hH
  obtain ⟨j, hj, e⟩ := TorsionFiltrationIndex.exists_relIndex_torsion_fixing_eq_pow (m := p ^ i) H (torsionFixingSubgroup₃ G A (p ^ (i + 1))) hp hn (dvd_pow_self p i0.ne')
    (fun h m P hP => (mem_fixingSubgroup_iff G).1 (hH m) P hP) fun g => by rw [← pow_succ]; exact mem_fixingSubgroup_iff G
  rw [e]
  exact ⟨pow_pos hp.pos j, Nat.pow_le_pow_right hp.pos hj, j, rfl⟩
end HilbertianFields.HilbertianProofs
