import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.GaloisFamilies.CyclicExtension
set_option autoImplicit false
open ArtinSoluble ArtinSoluble.R ArtinGalois.ReciprocityTheoremAssembly
noncomputable section
namespace ArtinGaloisProofs.r15_3

variable {p : ℕ} [Fact p.Prime]

theorem relIndex_pos (K : LimitField p) (H : Subgroup (𝔾 p)) : 0 < K.toSubgroup.relIndex H :=
  Nat.pos_of_ne_zero fun h => Subgroup.FiniteIndex.index_ne_zero (H := K.toSubgroup)
    (Subgroup.index_eq_zero_of_relIndex_eq_zero h)

theorem unram_K1 (D : Setting p) (w : Place p) : w.Unram D.K D.K1 :=
  fun x hx => D.K1_unram w ⟨hx.1, D.K_le_F hx.2⟩

theorem split_of_deg {D D' : Setting p} (E : Ext D D') (w : Place p)
    (h : D.K1.toSubgroup.relIndex (w.D ⊓ D.F) * w.resDeg D.F ∣ w.resDeg D'.F) : w.Split D'.F D'.K1 := by
  obtain ⟨φ, hφ⟩ := w.exists_isFrob D.F
  obtain ⟨φ', hφ'⟩ := w.exists_isFrob D'.F
  have hI : w.I ⊓ D.F ≤ D.K1.toSubgroup := D.K1_unram w
  have hK1F : D.K1 ≤ D.F := D.K1_le_K.trans D.K_le_F
  have h1 := hφ.of_le hφ' E.F
  have h2 : φ ^ (w.resDeg D'.F / w.resDeg D.F) ∈ D.K1 := by
    rw [hφ.pow_mem_iff hK1F hI]
    exact Nat.dvd_div_of_mul_dvd (by rwa [mul_comm])
  have h3 : φ' ∈ D.K1.toSubgroup := by
    simpa using mul_mem h2 (hI h1)
  have key : ∀ g : 𝔾 p, g ∈ D'.F → g ∈ D.K1 → g ∈ D'.K1 := by
    intro g hF hg
    obtain ⟨hg1, hg2⟩ := D.mem_K1.1 hg
    obtain ⟨hgK, hgω⟩ := D.mem_Kω.1 hg1
    refine D'.mem_K1.2 ⟨D'.mem_Kω.2 ⟨?_, ?_⟩, ?_⟩
    · rw [E.K]; exact ⟨hgK, hF⟩
    · rw [E.ω]; exact hgω
    · rw [E.rot g hF]; exact hg2
  intro x hx
  refine key x hx.2 (hφ'.D_le (H := D.K1.toSubgroup) D.K1.isClosed ?_ h3 hx)
  exact fun y hy => hI ⟨hy.1, E.F hy.2⟩

theorem inertia_mem_levelKer (D : Setting p) {w : Place p} (hw : Tame w) {x : 𝔾 p} (hx : x ∈ w.I ⊓ D.K.toSubgroup) :
    x ∈ D.levelKer D.pR := by
  have hR : w ∉ D.pR := by
    rintro (h | h)
    · exact hw.2 h
    · exact (D.R_deep w h).1 hw.1
  refine Subgroup.le_topologicalClosure _ (Subgroup.mem_sup_right (Subgroup.le_topologicalClosure _
    (Subgroup.subset_closure ⟨w, hR, 1, one_mem _, x, hx, by simp⟩)))

end ArtinGaloisProofs.r15_3
