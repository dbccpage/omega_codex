import Gln.GaussianModel.ArthurParameters.AmbientVariety.Lattice.Locus
import Gln.GaussianModel.Ramanujan.Variety.Points.LocalTriviality
import Gln.GaussianModel.Ramanujan.Variety.Dimension.ClosedPoints

noncomputable section

namespace ArthurParameters.Ambient.Uniformisation

open RamanujanBound

open ArthurParameters.Ambient.Pair Variety
open scoped MatrixGroups

variable {F : Local} {k : Type} [Field k] [IsAlgClosed k] [Algebra F.𝔽 k] {n : ℕ} {𝒯 : Kind F k n} {Γ : Subgroup SL(n, F.K)} {X : Variety k} {I : Ideal X.A}
  (u : Uniformisation 𝒯 Γ X I) {z w : Pair 𝒯} {A B A' B' : Lat F.O F.K n} {γ δ : Γ} {x y : X.Point}

theorem pt_smul_of_mem {γ : SL(n, F.K)} (g : γ ∈ Γ) : u.pt (γ • z) = u.pt z := (u.pt_eq.2 ⟨γ, g, rfl⟩).symm

@[simp] theorem pt_smul : u.pt (γ.1 • z) = u.pt z := u.pt_smul_of_mem γ.2

def image (A B : Lat F.O F.K n) : Set X.Point := closure (u.pt '' {z | z.Between A B})

theorem isClosed_image : IsClosed (u.image A B) := isClosed_closure


theorem pt_mem_image (l : B.scale 1 ≤ A) : u.pt z ∈ u.image A B ↔ ∃ γ : Γ, (γ.1 • z).Between A B := by
  obtain ⟨T, c, e⟩ := u.closed l
  refine ⟨fun h => ?_, fun ⟨γ, b⟩ => subset_closure ⟨_, b, u.pt_smul⟩⟩
  simpa using (e z).1 (closure_minimal (Set.image_subset_iff.2 fun w b => (e w).2 ⟨1, one_mem _, by simpa using b⟩) c h)

@[simp] theorem image_smul : u.image (γ.1 • A) (γ.1 • B) = u.image A B := by
  unfold image; congr 1; ext
  exact (MulAction.surjective γ.1).exists.trans (by simp)

variable [IsSmallLattice Γ]

theorem exists_open (z : Pair 𝒯) : ∃ U, IsOpen U ∧ ∀ w, u.pt w ∈ U ↔ ∃ γ : Γ, z.Near (γ.1 • w) := by
  obtain ⟨S, s⟩ := exists_components 𝒯 Γ
  refine ⟨⋂ B ∈ S, ⋂ A ∈ Finset.Icc (B.scale 1) B, ⋂ _ : u.pt z ∉ u.image A B, (u.image A B)ᶜ,
    isOpen_biInter_finset fun _ _ => isOpen_biInter_finset fun _ _ => isOpen_iInter_of_finite fun _ => u.isClosed_image.isOpen_compl, fun w => ?_⟩
  simp only [Set.mem_iInter, Set.mem_compl_iff, not_imp_not, Finset.mem_Icc]
  refine ⟨fun h => ?_, fun ⟨γ, h⟩ B _ A l => ?_⟩
  · obtain ⟨γ, g, s⟩ := s w _ w.on_top
    have := h _ s (γ • w.bot) (by simp [← Lat.sl_smul_scale, w.scale_top_le, w.between.le])
    rw [u.image_smul (γ := ⟨γ, g⟩)] at this
    obtain ⟨δ, b⟩ := (u.pt_mem_image w.scale_top_le).1 (this (subset_closure ⟨w, w.between, rfl⟩))
    exact ⟨δ⁻¹, by simpa using (near_smul (γ := δ.1⁻¹)).2 b⟩
  · rw [← u.pt_smul (γ := γ), u.pt_mem_image l.1, u.pt_mem_image l.1]
    exact Exists.imp fun _ => (near_smul.2 h).between

end ArthurParameters.Ambient.Uniformisation
