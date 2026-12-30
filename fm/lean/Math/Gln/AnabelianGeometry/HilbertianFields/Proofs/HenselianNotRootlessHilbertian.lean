import Gln.AnabelianGeometry.HilbertianFields.AbsoluteValueStatements
import Gln.AnabelianGeometry.HilbertianFields.Proofs.HenselMonicQuadratics
set_option autoImplicit false

open Polynomial HilbertianFields.HilbertianProofs.HenselQuadratics

theorem HilbertianFields.HilbertianProofs.henselian_not_rootless_hilbertian : HilbertianFields.HenselianNotRootlessHilbertian := by
  classical
  intro R K _ _ _ _ _ _ h hf hN
  obtain ⟨π, hπ, h0⟩ := exists_mem_maximalIdeal_ne_zero (K := K) hf
  obtain ⟨a, -, ha⟩ := hN {MonicQuadratic 1 (C (algebraMap R K π) * X), MonicQuadratic X 1} 1 one_ne_zero (by
    intro f hf
    rcases Finset.mem_insert.1 hf with rfl | hf
    · exact ⟨monicQuadratic_monic _ _, ⟨_, _, _, one_sub_four_mul_C_mul_X_ne_zero _, monicQuadratic_discriminant_identity _ _⟩, not_isRoot_monicQuadratic_one_C_mul_X _ h0⟩
    · rw [Finset.mem_singleton.1 hf]
      exact ⟨monicQuadratic_monic _ _, ⟨_, _, _, X_sq_sub_four_ne_zero, monicQuadratic_discriminant_identity _ _⟩, not_isRoot_monicQuadratic_X_one⟩)
  rcases exists_root_or_exists_root_of_henselian h π hπ a with ⟨x, hx⟩ | ⟨x, hx⟩
  · exact ha _ (Finset.mem_insert_self _ _) x hx
  · exact ha _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) x hx
