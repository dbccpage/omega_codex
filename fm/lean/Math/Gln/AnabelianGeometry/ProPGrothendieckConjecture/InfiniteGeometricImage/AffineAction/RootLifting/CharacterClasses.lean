import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.RootLifting.FiniteOrderCharacters

noncomputable section
namespace ProPGrothendieck.SO.A
open ProPGrothendieck.IR ProPGrothendieck.VirtuallySolubleAction
open ProPGrothendieck.SO.U (proP_surfaceGroup₂ IsSaturatedLatticePreimage Kb)
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {k : MulAut Y.Q} {U U' B B' : Subgroup Y.Q}
theorem cocycles_finite_and_stable_of_character (o : IsOpen (U : Set Y.Q)) (kb : Kb U k B) {ψ : U →* ℂ_[p]} (c : Continuous ψ) (b : B.subgroupOf U ≤ ψ.ker) : Module.Finite ℂ_[p] (ContinuousTwistedCocycles ψ) ∧ (∀ y : U, ψ ⟨_, (kb.2 y).1.2 y.2⟩ = ψ y) ∧
    ∀ z ∈ ContinuousTwistedCocycles ψ, (z ∘ fun y : U => ⟨_, (kb.2 y).1.2 y.2⟩) ∈ ContinuousTwistedCocycles ψ := by
  obtain ⟨_, x, -, -, -, h⟩ := exists_generators_cocycle_values o
  have e : ∀ y : U, ψ ⟨_, (kb.2 y).1.2 y.2⟩ = ψ y := fun y => by rw [← inv_mul_cancel_right (⟨_, _⟩ : U) y, map_mul, show ψ (_ * y⁻¹) = 1 from b ((kb.2 y).2 y.2), one_mul]
  exact ⟨(finite_cocycles_and_finrank_le_card (h ψ c).2).1, e, fun z => comp_mem_continuousTwistedCocycles₂ ((kb.1.comp continuous_subtype_val).subtype_mk _) (fun u v => Subtype.ext (by exact map_mul k u.1 v.1)) e⟩
theorem exists_root_below_congr_root_above (le : U' ≤ U) (bb : B' ≤ B) (o' : IsOpen (U' : Set Y.Q)) (st : IsSaturatedLatticePreimage U B) {r r' : ℕ} {c : Fin r → U} {c' : Fin r' → U'} (kb : Kb U k B) (kb' : Kb U' k B') (rt : SO.U.HasRootsOnCharacters U k B c) (rt' : SO.U.HasRootsOnCharacters U' k B' c') (ne : B ≠ U)
    (i : Fin r) : ∃ j, (c i : Y.Q)⁻¹ * c' j ∈ B := by
  have o := Subgroup.isOpen_mono le o'
  obtain ⟨N, n, l⟩ := C.exists_Cr_subset_of_isOpen Y o' (one_mem _)
  have := C.normal_of_Cr n
  have := N.quotient_finite_of_isOpen n.1
  obtain ⟨y, m, b⟩ := SetLike.not_le_iff_exists.1 fun h : N ≤ B => ne (le_antisymm (fun y m => ((st y).1 m).1) fun y m => mem_of_pow_mem_of_St st m N.index_ne_zero_of_finite (h (N.pow_index_mem y)))
  by_contra! h
  obtain ⟨ψ, cψ, -, k1, k2⟩ := exists_finite_order_character_far_from_one st o (insert ⟨y, le (l m)⟩ (Finset.univ.image fun j => (c i)⁻¹ * Subgroup.inclusion le (c' j))) (by simpa using ⟨b, h⟩) one_pos
  simp only [Finset.forall_mem_insert, Finset.forall_mem_image, norm_pos_iff, sub_ne_zero] at k2
  have c2 := cψ.comp (continuous_inclusion le)
  have k3 : B'.subgroupOf U' ≤ (ψ.comp (Subgroup.inclusion le)).ker := fun z m => k1 (bb m)
  obtain ⟨_, a1, a2⟩ := cocycles_finite_and_stable_of_character o kb cψ k1
  obtain ⟨_, b1, b2⟩ := cocycles_finite_and_stable_of_character o' kb' c2 k3
  obtain ⟨A, a⟩ := exists_induced_cohomology_operator a2 a1
  obtain ⟨A', a'⟩ := exists_induced_cohomology_operator b2 b1
  obtain ⟨z, z1, z2, z3⟩ := (isCohomologyEigenvalue_iff_hasEigenvalue a).2 ((hasEigenvalue_iff_of_det_eq_prod (fun t => rt _ ψ A t (fun _ => rfl) cψ (fun e => k2.1 (by rw [e]; rfl)) k1 a) _).2 ⟨i, rfl⟩)
  obtain ⟨s, e⟩ := Submodule.mem_span_singleton.1 z3
  obtain ⟨j, q⟩ := (hasEigenvalue_iff_of_det_eq_prod (fun t => rt' _ _ A' t (fun _ => rfl) c2 (fun e => k2.1 (DFunLike.congr_fun e ⟨y, l m⟩)) k3 a') _).1 ((isCohomologyEigenvalue_iff_hasEigenvalue a').1 ⟨z ∘ Subgroup.inclusion le,
    mem_Zc_iff_continuous_cocycle.2 ⟨(mem_Zc_iff_continuous_cocycle.1 z1).1.comp (continuous_inclusion le), fun u v => (mem_Zc_iff_continuous_cocycle.1 z1).2 (Subgroup.inclusion le u) (Subgroup.inclusion le v)⟩, mt (mem_coboundaries_of_restrict_mem le z1 (v := ⟨y, l m⟩) (fun u => l (‹N.Normal›.conj_mem y m u)) k2.1) z2,
    Submodule.mem_span_singleton.2 ⟨s, congrArg (· ∘ Subgroup.inclusion le) e⟩⟩)
  exact k2.2 (Finset.mem_univ j) (by rw [map_mul, ← show ψ (c i) = ψ _ from q, ← map_mul, inv_mul_cancel, map_one])
end ProPGrothendieck.SO.A
