import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.CocompactLattice
import Gln.ArtinConjecture.GaloisFields.Adeles.Unimodularity.Unitriangular
open NumberField MeasureTheory Topology Set Matrix
noncomputable section
namespace ArtinSoluble.X.A12.GlEx
open ArtinGalois.AdelicMeasuresSpectralDensities ArtinGaloisProofs.a12_unimod
variable {k : Type} [Field k] [NumberField k] {r : ℕ}

theorem discreteTopology_rationalPoints : DiscreteTopology (RationalGeneralLinear k r) := by
  have := disc k
  refine .of_continuous_injective (f := fun (g : RationalGeneralLinear k r) (i j : Fin r) =>
    (⟨g.1.val i j, by obtain ⟨_, a, rfl⟩ := g; exact ⟨a.val i j, rfl⟩⟩ : Set.range (algebraMap k (RamanujanSelberg.Ad k)))) ?_ ?_
  · exact continuous_pi fun i => continuous_pi fun j =>
      ((Units.continuous_val.comp continuous_subtype_val).matrix_elem i j).subtype_mk _
  · exact fun a b h => Subtype.ext (Units.ext (Matrix.ext fun i j => congrArg Subtype.val (congrFun₂ h i j)))

theorem row_red {R A : Type} [CommRing R] [CommRing A] (f : R →+* A) {C : Set A} (hC : ∀ x, ∃ q, f q + x ∈ C)
    {u : Matrix (Fin r) (Fin r) A} (h : u.BlockTriangular id) (h1 : ∀ i, u i i = 1) (i : Fin r) (m : ℕ) :
    ∃ q : Fin r → R, q i = 1 ∧ (∀ j < i, q j = 0) ∧ ∀ j, i < j → j.val < m → ∑ l, f (q l) * u l j ∈ C := by
  induction m with
  | zero => exact ⟨Pi.single i 1, by simp, fun j h => by simp [h.ne], by simp⟩
  | succ m ih =>
    obtain ⟨q, q1, q2, q3⟩ := ih
    by_cases hm : i.val < m ∧ m < r
    · obtain ⟨m, rfl⟩ : ∃ a : Fin r, a.val = m := ⟨⟨m, hm.2⟩, rfl⟩
      have im : i < m := hm.1
      obtain ⟨t, ht⟩ := hC (∑ l, f (q l) * u l m)
      refine ⟨fun l => (if l = m then t else 0) + q l, by simp [im.ne, q1],
        fun j h => by simp [(h.trans im).ne, q2 j h], fun j a b => ?_⟩
      simp only [map_add, add_mul, Finset.sum_add_distrib, apply_ite f, map_zero, ite_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rcases (show j = m ∨ j < m by omega) with rfl | c
      · rwa [h1, mul_one]
      · rw [h c, mul_zero, zero_add]; exact q3 j a c
    · exact ⟨q, q1, q2, fun j a b => q3 j a (by omega)⟩

theorem blockTriangular_of_adelicUnipotent (u : AdelicUpperUnipotent k r) : u.1.val.BlockTriangular id ∧ ∀ i, u.1.val i i = 1 := adelicUnitriangular_eq.le u.2

theorem isCompact_adelicUnipotent_box {C : Set (RamanujanSelberg.Ad k)} (hC : IsCompact C) : IsCompact {u : AdelicUpperUnipotent k r | ∀ i j, u.1.val i j ∈ C} := by
  have hK : IsCompact (C.matrix : Set (Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k))) := hC.matrix
  have h := ((Units.isClosedEmbedding_embedProduct (α := Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k))).comp
    (U_closed (k := k) (r := r)).isClosedEmbedding_subtypeVal).isCompact_preimage
    (hK.prod (hK.image (MulOpposite.continuous_op.comp continuous_id.matrix_adjugate)))
  refine Eq.mp (congrArg (IsCompact (X := AdelicUpperUnipotent k r)) ?_) h
  refine Set.ext fun u => ⟨fun h => h.1, fun h => ⟨h, u.1.val, h, congrArg MulOpposite.op ?_⟩⟩
  refine Units.eq_inv_of_mul_eq_one_left ((mul_adjugate _).trans ?_)
  rw [det_of_upperTriangular (blockTriangular_of_adelicUnipotent u).1]; simp [(blockTriangular_of_adelicUnipotent u).2]

theorem adelicUnipotent_cocompact : ∃ C : Set (AdelicUpperUnipotent k r), IsCompact C ∧ ∀ u, ∃ γ ∈ (RationalGeneralLinear k r).subgroupOf (AdelicUpperUnipotent k r), γ * u ∈ C := by
  obtain ⟨C, c1, c2⟩ := cocpt k
  refine ⟨_, isCompact_adelicUnipotent_box ((c1.insert 1).insert 0), fun u => ?_⟩
  choose q q1 q2 q3 using fun i => row_red _ c2 (blockTriangular_of_adelicUnipotent u).1 (blockTriangular_of_adelicUnipotent u).2 i r
  have hd : (of q).det ≠ 0 := by
    rw [det_of_upperTriangular (M := of q) fun i j h => q2 i j h]; simp [q1]
  let γ : AdelicUpperUnipotent k r := ⟨GeneralLinearGroup.map (algebraMap k _) (GeneralLinearGroup.mkOfDetNeZero _ hd), Subgroup.subset_closure
    ⟨fun i j h => (congrArg (algebraMap k (RamanujanSelberg.Ad k)) (q2 i j h)).trans (map_zero _),
      fun i => (congrArg (algebraMap k (RamanujanSelberg.Ad k)) (q1 i)).trans (map_one _)⟩⟩
  refine ⟨γ, ⟨_, rfl⟩, fun i j => ?_⟩
  rcases lt_trichotomy i j with h | rfl | h
  · exact .inr (.inr (q3 i j h j.2))
  · exact .inr (.inl ((blockTriangular_of_adelicUnipotent _).2 i))
  · exact .inl ((blockTriangular_of_adelicUnipotent _).1 h)

theorem exists_fix (ψ : AddChar (RamanujanSelberg.Ad k) Circle) (hc : Continuous ψ) (hn : ψ ≠ 1)
    (ht : ∀ a : k, ψ (algebraMap k _ a) = 1) (r : ℕ) : ∃ Z : Fix k r, Z.ψ = ψ := by
  have := lcG (k := k) (r := r)
  have := scG (k := k) (r := r)
  have := lcU (k := k) (r := r)
  have := discreteTopology_rationalPoints (k := k) (r := r)
  obtain ⟨μU, hU, DU, fdU, one⟩ := exists_covol ((RationalGeneralLinear k r).subgroupOf (AdelicUpperUnipotent k r))
    (DiscreteTopology.preimage_of_continuous_injective (RationalGeneralLinear k r : Set (RamanujanSelberg.G k r))
      (f := (Subtype.val : AdelicUpperUnipotent k r → _)) continuous_subtype_val Subtype.val_injective) adelicUnipotent_cocompact
  obtain ⟨D, hD⟩ := exists_fd (RationalGeneralLinear k r)
  exact ⟨⟨ψ, hc, hn, ht, μU, hU, DU, fdU, one, Measure.haar, inferInstance, D, hD _⟩, rfl⟩
end ArtinSoluble.X.A12.GlEx
