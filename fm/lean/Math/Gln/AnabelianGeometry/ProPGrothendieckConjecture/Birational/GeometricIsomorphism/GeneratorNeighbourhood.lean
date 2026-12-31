import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.LineAutomorphismStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.TripodGaloisAction.Reflection

noncomputable section
namespace ProPGrothendieck.Birational₂
open IntermediateField Topology
theorem exists_finset_fixing_iff_mem_galoisGroup (X : Fd) : ∃ S : Finset X.Ω, (∃ x ∈ S, Transcendental X.kb x) ∧ ∀ φ : X.Ω ≃ₐ[X.kb] X.Ω, (∀ x ∈ S, φ x = x) ↔ ∃ g : X.G, ∀ x, φ x = g x := by
  obtain ⟨S, e⟩ := X.fg
  refine ⟨S, by_contra fun o => X.tr ?_, fun φ => ⟨fun h => ⟨AlgEquiv.ofRingEquiv (f := φ.toRingEquiv) fun a => ?_, fun _ => rfl⟩, fun ⟨g, h⟩ x m => (h x).trans (g.commutes ⟨x, e.le (subset_adjoin _ _ m)⟩)⟩⟩
  · have := (isAlgebraic_adjoin_iff_isAlgebraic X.L X.Ω).2 fun x (m : x ∈ (S : Set X.Ω)) => IsAlgebraic.restrictScalars X.L (S := X.kb) (not_not.1 fun n => o ⟨x, m, n⟩)
    rw [← e]
    exact trdeg_eq_zero
  · exact DFunLike.congr_fun (algHom_ext_of_eq_adjoin X.L e.symm (φ₁ := (φ.restrictScalars X.L).toAlgHom.comp X.F.val) (φ₂ := X.F.val) fun x m => h x m) a
theorem trdeg_eq_one_of_dim_eq_one (X : Fd) (h : X.d = 1) : Algebra.trdeg X.kb X.Ω = 1 := by
  have a := trdeg_add_eq X.L X.F (A := X.Ω)
  rw [← trdeg_add_eq X.L X.kb (A := X.Ω), trdeg_eq_zero (R := X.F), add_zero, trdeg_eq_zero (A := X.kb), zero_add] at a
  exact a.symm.trans h
theorem exists_finset_fixing_subset_nhds_one (X : Fd) {U : Set X.G} (h : U ∈ 𝓝 1) : ∃ S : Finset X.Ω, ∀ g : X.G, (∀ x ∈ S, g x = x) → g ∈ U := by
  classical
  obtain ⟨E, _, e⟩ := (krullTopology_mem_nhds_one_iff X.F X.Ω U).1 h
  let b := Module.finBasis X.F E
  refine ⟨Finset.univ.image fun i => (b i).1, fun g u => e ((E.mem_fixingSubgroup_iff g).2 fun x m => ?_)⟩
  exact DFunLike.congr_fun (b.ext (f₁ := (g.toAlgHom.comp E.val).toLinearMap) (f₂ := E.val.toLinearMap) fun i => u _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))) ⟨x, m⟩
theorem t1d_of (ae : ExtendsToAutomorphismGroups) (lu : FiniteSetStabilizerStatement) (mo : GeneratorStabilizerMatching) : T1d := by
  classical
  intro X Y α p q k d d'
  obtain ⟨A, hA⟩ := ae X Y α p q k
  have : IsAlgClosed X.kb := IsAlgClosure.isAlgClosed X.L
  have : IsAlgClosed Y.kb := IsAlgClosure.isAlgClosed Y.L
  have : CharZero X.kb := charZero_of_injective_algebraMap (algebraMap X.L _).injective
  have : CharZero Y.kb := charZero_of_injective_algebraMap (algebraMap Y.L _).injective
  obtain ⟨S, a, b⟩ := exists_finset_fixing_iff_mem_galoisGroup X
  obtain ⟨S', a', b'⟩ := exists_finset_fixing_iff_mem_galoisGroup Y
  obtain ⟨t, -, t', -, h, h', e⟩ := lu _ _ _ _ A (trdeg_eq_one_of_dim_eq_one X d) (trdeg_eq_one_of_dim_eq_one Y d') S S' a a' fun φ => by
    rw [b, b', α.surjective.exists]
    exact exists_congr fun g => (hA g φ).1
  obtain ⟨τ, s, -, c⟩ := mo _ _ _ _ A (trdeg_eq_one_of_dim_eq_one X d) (trdeg_eq_one_of_dim_eq_one Y d') t t' h h' e
  obtain ⟨T, hT⟩ := exists_finset_fixing_subset_nhds_one X (U := α ⁻¹' MulAction.stabilizer Y.G s) (((stabilizer_isOpen_of_isIntegral s).preimage α.continuous).mem_nhds (by simp))
  refine ⟨τ, insert t T, fun g u x y v => ?_⟩
  have g1 := u t (Finset.mem_insert_self _ _)
  have g2 : α g s = s := hT g fun x m => u x (Finset.mem_insert_of_mem m)
  obtain ⟨φ, w⟩ := HyperbolicCurves.exists_algEquiv_map_transcendental_eq (trdeg_eq_one_of_dim_eq_one X d) h (u := t + algebraMap X.kb _ x) fun o => h (by simpa using o.sub (isAlgebraic_algebraMap x))
  let ψ : X.Ω ≃ₐ[X.kb] X.Ω := AlgEquiv.ofRingEquiv (f := g.symm.toRingEquiv.trans (φ.toRingEquiv.trans g.toRingEquiv)) fun z =>
    (congrArg g (φ.commutes ⟨g.symm z, mem_algebraicClosure_iff.2 ((mem_algebraicClosure_iff.1 z.2).algHom (g.symm.restrictScalars X.L).toAlgHom)⟩)).trans (g.apply_symm_apply _)
  have r (z) : ψ (g z) = g (φ z) := congrArg (fun z => g (φ z)) (g.symm_apply_apply z)
  have r1 := r t
  rw [w, map_add, g1] at r1
  have r2 := (hA g φ).2 ψ r s
  rw [g2, c φ x w, c ψ y (r1.trans (congrArg (t + ·) v.symm)), map_add, g2] at r2
  exact add_left_cancel r2
end ProPGrothendieck.Birational₂
