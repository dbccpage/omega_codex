import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.WeightEigenvalue
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.GeometricGroupComparison

noncomputable section
namespace ProPGrothendieck.MarkedLine
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.CurveSurfaceGroup IntermediateField
open AbsoluteGrothendieck.L0 (Qb)

theorem wt_main : NoWeightAboveOne := by
  classical
  intro p _ hp K Ω _ _ _ _ _ _ F D _ ⟨⟨t, ht⟩, hd, _, ha, _⟩ _ j l hl h
  let _ : Algebra ℚ_[p] Ω := ((algebraMap K Ω).comp (algebraMap ℚ_[p] K)).toAlgebra
  have : IsScalarTower ℚ_[p] K Ω := .of_algebraMap_eq fun _ => rfl
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap ℚ_[p] Ω).injective
  let ι : Qb p →ₐ[ℚ_[p]] Ω := IsAlgClosed.lift
  let _ : Algebra (Qb p) Ω := ι.toRingHom.toAlgebra
  have : IsScalarTower ℚ_[p] (Qb p) Ω := .of_algebraMap_eq fun c => (ι.commutes c).symm
  have r1 : ∀ z, IsAlgebraic (Qb p) z → z ∈ (algebraMap (Qb p) Ω).range := fun z hz =>
    minpoly.mem_range_of_degree_eq_one _ z (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible hz.isIntegral))
  have r2 : ∀ z, IsAlgebraic K z → z ∈ (algebraMap (Qb p) Ω).range := fun z hz => r1 z ((hz.restrictScalars ℚ_[p]).tower_top _)
  have r3 : ∀ c, IsAlgebraic K (algebraMap (Qb p) Ω c) := fun c =>
    ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ_[p]) c).algebraMap (A := Ω)).tower_top K
  have sub : ∀ (k : Type) [Field k] [Algebra k Ω] (S : Set Ω), (∀ c, IsAlgebraic K (algebraMap k Ω c)) →
      ∀ z ∈ adjoin k S, z ∈ adjoin (Qb p) S := fun k _ _ S hk =>
    Subfield.closure_mono (Set.union_subset_union_left _ (by rintro _ ⟨c, rfl⟩; exact r2 _ (hk c)))
  obtain ⟨x, hxF, hx, hxa⟩ := exists_transcendental_over_algebraicClosure F hd
  let M := adjoin (Qb p) (t : Set Ω)
  have hF : ∀ z ∈ F, z ∈ M := fun z hz => sub K _ isAlgebraic_algebraMap z (ht ▸ hz)
  have : Algebra.IsAlgebraic (Qb p)⟮x⟯ Ω := isAlgebraic_intermediateField_of_algebraMap_mem (A := (algebraicClosure K Ω)⟮x⟯) _ fun a =>
    sub _ _ (fun c => mem_algebraicClosure_iff.1 c.2) _ a.2
  obtain ⟨_, _, _, _, -⟩ := exists_genus_of_adjoin_finset x (fun e => by
    obtain ⟨c, rfl⟩ := r1 x e
    exact hx ((r3 c).tower_top _)) t M rfl (hF x hxF)
  have hb : Algebra.IsAlgebraic M Ω := isAlgebraic_intermediateField_of_algebraMap_mem (A := F) _ fun a => hF _ a.2
  have : IsAlgClosure M Ω := ⟨inferInstance, hb⟩
  let Ψ := IsAlgClosure.equiv M (AlgebraicClosure M) Ω
  let ψ : (Ω ≃ₐ[M] Ω) →* Ge F := MonoidHom.mk' (fun γ => ⟨{ γ.toRingEquiv with commutes' := fun z => γ.commutes ⟨z, hF z z.2⟩ },
    (_root_.mem_fixingSubgroup_iff _).2 fun z hz => by
      obtain ⟨c, rfl⟩ := r2 z hz
      exact γ.commutes (algebraMap (Qb p) M c)⟩) fun _ _ => rfl
  have hψ : Continuous ψ := continuous_induced_rng.2 (continuous_galois_monoidHom_of_apply_eq ((Ge F).subtype.comp ψ) fun _ _ => rfl)
  have fix : ∀ (k : Type) [Field k] [Algebra k Ω] (T : Ω →+* Ω), (∀ c, T (algebraMap k Ω c) = algebraMap k Ω c) →
      (∀ z ∈ t, T z = z) → ∀ z ∈ adjoin k (t : Set Ω), T z = z := fun k _ _ T h1 h2 =>
    (Subfield.closure_le (t := T.eqLocusField (RingHom.id Ω))).2 (Set.union_subset (by rintro _ ⟨c, rfl⟩; exact h1 c) h2)
  let b := Module.finBasis ℚ_[p] K
  have key := wt_core (B := (t ∪ Finset.univ.image fun i => algebraMap K Ω (b i)).image Ψ.symm) (j := j)
    (l := l.comp (ψ.comp (AlgEquiv.autCongr Ψ).toMonoidHom)) hp (hl.comp (hψ.comp (continuous_autCongr₂ Ψ))) fun σ T h1 h2 γ γ' h3 => by
    let T' : Ω ≃+* Ω := (Ψ.symm.toRingEquiv.trans T).trans Ψ.toRingEquiv
    have a1 : ∀ c, T' (algebraMap (Qb p) Ω c) = algebraMap (Qb p) Ω (σ c) := fun c => by
      change Ψ (T (Ψ.symm (algebraMap M Ω (algebraMap (Qb p) M c)))) = _
      rw [Ψ.symm.commutes, h1, Ψ.commutes]; rfl
    have a2 : ∀ z ∈ t ∪ Finset.univ.image fun i => algebraMap K Ω (b i), T' z = z := fun z hz => by
      change Ψ (T (Ψ.symm z)) = z
      rw [h2 _ (Finset.mem_image_of_mem _ hz), Ψ.apply_symm_apply]
    have a3 : ∀ c, T' (algebraMap K Ω c) = algebraMap K Ω c := fun c => by
      rw [← b.sum_repr c, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def, map_mul, map_mul, a2 (algebraMap K Ω (b i)) (by simp), ← IsScalarTower.algebraMap_apply,
        IsScalarTower.algebraMap_apply ℚ_[p] (Qb p) Ω, a1, σ.commutes]
    let s : Ω ≃ₐ[F] Ω := { T' with commutes' := fun z => fix K T' a3 (fun z hz => a2 z (Finset.mem_union_left _ hz)) z (ht ▸ z.2) }
    refine (h s (ψ (AlgEquiv.autCongr Ψ γ)) _ (eq_mul_inv_of_mul_eq (AlgEquiv.ext fun z => ?_))).trans ?_
    · change Ψ (γ' (Ψ.symm (Ψ (T (Ψ.symm z))))) = Ψ (T (Ψ.symm (Ψ (γ (Ψ.symm z)))))
      rw [Ψ.symm_apply_apply, Ψ.symm_apply_apply, h3]
    · rw [ck, CurvesBelowTowersStatements.chi_eq p (algebraMap (Qb p) Ω) σ.toRingEquiv s.toRingEquiv fun c => (a1 c).symm]
      rfl
  ext1 u
  let γ : Ω ≃ₐ[M] Ω := { u.1.toRingEquiv with commutes' := fun z => fix (Qb p) u.1.toRingEquiv (fun c =>
    (_root_.mem_fixingSubgroup_iff _).1 u.2 _ (r3 c)) (fun z hz => u.1.commutes ⟨z, ht ▸ subset_adjoin K _ hz⟩) z z.2 }
  obtain ⟨δ, hδ⟩ := (AlgEquiv.autCongr Ψ).surjective γ
  have e : l (ψ (AlgEquiv.autCongr Ψ δ)) = 1 := DFunLike.congr_fun key δ
  rw [hδ] at e
  exact e
end ProPGrothendieck.MarkedLine
