import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.KummerCocycle.UnitResidues
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.Statement

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.SecondMomentDistributions
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.ClassGroupPTorsion (GaM)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {M : Type} [Field M] [Algebra (RatFunc (Qb p)) M]
  [FiniteDimensional (RatFunc (Qb p)) M] [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M]
  {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F]

omit [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] in
theorem exists_open_normal_not_mem [CompactSpace F] [TotallyDisconnectedSpace F] {x : F} (hx : x ≠ 1) :
    ∃ N : Subgroup F, IsOpen (N : Set F) ∧ N.Normal ∧ x ∉ N := by
  obtain ⟨H, hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (isOpen_compl_singleton (x := x)) (Set.mem_compl_singleton_iff.mpr fun a => hx a.symm)
  exact ⟨H.toOpenSubgroup.toSubgroup, H.toOpenSubgroup.isOpen, H.isNormal', fun h => hH h rfl⟩

omit [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M]
  [IsScalarTower (Qb p) (RatFunc (Qb p)) M] in
theorem algebraMap_const_mem_of_comap_eq₂ (V : Place (Qb p) M) {O : ValuationSubring (AlgebraicClosure M)}
    (hO : O.comap (algebraMap M (AlgebraicClosure M)) = V.1) (c : Qb p) :
    algebraMap (Qb p) (AlgebraicClosure M) c ∈ O := by
  rw [IsScalarTower.algebraMap_apply (Qb p) M (AlgebraicClosure M), ← ValuationSubring.mem_comap, hO]
  exact V.2.1 c

theorem stabilisesValuationRing_pow {K L : Type} [Field K] [Field L] [Algebra K L] {O : ValuationSubring L} {σ : L ≃ₐ[K] L}
    (h : stabilisesValuationRing O σ) (n : ℕ) : stabilisesValuationRing O (σ ^ n) := by
  induction n with
  | zero => intro z; rfl
  | succ k ih => rw [pow_succ]; exact stabilisesValuationRing_mul ih h

omit [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] in
theorem exists_valuation_pow_eq_uniformiser (hP : ProP p F) (π : GaM M →* F) (hc : Continuous π) (hs : Function.Surjective π)
    (V : Place (Qb p) M) {O : ValuationSubring (AlgebraicClosure M)}
    (hO : O.comap (algebraMap M (AlgebraicClosure M)) = V.1) {t : M} (ht : IsUnif V t) {γ : GaM M}
    (hγ : stabilisesValuationRing O γ) (m : ℕ) {N : Subgroup F} (hNo : IsOpen (N : Set F)) (hNn : N.Normal)
    (hγN : π γ ^ (p ^ m) ∉ N) :
    ∃ r : AlgebraicClosure M, r ≠ 0 ∧ (∀ δ : GaM M, π δ = 1 → δ r = r) ∧
      O.valuation r ^ (p ^ m) = O.valuation (algebraMap M (AlgebraicClosure M) t) := by
  have := charZero_of_algebra_padicClosure p (M := M)
  have := isGalois_algebraicClosure_of_padicClosure p (M := M)
  set H : Subgroup (GaM M) := N.comap π
  have hHo : IsOpen (H : Set (GaM M)) := hNo.preimage hc
  have hHn : H.Normal := hNn.comap π
  have hHc : IsClosed (H : Set (GaM M)) := H.isClosed_of_isOpen hHo
  set L := IntermediateField.fixedField H
  have hLH : L.fixingSubgroup = H := InfiniteGalois.fixingSubgroup_fixedField ⟨H, hHc⟩
  have hfd : FiniteDimensional M L := (InfiniteGalois.isOpen_iff_finite L).1 (by rw [hLH]; exact hHo)
  have hgal : IsGalois M L := (InfiniteGalois.normal_iff_isGalois L).1 (by rw [hLH]; exact hHn)
  obtain ⟨sL, e, hsL, hsL0, -, hediv, hv, -, -, hact, htriv, -⟩ := stabiliser_action_finite_level hO ht L
  have hrank : Module.finrank M L = N.index := by
    rw [IntermediateField.finrank_eq_fixingSubgroup_index, hLH, Subgroup.index_comap_of_surjective _ hs]
  obtain ⟨b, hb⟩ := hP N hNo hNn
  rw [hrank, hb] at hediv
  obtain ⟨a, -, rfl⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).1 hediv
  have hk := algebraMap_const_mem_of_comap_eq₂ V hO
  obtain ⟨c, hce, hcs⟩ := hact γ hγ
  have h1 := acts_npow hk hγ hsL0 hcs (p ^ a)
  rw [hce] at h1
  have h2 := htriv (γ ^ p ^ a) (stabilisesValuationRing_pow hγ _) h1
  have h3 : γ ^ p ^ a ∈ H := by
    rw [← hLH]
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => h2 x hx
  have h4 : π γ ^ p ^ a ∈ N := by
    have : π (γ ^ p ^ a) ∈ N := h3
    rwa [map_pow] at this
  have hma : m < a := by
    by_contra hle
    have hle := not_lt.mp hle
    apply hγN
    have : p ^ m = p ^ a * p ^ (m - a) := by rw [← pow_add]; congr 1; omega
    rw [this, pow_mul]
    exact N.pow_mem h4 _
  refine ⟨sL ^ p ^ (a - m), pow_ne_zero _ hsL0, fun δ hδ => ?_, ?_⟩
  · have hδH : δ ∈ H := by
      show π δ ∈ N
      rw [hδ]
      exact N.one_mem
    rw [map_pow, (IntermediateField.mem_fixedField_iff _ _).1 hsL δ hδH]
  · rw [hv, map_pow, ← pow_mul, ← pow_add, Nat.sub_add_cancel hma.le]

end
end AbsoluteGrothendieck.MarkedGraphOfGroups
