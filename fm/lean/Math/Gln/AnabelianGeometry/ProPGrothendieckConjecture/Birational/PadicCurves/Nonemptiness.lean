import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.RankOneValuationStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.AlgebraicCurves.Nonemptiness

noncomputable section
namespace ProPGrothendieck.Birational₂
open IntermediateField
theorem isAlgebraic_of_isGaloisOrFiniteTower (k : Type) [Field k] (n : ℕ) : ∀ (L : Type) [Field L], IsGaloisOrFiniteTower k n L → ∃ _ : Algebra k L, Algebra.IsAlgebraic k L := by
  induction n with
  | zero => rintro L _ ⟨_, _⟩; exact ⟨_, inferInstance⟩
  | succ n ih =>
    rintro L _ ⟨M, _, _, h, t⟩
    obtain ⟨_, _⟩ := ih M t
    have : Algebra.IsAlgebraic M L := by rcases h with _ | _ <;> infer_instance
    let _ : Algebra k L := ((algebraMap M L).comp (algebraMap k M)).toAlgebra
    have : IsScalarTower k M L := .of_algebraMap_eq fun _ => rfl
    exact ⟨_, Algebra.IsAlgebraic.trans k M L⟩
theorem exists_commutator_not_mem_nuS {l : ℕ} [Fact l.Prime] {L Ω : Type} [Field L] [CharZero L] [Algebra ℚ_[l] L] [Algebra.IsAlgebraic ℚ_[l] L] [Field Ω] [Algebra L Ω] [IsAlgClosed Ω] {t : Ω} {D} (cv : Cv L⟮t⟯ D) (tp : HyperbolicCurves.IsThreePointSet t D) (p : ℕ) (hp : p.Prime) :
    ∃ x y : Ge L⟮t⟯, x * y * x⁻¹ * y⁻¹ ∉ NuS L⟮t⟯ D {p} := by
  have := cv.2.2.2.1
  obtain ⟨z, hz⟩ := HyperbolicCurves.tripodPlaces_t l L Ω L⟮t⟯ D (nonempty_algebraicClosure_ringHom_of_isAlgClosed ℚ_[l] L _) cv.1 cv.2.1 cv.2.2.2.2 t D tp
  have := Fact.mk hp
  obtain ⟨P, _, _, hP, x, y, n⟩ := HigherDimensionalSources.exists_noncommutative_pGroup p
  obtain ⟨f, ⟨⟨f1, f2⟩, f3⟩, -⟩ := hz P ![x, y]
  obtain ⟨e, he⟩ := IsPGroup.iff_card.1 hP
  refine ⟨z 0, z 1, fun m => n ?_⟩
  have := Subgroup.mem_sInf.1 m f.ker ⟨inferInstance, f1, fun q hq d => (Nat.prime_dvd_prime_iff_eq hq hp).1 (hq.dvd_of_dvd_pow (n := e) (by
    rw [Subgroup.index_ker] at d
    exact he ▸ d.trans (Subgroup.card_subgroup_dvd_card _))), f2⟩
  rw [MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv, show f (z 0) = x from congrFun f3 0, show f (z 1) = y from congrFun f3 1] at this
  rwa [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at this
theorem thricePuncturedLineOverPadicTowers_holds : ThricePuncturedLineOverPadicTowers := fun p n _ L _ tw ncl => by
  obtain ⟨_, _⟩ := isAlgebraic_of_isGaloisOrFiniteTower _ n L tw
  have := charZero_of_injective_algebraMap (algebraMap ℚ_[p] L).injective
  obtain ⟨Ω, _, _, _, t, n, a⟩ := exists_isAlgClosed_algebraic_over_transcendental L
  obtain ⟨D, cv, tp⟩ := HyperbolicCurves.exists_cv_and_tp n
  have m := mem_adjoin_simple_self L t
  refine ⟨⟨⟨L, Ω, L⟮t⟯, cv.1, cv.2.1 ▸ one_ne_zero⟩, D, cv.2.2.2.2, cv.2.1, ncl, exists_commutator_not_mem_nuS (l := p) cv tp, t, {t},
    ⟨n, fun s _ => s.1.commutes ⟨t, m⟩, fun V v o => (HyperbolicCurves.valuation_mul_one_sub_eq_one_iff.1 ((tp.2 V v).1 o)).1⟩,
    ⟨(HyperbolicCurves.transcendental_inv_and_one_sub n).2.2, fun s _ => s.1.commutes ⟨_, sub_mem (one_mem _) m⟩, fun V v o => (HyperbolicCurves.valuation_mul_one_sub_eq_one_iff.1 ((tp.2 V v).1 o)).2⟩, by rw [Finset.coe_singleton],
    fun (x : Ω) h => isAlgebraic_algebraMap (⟨x, Algebra.subset_adjoin (Finset.mem_singleton.1 h)⟩ : Algebra.adjoin ℤ ({t} : Set Ω)), fun V v o => ?_⟩, ⟨.refl L⟩, t, rfl, tp⟩
  by_contra! h
  refine (tp.2 V v).2 (HyperbolicCurves.valuation_mul_one_sub_eq_one_iff.2 ⟨by simpa using h 0 isAlgebraic_zero, ?_⟩) o
  rw [← h 1 isAlgebraic_one, ← Valuation.map_neg, neg_sub]
end ProPGrothendieck.Birational₂
