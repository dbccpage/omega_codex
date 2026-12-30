import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Reduction.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Basic
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part34
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part24.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.InertiaAndFiniteOrbits.InertiaCharacter
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.InertiaAndFiniteOrbits.ExtensionByZero
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.Statements

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.K
open Filter Topology Function AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal ProPGrothendieck.MotivicMarkedExtensions.W
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open ProPGrothendieck.SurfaceGroupOuterActions.K (HasWeightsZeroOneAlong)
variable {p : ℕ} [Fact p.Prime] {K κ : Type} [Field K] [Field κ] [Algebra K κ] (Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p) {E' : Type} [Group E'] [TopologicalSpace E'] [Pf E'] {jq : Y.Q →* E'} {πq : E' →* (κ ≃ₐ[K] κ)} {k' : E' →* MulAut Y.Q}
theorem exists_multiplier_actsOnSecondHomologyBy [IsAlgClosure K κ] (x : IsGaloisExtensionByGroup jq πq) (hk : ∀ e q, jq (k' e q) = e * jq q * e⁻¹) : ∃ μ : (κ ≃ₐ[K] κ) →* ℤ_[p]ˣ, Continuous μ ∧ ∀ e, NodalSurfaceGroup.ActsOnSecondHomologyBy p (tp Y.a) (tp Y.b) (k' e) ((μ (πq e) : ℤ_[p]ˣ) : ℤ_[p]) := by
  let Z : SurfaceActionWeightCriterion.Ac Y := { E := E', j := jq, κ := k', pr := 1, con := ⟨x.1, x.2.1, continuous_const⟩, inn := fun e q => ⟨hk e q, rfl⟩ }
  obtain ⟨χ, cχ, hχ⟩ : ∃ χ : E' →* ℤ_[p]ˣ, Continuous χ ∧ ∀ e (u : ℤ_[p]ˣ), NodalSurfaceGroup.ActsOnSecondHomologyBy p (tp Y.a) (tp Y.b) (k' e) u ↔ χ e = u := MarkedSurfaceGroups.hi_z Z
  have tr : πq.ker ≤ χ.ker := fun e h => by
    obtain ⟨q, rfl⟩ := x.2.2.2.2.le h
    refine (hχ (jq q) 1).1 ?_
    have := SurfaceActionWeightCriterion.h2_j_mul (Z := Z) q (1 : E') (fun l l' _ _ => by simp)
    simpa [SurfaceActionWeightCriterion.Ac.H2, Z] using this
  have e : ∀ e, πq.liftOfSurjective x.2.2.2.1 ⟨χ, tr⟩ (πq e) = χ e := fun e => MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ e
  exact ⟨_, (x.2.2.1.isClosedMap.isQuotientMap x.2.2.1 x.2.2.2.1).continuous_iff.2 (cχ.congr fun y => (e y).symm), fun y => (hχ y _).2 (e y).symm⟩
theorem placeWeight_hi [NumberField K] [IsAlgClosure K κ] {P E : Type} [Group P] [TopologicalSpace P] [Pf P] [Group E] [TopologicalSpace E] [Pf E] {j : P →* E} {π : E →* (κ ≃ₐ[K] κ)} (xt : IsGaloisExtensionByGroup j π) (x : IsGaloisExtensionByGroup jq πq)
    (hk : ∀ e q, jq (k' e q) = e * jq q * e⁻¹) {r : P →* Y.Q} {φ : E →* E'} (up : ProfiniteSurfaceGroupLocal.Up p ⊤ (r.comp (Subgroup.subtype ⊤))) (φc : Continuous φ) (φs : Surjective φ) (fj : ∀ y, φ (j y) = jq (r y)) (fp : ∀ e, πq (φ e) = π e)
    (W : ∀ ι (N : Subgroup (E × padicAbsGaloisGroup p)) (k : N →* MulAut P), ↑N = MotivicMarkedExtensions.PairsOverPlace (p := p) π ι → (∀ z d, j (k z d) = z.1.1 * j d * z.1.1⁻¹) → HasWeightsZeroOneAlong p (k ·) (·.1.2) Set.univ)
    {μ : (κ ≃ₐ[K] κ) →* ℤ_[p]ˣ} (h2 : ∀ e, NodalSurfaceGroup.ActsOnSecondHomologyBy p (tp Y.a) (tp Y.b) (k' e) ((μ (πq e) : ℤ_[p]ˣ) : ℤ_[p])) : MotivicMarkedExtensions.X.IsTrivialOrChiOnInertia μ := by
  intro ι
  have := IsAlgClosure.isAlgClosed K (K := κ)
  have : CharZero κ := ι.charZero
  obtain ⟨κa, k1, -⟩ := k_act xt
  let N := pairsOverEmbedding π ι
  have : CompactSpace N := isCompact_iff_compactSpace.1 (isClosed_pairsOverEmbedding ι xt.2.2.1).isCompact
  let N' := pairsOverEmbedding πq ι
  have : CompactSpace N' := isCompact_iff_compactSpace.1 (isClosed_pairsOverEmbedding ι x.2.2.1).isCompact
  have : Pf N' := {}
  let j' : Y.Q →* N' := ((MonoidHom.inl _ _).comp jq).codRestrict _ fun q y => congrArg (fun s : κ ≃ₐ[K] κ => ι (s y)) (x.2.2.2.2.ge ⟨q, rfl⟩ : πq (jq q) = 1)
  let κ' : N' →* MulAut Y.Q := k'.comp ((MonoidHom.fst _ _).comp N'.subtype)
  let r' : N' →* padicAbsGaloisGroup p := (MonoidHom.snd _ _).comp N'.subtype
  have kr : ∀ z, r' z = 1 → z ∈ j'.range := fun z o => (x.2.2.2.2.le (AlgEquiv.ext fun y => ι.injective ((z.2 y).trans (DFunLike.congr_fun o _)) : πq z.1.1 = 1)).imp fun q e => Subtype.ext (Prod.ext e (Eq.symm o))
  have ax : IsFiniteIndexLocalAction j' κ' r' := ⟨Y.odd, fun U o _ => Y.pro ⟨U, o⟩, (x.1.prodMk continuous_const).subtype_mk _, fun a b e => x.2.1 (congrArg (·.1.1) e), continuous_snd.comp continuous_subtype_val,
    by rw [MonoidHom.range_comp, Subgroup.range_subtype]; exact isOpen_snd_image_pairsOverEmbedding ι x.2.2.2.1, rfl, fun e q => Subtype.ext (Prod.ext (hk e.1.1 q) (show 1 = e.1.2 * 1 * e.1.2⁻¹ by simp)), .of_forall kr, fun e o => ⟨0, by simpa using kr e o⟩⟩
  let kN : N →* MulAut P := κa.comp ((MonoidHom.fst _ _).comp N.subtype)
  have W0 := W ι N kN rfl (fun z => k1 _)
  let t : (⊤ : OpenSubgroup N) →* N' := (((φ.prodMap (.id _)).comp N.subtype).comp (⊤ : OpenSubgroup N).toSubgroup.subtype).codRestrict _ fun z y => by
    show ι (πq (φ z.1.1.1) y) = z.1.1.2 (ι y)
    rw [fp]; exact z.1.2 y
  have ct : Continuous t := (((φc.prodMap continuous_id).comp continuous_subtype_val).comp continuous_subtype_val).subtype_mk _
  have st : Surjective t := fun y => (φs y.1.1).elim fun e w => ⟨⟨⟨(e, y.1.2), fun c => by rw [← fp, w]; exact y.2 c⟩, trivial⟩, Subtype.ext (Prod.ext w rfl)⟩
  have kk : ∀ (e : E) u, r (κa e u) = k' (φ e) (r u) := fun e u => x.2.1 (by rw [← fj, k1, map_mul, map_mul, map_inv, fj, hk])
  have wg : HasWeightsZeroOneAlong p (κ' ·) r' Set.univ := MarkedSurfaceGroups.weights_level_of_weights (N := ⊤) (q := r.comp (Subgroup.subtype ⊤)) (R := ⊤) (m := t) (κ := kN) (κ₁ := κ') (r := (·.1.2)) (S := Set.univ) isOpen_univ up ct st (fun _ _ _ => trivial)
    (fun e u v h => (congrArg r h).trans (kk _ _)) (fun _ => rfl) (fun _ => Iff.rfl) W0
  obtain ⟨m, m1, ev⟩ := MotivicMarkedExtensions.X.eventually_eq_cyclotomicChar_pow_of_closed ax wg (fun e => μ (πq e.1.1)) (.of_forall fun e => h2 e.1.1)
  refine ⟨m, m1, ?_⟩
  let N₀ := pairsOverEmbedding (MonoidHom.id (κ ≃ₐ[K] κ)) ι
  let Φ : N' →* N₀ := ((πq.prodMap (MonoidHom.id _)).comp N'.subtype).codRestrict N₀ fun z y => z.2 y
  have cΦ : Continuous Φ := ((x.2.2.1.comp (continuous_fst.comp continuous_subtype_val)).prodMk (continuous_snd.comp continuous_subtype_val)).subtype_mk _
  have sΦ : Surjective Φ := fun z => (x.2.2.2.1 z.1.1).elim fun e h => ⟨⟨(e, z.1.2), fun y => (congrArg (fun s : κ ≃ₐ[K] κ => ι (s y)) h).trans (z.2 y)⟩, Subtype.ext (Prod.ext h rfl)⟩
  have oΦ : IsOpenMap Φ := (MonoidHom.isOpenQuotientMap_of_isQuotientMap (cΦ.isClosedMap.isQuotientMap cΦ sΦ)).isOpenMap
  have E₀ := oΦ.image_mem_nhds ev
  rw [map_one, nhds_subtype_eq_comap] at E₀
  obtain ⟨s, ht, hs⟩ := mem_comap.1 E₀
  refine mem_of_superset ht fun z hz mz hH => ?_
  obtain ⟨e, he, ee⟩ := hs (show (⟨z, mz⟩ : N₀) ∈ Subtype.val ⁻¹' s from hz)
  have e1 : πq e.1.1 = z.1 := congrArg (·.1.1) ee
  have e2 : e.1.2 = z.2 := congrArg (·.1.2) ee
  have q : μ (πq e.1.1) = padicCyclotomicChar (r' e) ^ m := he (show e.1.2 ∈ padicInertiaSubgroup p from e2 ▸ hH)
  have ch : cy p K κ (πq e.1.1) = padicCyclotomicChar (r' e) := (CurvesBelowTowersStatements.chi_eq p ι (MulSemiringAction.toRingAut _ κ (πq e.1.1)) e.1.2.toRingEquiv fun y => e.2 y).symm
  rw [← e1, ch]
  exact q
end ProPGrothendieck.MotivicMarkedExtensions.T1.K
