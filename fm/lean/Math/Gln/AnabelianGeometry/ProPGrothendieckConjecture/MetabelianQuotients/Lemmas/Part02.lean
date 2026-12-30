import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MetabelianQuotients.Statements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MetabelianQuotients.Lemmas.Part01
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.WeightOneForms.CoordinateChange
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.ComponentSums.Specialisation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Assembly.GroupAction

noncomputable section
namespace ProPGrothendieck.MetabelianQuotients
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ClassGroupPTorsion IntermediateField
open AbsoluteGrothendieck.L0 (Qb chi form GaussField₂)

theorem mem_valuationSubring_algebraicClosure_of_base {M : Type} [Field M] (O : ValuationSubring (AlgebraicClosure M))
    (h : ∀ m : M, algebraMap M _ m ∈ O) (z : AlgebraicClosure M) : z ∈ O := by
  obtain ⟨P, hP, hz⟩ := (Algebra.IsIntegral.isIntegral (R := M) z)
  let φ : M →+* O := (algebraMap M (AlgebraicClosure M)).codRestrict O h
  have hi : IsIntegral O z := ⟨P.map φ, hP.map φ, by rw [Polynomial.eval₂_map]; exact hz⟩
  obtain ⟨y, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (R := O) (K := AlgebraicClosure M)).1 hi
  exact y.2

theorem isAlgebraicOverSubfield_of_genOver₂ {CC : Type} [NormedField CC] {K L : Subfield CC} {x : CC} {F : Polynomial CC}
    (hL : GaussFieldAbelConverse.GenOver K L x F) {s : CC} (hs : s ∈ L) : isAlgebraicOverSubfield K s := by
  obtain ⟨h1, h2, h3, -, rfl⟩ := hL
  have hx : IsAlgebraic K x := AbsoluteGrothendieck.TowerFormsPoints.ComponentSums.isAlgebraicOverSubfield_iff_isAlgebraic.1 ⟨F, h1.ne_zero, fun n => (h2 n).1, h3⟩
  have hle : Subfield.closure ((K : Set CC) ∪ {x}) ≤ (algebraicClosure K CC).toSubfield := by
    rw [Subfield.closure_le]
    rintro y (hy | rfl)
    · exact (algebraicClosure K CC).algebraMap_mem ⟨y, hy⟩
    · exact mem_algebraicClosure_iff.2 hx
  exact AbsoluteGrothendieck.TowerFormsPoints.ComponentSums.isAlgebraicOverSubfield_iff_isAlgebraic.2 (mem_algebraicClosure_iff.1 (hle hs))

variable {p : ℕ} [Fact p.Prime]
  {M : Type} [Field M] [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M] [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M]
  {M' : Type} [Field M'] [Algebra (Qb p) M']

theorem exists_fixesMaxProPUnramifiedOutside_map (f : M' →ₐ[Qb p] M) (Θ : AlgebraicClosure M' ≃+* AlgebraicClosure M) (t : GaM M →* GaM M')
    (hf : ∀ z, Θ (algebraMap M' _ z) = algebraMap M _ (f z)) (ht : ∀ γ z, Θ (t γ z) = γ (Θ z)) (hk : Continuous t)
    (S' : Finset (Place (Qb p) M')) : ∃ S : Finset (Place (Qb p) M), ∀ γ, FixesMaxProPUnramifiedOutside p S γ → FixesMaxProPUnramifiedOutside p S' (t γ) := by
  have hz : ∀ W : Place (Qb p) M', ∃ z, z ∉ W.1 := fun W => by
    by_contra hc
    push Not at hc
    exact W.2.2 (eq_top_iff.2 fun z _ => hc z)
  choose z hz using hz
  have hfin : (⋃ W ∈ (S' : Set (Place (Qb p) M')), {V : Place (Qb p) M | f (z W) ∉ V.1}).Finite :=
    S'.finite_toSet.biUnion fun W _ => FunctionFieldAdelesRiemannRoch.finite_setOf_poles₂ _
  refine ⟨hfin.toFinset, fun γ hγ N hN hNo hi hU => ?_⟩
  refine hγ (N.comap t) (hN.comap _) (hNo.preimage hk) ?_ fun V O hV hO δ hδ => ?_
  · obtain ⟨e, he⟩ := hi
    have hd : (N.comap t).index ∣ p ^ e := by
      rw [Subgroup.index_comap, ← he]
      exact Subgroup.relIndex_dvd_index_of_normal _ _
    obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow Fact.out).1 hd
    exact ⟨i, hi⟩
  have key : ∀ y : M', Θ (algebraMap M' _ y) ∈ O ↔ f y ∈ V.1 := fun y => by
    rw [hf, ← hO]
    rfl
  let W : Place (Qb p) M' := ⟨V.1.comap (f : M' →+* M), fun r => by
    show f _ ∈ V.1
    rw [f.commutes]
    exact V.2.1 _, fun h => V.2.2 (by
      refine eq_top_iff.2 fun y _ => ?_
      have h1 := mem_valuationSubring_algebraicClosure_of_base (O.comap Θ.toRingHom) (fun m => (key m).2 (by
        have h' : m ∈ V.1.comap (f : M' →+* M) := by rw [h]; exact ValuationSubring.mem_top m
        exact h')) (Θ.symm (algebraMap M _ y))
      have h2 : Θ (Θ.symm (algebraMap M _ y)) ∈ O := h1
      rw [Θ.apply_symm_apply] at h2
      rw [← hO]
      exact h2)⟩
  refine hU W (O.comap Θ.toRingHom) (fun hW => hV ?_) ?_ (t δ) fun y => ?_
  · rw [Set.Finite.mem_toFinset]
    exact Set.mem_biUnion hW (hz W)
  · ext y
    exact key y
  · show Θ y ∈ O ↔ Θ (t δ y) ∈ O
    rw [ht]
    exact hδ _

theorem fn_of : padicFunctionFieldFirstProperty → padicFunctionFieldSecondProperty := by
  intro hPN p _ M _ _ _ _ _ M' _ _ _ _ _ f Θ t0 hf ht h c P
  have hq : ∀ s : Qb p, Θ (algebraMap (Qb p) _ s) = algebraMap (Qb p) _ s := fun s => by
    rw [IsScalarTower.algebraMap_apply (Qb p) M' (AlgebraicClosure M'), hf, f.commutes,
      ← IsScalarTower.algebraMap_apply]
  let t : GaM M →* GaM M' := MonoidHom.mk' t0 fun γ δ => AlgEquiv.ext fun z => Θ.injective (by
    rw [ht, AlgEquiv.mul_apply, AlgEquiv.mul_apply, ht, ht])
  have hk : Continuous t := CurveSurfaceGroup.continuous_algEquiv_of_eventually_eq _ fun x z => by
    refine Filter.mem_of_superset ((CurveSurfaceGroup.isOpen_setOf_algEquiv_apply_eq (Θ z) (x (Θ z))).mem_nhds rfl) fun y hy => Θ.injective ?_
    show Θ (t0 y z) = Θ (t0 x z)
    rw [ht, ht, show y (Θ z) = x (Θ z) from hy]
  refine ⟨fun S' ⟨c1, c2, B, c3⟩ => ?_, fun g hg => ?_⟩
  · classical
    obtain ⟨S, hS⟩ := exists_fixesMaxProPUnramifiedOutside_map f Θ t hf ht hk S'
    refine ⟨S, fun i => ⟨(c1 i).1.comp hk.continuousOn fun _ _ => trivial, fun x _ y _ => ?_⟩,
      fun γ hγ => c2 _ (hS γ hγ), B.image Θ, fun σ τ hτ γ γ' hγ => ?_⟩
    · show P (t (x * y)) i = P (t x) i + P (t y) i
      rw [map_mul]
      exact (c1 i).2 _ trivial _ trivial
    · refine c3 σ (Θ.trans (RingEquiv.trans τ Θ.symm)) ⟨fun s => ?_, fun z hz => ?_⟩ _ _ fun z => Θ.injective ?_
      · show Θ.symm (τ (Θ _)) = _
        rw [hq, hτ.1, Θ.symm_apply_eq, hq]
      · show Θ.symm (τ (Θ _)) = _
        rw [hτ.2 _ (Finset.mem_image_of_mem _ hz), Θ.symm_apply_apply]
      · show Θ (t0 γ' (Θ.symm (τ (Θ z)))) = Θ (Θ.symm (τ (Θ (t0 γ z))))
        rw [ht, ht, Θ.apply_symm_apply, Θ.apply_symm_apply, hγ]
  · intro n G io q L x0 F hL D h1 h2 h3 h4 h5
    obtain ⟨-, hB, hC⟩ := (hPN p M).2 n G io h1 h2 (isAlgebraicOverSubfield_of_genOver₂ hL h3)
    classical
    obtain ⟨L', x1, F', hL', D', hD', hm⟩ := hB {algebraMap M _ (xM p M), algebraMap M _ (f (xM p M'))}
    have m1 := hm _ (Finset.mem_insert_self _ _)
    have m2 := hm _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    obtain ⟨⟨k0, hk0⟩, hch, -⟩ := hC L' x1 F' hL' D' hD' m1
    have hag := (hC L x0 F hL D h4 h3).2.2 L' x1 F' hL' D' hD'
    have hnC : io (algebraMap M _ (f (xM p M'))) ∉ G.C' := fun hc => by
      have e := hch _ m2 k0
      rw [(hD' k0).2.2.2.1 _ hc] at e
      rcases mul_eq_zero.1 e.symm with h0 | h0
      · exact differential_map_X_ne_zero f ((map_eq_zero _).1 ((map_eq_zero io).1 h0))
      · exact hk0 h0
    have ex : (io.comp Θ.toRingHom) (algebraMap M' _ (xM p M')) = io (algebraMap M _ (f (xM p M'))) :=
      congrArg io (hf _)
    obtain ⟨T, hT, h5⟩ := h5
    obtain ⟨g1, g2⟩ := hg n G (io.comp Θ.toRingHom) (fun σ => t0 (q σ)) L' x1 F' hL' D'
      (fun s => (congrArg io (hq s)).trans (h1 s)) (ex ▸ hnC) (ex ▸ m2) hD'
      ⟨T, hT, fun σ hσ => ⟨trivial, fun z => ((h5 σ hσ).2 (Θ z)).trans (congrArg io (ht _ z).symm)⟩⟩
    refine ⟨g1, fun k => (g2 k).trans ?_⟩
    have eg : (io.comp Θ.toRingHom) (algebraMap M' _ g) = io (algebraMap M _ (f g)) := congrArg io (hf _)
    rw [ex, hch _ m2 k, hag k _ h3 m1]
    simp only [Fin.sum_univ_one, Matrix.cons_val_zero, eg, map_mul]
    ring
end ProPGrothendieck.MetabelianQuotients
