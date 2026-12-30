import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.SurfaceGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GraphClassStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Assembly.NormStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Inertia.ClassCount

noncomputable section
namespace ProPGrothendieck.PadicSimpsonCocycles
open NormedSpace IntermediateField Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence
open scoped Pointwise
open AbsoluteGrothendieck.ResiduesAndForms.C.Res (Place IsUnif)
theorem exists_genus_riemannHurwitz_component (kt : SurfaceActionWeightCriterion.CurveGroupComparison) {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (X : ClosedCurveField p) (M L : IntermediateField (Qb p) X.Ω) (hML : M ≤ L) {g : ℕ} (hg : IsFunctionFieldOfGenus (Qb p) M g)
    {A : Type} [Group A] [Finite A] (φ : X.PointwiseFixingSubgroup M →* A) (hk : ∀ s : X.PointwiseFixingSubgroup M, s.1 ∈ X.PointwiseFixingSubgroup L ↔ φ s = 1) {β : Type} [Fintype β] (P : β → X.ValuationRings) (hP : ∀ b, IsPlaceTrivialOnConstants ℚ_[p] (P b))
    (sep : ∀ b b', ∀ s ∈ X.PointwiseFixingSubgroup M, s • P b = P b' → b = b') (hu : ∀ W u, IsPlaceTrivialOnConstants ℚ_[p] W → (∀ b, ∀ s ∈ X.PointwiseFixingSubgroup M, s • P b ≠ W) → IsUniformiserIn X M W u → IsUniformiserIn X L W u)
    (Y : β → Subgroup A) (hY : ∀ b a, a ∈ Y b ↔ ∃ s : X.PointwiseFixingSubgroup M, s.1 • P b = P b ∧ φ s = a) :
    ∃ γ, IsFunctionFieldOfGenus (Qb p) L γ ∧ (φ.range.index : ℤ) * (2 * γ - 2) = Nat.card A * (2 * (g : ℤ) - 2) + ∑ b, ((Nat.card A : ℤ) - (Y b).index) := by
  obtain ⟨hal, ψ, hψ, -, hM⟩ := kt p X hp M g hg
  obtain ⟨i1, i2, i3, rfl⟩ := hg
  have : CharZero X.Ω := (algebraMap (Qb p) X.Ω).charZero_iff (algebraMap (Qb p) X.Ω).injective |>.1 inferInstance
  have : IsAlgClosure M X.Ω := ⟨inferInstance, hal⟩
  have : IsGalois M X.Ω := {}
  have hd : Module.finrank M (extendScalars hML) = Nat.card φ.range := by
    rw [finrank_eq_fixingSubgroup_index, ← Subgroup.index_ker, ← Subgroup.index_comap_of_surjective φ.ker (f := ψ.toMonoidHom) ψ.surjective]
    congr 1
    ext γ
    rw [Subgroup.mem_comap, MonoidHom.mem_ker, ← hk, IntermediateField.mem_fixingSubgroup_iff, ClosedCurveField.PointwiseFixingSubgroup, mem_fixingSubgroup_iff]
    refine forall_congr' fun z => ?_
    show (z ∈ L → _) ↔ (z ∈ L → (ψ γ).1 z = z)
    rw [hψ]
  let _ : Algebra M L := (inclusion hML).toAlgebra
  have : IsScalarTower (Qb p) M L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hd' : Module.finrank M L = Nat.card φ.range := hd
  have : FiniteDimensional M L := Module.finite_of_finrank_pos (hd' ▸ Nat.card_pos)
  let _ : Algebra (RatFunc (Qb p)) L := ((algebraMap M L).comp (algebraMap _ M)).toAlgebra
  have : IsScalarTower (RatFunc (Qb p)) M L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FiniteDimensional (RatFunc (Qb p)) L := Module.Finite.trans M L
  have : IsScalarTower (Qb p) (RatFunc (Qb p)) L := IsScalarTower.of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply (RatFunc (Qb p)) M L, ← IsScalarTower.algebraMap_apply (Qb p) (RatFunc (Qb p)) M, ← IsScalarTower.algebraMap_apply]
  have hg' : IsFunctionFieldOfGenus (Qb p) L (AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.gen (Qb p) L) := ⟨_, inferInstance, inferInstance, rfl⟩
  refine ⟨_, hg', ?_⟩
  obtain ⟨-, _, -, -, hL⟩ := kt p X hp L _ hg'
  have cc : ∀ W : X.ValuationRings, (W.comap (algebraMap L X.Ω)).comap (algebraMap M L) = W.comap (algebraMap M X.Ω) := fun _ => rfl
  choose ι hι using fun b => (hM (P b)).1.1 (hP b)
  have ho := fun b => ((hM (P b)).2 _ (hι b)).2.2.2.1
  have hinj : Function.Injective ι := fun b b' h => by
    obtain ⟨s, hs, e⟩ := (ho b (P b')).1 (h ▸ hι b')
    exact sep b b' s hs e
  rw [genus_formula_card_places_over_branch (F' := L) ι hinj, hd', mul_add, ← mul_assoc, ← Nat.cast_mul, Subgroup.index_mul_card, Finset.mul_sum]
  · congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [mul_sub, ← Nat.cast_mul, Subgroup.index_mul_card, ← Nat.cast_mul]
    congr 2
    have h1 : ∀ s : X.PointwiseFixingSubgroup M, (s.1 • P b).comap (algebraMap M X.Ω) = (ι b).1 := fun s => (ho b _).2 ⟨s, s.2, rfl⟩
    choose c hc using fun s : X.PointwiseFixingSubgroup M => (hL (s.1 • P b)).1.1 ((hM _).1.2 ⟨_, h1 s⟩)
    refine range_index_mul_card_classes_eq_index φ (Y b) (fun a ha => ?_) (fun s => ⟨c s, by rw [← hc, cc, h1]⟩) ?_ fun s s' => ?_
    · obtain ⟨s, -, e⟩ := (hY b a).1 ha
      exact ⟨s, e⟩
    · rintro ⟨V', hV⟩
      obtain ⟨W, hW⟩ := exists_valuationSubring_comap_eq₄ (algebraMap L X.Ω) V'.1
      obtain ⟨s, hs, rfl⟩ := (ho b W).1 (by rw [← cc, hW, hV])
      exact ⟨⟨s, hs⟩, Subtype.ext (Subtype.ext ((hc ⟨s, hs⟩).symm.trans hW))⟩
    · have h2 := ((hL _).2 _ (hc s')).2.2.2.1 (s.1 • P b)
      rw [hc] at h2
      rw [Subtype.mk.injEq, hY]
      refine (Subtype.val_inj.symm.trans h2).trans ⟨?_, ?_⟩
      · rintro ⟨j, hj, e⟩
        have hj' : j ∈ X.PointwiseFixingSubgroup M := fixingSubgroup_antitone _ _ hML hj
        refine ⟨s⁻¹ * ⟨j, hj'⟩ * s', ?_, ?_⟩
        · show (s.1⁻¹ * j * s'.1) • P b = P b
          rw [mul_smul, mul_smul, e, inv_smul_smul]
        · rw [map_mul, map_mul, (hk ⟨j, hj'⟩).1 hj, mul_one, map_inv]
      · rintro ⟨σ, h3, h4⟩
        refine ⟨(s * σ * s'⁻¹).1, (hk _).2 ?_, ?_⟩
        · rw [map_mul, map_mul, h4, map_inv]; group
        · show (s.1 * σ.1 * s'.1⁻¹) • s'.1 • P b = _
          rw [mul_smul, inv_smul_smul, mul_smul, h3]
  · intro V' V t h ht hn
    obtain ⟨W, hW⟩ := exists_valuationSubring_comap_eq₄ (algebraMap L X.Ω) V'.1
    have hV : W.comap (algebraMap M X.Ω) = V.1 := by rw [← cc, hW, h]
    refine (((hL W).2 _ hW).2.1 _).1 (hu W t ((hM W).1.2 ⟨_, hV⟩) (fun b s hs e => hn ⟨b, Subtype.ext ?_⟩) ((((hM W).2 _ hV).2.1 t).2 ht))
    rw [← hV, (ho b W).2 ⟨s, hs, e⟩]
theorem quotient_mk_eq_inv_mul_iff {Q : Type} [Group Q] (O : Subgroup Q) [O.Normal] (f f' a : Q) :
    QuotientGroup.mk' O a = (QuotientGroup.mk' O f)⁻¹ * QuotientGroup.mk' O f' ↔ ∃ o ∈ O, f' = o * f * a := by
  rw [eq_inv_mul_iff_mul_eq, ← map_mul, eq_comm, ← mul_inv_eq_one, ← map_inv, ← map_mul, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
  exact ⟨fun h => ⟨_, h, by group⟩, fun ⟨o, ho, e⟩ => by simpa [e, mul_assoc] using ho⟩
theorem layerGenusFormula_of_inertiaAtMarkedPoints : W0 → SurfaceActionWeightCriterion.CurveGroupComparison → LayerRepresentations → InertiaAtMarkedPoints → LayerGenusFormula₂ := by
  intro _ kt sb iy p _ _ hp
  obtain ⟨_, sb⟩ := sb p hp
  obtain ⟨_, iy⟩ := iy p hp
  refine ⟨0, fun Q _ _ _ _ _ g h S O x hU hS hh => ?_⟩
  replace sb := fun v => sb Q g h S O x hU hS hh v O le_rfl
  replace iy := iy Q g h S O x hU hS hh
  classical
  have : O.toSubgroup.FiniteIndex := by
    obtain ⟨e, he⟩ := hU O.toOpenSubgroup
    exact ⟨he ▸ pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  let q := QuotientGroup.mk' O.toSubgroup
  let φ : ∀ v, S.X.PointwiseFixingSubgroup (S.M v) →* Q ⧸ O.toSubgroup := fun v => MonoidHom.mk' (fun s => q (S.π v s)) fun s s' => by
    rw [← map_mul, ← S.mul v s s.2 s' s'.2]; rfl
  let Y : Fin S.k × Bool → Subgroup (Q ⧸ O.toSubgroup) := fun b => (q.comp (S.y b)).range
  choose L hML hJ _ hun _ using sb
  have hv := fun v => exists_genus_riemannHurwitz_component kt hp S.X (S.M v) (L v) (hML v) (S.curveCondition v).2 (φ v) (fun s => by
      rw [← SetLike.mem_coe, hJ]
      exact ⟨fun h => (QuotientGroup.eq_one_iff _).2 h.2, fun h => ⟨s.2, (QuotientGroup.eq_one_iff _).1 h⟩⟩)
    (β := {b // S.vx b = v}) (fun b => S.P b) (fun b => (S.marking₂ b).1.1)
    (fun ⟨b, hb⟩ ⟨b', hb'⟩ s hs e => Subtype.ext (S.sep b b' (hb.trans hb'.symm) s (hb ▸ hs) e))
    (fun W u hW hn => hun v W u hW fun ⟨b, hb, s, hs, e⟩ => hn ⟨b, hb⟩ s hs e) (fun b => Y b) (by
      rintro ⟨b, rfl⟩ a
      constructor
      · rintro ⟨z, rfl⟩
        obtain ⟨s, hs, e, e'⟩ := (iy b).2.1 z
        exact ⟨⟨s, hs⟩, e, congrArg q e'⟩
      · rintro ⟨s, e, rfl⟩
        obtain ⟨a, ha, -⟩ := (iy b).2.2 s s.2 e
        exact ⟨_, congrArg q ha.symm⟩)
  choose γ hγ hv using hv
  have hY : ∀ i, (Y (i, false)).index = (Y (i, true)).index := fun i => by
    rw [← Subgroup.index_comap_of_surjective (Y (i, true)) (f := (MulAut.conj (q (S.τ i))).toMonoidHom) (MulAut.conj _).surjective]
    congr 1
    ext z
    have key : ∀ a, q (S.y (i, true) a⁻¹) = q (S.τ i) * q (S.y (i, false) a) * (q (S.τ i))⁻¹ := fun a => by
      rw [← map_inv, ← map_mul, ← map_mul, map_inv (S.y _), eq_inv_of_mul_eq_one_left (S.edge i a)]
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨a⁻¹, key a⟩
    · rintro ⟨a, e⟩
      refine ⟨a⁻¹, (MulAut.conj (q (S.τ i))).injective ?_⟩
      have := key a⁻¹
      rw [inv_inv] at this
      exact this.symm.trans e
  obtain ⟨n, f, v, hf, hn⟩ := exists_coset_reps_sum_eq_sum_index_mul q (QuotientGroup.mk'_surjective _) fun v => (φ v).range
  obtain ⟨m, f', e, hf', hm⟩ := exists_coset_reps_sum_eq_sum_index_mul q (QuotientGroup.mk'_surjective _) fun i => Y (i, true)
  refine ⟨n, m, f, v, f', e, γ, L, fun a w => ?_, fun a w => ?_, fun v => ⟨hJ v, hγ v⟩, ?_⟩
  · refine (existsUnique_congr fun i => and_congr_right fun _ => ?_).1 (hf a w)
    constructor
    · rintro ⟨s, hs⟩
      obtain ⟨o, ho, e⟩ := (quotient_mk_eq_inv_mul_iff _ _ _ _).1 hs
      exact ⟨o, ho, s, s.2, e⟩
    · rintro ⟨o, ho, s, hs, e⟩
      exact ⟨⟨s, hs⟩, (quotient_mk_eq_inv_mul_iff _ _ _ _).2 ⟨o, ho, e⟩⟩
  · refine (existsUnique_congr fun i => and_congr_right fun _ => ?_).1 (hf' a w)
    constructor
    · rintro ⟨s, hs⟩
      obtain ⟨o, ho, e⟩ := (quotient_mk_eq_inv_mul_iff _ _ _ _).1 hs
      exact ⟨o, ho, s, e⟩
    · rintro ⟨o, ho, s, e⟩
      exact ⟨s, (quotient_mk_eq_inv_mul_iff _ _ _ _).2 ⟨o, ho, e⟩⟩
  · have h1 := hn fun w => 2 * (γ w : ℤ) - 2
    have h2 := hm fun _ => 1
    have h3 := congrArg (Nat.cast : ℕ → ℤ) S.cnt
    rw [Finset.sum_congr rfl fun w _ => hv w, Finset.sum_add_distrib, Fintype.sum_fiberwise S.vx (fun b => (Nat.card (Q ⧸ O.toSubgroup) : ℤ) - (Y b).index),
      Fintype.sum_prod_type, ← Finset.mul_sum] at h1
    simp only [Fintype.sum_bool, hY, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul, mul_one,
      ← Finset.mul_sum] at h1 h2
    rw [← h2, ← Subgroup.index] at h1
    obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := by
      have := hS.1
      rcases g with _ | g
      · simp at hh; omega
      · exact ⟨g, rfl⟩
    rw [Nat.add_sub_cancel] at hh
    zify at hh ⊢
    push_cast at h1 h3
    apply mul_left_cancel₀ (two_ne_zero (α := ℤ))
    linear_combination h1 + 2 * (O.toSubgroup.index : ℤ) * h3 - 2 * hh
end ProPGrothendieck.PadicSimpsonCocycles
