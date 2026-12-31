import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HigherDimensionalSources.PencilIrreducibility

noncomputable section
namespace ProPGrothendieck.HigherDimensionalSources
open Polynomial IntermediateField
theorem mem_place_independent_off_exceptional (bn : BertiniNoether₂) {k Ω σ : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] [Finite σ] {t : Ω} {x : σ → Ω} (hb : IsTranscendenceBasis k fun o : Option σ => o.elim t x)
    (B : Finset Ω) (m : ∀ o : Option σ, o.elim t x ∈ adjoin k (B : Set Ω)) {N} (e : adjoin k (B : Set Ω) = N) [Algebra.IsAlgebraic N Ω] {s : N} (o : s = t) (h : algebraicClosure k⟮s⟯ N = ⊥) :
    ∃ Z : Set k, Z.Finite ∧ ∀ a : ℕ, (a : k) ∉ Z → ∀ z ∈ N, ∃ P : Prop, ∀ W : ValuationSubring Ω, (∀ c ∈ adjoin k (Set.range x), c ∈ W) → W.valuation (t - a) < 1 → (z ∈ W ↔ P) := by
  subst o
  have : IsAlgClosed (algebraicClosure k⟮s⟯ Ω) := IsAlgClosure.isAlgClosed k⟮s⟯
  have : CharZero k⟮s⟯ := charZero_of_injective_algebraMap (algebraMap k _).injective
  have i := algebraicIndependent_adjoin_iff.2 ((AlgebraicIndependent.of_comp (x := fun o => (⟨_, e.le (m o)⟩ : N)) N.val hb.1).adjoin_of_disjoint (s := {none}) (t := Set.range some) (by simp))
  rw [Set.image_singleton] at i
  refine (mem_place_independent_of_adjoin bn ((algebraMap k⟮s⟯ (algebraicClosure k⟮s⟯ Ω)).comp (aeval (AdjoinSimple.gen k s)).toRingHom) (fun q => (aeval_algHom_apply (N.val.comp k⟮s⟯.val) _ q).symm)
    ((i.comp (fun j => ⟨_, j, rfl⟩) fun _ _ o => Option.some.inj (congrArg Subtype.val o)).map' (f := IsScalarTower.toAlgHom k⟮s⟯ N Ω) Subtype.val_injective).algebraicClosure hb B m fun γ o => ?_).imp fun Z => .imp_right fun H a n z q => H a n z (e.ge q)
  exact (exists_ringEquiv_fixing_inverse_on_constants h (.ofRingEquiv (f := γ.toRingEquiv) fun z => (adjoin_simple_le_iff.2 o : _ ≤ (RingHom.eqLocusField (γ.toRingEquiv.toRingHom.comp (algebraMap N Ω)) (algebraMap N Ω)).toIntermediateField
    γ.commutes) z.2)).imp fun _ => .imp_left fun v z q => v ⟨z, e.le q⟩
theorem exists_isResidueData_fg_trdeg_eq {K E Ω : Type} [Field K] [Field E] [Field Ω] [Algebra K E] [Algebra E Ω] [Algebra K Ω] [IsScalarTower K E Ω] [Algebra.EssFiniteType K E] {L : IntermediateField K Ω} (f : L.FG)
    (g : ∀ c, algebraMap E Ω c ∈ L) {V : ValuationSubring Ω} (h : ∀ c, algebraMap E Ω c ∈ V) {t : Ω} {a : E} (l : V.valuation (t - algebraMap E Ω a) < 1) (n : Transcendental E t) [Algebra.IsAlgebraic E⟮t⟯ Ω] :
    ∃ (Ω0 : Type) (_ : Field Ω0) (_ : Algebra K Ω0) (r : V →+* Ω0) (L0 : IntermediateField K Ω0), IsResidueData L V r L0 ∧ L0.FG ∧ Algebra.trdeg K L0 = Algebra.trdeg K E := by
  obtain ⟨Ω0, _, r, r1, r2⟩ : ∃ (Ω0 : Type) (_ : Field Ω0) (r : V →+* Ω0), Function.Surjective r ∧ ∀ z, r z = 0 ↔ V.valuation z < 1 :=
    ⟨_, _, IsLocalRing.residue V, IsLocalRing.residue_surjective, fun z => (IsLocalRing.residue_eq_zero_iff z).trans (V.valuation_lt_one_iff z)⟩
  let := (r.comp ((algebraMap E Ω).codRestrict V h)).toAlgebra
  let := ((algebraMap E Ω0).comp (algebraMap K E)).toAlgebra
  have : IsScalarTower K E Ω0 := .of_algebraMap_eq fun _ => rfl
  obtain ⟨M, q⟩ : ∃ M : IntermediateField E Ω0, ∀ y, y ∈ M ↔ ∃ z : V, z.1 ∈ L ∧ r z = y := ⟨⟨⟨(L.toSubsemiring.comap V.subtype).map r, fun c => ⟨⟨_, h c⟩, g c, rfl⟩⟩, by
    rintro _ ⟨z, m, rfl⟩
    by_cases o : r z = 0
    · exact ⟨z, m, by rw [o, inv_zero]⟩
    have := not_or.1 (mt (FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ V z).2 (mt (r2 z).2 o))
    exact ⟨⟨_, not_not.1 this.2⟩, L.inv_mem m, eq_inv_of_mul_eq_one_left (by rw [← map_mul, ← map_one r]; exact congrArg r (Subtype.ext (inv_mul_cancel₀ this.1)))⟩⟩, fun _ => .rfl⟩
  obtain ⟨B, rfl⟩ := f
  have := finiteDimensional_adjoin (K := E⟮t⟯) (S := (B : Set Ω)) fun x _ => Algebra.IsIntegral.isIntegral x
  have le : ∀ y ∈ adjoin K (B : Set Ω), y ∈ adjoin E⟮t⟯ (B : Set Ω) := fun y m => (adjoin_le_iff (F := K) (T := (adjoin E⟮t⟯ (B : Set Ω)).toSubfield.toIntermediateField fun c =>
    IsScalarTower.algebraMap_apply K E Ω c ▸ (adjoin E⟮t⟯ (B : Set Ω)).algebraMap_mem ⟨_, E⟮t⟯.algebraMap_mem _⟩)).2 (subset_adjoin E⟮t⟯ _) m
  generalize adjoin E⟮t⟯ (B : Set Ω) = P at this le
  have : FiniteDimensional E M := Module.rank_lt_aleph0_iff.1 ((rank_le (n := Module.finrank E⟮t⟯ P) fun s i => by
    choose z z1 z2 using fun j : s => (q _).1 j.1.2
    have d : ∀ e : s → E, V.valuation (∑ j, algebraMap E Ω (e j) * (z j).1) < 1 → e = 0 := fun e v => _root_.funext (Fintype.linearIndependent_iff.1 i e (Subtype.ext (by
      refine .trans ?_ ((r2 (∑ j, ⟨_, h (e j)⟩ * z j)).2 (by simpa using v))
      rw [IntermediateField.coe_sum, map_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [map_mul, z2]; exact Algebra.smul_def (e j) j.1.1)))
    have u : LinearIndependent E⟮t⟯ fun j => (z j).1 := Fintype.linearIndependent_iff.2 fun c o j => Subtype.ext (coeff_eq_zero_of_sum_mul_eq_zero h l n (fun j => (z j).2) d (fun j => (c j).2) o j)
    exact (Fintype.card_coe s).ge.trans (LinearIndependent.of_comp (v := fun j => (⟨(z j).1, le _ (z1 j)⟩ : P)) P.val.toLinearMap u).fintype_card_le_finrank).trans_lt Cardinal.natCast_lt_aleph0)
  exact ⟨Ω0, _, _, r, M.restrictScalars K, ⟨r1, fun c => by rw [IsScalarTower.algebraMap_apply K E Ω]; exact ⟨h _, rfl⟩, q⟩, essFiniteType_iff.1 (.comp K E M),
    (trdeg_add_eq K E (A := M)).symm.trans (by rw [trdeg_eq_zero (R := E), add_zero])⟩
end ProPGrothendieck.HigherDimensionalSources
