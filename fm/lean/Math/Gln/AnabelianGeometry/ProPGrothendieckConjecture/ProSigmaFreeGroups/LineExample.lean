import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaFreeGroups.Statements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FreeQuotientExamples.CyclicCover
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaSurfaceGroups.ValuationRings
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaSurfaceGroups.DiscreteValuationCase

noncomputable section
namespace ProPGrothendieck.ProSigmaFreeGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res IntermediateField Polynomial
open AbsoluteGrothendieck.L0 (Qb)
theorem exists_line_free_quotient (pkf : OpenCurveProPFree) (P : Set ℕ) (p : ℕ) [Fact p.Prime] (r : ℕ) {K Ω : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] {t : Ω} (n : Transcendental K t) [Algebra.IsAlgebraic K⟮t⟯ Ω]
    (hι : Nonempty (algebraicClosure K Ω →+* Qb p)) : ∃ (D : Set _) (Q : Type) (_ : Group Q) (_ : TopologicalSpace Q) (_ : IsTopologicalGroup Q) (_ : T2Space Q) (y : Fin r → Q) (i : Ge K⟮t⟯ →* Q),
      Cv K⟮t⟯ D ∧ (∀ V ∈ D, AdjoinSimple.gen K t ∈ V) ∧ FeP P y ∧ Continuous i ∧ Function.Surjective i ∧ i.ker = NuS K⟮t⟯ D P := by
  classical
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  obtain ⟨a, b, c, d, -⟩ := FinitelyGeneratedFields.Cv_adjoin_of_transcendental t n
  have cv : Cv K⟮t⟯ (⋃ c : Fin (r + 1), {V | (∀ c, algebraMap K _ c ∈ V) ∧ (AdjoinSimple.gen K t - c.1)⁻¹ ∉ V}) := ⟨a, b, c, d, Set.finite_iUnion fun c =>
    Set.Subsingleton.finite fun _ u _ => (existsUnique_place_at_natCast n rfl rfl c).unique u⟩
  obtain ⟨⟨m, hm⟩, -, -, -, -, S, -, -, -, s, -⟩ := geometricGroup_comparison p K Ω _ _ cv
  choose V v1 v2 using existsUnique_place_at_natCast n.algebraicClosure (constantExtension_adjoin_eq_adjoin_algebraicClosure {t}) (u := CurvesBelowTowersStatements.geometricFunctionFieldInclusion K⟮t⟯ (AdjoinSimple.gen K t)) rfl
  have e : S.card = r + 1 := by
    refine (Finset.card_bij (s := .univ) (fun (c : Fin (r + 1)) _ => ⟨V c, (v1 c).1, fun o => (v1 c).2 (o.ge trivial)⟩) (fun c _ => (s _).2 (Set.mem_iUnion.2 ⟨c, fun z => (v1 c).1 (algebraMap K _ z),
      by simpa using (v1 c).2⟩)) (fun a _ b _ o => by_contra fun q => ?_) fun W o => let ⟨c, u⟩ := Set.mem_iUnion.1 ((s W).1 o)
        ⟨c, Finset.mem_univ _, Subtype.ext (v2 c _ ⟨W.2.1, by simpa using u.2⟩).symm⟩).symm.trans (Fintype.card_fin _)
    have := (V a).valuation.map_sub_lt ((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ ..).2 (.inr ((show V a = V b from congrArg Subtype.val o) ▸ (v1 b).2))) ((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ ..).2 (.inr (v1 a).2))
    rw [sub_sub_sub_cancel_left, FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂, sub_eq_zero, Nat.cast_inj, Fin.val_inj] at this
    exact this.elim q (· (by simpa using (v1 a).1 (a.1 - b.1)⁻¹))
  obtain rfl : m = 0 := ((gn_holds₂ _ (RatFunc _) _ 0 ⟨_, inferInstance, inferInstance, FunctionFieldAdelesRiemannRoch.genus_ratFunc_eq_zero⟩).1 (.refl _) ((RatFunc.algEquivOfTranscendental t n.algebraicClosure).trans
    (equivOfEq (constantExtension_adjoin_eq_adjoin_algebraicClosure {t}).symm)).toRingEquiv (AlgEquiv.commutes _) m).1 hm
  obtain ⟨Q, _, _, _, _, y, i, h⟩ := pkf K Ω _ _ cv p P 0 r S hι hm s (Finset.card_pos.1 (by omega)) (by omega)
  refine ⟨_, Q, _, _, ‹_›, ‹_›, y, i, cv, fun W o => ?_, h⟩
  obtain ⟨c, u⟩ := Set.mem_iUnion.1 o
  simpa using add_mem ((W.mem_or_inv_mem _).resolve_right u.2) (_root_.natCast_mem W c.1)

theorem exists_inertia_moving_sqrt {K Ω : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] {y : Ω} (m : Transcendental K (y ^ 2))
    [Algebra.IsAlgebraic K⟮y ^ 2⟯ Ω] : ∃ (V : ValuationSubring Ω) (s : Ge K⟮y ^ 2⟯), IsPlaceTrivialOnConstants K V ∧ y ^ 2 ∉ V ∧ (∀ x ∈ V, V.valuation (s.1 x - x) < 1) ∧ s.1 y ≠ y := by
  classical
  have := hs_gal K⟮y ^ 2⟯
  let e := (IntermediateField.val _).comp (RatFunc.algEquivOfTranscendental _ m).toAlgHom
  have eX : e RatFunc.X = y ^ 2 := RatFunc.algEquivOfTranscendental_X ..
  obtain ⟨V, h⟩ := rep_ext e.toRingHom (RatFunc.inftyValuation K).valuationSubring
  have E : (V.valuation.comap e.toRingHom).IsEquiv (RatFunc.inftyValuation K) :=
    Valuation.isEquiv_iff_val_le_one.2 fun {x} => (V.valuation_le_one_iff _).trans (h x)
  have hK : ∀ c, algebraMap K Ω c ∈ V := fun c => e.commutes c ▸ (h _).2 (by
    obtain rfl | c0 := eq_or_ne c 0
    exacts [by simp, (RatFunc.inftyValuation.C K c0).le])
  have n : y ^ 2 ∉ V := fun o => by
    have := (h RatFunc.X).1 (eX ▸ o :)
    rw [Valuation.mem_valuationSubring_iff, RatFunc.inftyValuation.X, ← WithZero.exp_zero, WithZero.exp_le_exp] at this
    omega
  have ha : ∀ x, IsAlgebraic K x → x ∈ V := fun x => ProSigmaSurfaceGroups.mem_valuationSubring_of_isAlgebraic V hK
  by_contra hn
  obtain ⟨z, hz⟩ := ProSigmaSurfaceGroups.inertiaFixedRootHasValueBelow_holds K⟮y ^ 2⟯ Ω V y 2 (fun c c0 => le_antisymm ((V.valuation_le_one_iff _).2 (_root_.natCast_mem V c)) (not_lt.1 fun a =>
      ((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ ..).1 a).elim (fun b => c0 (by exact_mod_cast (algebraMap K Ω).injective (by simpa using b : algebraMap K Ω c = algebraMap K Ω 0)))
        fun b => b (ha _ (isAlgebraic_natCast c).inv))) two_ne_zero ⟨AdjoinSimple.gen K _, rfl⟩ fun s hs => not_not.1 fun c =>
    hn ⟨V, ⟨s, (hs_mem _).2 fun x hx => sub_eq_zero.1 (((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ ..).1 (hs x (ha x hx))).resolve_right fun b => b (ha _ ((isAlgebraic_algEquiv_apply₂ _ hx).sub hx).inv))⟩,
      ⟨fun o => n (o ▸ trivial), ha⟩, n, hs, c⟩
  obtain ⟨w, rfl⟩ := (RatFunc.algEquivOfTranscendental _ m).surjective z
  have := congrArg WithZero.log (E.eq_iff.1 (show V.valuation (e RatFunc.X) = V.valuation (e (w ^ 2)) by rw [eX, map_pow, map_pow, map_pow, hz]; rfl))
  simp only [map_pow, RatFunc.inftyValuation.X, WithZero.log_pow, WithZero.log_exp, nsmul_eq_mul] at this
  omega

theorem memR_of_openCurveProPFree (pkf : OpenCurveProPFree) : FreeQuotientExamplesNumberField := by
  intro P r hr
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨K, _, _, fg⟩ : ∃ (K : Type) (_ : Field K) (_ : NumberField K), ∃ s : Finset K, Subfield.closure (s : Set K) = ⊤ := ⟨ℚ, _, inferInstance, FinitelyGeneratedFields.rat_fg_and_isAlgClosure.1⟩
  obtain ⟨Ω, _, _, t, _, b⟩ := mvX K 1
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  have d : Algebra.trdeg K Ω = 1 := by simpa using b.cardinalMk_eq_trdeg.symm
  have n := b.1.transcendental 0
  generalize t 0 = y at n
  have m := n.pow two_pos
  have := (trdeg_eq_one_and_isAlgebraic_of_transcendental_mem d _ (mem_adjoin_simple_self K _) n).2
  have := (trdeg_eq_one_and_isAlgebraic_of_transcendental_mem d _ (mem_adjoin_simple_self K _) m).2
  obtain ⟨D, Q, _, _, _, _, x, i, cv, hD, f, i1, i2, k⟩ := exists_line_free_quotient pkf P 3 r m (emb 3 _ K (sp_of_numberField 3 K)).1
  have le : K⟮y ^ 2⟯ ≤ K⟮y⟯ := adjoin_simple_le_iff.2 (pow_mem (mem_adjoin_simple_self K y) 2)
  obtain ⟨ρ, r1, -, r0, -, r4⟩ := klR (C := D) (fun _ => .rfl) (inclusion le : _ →+* K⟮y⟯) fun _ => rfl
  obtain ⟨c1, c2, c3, c4, -⟩ := FinitelyGeneratedFields.Cv_adjoin_of_transcendental y n
  obtain ⟨k1, k2, -, k3, -⟩ := kl_main 3 P K Ω _ _ le D _ cv.1 c1 cv.2.1 cv.2.2.2.2 rfl
  obtain ⟨V, s, v1, v2, v3, v4⟩ := exists_inertia_moving_sqrt m
  have s1 : i s = 1 := k.ge (Subgroup.mem_sInf.2 fun U hU => hU.2.2.2 V v1 (fun o => v2 (hD _ o)) s v3)
  have pm : ∀ g : Ge K⟮y ^ 2⟯, g.1 y = y ∨ g.1 y = -y := fun g => sq_eq_sq_iff_eq_or_eq_neg.1 (by rw [← map_pow]; exact g.1.commutes (AdjoinSimple.gen K _))
  have on : ∀ g : Ge K⟮y ^ 2⟯, g.1 y = y → ∃ u, i (ρ u) = i g := fun g e =>
    (r4 g (hs_fix g.1 (S := {y}) (by rintro _ rfl; exact e))).imp fun _ => congrArg i
  refine ⟨K, Ω, Q, _, ‹_›, _, _, ‹_›, _, _, _, D, _, _, ‹_›, ‹_›, x, i.comp ρ, i, fg, ⟨c1, c2, c3, c4, k1⟩, ⟨hr, f⟩, i1.comp r1, i2.forall.2 fun g => ?_,
    fun g u => k.ge ((k3 g (ρ g) (r0 g)).1 u), normal_map_comap_geometric le ρ r0 i.ker (k.symm ▸ k2), le.lt_of_not_ge fun u => not_mem_adjoin_prime_pow Nat.prime_two m (u (mem_adjoin_simple_self K y)), cv, k,
    fun s t e => congrArg i (Subtype.ext (AlgEquiv.ext fun z => (e z).trans (r0 s z).symm))⟩
  refine (pm g).elim (on g) fun e => ?_
  simpa [s1] using on (g * s) (by rw [Subgroup.coe_mul, AlgEquiv.mul_apply, (pm s).resolve_left v4, map_neg, e, neg_neg])
end ProPGrothendieck.ProSigmaFreeGroups
