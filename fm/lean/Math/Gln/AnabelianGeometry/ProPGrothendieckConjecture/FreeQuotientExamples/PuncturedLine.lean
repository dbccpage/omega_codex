import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MetabelianQuotients.Lemmas.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part18
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part02
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.HyperellipticExamples.RationalFunctionFieldGenus

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res IntermediateField Polynomial
open AbsoluteGrothendieck.L0 (Qb)
theorem existsUnique_place_at_zero {k F : Type} [Field k] [Field F] [Algebra k F] {u : F} (n : Transcendental k u) (a : k⟮u⟯ = ⊤) : ∃! V : ValuationSubring F, (∀ c, algebraMap k F c ∈ V) ∧ u⁻¹ ∉ V := by
  classical
  have v : ∀ V : ValuationSubring F, (∀ c, algebraMap k F c ∈ V) ∧ u⁻¹ ∉ V → ∀ q : k[X], V.valuation (aeval u q) ≤ 1 ∧ (V.valuation (aeval u q) < 1 ↔ X ∣ q) := fun V ⟨b, c⟩ => by
    have l : ∀ q : k[X], V.valuation (aeval u q) ≤ 1 := fun q => (V.valuation_le_one_iff _).2 (by
      rw [aeval_eq_sum_range]; exact sum_mem fun i _ => by rw [Algebra.smul_def]; exact mul_mem (b _) (pow_mem ((V.mem_or_inv_mem u).resolve_right c) i))
    have m : ∀ q : k[X], V.valuation (aeval u (X * q)) < 1 := fun q => by rw [map_mul, map_mul, aeval_X]; exact mul_lt_one_of_lt_of_le ((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ V u).2 (.inr c)) (l q)
    refine fun q => ⟨l q, fun o => X_dvd_iff.2 ?_, fun ⟨r, e⟩ => e ▸ m r⟩
    have := V.valuation.map_sub_lt o (m q.divX)
    rw [← map_sub, sub_eq_of_eq_add' (X_mul_divX_add q).symm, aeval_C, FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂, map_eq_zero, ← map_inv₀] at this
    exact this.resolve_right (· (b _))
  have w : ∀ V W : ValuationSubring F, (∀ c, algebraMap k F c ∈ V) ∧ u⁻¹ ∉ V → (∀ c, algebraMap k F c ∈ W) ∧ u⁻¹ ∉ W → V ≤ W := fun V W b c x m => by
    obtain ⟨y, e⟩ := (RatFunc.algEquivOfTranscendental u n).surjective ⟨x, a.ge trivial⟩
    obtain rfl := (RatFunc.algEquivOfTranscendental_apply u n y).symm.trans (congrArg Subtype.val e)
    rw [← W.valuation_le_one_iff, map_div₀, (v W c _).1.eq_of_not_lt fun o => not_isUnit_X (y.isCoprime_num_denom.isUnit_of_dvd' ((v V b _).2.1 ?_) ((v W c _).2.1 o)), div_one]
    · exact (v W c _).1
    rw [← div_mul_cancel₀ (aeval u y.num) (b := aeval u y.denom) fun z => n ⟨_, y.denom_ne_zero, z⟩, map_mul, mul_comm]
    exact mul_lt_one_of_lt_of_le ((v V b _).2.2 ((v W c _).2.1 o)) ((V.valuation_le_one_iff _).2 m)
  refine existsUnique_of_exists_of_unique ?_ fun V W b c => (w V W b c).antisymm (w W V c b)
  let e := (IntermediateField.val _).comp (RatFunc.algEquivOfTranscendental u⁻¹ (mt IsAlgebraic.inv_iff.1 n)).toAlgHom
  obtain ⟨V, h⟩ := rep_ext e.toRingHom (RatFunc.inftyValuation k).valuationSubring
  refine ⟨V, fun c => e.commutes c ▸ (h _).2 ?_, fun o => ?_⟩
  · obtain rfl | c0 := eq_or_ne c 0
    exacts [by simp, (RatFunc.inftyValuation.C k c0).le]
  have := (h RatFunc.X).1 ((congrArg (· ∈ V) (RatFunc.algEquivOfTranscendental_X ..)).mpr o)
  rw [Valuation.mem_valuationSubring_iff, RatFunc.inftyValuation.X, ← WithZero.exp_zero, WithZero.exp_le_exp] at this
  omega
theorem existsUnique_place_at_natCast {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {t : Ω} (n : Transcendental k t) {M : IntermediateField k Ω} (e : M = k⟮t⟯) {u : M} (o : u = t) (c : ℕ) :
    ∃! V : ValuationSubring M, (∀ c, algebraMap k M c ∈ V) ∧ (u - c)⁻¹ ∉ V := by
  subst e
  refine existsUnique_place_at_zero (fun a => n (o ▸ isAlgebraic_iff.1 (by simpa using a.add (isAlgebraic_natCast c)))) (top_unique (.trans (b := k⟮u⟯) (lift_injective _ (by simp [o])).le
    (adjoin_simple_le_iff.2 (by simpa using add_mem (mem_adjoin_simple_self k (u - c)) (_root_.natCast_mem _ c)))))
theorem exists_free_proP_basis {p g n r : ℕ} {Q : Type} [Group Q] [TopologicalSpace Q] {α β : Fin g → Q} {x : Fin n → Q} (h : CurveSurfaceGroup.Pre p α β x) (a : g = 0) (b : n = r + 1) : ∃ y : Fin r → Q,
    ∀ (P : Type) [Group P] [Finite P], IsPGroup p P → ∀ ξ : Fin r → P, ∃! t : Q →* P, IsLocallyConstant t ∧ t ∘ y = ξ := by
  subst a b
  refine ⟨x ∘ Fin.succ, fun P _ _ o ξ => (existsUnique_congr fun t => and_congr_right' ?_).1 (h.2 P o 1 1 (Fin.cons (List.ofFn ξ).prod⁻¹ ξ) (by simp [CuspedSurfaceGroupWeights.rel]))⟩
  refine ⟨fun u => _root_.funext fun i => u.2.2 i.succ, fun u => ⟨nofun, nofun, Fin.cases ?_ (congrFun u)⟩⟩
  simpa [CuspedSurfaceGroupWeights.rel, ← u, map_list_prod, List.map_ofFn, mul_eq_one_iff_eq_inv, Function.comp_def] using congrArg t h.1
theorem exists_grp_and_pre (p : ℕ) [Fact p.Prime] {k M Ω : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field M] [Algebra k M] [Field Ω] [Algebra M Ω] [IsAlgClosed Ω] (a : Algebra.IsAlgebraic M Ω)
    (hι : Nonempty (k →+* Qb p)) {n : ℕ} (g : IsFunctionFieldOfGenus k M n) (S : Finset (Place k M)) : ∃ (Q : Type) (_ : Group Q) (_ : TopologicalSpace Q) (_ : IsTopologicalGroup Q) (_ : T2Space Q)
      (π : (Ω ≃ₐ[M] Ω) →* Q) (α β : Fin n → Q) (x : Fin S.card → Q), CurveSurfaceGroup.Grp p S π ∧ CurveSurfaceGroup.Pre p α β x := by
  obtain ⟨_, _, _, rfl⟩ := g
  have : IsAlgClosure M Ω := ⟨‹_›, a⟩
  obtain ⟨-, ⟨Q, _, _, _, _, _, _, π, hπ⟩, -⟩ := CurveSurfaceGroup.curveGroupExists_holds p _ M Ω S
  obtain ⟨α, β, x, h⟩ := pk p _ M Ω Q π S hι hπ
  exact ⟨Q, _, _, ‹_›, ‹_›, π, α, β, x, hπ, h⟩
theorem punctured_line_free_quotient (p : ℕ) [Fact p.Prime] (r : ℕ) {K Ω : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] {t : Ω} (n : Transcendental K t) [Algebra.IsAlgebraic K⟮t⟯ Ω]
    (hι : Nonempty (algebraicClosure K Ω →+* Qb p)) : ∃ (D : Set _) (Q : Type) (_ : Group Q) (_ : TopologicalSpace Q) (_ : IsTopologicalGroup Q) (_ : T2Space Q) (y : Fin r → Q) (i : Ge K⟮t⟯ →* Q),
      Cv K⟮t⟯ D ∧ (∀ (P : Type) [Group P] [Finite P], IsPGroup p P → ∀ ξ : Fin r → P, ∃! t : Q →* P, IsLocallyConstant t ∧ t ∘ y = ξ) ∧ IsStableUnramifiedProPQuotient K⟮t⟯ D p i ∧ i.ker = MaxProPUnramifiedKernel K⟮t⟯ D p := by
  classical
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  obtain ⟨a, b, c, d, -⟩ := FinitelyGeneratedFields.Cv_adjoin_of_transcendental t n
  have cv : Cv K⟮t⟯ (⋃ c : Fin (r + 1), {V | (∀ c, algebraMap K _ c ∈ V) ∧ (AdjoinSimple.gen K t - c.1)⁻¹ ∉ V}) := ⟨a, b, c, d, Set.finite_iUnion fun c =>
    Set.Subsingleton.finite fun _ u _ => (existsUnique_place_at_natCast n rfl rfl c).unique u⟩
  obtain ⟨⟨m, hm⟩, hA, -, -, ψ, S, -, hψ, -, s, hN⟩ := geometricGroup_comparison p K Ω _ _ cv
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
  obtain ⟨Q, _, _, _, _, π, α, β, x, hπ, h⟩ := exists_grp_and_pre p hA hι hm S
  obtain ⟨y, f⟩ := exists_free_proP_basis h rfl e
  have k : (π.comp ψ.symm.toMonoidHom).ker = MaxProPUnramifiedKernel _ _ p := Subgroup.ext (ψ.surjective.forall.2 fun γ => .trans (by simp) ((hπ.2.2 γ).trans (hN γ).symm))
  exact ⟨_, Q, _, _, ‹_›, ‹_›, y, _, cv, f, ⟨hπ.1.comp hψ, hπ.2.1.comp ψ.symm.surjective, k.ge, k ▸ normal_map_Nu ..⟩, k⟩
end ProPGrothendieck
