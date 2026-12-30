import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.CocyclePaths.ComponentPath.Construction

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open ProPGrothendieck.IR Module Submodule
section
variable {p : ℕ} [Fact p.Prime] {U O J : Type} [Group U] [TopologicalSpace U] [IsTopologicalGroup U] [CompactSpace U] [Group O] [TopologicalSpace O] [Fintype J] {N : Set (O → O)} {j : O →* U}
theorem mul_mem_paths (z : J → O) (zi : ∀ ψ : Pt p O, ∀ c ∈ ContinuousTwistedCocycles ψ, c ∘ z = 0 → c = 0) (fv : ∀ k, HasFreeFiniteRankHomology p (Fin k → U)) {n : ℕ} {x : Fin n → O} {t : Fin n → Pt p (U × U) → End ℂ_[p] (O → ℂ_[p])} (e : ∀ i, paE x (t i)) {φ} (m : φ ∈ BoundedCharacterFunctions p (U × U))
    (h : ∀ δ π : Pt p U, Continuous π → Continuous (δ * π) → φ (δ.coprod π) ≠ 0 → (∀ i, ∃ v ∈ ContinuousTwistedCocycles δ, t i (δ.coprod π) ∈ DirectionSteps N (δ.comp j) (π.comp j) (v ∘ j)) ∧ ∀ v ∈ ContinuousTwistedCocycles δ, ∀ T ∈ DirectionSteps N (δ.comp j) (π.comp j) (v ∘ j),
      T ∈ (ContinuousTwistedCocycles (π.comp j)).compatibleMaps ⊥ ⊔ span ℂ_[p] (Set.range (t · (δ.coprod π))) ∧ (∀ c ∈ ContinuousTwistedCocycles (π.comp j), T c ∈ ContinuousTwistedCocycles ((δ * π).comp j)) ∧ ∀ c ∈ TwistedCoboundaries (π.comp j), T c ∈ TwistedCoboundaries ((δ * π).comp j))
    (R : Pt p U → Prop) (hR : ∀ χ, R χ → TwistedCoboundaries (χ.comp j) ≤ ContinuousTwistedCocycles (χ.comp j) ∧ (∃ π : Pt p U, Continuous π ∧ φ (stepBetweenCharacters χ π) ≠ 0) ∧ ∃ π : Pt p U, Continuous π ∧ φ (stepBetweenCharacters π χ) ≠ 0) :
    ∀ χ ∈ FiniteOrderCharacters₂ p U, ∀ χ' ∈ FiniteOrderCharacters₂ p U, ∀ ω ∈ FiniteOrderCharacters₂ p U, R χ → R χ' → R ω → ∀ a ∈ GenericPathSpace N j χ' ω, ∀ b ∈ GenericPathSpace N j χ χ', a * b ∈ GenericPathSpace N j χ ω := by
  obtain ⟨D, hD⟩ : ∃ D : Pt p U → Pt p U → End ℂ_[p] (O → ℂ_[p]) → Prop, ∀ π π' T, D π π' T ↔ (Continuous π ∧ Continuous π' ∧ φ (stepBetweenCharacters π π') ≠ 0) ∧ ∃ δ, π' = δ * π ∧ ∃ v ∈ ContinuousTwistedCocycles δ, T ∈ DirectionSteps N (δ.comp j) (π.comp j) (v ∘ j) := ⟨_, fun _ _ _ => .rfl⟩
  have d1 : ∀ π π' : Pt p U, Continuous π ∧ Continuous π' ∧ φ (stepBetweenCharacters π π') ≠ 0 → ∀ i, D π π' (t i (stepBetweenCharacters π π')) := fun π π' g i => (hD ..).2 ⟨g, _, character_eq_mul_inv_mul π π', (h _ π g.1 (character_eq_mul_inv_mul π π' ▸ g.2.1) g.2.2).1 i⟩
  have d2 : ∀ π π' T, D π π' T → T ∈ (ContinuousTwistedCocycles (π.comp j)).compatibleMaps ⊥ ⊔ span ℂ_[p] (Set.range (t · (stepBetweenCharacters π π'))) ∧ (∀ c ∈ ContinuousTwistedCocycles (π.comp j), T c ∈ ContinuousTwistedCocycles (π'.comp j)) ∧ ∀ c ∈ TwistedCoboundaries (π.comp j), T c ∈ TwistedCoboundaries (π'.comp j) := fun π π' T o => by
    obtain ⟨g, δ, rfl, v, a, b⟩ := (hD ..).1 o
    rw [stepBetweenCharacters_mul] at g ⊢
    exact (h δ π g.1 g.2.1 g.2.2).2 v a T b
  have gd : ∀ χ ∈ FiniteOrderCharacters₂ p U, ∀ ω ∈ FiniteOrderCharacters₂ p U, R χ → R ω → ∀ k (Ξ : Pt p (Fin (k + 2) → U)), IsGenericPointOf Set.univ Ξ → ∀ i < k + 3, Continuous (paP χ ω Ξ i) ∧ Continuous (paP χ ω Ξ (i + 1)) ∧ φ (stepBetweenCharacters (paP χ ω Ξ i) (paP χ ω Ξ (i + 1))) ≠ 0 :=
    fun χ a ω b r r' k Ξ g i l => ⟨continuous_apply_of_ulO (ulO_paP a b _) g.2.1, continuous_apply_of_ulO (ulO_paP a b _) g.2.1, by
      obtain ⟨A, B, c, c', o, u, v⟩ : ∃ A B : Pt p U, Continuous A ∧ Continuous B ∧ φ (stepBetweenCharacters A B) ≠ 0 ∧ (i = 0 → A = χ) ∧ (i = k + 2 → B = ω) := by
        by_cases q : i = 0
        · exact (hR χ r).2.1.elim fun B o => ⟨χ, B, IsLocallyConstant.continuous a, o.1, o.2, fun _ => rfl, by omega⟩
        · exact (hR ω r').2.2.elim fun A o => ⟨A, ω, o.1, IsLocallyConstant.continuous b, o.2, by omega, fun _ => rfl⟩
      obtain ⟨Ψ, s, w⟩ := exists_continuous_paP_eq (k := k) (fun l => if l = 0 then χ else if l = k + 3 then ω else if l ≤ i then A else B) fun l _ => by
        split_ifs
        exacts [IsLocallyConstant.continuous a, IsLocallyConstant.continuous b, c, c']
      simp only [if_true, show k + 3 ≠ 0 by omega, if_false] at w
      refine g.2.2 _ (holdsOffThinSet_ne_zero_of_pointMapCondition (fv _) (ulO_stepBetweenCharacters (ulO_paP a b i) (ulO_paP a b (i + 1))) m s ?_)
      rw [w i (by omega), w (i + 1) (by omega), if_neg l.ne, if_pos le_rfl, if_neg i.succ_ne_zero, if_neg i.not_succ_le_self]
      convert o
      · split_ifs with q
        exacts [(u q).symm, rfl]
      · split_ifs with q
        exacts [(v (by omega)).symm, rfl]⟩
  have M : ∀ k (π : ℕ → Pt p U) (T : ℕ → _), π 0 ∈ FiniteOrderCharacters₂ p U → π (k + 3) ∈ FiniteOrderCharacters₂ p U → R (π 0) → R (π (k + 3)) → (∀ i < k + 3, D (π i) (π (i + 1)) (T i)) → composedPathOperator T (k + 3) ∈ GenericPathSpace N j (π 0) (π (k + 3)) := fun k π T a b r r' o => by
    have l : (ContinuousTwistedCocycles ((π 0).comp j)).compatibleMaps ⊥ ≤ GenericPathSpace N j (π 0) (π (k + 3)) := fun S u => mem_sup_left fun c q => show S c ∈ TwistedCoboundaries _ by rw [show S c = 0 from u q]; exact zero_mem _
    have g := fun i l => ((hD ..).1 (o i l)).1
    refine sup_le l (span_le.2 ?_) (composedPathOperator_mem_sup_span (fun i => ContinuousTwistedCocycles ((π i).comp j)) (fun i a => t a (stepBetweenCharacters (π i) (π (i + 1)))) fun i l => ⟨fun a => (d2 _ _ _ (d1 _ _ (g i l) a)).2.1, (d2 _ _ _ (o i l)).1⟩)
    rintro _ ⟨u, v, rfl⟩
    have := Nonempty.intro (v 0 (by omega)).choose
    choose! I v using v
    obtain ⟨Ψ, s, w⟩ := exists_continuous_paP_eq π fun i l => (g i l).1
    have q : composedPathOperator (fun i => t (I i) (stepBetweenCharacters (paP (π 0) (π (k + 3)) Ψ i) (paP (π 0) (π (k + 3)) Ψ (i + 1)))) (k + 3) = composedPathOperator u (k + 3) := composedPathOperator_congr fun i l => by rw [v i l, w i (by omega), w (i + 1) (by omega)]
    rw [← q]
    refine mem_of_forall_generic_mem z (fv _) (componentPath_e (x := x) (P := fun Ξ i => t (I i) (stepBetweenCharacters (paP (π 0) (π (k + 3)) Ξ i) (paP (π 0) (π (k + 3)) Ξ (i + 1)))) (fun i => ?_) (k + 2)) (zi ((π (k + 3)).comp j)) l (fun Ξ y => ?_) s ?_
    · obtain ⟨τ, c, d⟩ := e (I i)
      exact ⟨_, fun f y => comp_mem_boundedFunctions_of_ulO (fv _) (ulO_stepBetweenCharacters (ulO_paP a b i) (ulO_paP a b (i + 1))) (c f y), fun Ξ => d _⟩
    · have f := fun i l => d1 _ _ (gd _ a _ b r r' k Ξ y i l) (I i)
      have en : paP (π 0) (π (k + 3)) Ξ (k + 3) = π (k + 3) := dif_neg (lt_irrefl _)
      have cm := composedPathOperator_apply_mem (fun i => ContinuousTwistedCocycles ((paP (π 0) (π (k + 3)) Ξ i).comp j)) fun i l => (d2 _ _ _ (f i l)).2.1
      simp only [en] at cm
      choose! δ hδ using fun i l => ((hD ..).1 (f i l)).2
      exact ⟨mem_sup_right (subset_span ⟨k, Ξ, paP (π 0) (π (k + 3)) Ξ, δ, _, y, rfl, en, fun i => dif_pos i.2, hδ, rfl⟩), cm⟩
    · rw [q]
      exact composedPathOperator_apply_mem (fun i => ContinuousTwistedCocycles ((π i).comp j)) fun i l => v i l ▸ (d2 _ _ _ (d1 _ _ (g i l) _)).2.1
  have G : ∀ χ ∈ FiniteOrderCharacters₂ p U, ∀ ω ∈ FiniteOrderCharacters₂ p U, R χ → R ω → GenericPathSpace N j χ ω ≤ (ContinuousTwistedCocycles (χ.comp j)).compatibleMaps (TwistedCoboundaries (ω.comp j)) ⊔
      span ℂ_[p] {S | ∃ (k : ℕ) (π : ℕ → Pt p U) (T : ℕ → _), π 0 = χ ∧ π (k + 3) = ω ∧ (∀ i < k + 3, D (π i) (π (i + 1)) (T i)) ∧ S = composedPathOperator T (k + 3)} := fun χ a ω b r r' => sup_le_sup_left (span_mono (by
    rintro _ ⟨k, Ξ, π, δ, T, g, rfl, rfl, u, v, rfl⟩
    exact ⟨k, π, T, rfl, rfl, fun i l => (hD ..).2 ⟨paP_eq_of_comp_mulSingle u i (by omega) ▸ paP_eq_of_comp_mulSingle u (i + 1) (by omega) ▸ gd _ a _ b r r' k Ξ g i l, _, v i l⟩, rfl⟩)) _
  intro χ a χ' a' ω b r r' s A u B v
  refine mul_mem_of_mem_sup_span ?_ (fun A u B v => ?_) ?_ A (G _ a' _ b r' s u) B (G _ a _ a' r r' v)
  · rintro A u _ ⟨k, π, T, rfl, rfl, o, rfl⟩
    exact mem_sup_left fun c q => u (composedPathOperator_apply_mem (fun i => ContinuousTwistedCocycles ((π i).comp j)) (fun i l => (d2 _ _ _ (o i l)).2.1) c q)
  · refine mem_sup_left fun c q => sup_le (a := (ContinuousTwistedCocycles (χ'.comp j)).compatibleMaps (TwistedCoboundaries (ω.comp j))) (c := (TwistedCoboundaries (χ'.comp j)).compatibleMaps (TwistedCoboundaries (ω.comp j))) (fun S o d w => o ((hR _ r').1 w)) (span_le.2 ?_) u (v q)
    rintro _ ⟨k, π, T, rfl, rfl, o, rfl⟩
    exact composedPathOperator_apply_mem (fun i => TwistedCoboundaries ((π i).comp j)) fun i l => (d2 _ _ _ (o i l)).2.2
  · rintro _ ⟨k', π', T', w, rfl, o', rfl⟩ _ ⟨k, π, T, rfl, rfl, o, rfl⟩
    have := M (k + 3 + k') (fun i => if i < k + 3 then π i else π' (i - (k + 3))) (fun i => if i < k + 3 then T i else T' (i - (k + 3)))
    simp only [show 0 < k + 3 by omega, if_true, show ¬ k + 3 + k' + 3 < k + 3 by omega, if_false, show k + 3 + k' + 3 - (k + 3) = k' + 3 by omega] at this
    have := this a b r s fun i l => by
      split_ifs with q q' q'
      · exact o i q
      · rw [show i + 1 - (k + 3) = 0 by omega, w, show k + 3 = i + 1 by omega]; exact o i q
      · omega
      · rw [show i + 1 - (k + 3) = i - (k + 3) + 1 by omega]; exact o' _ (by omega)
    rwa [add_assoc, composedPathOperator_add, composedPathOperator_congr (t' := T') fun i _ => by rw [if_neg (by omega), Nat.add_sub_cancel_left], composedPathOperator_congr (t' := T) fun i l => if_pos l] at this
end
theorem PA_of_BF_of_CY (bf : BoundedFunctionRingProperties) (cy : BoundedStepsSpanAndReadSplittings) : PathsCompose := by
  intro p hp Q _ _ _ _ _ _ g a b G₀ p2 hQ h3 h4 h5 E _ _ _ _ κ h6 h7 U h8 h9 O le hO a2
  obtain ⟨O₁, d, cr, H⟩ := cy p Q g a b G₀ p2 hQ h3 h4 h5 E κ h6 h7 U h8 h9 O le hO a2
  obtain ⟨h, x', χ', u'⟩ := universalStatement_holds p Q g a b G₀ p2 hQ h3 h4 h5 U h9.1
  obtain ⟨f1, f2, f3⟩ := kf_holds p Q g a b G₀ p2 hQ h3 h4 h5 U U h9.1 h9.1
  have := f1.1
  have oO : IsOpen (O : Set Q) := by
    obtain ⟨V, o, ph⟩ := exists_isOpen_frattini u'.2.1
    refine Subgroup.isOpen_mono (H₁ := V.map U.subtype) ?_ (h9.1.isOpenMap_subtype_val _ o)
    rintro _ ⟨y, m, rfl⟩
    exact (hO _).2 ⟨y.2, fun f k => ph (.mk' (fun y => .ofAdd (f y)) fun u v => congrArg Multiplicative.ofAdd (k.2.2 _ u.2 _ v.2)) (continuous_ofAdd.comp (k.1.comp continuous_subtype_val)) m⟩
  obtain ⟨O₂, l, cr₂⟩ := exists_characteristic_le_of_isProPSurfaceGroup hQ h3 O oO
  refine ⟨O₁ ⊓ O₂, d, cr_inf₂ cr cr₂, fun O' l' d' o cr' => ?_⟩
  obtain ⟨n, x, v, σ, t, e, th⟩ := H O' (l'.trans inf_le_left) d' o cr'
  obtain ⟨k1, -, k2⟩ := (deepGroupProperties_holds p Q g a b G₀ p2 hQ h3 h4 h5 E κ h6 h7 U h8 h9 O le oO).2 O' (l'.trans (inf_le_right.trans l)) cr'
  obtain ⟨r, er, hr⟩ := k2 _ ((dr_le_self d').trans k1)
  obtain ⟨_, z, θ, u⟩ := universalStatement_holds p Q g a b G₀ p2 hQ h3 h4 h5 O oO
  have ub := ub_of_uv hQ u
  have cj : Continuous (Subgroup.inclusion le) := continuous_subtype_val.subtype_mk _
  obtain ⟨J, -, k⟩ := primitivesFromValuesAndPairing_holds p Q g a b G₀ p2 hQ h3 h4 h5 O _ z θ (O × O) u (kf_holds p Q g a b G₀ p2 hQ h3 h4 h5 O O oO oO).2.1 ((uc p _).comp (.inl _ _)) ((uc p _).comp (.inr _ _))
    ⟨(·, 1), 1, by fun_prop, .const 1, fun _ _ => (mul_one _).symm⟩ ⟨(1, ·), 1, by fun_prop, .const 1, fun _ _ => (mul_one _).symm⟩
  have pr : ∀ ψ ω : Pt p O, Continuous ψ → Continuous ω → ∀ y, ψ y * ω y ≠ 1 → ∀ v ∈ ContinuousTwistedCocycles ψ, ∀ c ∈ ContinuousTwistedCocycles ω, ∃ s, IsCupProductPrimitive₂ ψ ω v c s := fun ψ ω cψ cω y n v s c t => by
    replace k := (k ⟨ψ.coprod ω, cψ.fst'.mul cω.snd'⟩ ψ ω (ψ.coprod_comp_inl ω).symm (ψ.coprod_comp_inr ω).symm).1 v s c t
    obtain ⟨i, hi⟩ : ∃ i, ψ (z i) * ω (z i) - 1 ≠ 0 := not_forall.1 fun q => n (mem_closed_subgroup_of_generators_mem₄ ub (ψ * ω).ker (isClosed_eq (cψ.mul cω) continuous_const) (fun i => sub_eq_zero.1 (q i)) y)
    obtain ⟨β, k⟩ : ∃ β, ∀ w, (∃ b, IsCupProductPrimitive₂ ψ ω v c b ∧ b ∘ z = w) ↔ SurfaceGroupOuterActions.mu ((ψ * ω) ∘ z - 1) w = β := ⟨_, k⟩
    obtain i | i := i
    · exact ((k (Pi.single (.inr i) (β / (ψ (z (.inl i)) * ω (z (.inl i)) - 1)))).2 (by simp [SurfaceGroupOuterActions.mu, Pi.single_apply, mul_div_cancel₀ _ hi])).imp fun _ => And.left
    · exact ((k (Pi.single (.inl i) (-(β / (ψ (z (.inr i)) * ω (z (.inr i)) - 1))))).2 (by simp [SurfaceGroupOuterActions.mu, Pi.single_apply, mul_div_cancel₀ _ hi])).imp fun _ => And.left
  obtain ⟨y, ψ₀, c₀, n₀⟩ : ∃ (y : O) (ψ : Pt p U), Continuous ψ ∧ ψ (Subgroup.inclusion le y) ≠ 1 := by
    obtain ⟨l, c, w, -⟩ := FinitelyGeneratedFields.et_ex u'.2.1 1 0
    have := O.quotient_finite_of_isOpen oO
    let i : Fin h := ⟨0, by have := u'.2.1.1; omega⟩
    obtain ⟨m, m0, -, q⟩ := O.exists_pow_mem_of_index_ne_zero O.index_ne_zero_of_finite (x' (.inl i))
    obtain ⟨ψ, s, n⟩ := exists_finiteOrderCharacter_satisfying (p := p) (R := fun ψ => ψ (x' (.inl i) ^ m) ≠ 1) ⟨{x' (.inl i) ^ m}, fun y s n => m0.ne' (by
      simpa [Finset.mem_singleton.1 s, show (l (x' (.inl i))).toAdd = 1 from w i] using congrArg Multiplicative.toAdd (n l c)), fun ψ _ _ n => n _ (Finset.mem_singleton_self _)⟩
    exact ⟨⟨_, q⟩, ψ, IsLocallyConstant.continuous s, n⟩
  generalize Subgroup.inclusion le = j at *
  obtain ⟨-, ⟨_, -⟩, -⟩ := boundedRingNoetherianFactorial_holds p _ f2
  obtain ⟨-, ⟨_, -⟩, -⟩ := boundedRingNoetherianFactorial_holds p _ f1
  obtain ⟨φ, m, w, th⟩ := Th_and_of_isDomain th (show HoldsOffThinSet fun Ψ : Pt p (U × U) => Ψ (j y, j y) - Ψ 1 ≠ 0 from ⟨_, sub_mem (character_apply_mem_boundedFunctions (j y, j y)) (character_apply_mem_boundedFunctions 1), ⟨ψ₀.coprod 1, trivial, c₀.fst'.mul continuous_const, by simpa [sub_eq_zero] using n₀⟩, fun _ _ _ => id⟩)
  obtain ⟨_, _, s, _, y', θ', q⟩ := id f2
  obtain ⟨Ψ, z1, n1⟩ := exists_finiteOrderCharacter_satisfying ((bf p _ _ y' θ' s q.1 q.2.1 q.2.2).2.1 (φ · ≠ 0) ⟨φ, m, w, fun _ _ _ => id⟩)
  have zl : Ψ.comp (.inl U U) ∈ FiniteOrderCharacters₂ p U := IsLocallyConstant.comp_continuous (f := fun y => (y, 1)) z1 (by fun_prop)
  have zr : Ψ.comp (.inr U U) ∈ FiniteOrderCharacters₂ p U := IsLocallyConstant.comp_continuous (f := fun y => (1, y)) z1 (by fun_prop)
  have zm : Ψ.comp (.inl U U) * Ψ.comp (.inr U U) ∈ FiniteOrderCharacters₂ p U := IsLocallyConstant.mul zl zr
  rw [← Ψ.coprod_unique, ← stepBetweenCharacters_mul] at n1
  have o2 : pointMapCondition fun ψ : Pt p U => ψ := pointMapCondition_comp (.id U) continuous_id
  refine ⟨_, Th_and_of_isDomain (Th_of_forall_continuous fun ψ c => twistedCoboundaries_le_cocycles (ψ := ψ.comp j) (c.comp cj)) (Th_and_of_isDomain (holdsOffThinSet_ne_zero_of_pointMapCondition f1 (ulO_stepBetweenCharacters o2 (pointMapCondition_const zm)) m (IsLocallyConstant.continuous zr) n1) (holdsOffThinSet_ne_zero_of_pointMapCondition f1 (ulO_stepBetweenCharacters (pointMapCondition_const zr) o2) m (IsLocallyConstant.continuous zm) n1)),
    mul_mem_paths z (fun _ => cocycle_eq_zero_of_comp_eq_zero ub) (fun _ => f3 _) (fun i => ⟨fun Ψ a => σ i a Ψ, (e i).2⟩) m (fun δ π c c' n => ?_) _ fun χ s => ⟨s.1, ⟨_, IsLocallyConstant.continuous zm, s.2.1⟩, _, IsLocallyConstant.continuous zr, s.2.2⟩⟩
  have cδ : Continuous δ := (c'.mul (c.comp continuous_inv)).congr fun y => by simp [((Group.isUnit y).map π).ne_zero]
  obtain ⟨t1, t2⟩ := th _ trivial (cδ.fst'.mul c.snd') n
  obtain ⟨t3, t4, -⟩ := t1 δ (π.comp j) (δ.coprod_comp_inl π).symm (by rw [MonoidHom.coprod_comp_inr])
  refine ⟨fun i => ⟨_, t3 i⟩, fun w s T q => ⟨t4 w s q, ?_⟩⟩
  have s' : w ∘ j ∈ ContinuousTwistedCocycles (δ.comp j) := mem_Zc_iff_continuous_cocycle.2 ⟨(mem_Zc_iff_continuous_cocycle.1 s).1.comp cj, fun a b => by simp [(mem_Zc_iff_continuous_cocycle.1 s).2]⟩
  have := directionSteps_map_cocycles_and_coboundaries (N := rs _ O) (ψ := δ.comp j) (χ := π.comp j) (fun k o => by obtain ⟨k, rfl⟩ := er.le o; exact ⟨(hr k).1, map_mul (r k), (hr k).2.2⟩) (cδ.comp cj) (c.comp cj) s'
    (pr (δ.comp j) (π.comp j) (cδ.comp cj) (c.comp cj) y (by simpa [sub_eq_zero] using t2) _ s') q
  exact ⟨this.1, fun c m => (this.2 c m).symm ▸ zero_mem _⟩
theorem componentPath_of_separatingElement (h : BoundedFunctionRingProperties ∧ SpansStabiliseUniformly ∧ CommonConstituentsAreRare ∧ RisingFamiliesPersist ∧ SplittingSymmetries ∧ YK' ∧ StableFamilyInclusion) (cy : BoundedStepsSpanAndReadSplittings) : PathsCompose := PA_of_BF_of_CY h.1 cy
end ProPGrothendieck.VirtuallySolubleAction
