import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.CrossRatios

noncomputable section
namespace ProPGrothendieck.MarkedLine
open IntermediateField Filter
theorem charZero_and_subPadic_of_finiteDimensional (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] : CharZero K ∧ IsSubPadic p K :=
  ⟨charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective, K, _, _, fg_top _ _, ⟨.id K⟩⟩
theorem isAlgClosure_of_isAlgClosed_of_isAlgebraic {k κ : Type} [Field k] [Field κ] [Algebra k κ] [IsAlgClosed κ] (h : Algebra.IsAlgebraic k κ) : IsAlgClosure k κ := ⟨‹_›, h⟩
theorem or_of (dv : RationalPointDecomposition) (up : GeometricActionInnerCriterion) (fi : FillingAllButThreeMarks) (rg : ActionFixesOrientation) : MarkedActionAtRationalPoints := by
  intro p _ Q _ _ _ _ _ _ n x mk hP h2 K Ω _ _ _ _ _ _ F D O cv hO A V V' ζ ζ' b b' T T' v v' f f'
  obtain ⟨_, sp⟩ := charZero_and_subPadic_of_finiteDimensional p K
  have := isAlgClosure_of_isAlgClosed_of_isAlgebraic cv.2.2.2.1
  obtain ⟨h, G, _, _, _, _, _, _, y, q, my, hG, qs, H⟩ := fi p Q n x mk hP
  obtain ⟨B, e⟩ := (H F Ω).1 A
  have k : ∀ {V ζ b} (T : MarkedPuncturedLine p x ζ b), LiesOverRationalPointOutside F D V → FibreIsMarkedLine A V T → ∃ S : MarkedPuncturedLine p y ζ (b ∘ Fin.castLE h), ∀ σ d, S.IsGaloisActionOnMarkedLine σ d → ∃ g, (∀ z, (σ z : Ω) = B.π g z) ∧ DifferByInner (B.ρ g) d := fun {V ζ b} T v f =>
    ((H K _).2 ζ b T).imp fun S s σ d a => by
      obtain ⟨c, c1, c2⟩ := s σ d a
      obtain ⟨t, w⟩ := (dv K Ω F D V cv).2.1 v σ
      obtain ⟨g, rfl⟩ := B.πs t
      obtain ⟨u, u1, u2⟩ := e g
      obtain ⟨r, o⟩ := f u σ c (u1 ▸ w) c1
      exact ⟨g, w.2, q r, qs.forall.2 fun z => (congrFun c2 z).trans (by simp [o, show B.ρ g (q z) = _ from congrFun u2 z])⟩
  obtain ⟨S, s⟩ := k T v f
  obtain ⟨S', s'⟩ := k T' v' f'
  refine rg p G 3 y my hG h2 K _ sp _ _ _ _ S S' fun σ c d a a' => ?_
  obtain ⟨g, g1, g2⟩ := s σ c a
  obtain ⟨g', g1', g2'⟩ := s' σ d a'
  obtain ⟨r, o⟩ := (up p G 3 y my hG h2 K Ω F D O cv hO B).1 rfl (g⁻¹ * g') ((hs_mem _).2 fun z u => by
    rw [map_mul, map_inv]; exact (B.π g).symm_apply_eq.2 ((g1' ⟨z, mem_algebraicClosure_iff.2 u⟩).symm.trans (g1 _)))
  exact (g2.symm.trans ⟨B.ρ g r, fun z => by simpa using congrArg (B.ρ g) (o z)⟩).trans g2'
theorem exists_conj_mulAut_hom_of_range_normal {Q E : Type} [Group Q] [Group E] {j : Q →* E} (h : Function.Injective j) [j.range.Normal] : ∃ ρ : E →* MulAut Q, ∀ e q, j (ρ e q) = e * j q * e⁻¹ :=
  ⟨(MulAut.congr (MonoidHom.ofInjective h).symm).toMonoidHom.comp MulAut.conjNormal, fun _ _ => congrArg Subtype.val ((MonoidHom.ofInjective h).apply_symm_apply _)⟩
theorem fz_of (g1 : G1) (ok : PowerDivisibleElementsFinite) (dv : RationalPointDecomposition) (up : GeometricActionInnerCriterion) (lo : MarkedLineActionCharacterization) (ac : MarkedLineOuterActionExists) (kq : KummerClassesOfCrossRatios) (uq : MarkingsOfLineUnique) (ty : MarkedLineExists) (or : MarkedActionAtRationalPoints) (sz : MarkedLineSpecialization) (k5 : K5) : FZ := by
  intro p _ K Ω Q E _ _ _ _ _ _ F D _ _ _ _ _ _ _ _ _ _ n x j π V W cv mk hP j1 j2 p1 p2 pk mr un v w vi vl h2 fb
  have lm : RationalPointsTendTo F D V W := ⟨v, w, vi, vl⟩
  have : T2Space Q := .of_injective_continuous j2 j1
  obtain ⟨_, sp⟩ := charZero_and_subPadic_of_finiteDimensional p K
  obtain ⟨O, hO⟩ := (ok p K).2.1
  have := cv.2.2.2.1
  have := isAlgClosure_of_isAlgClosed_of_isAlgebraic cv.2.2.2.1
  have : j.range.Normal := pk ▸ inferInstance
  obtain ⟨ρ, r⟩ := exists_conj_mulAut_hom_of_range_normal j2
  have rc : Continuous fun z : E × Q => ρ z.1 z.2 := (j1.isClosedEmbedding j2).isEmbedding.continuous_iff.2 (by simp only [Function.comp_def, r]; fun_prop)
  have rf : ∀ {e} {c : Q → Q}, (∀ q, j (c q) = e * j q * e⁻¹) → c = ρ e := fun h => funext fun q => j2 ((h q).trans (r _ q).symm)
  choose u u1 u2 q u3 using mr
  let A : MarkedOuterAction p x F Ω := ⟨E, π, ρ, p1, p2, rc, fun e => ⟨rc.comp (.prodMk_right e), fun i => q i e, fun i => ⟨u i, u1 i, u2 i, by rw [j2 ((r e _).trans (u3 i e))]; simp [mul_assoc, ck]⟩⟩,
    fun e o => let ⟨q, h⟩ := pk.le o; ⟨q, fun y => j2 (by simp [r, h])⟩⟩
  choose b fb using fb
  choose ζ T f using fun m => (lo p Q n x mk hP K _ _ _).1 (fb m)
  replace f : ∀ m, FibreIsMarkedLine A (V m) (T m) := fun m e σ d a => f m σ _ d ⟨e, a.1, a.2, r e⟩
  obtain ⟨ζ, rfl⟩ : ∃ ξ, ζ = fun _ => ξ := ⟨ζ 0, funext fun m => or p Q n x mk hP h2 K Ω F D O cv hO A _ _ _ _ _ _ _ _ (v m) (v 0) (f m) (f 0)⟩
  have ep : IsCompatiblePrimitiveRootSystem₄ p fun m => (ζ m : Ω) := (T 0).ep.map (algebraMap _ Ω)
  choose c c1 c2 using fun i i' k l (o : MarkIndicesDistinct i i' k l) => exists_cc_eq_ka g1 mk hP A o
  have H : ∀ i i' k l o, IsCyclotomicCocycle p (c i i' k l o) ∧ IsUnramifiedOutside₃ p D (c i i' k l o) ∧ ∀ m, cr (b m) i i' k l ≠ 0 ∧ ∃ r, (∀ e, r e ^ p ^ e = algebraMap K Ω (cr (b m) i i' k l)) ∧
      ∀ s σ, StabilizesPlaceInducing (V m) s σ → Km p (fun m => (ζ m : Ω)) (c i i' k l o s) s r := fun i i' k l o => ⟨c1 .., fun U a b s h => by
    obtain ⟨e, rfl, g⟩ := un U a b s h
    exact (c2 _ _ _ _ o e).trans (ka_eq_zero_of_degenerate g1 mk hP o (A.st e) (.inr (.inr ⟨1, fun y => j2 ((r e y).trans (by simp [g]))⟩))), fun m => ⟨crossRatio_ne_zero_of_markIndicesDistinct (T m).inj o, by
    obtain ⟨t, t1, t2⟩ := (kq p Q n x mk hP K _ _ _ (T m)).2 _ _ _ _ o
    obtain ⟨B, g⟩ := ac p Q n x mk hP K _ _ _ (T m)
    refine ⟨fun e => t e, fun e => congrArg Subtype.val (t1 e), A.πs.forall.2 fun e => B.πs.forall.2 fun e' h m' => ?_⟩
    have a := (g _ _).2 ⟨e', rfl, rfl⟩
    rw [c2, ← kummerInvariant_eq_of_differByInner g1 mk hP o (A.st e) (f m e _ _ h a), ← h.2]
    exact congrArg Subtype.val (t2 _ _ a m')⟩⟩
  choose α a1 a2 a3 using fun i i' k l (o : MarkIndicesDistinct i i' k l) => show ∃ a : F, (∀ᶠ m in hyperfilter ℕ, HasValueAtPlace₄ (V m) a (cr (b m) i i' k l)) ∧ (∀ U, IsPlaceTrivialOnConstants K U → U.comap (algebraMap F Ω) ∉ D → U.valuation a = 1) ∧
      ∀ r : ℕ → Ω, (∀ e, r e ^ p ^ e = a) → ∀ s ∈ Ge F, Km p (fun m => (ζ m : Ω)) (c i i' k l o s) s r by
    have z := fun m {i j} (e : i ≠ j) => sub_ne_zero.2 ((T m).inj.ne e)
    by_cases e : i = i' ∨ k = l
    · refine ⟨1, .of_forall fun m => ?_, by simp, fun t h => A.πs.forall.2 fun s g m => ?_⟩
      · obtain rfl | rfl := e <;> simp [HasValueAtPlace₄, cr, mul_comm, z m o.1, z m o.2.2.2]
      rw [c2, ka_eq_zero_of_degenerate g1 mk hP o (A.st s) (e.imp_right .inl)]
      simpa using (hs_mem _).1 g _ (.of_pow (pow_pos (Fact.out : p.Prime).pos m) (by rw [h]; exact isAlgebraic_one))
    obtain ⟨e1, e2⟩ := not_or.1 e
    have o' : MarkIndicesDistinct i l k i' := ⟨o.1, e1, Ne.symm e2, o.2.2.2.symm⟩
    exact k5 p h2 K Ω F D O cv hO V W _ ![c i i' k l o, c i l k i' o'] ![fun m => cr (b m) i i' k l, fun m => cr (b m) i l k i'] lm ep (fun m => by
      have := z m o.1; have := z m o.2.2.2; have := z m o'.2.2.2
      simp only [cr, Matrix.cons_val]; field_simp; ring) (Fin.forall_fin_two.2 ⟨H .., H ..⟩)
  obtain ⟨a, m, b1, b2⟩ := exists_points_with_values_and_crossRatios cv lm dv mk.1 (fun m => (T m).inj) a1
  have ai : Function.Injective a := fun i j o => (T m).inj ((b1 i).uniq (v m).1 (o ▸ b1 j))
  obtain ⟨ξ, ⟨S⟩⟩ := ty p Q n x mk hP F Ω (vs_holds₂ p K F (fg_top_iff.2 (essFiniteType_iff.2 cv.1)) sp) a ai
  obtain ⟨ξ, rfl⟩ : ∃ η : ℕ → algebraicClosure K Ω, ξ = fun m => (η m : Ω) := ⟨fun m => ⟨ξ m, mem_algebraicClosure_iff.2 (.of_pow (pow_pos (Fact.out : p.Prime).pos m)
    (by rw [(S.ep m).1.pow_eq_one]; exact isAlgebraic_one))⟩, rfl⟩
  obtain ⟨S0, s0⟩ := sz p Q n x mk hP K Ω F D O cv hO _ ξ a _ S (v m) (T m).inj b1
  obtain ⟨β, la, β1, β2, β3⟩ := (uq p Q n x mk hP K _ _ _ _ S0).1 (T m)
  obtain ⟨S', s'⟩ := (uq p Q n x mk hP F Ω _ _ a S).2 β la β1 ep fun m => congrArg Subtype.val (β2 m)
  obtain ⟨B, g⟩ := ac p Q n x mk hP F Ω _ _ S'
  have U := (up p Q n x mk hP h2 K Ω F D O cv hO A).2 B ⟨⟨⟨{s | ∀ y, s y ∈ V m ↔ y ∈ V m}, fun h h' y => (h _).trans (h' y)⟩, fun _ => .rfl⟩, fun {s} h y => (h _).symm.trans (by simp)⟩
    (fun s => let ⟨t, h⟩ := (dv K Ω F D _ cv).2.1 (v m) (restrictToConstants F s); ⟨t, h.1, (hs_mem _).2 fun y o => (h.2 ⟨_, mem_algebraicClosure_iff.2 (isAlgebraic_algEquiv_apply₂ t⁻¹ o)⟩).trans (t.apply_symm_apply y)⟩)
    (fun e e' h o => by
      have d : StabilizesPlaceInducing (V m) (A.π e) (restrictToConstants F (A.π e)) := ⟨o, fun _ => rfl⟩
      obtain ⟨c, d1, d2⟩ := s0 _ _ d
      obtain ⟨e'', d3, d4⟩ := (g _ _).1 ((s' _ _).1 d1)
      exact (f m e _ _ d ((β3 _ _).1 d2)).trans (d4 ▸ B.io (d3.trans h))) fun e e' h o i i' k l w => by
      obtain ⟨t, t1, t2⟩ := (kq p Q n x mk hP F Ω _ _ S').2 _ _ _ _ w
      exact (c2 _ _ _ _ w e).symm.trans (hasKummerValue_unique ep (fun m z => crossRatio_ne_zero_of_markIndicesDistinct ai w ((map_eq_zero (algebraMap F Ω)).1 (by rw [← t1 m, z, zero_pow (pow_pos (Fact.out : p.Prime).pos m).ne'])))
        (a3 _ _ _ _ w t (b2 _ _ _ _ w ▸ t1) _ o) (t2 _ _ ((g _ _).2 ⟨e', h.symm, rfl⟩)))
  refine ⟨a, (lo p Q n x mk hP F Ω _ a).2 ⟨_, S', ?_⟩, fun U h h' i k l m e1 e2 e3 e4 => ?_⟩
  · rintro _ c d ⟨e, rfl, h⟩ o
    obtain ⟨e', o', rfl⟩ := (g _ _).1 o
    exact rf h ▸ U e e' o'.symm
  have o : MarkIndicesDistinct k i l m := ⟨e3, e4, e1, e2⟩
  exact eq_of_div_eq_one ((map_div₀ ..).symm.trans (b2 k i l m o ▸ a2 k i l m o U h h' : U.valuation (cr a k i l m :) = 1))
end ProPGrothendieck.MarkedLine
