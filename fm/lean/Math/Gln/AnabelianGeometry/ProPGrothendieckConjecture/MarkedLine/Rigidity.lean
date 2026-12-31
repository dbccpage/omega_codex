import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.OuterActionHomomorphism

noncomputable section
namespace ProPGrothendieck.MarkedLine
open IntermediateField Polynomial
section
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {V : ValuationSubring Ω} (h : IsPlaceTrivialOnConstants k V)
include h
theorem valuation_le_valuation_sub_of_mem_adjoin₂ {z f : Ω} {a : k} (l : HasValueAtPlace₄ V z a) (m : f ∈ k⟮z⟯) (o : V.valuation f < 1) : V.valuation f ≤ V.valuation (z - algebraMap k Ω a) := by
  have A : ∀ q : k[X], HasValueAtPlace₄ V (aeval z q) (q.eval a) := fun q => q.induction_on (fun c => by simpa using hasValueAtPlace_algebraMap_const c)
    (fun _ _ b c => by simpa using b.sub ((hasValueAtPlace_algebraMap_const 0).sub c)) fun _ _ b => by simpa [pow_succ, ← mul_assoc] using b.mul h l
  have B : ∀ q : k[X], q ≠ 0 → ∃ e, V.valuation (aeval z q) = V.valuation (z - algebraMap k Ω a) ^ e := fun q q0 =>
    let ⟨r, e, d⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd q q0 a
    ⟨q.rootMultiplicity a, by
      conv_lhs => rw [e]
      rw [map_mul, map_mul, (A r).one h (mt dvd_iff_isRoot.2 d), mul_one, map_pow, map_pow, aeval_sub, aeval_X, aeval_C]⟩
  obtain ⟨r, s, rfl⟩ := (mem_adjoin_simple_iff k f).1 m
  by_cases e : aeval z r / aeval z s = 0
  · simp [e]
  obtain ⟨e1, e2⟩ := div_ne_zero_iff.1 e
  obtain ⟨u, hu⟩ := B r (by rintro rfl; simp at e1)
  obtain ⟨v, hv⟩ := B s (by rintro rfl; simp at e2)
  have := zero_lt_iff.2 ((map_ne_zero V.valuation).2 e2)
  rw [map_div₀, div_lt_one₀ this, hu, hv] at o
  rw [map_div₀, div_le_iff₀ this, hu, hv, ← pow_succ']
  exact pow_le_pow_right_of_le_one' (le_of_lt l) (by_contra fun c => o.not_ge (pow_le_pow_right_of_le_one' (le_of_lt l) (by omega)))
theorem eq_one_of_inertia_apply_eq_mul_of_valuation_pow {s : Ω → Ω} (i : ∀ y ∈ V, V.valuation (s y - y) < 1) {r w : Ω} {N : ℕ} (N0 : N ≠ 0) (o : V.valuation (r ^ N) = 1) (a : IsAlgebraic k w) (e : s r = w * r) : w = 1 := by
  rw [map_pow, pow_eq_one_iff_of_nonneg zero_le N0] at o
  have := i r ((V.valuation_le_one_iff r).1 o.le)
  rw [e, ← sub_one_mul, map_mul, o, mul_one, FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂] at this
  exact sub_eq_zero.1 (this.resolve_right (not_not.2 (h.2 _ (a.sub isAlgebraic_one).inv)))
theorem hasValueAtPlace_of_valuation_ratio_ne_one {w : Ω} {a b c : k} (o : b ≠ c) (e : ∀ d, d = b ∨ d = c → V.valuation ((w - algebraMap k Ω a) / (w - algebraMap k Ω d)) ≠ 1) : HasValueAtPlace₄ V w a := by
  by_contra n
  have A : ∀ d, d = b ∨ d = c → HasValueAtPlace₄ V w d := fun d u => by_contra fun m => e d u (by
    have t : ∀ a d : k, ¬ HasValueAtPlace₄ V w d → V.valuation (w - algebraMap k Ω a) ≤ V.valuation (w - algebraMap k Ω d) := fun a d m => by
      simpa using V.valuation.map_add_le le_rfl (((hasValueAtPlace_algebraMap_const (d - a)).le h).trans (not_lt.1 m))
    rw [map_div₀, (t a d m).antisymm (t d a n), div_self fun z => m (z.trans_lt zero_lt_one)])
  exact o ((A b (.inl rfl)).uniq h (A c (.inr rfl)))
end
theorem marked_line_fg_trdeg_one_ker_eq (ti : KummerCharactersInertiaOnLine) {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {n : ℕ} {x : Fin n → Q} {k κ : Type} [Field k] [CharZero k] [Field κ] [Algebra k κ]
    {ζ : ℕ → κ} {a : Fin n → k} (T : MarkedPuncturedLine p x ζ a) : T.M.FG ∧ Algebra.trdeg k T.M = 1 ∧ ∃ C : Set (ValuationSubring T.M), C.Finite ∧ T.h.ker = NuS T.M C {p} := by
  have cv := cv_marked_line_empty T
  choose V s v1 v2 _ using T.can
  have c : ∀ (W : ValuationSubring T.Ω) (f : T.M), (W.comap (algebraMap T.M T.Ω)).valuation f < 1 ↔ W.valuation f < 1 := fun W f => by
    rw [FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂, FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂]; exact or_congr (by simp) .rfl
  refine ⟨cv.1, cv.2.1, Set.range fun i => (V i).comap (algebraMap T.M T.Ω), Set.finite_range _, ?_⟩
  rw [proSigmaKernel_singleton_eq_maxProPUnramifiedKernel _ _ Fact.out, T.hk]
  refine congrArg sInf (Set.ext fun U => and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun W w => imp_congr_left (not_congr
    (exists_congr fun i => ⟨fun l => ?_, fun e => by rw [← e]; exact (c _ _).2 (v2 i)⟩)))
  obtain ⟨g, e⟩ := (((ti p k T.Ω T.M T.z _ T.gen T.tr (T.ep.map T.θ.toRingHom)).2.2 _ (isAlgebraic_algebraMap (a i))).2 _ (v1 i) (v2 i)).1 W w ((c _ _).1 l)
  exact ValuationSubring.ext _ _ fun f => (e f).symm.trans (by rw [show g.1 f = f from g.1.commutes f]; rfl)
theorem exists_algEquiv_compatible_markedLines (ti : KummerCharactersInertiaOnLine) {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [T2Space Q] {n : ℕ} {x : Fin n → Q} {k κ : Type} [Field k] [CharZero k] [Field κ] [Algebra k κ]
    [IsAlgClosure k κ] {ζ ζ' : ℕ → κ} {a a' : Fin n → k} (T : MarkedPuncturedLine p x ζ a) (T' : MarkedPuncturedLine p x ζ' a') (p2 : p ≠ 2) (sp : IsSubPadic p k) (cz : ∀ z : Q, (∀ y, z * y = y * z) → z = 1) [Nontrivial Q]
    (H : ∀ σ c d, T.IsGaloisActionOnMarkedLine σ c → T'.IsGaloisActionOnMarkedLine σ d → DifferByInner c d) : ∃ Θ : T'.Ω ≃ₐ[k] T.Ω, (∀ y, Θ (T'.θ y) = T.θ y) ∧ T'.M.map Θ = T.M ∧ ∀ s : Ge T.M, ∃ t : Ge T'.M, T'.h t = T.h s ∧ ∀ y, Θ (t.1 y) = s.1 (Θ y) := by
  obtain ⟨φ, a1, a2, a3, a4, a5, a6, a7⟩ := exists_outerAction_hom_ker_eq T cz
  obtain ⟨ψ, b1, b2, b3, b4, b5, b6, b7⟩ := exists_outerAction_hom_ker_eq T' cz
  have := isGalois_of_isAlgClosed_of_charZero T.M
  have := isGalois_of_isAlgClosed_of_charZero T'.M
  obtain ⟨E, _, _, _, _, i, j, c1, c2, c3, c4, c5⟩ := exists_common_quotient_of_homs φ ψ (fun s => by
      obtain ⟨t, e⟩ := b3 (φ s).1
      obtain ⟨q, o⟩ := (H _ _ _ (a2 s) (e ▸ b2 t)).symm
      obtain ⟨g, rfl⟩ := T'.hs q
      exact ⟨g * t, by rw [map_mul, b4]; exact Prod.ext (e.symm.trans (one_mul _).symm) (funext o)⟩) (fun t => by
      obtain ⟨s, e⟩ := a3 (ψ t).1
      obtain ⟨q, o⟩ := H _ _ _ (e ▸ a2 s) (b2 t)
      obtain ⟨g, rfl⟩ := T.hs q
      exact ⟨g * s, by rw [map_mul, a4]; exact Prod.ext ((one_mul _).trans e) (funext o).symm⟩) (by
      convert (isClosed_iInter fun y => (isOpen_compl_iff.1 (((a5 y).comp_continuous continuous_fst).prodMk ((b5 y).comp_continuous continuous_snd) {z | z.1 = z.2}ᶜ))).inter
        (isClosed_iInter fun q => isClosed_eq ((a6 q).comp continuous_fst) ((b6 q).comp continuous_snd)) using 1
      ext z
      exact Prod.ext_iff.trans (and_congr (AlgEquiv.ext_iff.trans (.symm Set.mem_iInter)) (funext_iff.trans (.symm Set.mem_iInter))))
  obtain ⟨d1, d2, C, d3, d4⟩ := marked_line_fg_trdeg_one_ker_eq ti T
  obtain ⟨e1, e2, C', e3, e4⟩ := marked_line_fg_trdeg_one_ker_eq ti T'
  obtain ⟨ε, f1⟩ := exists_algEquiv_algebraicClosure_coe_eq T.θ
  obtain ⟨ε', f2⟩ := exists_algEquiv_algebraicClosure_coe_eq T'.θ
  have nc : ∀ {G : Type} [Group G] (h : G →* Q), Function.Surjective h → ∃ x y : G, x * y * x⁻¹ * y⁻¹ ∉ h.ker := by
    intro G _ h s
    by_contra c
    obtain ⟨z, o⟩ := exists_ne (1 : Q)
    obtain ⟨z, rfl⟩ := s z
    exact o (cz _ (s.forall.2 fun y => by
      rw [← mul_inv_eq_iff_eq_mul, ← mul_inv_eq_one, ← h.map_inv, ← h.map_inv, ← h.map_mul, ← h.map_mul, ← h.map_mul]
      exact not_not.1 fun e => c ⟨z, y, e⟩))
  obtain ⟨f, ⟨Θ, g1, g2, g3⟩, -⟩ := OpenImageReduction.proPIsomorphismUniquelyGeometric_holds p {p} k T.Ω T'.Ω E T.M T'.M C C' (ε'.symm.trans ε) i j p2 rfl sp d1 d2 d3 c1 c3
    (by rw [← d4, ← a7]; ext s; simpa using c5 s 1) (d4 ▸ nc _ T.hs) e1 e2 e3 c2 c4 (by rw [← e4, ← b7]; ext s; simpa [eq_comm] using c5 1 s) (e4 ▸ nc _ T'.hs)
    fun s t o => ε'.surjective.forall₂.2 fun u v r => by
      rw [f2, f2, ← b1, ← (c5 s t).1 o] at r
      simp only [AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply, f1]
      rw [T'.θ.injective r, a1]
  refine ⟨Θ, fun y => by rw [← f2, g1, ← f1]; simp, IntermediateField.ext fun y => ⟨?_, fun m => (IntermediateField.mem_map _).2 ⟨_, (f.symm ⟨y, m⟩).2, (g2 _).trans (by simp)⟩⟩, fun s => ?_⟩
  · rintro ⟨y, m, rfl⟩
    exact (g2 ⟨y, m⟩).symm ▸ (f _).2
  let t : T'.Ω ≃ₐ[T'.M] T'.Ω := { (Θ.toRingEquiv.trans s.1.toRingEquiv).trans Θ.symm.toRingEquiv with
    commutes' := fun y => Θ.symm_apply_eq.2 (show s.1 (Θ y) = Θ y by rw [g2]; exact s.1.commutes _) }
  have t1 : ∀ y, Θ (t y) = s.1 (Θ y) := fun y => Θ.apply_symm_apply _
  clear_value t
  have t2 : t ∈ Ge T'.M := (mem_Ge_iff_fixes_algebraic _ t).2 fun y o => Θ.injective ((t1 y).trans ((mem_Ge_iff_fixes_algebraic _ _).1 s.2 _ (o.algHom Θ.toAlgHom)))
  have := fun y => congrFun (congrArg Prod.snd ((a4 s).symm.trans (((c5 _ _).1 (g3 _ t t1).symm).trans (b4 ⟨t, t2⟩)))) y
  refine ⟨⟨t, t2⟩, inv_mul_eq_one.1 (cz _ fun y => ?_), t1⟩
  rw [mul_assoc, mul_inv_eq_iff_eq_mul.1 (this y)]
  group
theorem rigidity_of_kummerClassesOfCrossRatios : PW → MarksGenerate → MarkCentralizersAndCentre → CompatibleRootsOfUnityExist₃ → KummerCharactersInertiaOnLine → G1 → MarkedLineOuterActionExists → KummerClassesOfCrossRatios → ActionFixesOrientation := by
  intro _ _ cz ru ti g1 _ kq p _ Q _ _ _ _ _ _ n x mk hP p2 k κ _ _ _ _ _ sp ζ ζ' a a' T T' H
  have := IsAlgClosure.isAlgClosed k (K := κ)
  have : CharZero κ := charZero_of_injective_algebraMap (algebraMap k κ).injective
  have := mk.1
  obtain ⟨u, v, w, a1, a2, a3⟩ : ∃ u v w : Fin n, u ≠ v ∧ u ≠ w ∧ v ≠ w := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, by simp, by simp, by simp⟩
  choose l hl using fun j => ((g1 p Q n x mk hP).2.1 u j).exists
  have l1 : ∀ j, u ≠ j → (l j (x u)).toAdd = 1 := fun j o => by simp [(hl j).2, o]
  have : Nontrivial Q := ⟨x u, 1, fun e => by simpa [e] using l1 v a1⟩
  obtain ⟨Θ, b1, b2, b3⟩ := exists_algEquiv_compatible_markedLines ti T T' p2 sp (cz p Q n x mk hP).2 H
  obtain ⟨V, s, v1, v2, v3, v4, v5⟩ := T.can u
  obtain ⟨t, t1, t2⟩ := b3 s
  have N0 := fun m => pow_pos (Fact.out : p.Prime).pos m
  have al := fun y : κ => (Algebra.IsAlgebraic.isAlgebraic (R := k) y).algHom T.θ
  have A : ∀ j, u ≠ j → ∀ m, ∃ r, r ^ p ^ m = (Θ T'.z - algebraMap k _ (a' u)) / (Θ T'.z - algebraMap k _ (a' j)) ∧ s.1 r = T.θ (ζ' m) * r := fun j o m => by
    choose r hr using fun m => IsAlgClosed.exists_pow_nat_eq ((T'.z - algebraMap k T'.Ω (a' u)) / (T'.z - algebraMap k _ (a' j))) (N0 m)
    refine ⟨Θ (r m), by rw [← map_pow, hr]; simp, ?_⟩
    rw [← t2, (kq p Q n x mk hP k κ ζ' a' T').1 u j _ (hl j) r hr t m, t1, v4, l1 j o, Function.comp_apply, ← map_pow, ((ru p κ).2 _ T'.ep).1, map_mul, b1]
  have B : HasValueAtPlace₄ V (Θ T'.z) (a' u) := hasValueAtPlace_of_valuation_ratio_ne_one v1 (T'.inj.ne a3) fun d o e => by
    obtain ⟨j, o', rfl⟩ : ∃ j, u ≠ j ∧ d = a' j := o.elim (⟨v, a1, ·⟩) (⟨w, a2, ·⟩)
    obtain ⟨r, c, d⟩ := A j o' 1
    exact (T'.ep 1).1.ne_one (by simpa using (Fact.out : p.Prime).one_lt) (T.θ.injective ((eq_one_of_inertia_apply_eq_mul_of_valuation_pow v1 v3 (N0 1).ne' (c ▸ e) (al _) d).trans (map_one _).symm))
  have G : k⟮Θ T'.z⟯ = k⟮T.z.1⟯ := by rw [T.gen, ← b2, ← congrArg (IntermediateField.map Θ.toAlgHom) T'.gen, adjoin_map, Set.image_singleton]; rfl
  have D := (valuation_le_valuation_sub_of_mem_adjoin₂ v1 v2 (sub_mem (G ▸ mem_adjoin_simple_self k _) (_root_.algebraMap_mem _ _)) B).antisymm
    (valuation_le_valuation_sub_of_mem_adjoin₂ v1 B (sub_mem (G ▸ mem_adjoin_simple_self k _) (_root_.algebraMap_mem _ _)) v2)
  have z0 : T.z.1 - algebraMap k _ (a u) ≠ 0 := fun e => T.tr (by rw [show T.z = algebraMap k _ (a u) from Subtype.ext (sub_eq_zero.1 e :)]; exact isAlgebraic_algebraMap _)
  funext m
  obtain ⟨r, c, d⟩ := A v a1 m
  obtain ⟨q, e⟩ := IsAlgClosed.exists_pow_nat_eq (T.z.1 - algebraMap k _ (a u)) (N0 m)
  refine (eq_of_div_eq_one (T.θ.injective ((eq_one_of_inertia_apply_eq_mul_of_valuation_pow v1 v3 (r := r / q) (N0 m).ne' ?_ (al (ζ' m / ζ m)) ?_).trans (map_one _).symm))).symm
  · rw [div_pow, c, e, map_div₀, map_div₀, (B.sub (hasValueAtPlace_algebraMap_const _)).one v1 (sub_ne_zero.2 (T'.inj.ne a1)), div_one, D, div_self ((_root_.map_ne_zero _).2 z0)]
  · rw [map_div₀, d, v5 m q e, map_div₀, mul_div_mul_comm]
end ProPGrothendieck.MarkedLine
