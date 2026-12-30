import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.ConjugateValuations

noncomputable section
namespace ProPGrothendieck.MarkedLine
open IntermediateField PadicInt FinitelyGeneratedFields
section
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {V : ValuationSubring Ω} {M : IntermediateField k Ω}
theorem eq_one_of_inertia_apply_eq_mul (v : IsPlaceTrivialOnConstants k V) {s : Ω → Ω} (i : In V s) {r c : Ω} (o : V.valuation r = 1) (a : IsAlgebraic k c) (e : s r = c * r) : c = 1 := by
  have := i r ((V.valuation_le_one_iff r).1 o.le)
  rw [e, ← sub_one_mul, map_mul, o, mul_one, valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂] at this
  exact sub_eq_zero.1 (this.resolve_right (· (v.2 _ (a.sub isAlgebraic_one).inv)))
theorem stabilizes_iff_inertia [IsAlgClosed Ω] (d : Algebra.trdeg k Ω = 1) (v : IsPlaceTrivialOnConstants k V) (s : Ge M) : (∀ y, s.1 y ∈ V ↔ y ∈ V) ↔ In V s.1 := by
  refine ⟨fun h y m => ?_, fun i y => ⟨fun m => by_contra fun n => ?_, fun m => by simpa using add_mem ((V.valuation_le_one_iff _).1 (i y m).le) m⟩⟩
  · obtain ⟨c, l⟩ := exists_algebraicClosure_valuation_sub_lt_one d v m
    have : V.valuation (s.1 (y - c)) < 1 := by rwa [valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂, map_eq_zero, ← map_inv₀, h, ← valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂]
    rw [map_sub, (hs_mem _).1 s.2 _ (mem_algebraicClosure_iff.1 c.2)] at this
    simpa using V.valuation.map_sub_lt this l
  have := V.valuation.map_add_lt (i _ ((V.mem_or_inv_mem y).resolve_left n)) ((valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ V y⁻¹).2 (.inr (by simpa using n)))
  rw [sub_add_cancel, valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂] at this
  exact this.elim (fun e => n (by simp [show y = 0 by simpa using e])) (by simp [m])
variable {p : ℕ} [Fact p.Prime] [CharZero Ω] [IsAlgClosed Ω] [Algebra.IsAlgebraic M Ω] {ζ : ℕ → Ω}
theorem exists_kummerCharacter_trivial_on_inertia (ru : CompatibleRootsOfUnityExist₃) (h : IsCompatiblePrimitiveRootSystem₄ p ζ) (f : Ω) (f0 : f ≠ 0) (fx : ∀ s : Ge M, s.1 f = f) : ∃ l : Ge M →* Multiplicative ℤ_[p], Continuous l ∧ (∀ s t, MovesRootsByKummerValue p ζ t s.1 f ↔ t = (l s).toAdd) ∧
    ∀ V, IsPlaceTrivialOnConstants k V → V.valuation f = 1 → ∀ s : Ge M, In V s.1 → l s = 1 := by
  obtain ⟨-, a, b, -⟩ := (ru p Ω).2 ζ h
  choose R e using fun x : Ω => IsAlgClosed.exists_pow_nat_eq x (NeZero.pos p)
  obtain ⟨r, r0, r1⟩ : ∃ r : ℕ → Ω, r 0 = f ∧ ∀ m, r (m + 1) ^ p = r m := ⟨Nat.rec f fun _ => R, rfl, fun _ => e _⟩
  have r2 : ∀ m, r m ^ p ^ m = f := Nat.rec (by simpa using r0) fun m o => by rw [pow_succ', pow_mul, r1, o]
  have r3 : ∀ m, r m ≠ 0 := fun m z => f0 (by simp [← r2 m, z, NeZero.ne p])
  have al : ∀ m (x : Ω), x ^ p ^ m = 1 → IsAlgebraic k x := fun m x o => .of_pow (NeZero.pos _) (o ▸ isAlgebraic_one)
  choose t t1 t2 using fun s : Ge M => b (fun m => s.1 (r m) / r m) (by simp [*]) fun m => by rw [div_pow, ← map_pow, r1]
  simp only [div_eq_iff (r3 _)] at t1 t2
  refine ⟨.mk' (fun s => .ofAdd (t s)) fun s u => congrArg _ (t2 _ (t s + t u) fun m => ?_).symm, continuous_ofAdd.comp ((et_cont_iff _).2 fun m =>
    .desc _ (fun x => ζ m ^ x.val * r m) (by convert (isLocallyConstant_algEquiv_apply₃ (A := M) (r m)).comp_continuous continuous_subtype_val using 1; exact funext fun s => (t1 s m).symm) fun x y o =>
      ZMod.val_injective _ ((h m).1.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) (mul_right_cancel₀ (r3 m) o))),
    fun s u => ⟨fun o => t2 s u fun m => o m _ (r2 m), by
      rintro rfl m x o
      rw [← div_mul_cancel₀ x (r3 m), map_mul, t1, (hs_mem _).1 s.2 _ (al m _ (by rw [div_pow, o, r2, div_self f0])), mul_left_comm]; rfl⟩,
    fun V v o s i => congrArg Multiplicative.ofAdd (t2 s 0 fun m => ?_).symm⟩
  · rw [Subgroup.coe_mul, AlgEquiv.mul_apply, t1, map_mul, map_pow, t1, (hs_mem _).1 s.2 _ (al m _ (h m).1.1), (a ..).1]; ring
  rw [t1, eq_one_of_inertia_apply_eq_mul v i ((pow_eq_one_iff_left (NeZero.ne (p ^ m))).1 (by rw [← map_pow, r2, o])) ((al m _ (h m).1.1).pow _) (t1 s m)]; simp
end
theorem kummerCharactersInertiaOnLine_of_padicPowers : PW → CompatibleRootsOfUnityExist₃ → KummerCharactersInertiaOnLine := by
  intro _ ru p _ k Ω _ _ _ _ _ M _ z ζ e n h
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  have := hs_gal M
  have := compactSpace_Ge M
  replace n : Transcendental k z.1 := mt isAlgebraic_iff.2 n
  have d : Algebra.trdeg k Ω = 1 := have : Algebra.IsAlgebraic k⟮z.1⟯ Ω := e.symm ▸ ‹_›; (hs_tr _).symm.trans (Cv_adjoin_of_transcendental _ n).2.1
  have d' : Algebra.trdeg (algebraicClosure k Ω) Ω = 1 := by rw [← d, ← trdeg_add_eq k (algebraicClosure k Ω), trdeg_eq_zero (R := k), zero_add]
  have q : ∀ {V}, IsPlaceTrivialOnConstants k V → ∀ c, algebraMap (algebraicClosure k Ω) Ω c ∈ V := fun v c => v.2 _ (mem_algebraicClosure_iff.1 c.2)
  refine ⟨exists_kummerCharacter_trivial_on_inertia ru h, fun V v => ⟨fun y m => let ⟨c, l⟩ := exists_algebraicClosure_valuation_sub_lt_one d v m; ⟨c, mem_algebraicClosure_iff.1 c.2, l⟩, stabilizes_iff_inertia d v⟩, fun a al =>
    ⟨(exists_valuationSubring_valuation_sub_const_lt_one _ n.algebraicClosure ⟨a, mem_algebraicClosure_iff.2 al⟩).imp fun V v => ⟨⟨v.1, fun x o => v.2.1 ⟨x, mem_algebraicClosure_iff.2 o⟩⟩, v.2.2⟩, fun V v o => ?_⟩⟩
  have tr : ∀ m r, r ^ m = z - a → Transcendental (algebraicClosure k Ω) r := fun m r b => Transcendental.algebraicClosure fun c => n (by simpa [b] using (c.pow m).add al)
  have u := tr 1 _ (pow_one _)
  have u0 : z - a ≠ 0 := fun b => u (b ▸ isAlgebraic_zero)
  have cj : ∀ m r r' W, r ^ m = z - a → r' ^ m = z - a → IsPlaceTrivialOnConstants k W → W.valuation (z - a) < 1 → ∃ g : Ge M, g.1 r = r' ∧ ∀ y, g.1 y ∈ W ↔ y ∈ V := fun m r r' W b c w l => by
    obtain ⟨g, g1, g2⟩ := exists_ringEquiv_conj_valuationSubring d' (tr m r b) (q v) (lt_of_pow_lt_pow_left' m (by rwa [← map_pow, b, one_pow])) (tr m r' c) (q w) (lt_of_pow_lt_pow_left' m (by rwa [← map_pow, c, one_pow]))
    have f : ∀ x, IsAlgebraic k x → g x = x := fun x o => g1 ⟨x, mem_algebraicClosure_iff.2 o⟩
    have : ∀ x ∈ k⟮z.1⟯, g x = x := fun x o => adjoin_induction k (p := fun x _ => g x = x) (by rintro _ rfl; rw [← sub_left_inj (a := a), ← c, ← g2.1, ← map_pow, b, map_sub, f a al])
      (fun c => f _ (isAlgebraic_algebraMap c)) (by simp +contextual) (by simp +contextual) (by simp +contextual) o
    exact ⟨⟨.ofRingEquiv (f := g) fun x => this x (e.ge x.2), (hs_mem _).2 f⟩, g2⟩
  obtain ⟨l, l1, l2, -⟩ := exists_kummerCharacter_trivial_on_inertia ru h _ u0 fun s : Ge M => by rw [map_sub, (hs_mem _).1 s.2 a al]; exact congrArg (· - a) (s.1.commutes z)
  let D : Subgroup (Ge M) := ⟨⟨⟨{s | ∀ y, s.1 y ∈ V ↔ y ∈ V}, fun b c y => (b _).trans (c y)⟩, fun _ => .rfl⟩, fun {s} b y => (b _).symm.trans (by simp)⟩
  have : CompactSpace D := isCompact_iff_compactSpace.1 (IsClosed.isCompact (Set.ofPred_forall _ ▸ isClosed_iInter fun y =>
    ⟨(isLocallyConstant_algEquiv_apply₃ (A := M) y).comp_continuous continuous_subtype_val {x | x ∈ V ↔ y ∈ V}ᶜ⟩ :))
  have c : Continuous (l.comp D.subtype) := l1.comp continuous_subtype_val
  have rt := fun m => IsAlgClosed.exists_pow_nat_eq (z - a) (NeZero.pos (p ^ m))
  have r0 : ∀ {m r}, r ^ p ^ m = z - a → r ≠ 0 := fun b c => tr _ _ b (c ▸ isAlgebraic_zero)
  have su : Function.Surjective (l.comp D.subtype) := fun t => (isCompact_range c).isClosed.closure_subset (Metric.mem_closure_range_iff.2 fun ε b => by
    obtain ⟨m, b⟩ := exists_pow_neg_lt p b
    obtain ⟨r, f⟩ := rt m
    obtain ⟨g, g1, g2⟩ := cj _ r (ζ m ^ (toZModPow m t.toAdd).val * r) V f (by rw [mul_pow, pow_right_comm, (h m).1.1, one_pow, one_mul, f]) v o
    exact ⟨⟨g, g2⟩, ((et_red_iff m _ _).1 (ZMod.val_injective _ ((h m).1.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
      (mul_right_cancel₀ (r0 f) (g1.symm.trans ((l2 g _).2 rfl m r f)))))).trans_lt b⟩)
  refine ⟨fun W w b => (cj 1 _ _ W (pow_one _) (pow_one _) w b).imp fun _ => And.right, fun t => let ⟨s, b⟩ := su (.ofAdd t); ⟨s, (stabilizes_iff_inertia d v _).1 s.2, (l2 ..).2 (congrArg Multiplicative.toAdd b).symm⟩, ?_⟩
  intro Q _ _ _ _ _ _ hP φ φc s s' t i i' b b'
  have kk : (l.comp D.subtype).ker ≤ (φ.comp D.subtype).ker := fun s b => continuous_hom_trivial_of_characters_trivial p Ω (G := (D ⊓ l.ker).map (Ge M).subtype) (fun κ k1 k2 g => by
    have al : ∀ g, IsAlgebraic k (κ g).1 := fun g => let ⟨m, b⟩ := k2 g; .of_pow (NeZero.pos (p ^ m)) (by rw [← Units.val_pow_eq_pow_val, b]; exact isAlgebraic_one)
    obtain ⟨r, r1, r2⟩ := @km M Ω _ (algebraRat.charZero _) _ _ (@IsAlgClosure.mk _ _ _ _ _ (_) ‹_› ‹_›) _ κ k1 fun g x => (hs_mem _).1 (Subgroup.map_subtype_le _ g.2) _ (al x)
    obtain ⟨e, e0, x, y, f⟩ := exists_valuation_pow_eq_pow_div_pow d' u (q v) o r1
    obtain ⟨m, e, e1, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd e0 p (Fact.out : p.Prime).ne_one
    obtain ⟨ρ, w⟩ := rt m
    obtain ⟨j, k2⟩ := k2 g
    have r2 := r2 g
    obtain ⟨_, g, ⟨g1, g2⟩, rfl⟩ := g
    have : g.1 ρ = ρ := by simpa using (l2 g 0).2 (congrArg Multiplicative.toAdd g2).symm m ρ w
    refine (pow_eq_one_iff_of_coprime (((Fact.out : p.Prime).coprime_iff_not_dvd.2 e1).pow_left j)).1 ⟨k2, Units.ext (eq_one_of_inertia_apply_eq_mul v ((stabilizes_iff_inertia d v g).1 g1) (r := r ^ e / (ρ ^ x / ρ ^ y))
      ((pow_eq_one_iff_left (NeZero.ne (p ^ m))).1 ?_) ((al _).pow e) (by simp [this, show g.1 r = _ from r2, mul_pow, mul_div_assoc]))⟩
    rw [← map_pow, div_pow, div_pow, pow_right_comm ρ x, pow_right_comm ρ y, w, ← pow_mul', map_div₀, map_pow, f, map_div₀, map_pow, map_pow, div_self (by simp [u0])])
    Q hP (φ.comp (Subgroup.inclusion (Subgroup.map_subtype_le _))) (φc.comp (continuous_subtype_val.subtype_mk _)) ⟨s.1.1, s.1, ⟨s.2, b⟩, rfl⟩
  let E := (l.comp D.subtype).liftOfRightInverse _ (Function.rightInverse_surjInv su) ⟨_, kk⟩
  have f : ∀ x : D, E (l x) = φ x := fun x => (l.comp D.subtype).liftOfRightInverse_comp_apply _ _ _ x
  exact ⟨E, (c.isClosedMap.isQuotientMap c su).continuous_iff.2 ((φc.comp continuous_subtype_val).congr fun x => (f x).symm),
    (l2 ..).1 b ▸ f ⟨s, (stabilizes_iff_inertia d v s).2 i⟩, (l2 ..).1 b' ▸ f ⟨s', (stabilizes_iff_inertia d v s').2 i'⟩⟩
end ProPGrothendieck.MarkedLine
