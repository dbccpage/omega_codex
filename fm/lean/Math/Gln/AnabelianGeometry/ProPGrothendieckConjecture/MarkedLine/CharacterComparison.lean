import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.OuterActionHomomorphism
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.TowerAutomorphism
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part01

noncomputable section
namespace ProPGrothendieck.MarkedLine
open IntermediateField
section
variable {p : ℕ} [Fact p.Prime] {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {M : IntermediateField k Ω} {V : ValuationSubring Ω}
theorem maxProPUnramifiedKernel_le_ker_of_inertia_trivial {C} (l : Ge M →* Multiplicative ℤ_[p]) (c : Continuous l) (h : ∀ V, IsPlaceTrivialOnConstants k V → V.comap (algebraMap M Ω) ∉ C → ∀ s : Ge M, FinitelyGeneratedFields.In V s.1 → l s = 1) : MaxProPUnramifiedKernel M C p ≤ l.ker := fun s o => by
  refine Multiplicative.toAdd.injective (PadicInt.ext_of_toZModPow.1 fun m => ?_)
  let φ := (PadicInt.toZModPow (p := p) m).toAddMonoidHom.toMultiplicative.comp l
  have : s ∈ φ.ker := Subgroup.mem_sInf.1 o _ ⟨inferInstance, ?_, ?_, fun V a b t i => by simp [φ, h V a b t i]⟩
  · simpa [φ] using this
  · exact ((FinitelyGeneratedFields.ab_lc p m).comp_continuous c).isOpen_fiber 0
  · rw [Subgroup.index_ker]
    have := Subgroup.card_subgroup_dvd_card φ.range
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, Nat.dvd_prime_pow Fact.out] at this
    exact this.imp fun _ o => o.2
theorem isAlgebraic_eq_zero_of_valuation_lt_one (h : IsPlaceTrivialOnConstants k V) {c : Ω} (a : IsAlgebraic k c) (l : V.valuation c < 1) : c = 0 := ((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ ..).1 l).resolve_right fun o => o (h.2 _ a.inv)
theorem valuation_sub_le_of_not_valuation_sub_lt_one (h : IsPlaceTrivialOnConstants k V) {z : Ω} (a : k) {b : k} (l : ¬ V.valuation (z - algebraMap k Ω b) < 1) : V.valuation (z - algebraMap k Ω a) ≤ V.valuation (z - algebraMap k Ω b) := by
  simpa using V.valuation.map_add_le le_rfl (((hasValueAtPlace_algebraMap_const (b - a)).le h).trans (not_lt.1 l))
theorem movesRootsByKummerValue_div [CharZero Ω] [IsAlgClosed Ω] (ru : CompatibleRootsOfUnityExist₃) {ζ : ℕ → Ω} (e : IsCompatiblePrimitiveRootSystem₄ p ζ) {s : Ω ≃ₐ[M] Ω} {t u f g} (o : g ≠ 0) (a : MovesRootsByKummerValue p ζ t s f) (b : MovesRootsByKummerValue p ζ u s g) : MovesRootsByKummerValue p ζ (t - u) s (f / g) := fun m r h => by
  have P : 0 < p ^ m := pow_pos (Fact.out : p.Prime).pos m
  obtain ⟨w, rfl⟩ := IsAlgClosed.exists_pow_nat_eq g P
  have := a m (r * w) (by rw [mul_pow, h, div_mul_cancel₀ _ o])
  rw [map_mul, b m w rfl, ← sub_add_cancel t u, (((ru p Ω).2 ζ e).2.1 m _ u).1] at this
  exact mul_right_cancel₀ (mul_ne_zero (pow_ne_zero _ ((e m).1.ne_zero P.ne')) fun o' => o (by rw [o', zero_pow P.ne'])) (this.trans (by ring))
end
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [T2Space Q] {n : ℕ} {x : Fin n → Q} {k κ : Type} [Field k] [CharZero k] [Field κ] [Algebra k κ]
  {ζ : ℕ → κ} {a : Fin n → k} (T : MarkedPuncturedLine p x ζ a)
omit [Fact p.Prime] [T2Space Q] [CharZero k] in
theorem coordinate_sub_algebraMap_ne_zero (b : k) : (T.z : T.Ω) - algebraMap k _ b ≠ 0 := fun o => T.tr (by
  rw [show T.z = algebraMap k _ b from Subtype.ext (sub_eq_zero.1 o)]; exact isAlgebraic_algebraMap b)
theorem exists_character_movesRootsByKummerValue_ratio (ru : CompatibleRootsOfUnityExist₃) (ti : KummerCharactersInertiaOnLine) (j k' : Fin n) : ∃ l, IsMarkDifferenceCharacter p x j k' l ∧ ∀ u, MovesRootsByKummerValue p (T.θ ∘ ζ) (l (T.h u)).toAdd u.1 ((T.z - algebraMap k _ (a j)) / (T.z - algebraMap k _ (a k'))) := by
  have := charZero_of_injective_algebraMap (algebraMap k T.Ω).injective
  have e : IsCompatiblePrimitiveRootSystem₄ p (T.θ ∘ ζ) := T.ep.map T.θ.toRingHom
  have t := (ti p k T.Ω T.M T.z _ T.gen T.tr e).1
  have f : ∀ b (s : Ge T.M), s.1 (T.z - algebraMap k _ b) = T.z - algebraMap k _ b := fun b s => s.1.commutes (T.z - algebraMap k _ b)
  obtain ⟨L, c, z, u⟩ := t _ (div_ne_zero (coordinate_sub_algebraMap_ne_zero T (a j)) (coordinate_sub_algebraMap_ne_zero T (a k'))) fun s => by rw [map_div₀, f, f]
  have N : T.h.ker ≤ L.ker := T.hk ▸ maxProPUnramifiedKernel_le_ker_of_inertia_trivial L c fun V h o => u V h (by
    have : ∀ i, ¬ V.valuation (T.z - algebraMap k T.Ω (a i)) < 1 := fun i l => o ⟨i, (FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ ..).2 (.inr (((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ ..).1 l).resolve_left (coordinate_sub_algebraMap_ne_zero T _)))⟩
    rw [map_div₀, (valuation_sub_le_of_not_valuation_sub_lt_one h _ (this _)).antisymm (valuation_sub_le_of_not_valuation_sub_lt_one h _ (this _)), div_self ((map_ne_zero _).2 (coordinate_sub_algebraMap_ne_zero T _))])
  have := compactSpace_Ge T.M
  obtain ⟨l, q⟩ : ∃ l : Q →* _, ∀ s, l (T.h s) = L s := ⟨T.h.liftOfSurjective T.hs ⟨L, N⟩, fun s => by simp⟩
  refine ⟨l, ⟨(T.hc.isClosedMap.isQuotientMap T.hc T.hs).continuous_iff.2 (c.congr fun s => (q s).symm), fun m => ?_⟩, fun s => q s ▸ (z s _).2 rfl⟩
  obtain ⟨V, s, h, v, i, r, w⟩ := T.can m
  have : ∀ j, MovesRootsByKummerValue p (T.θ ∘ ζ) (if m = j then 1 else 0) s.1 (T.z - algebraMap k _ (a j)) := fun j => by
    split_ifs with o
    · exact fun d y b => by rw [((ru p _).2 _ e).1, w d y (o ▸ b)]; rfl
    obtain ⟨L, -, z, u⟩ := t _ (coordinate_sub_algebraMap_ne_zero T (a j)) (f _)
    exact (z s _).2 (by rw [u V h ((HasValueAtPlace₄.sub v (hasValueAtPlace_algebraMap_const _)).one h (sub_ne_zero.2 (T.inj.ne o))) s i]; rfl)
  rw [← r, q]
  exact ((z s _).1 (movesRootsByKummerValue_div ru e (coordinate_sub_algebraMap_ne_zero T _) (this j) (this k'))).symm
variable [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q] [IsAlgClosure k κ]
theorem exists_stabilizing_conj_padicPow_cyclotomic (ru : CompatibleRootsOfUnityExist₃) (ti : KummerCharactersInertiaOnLine) (pp : ∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) (i : Fin n) : ∃ V, IsPlaceTrivialOnConstants k V ∧ HasValueAtPlace₄ V (T.z : T.Ω) (a i) ∧
    ∀ (σ : κ ≃ₐ[k] κ) (c : Q → Q) (s : T.Ω ≃ₐ[T.M] T.Ω), (∀ y, T.θ (σ y) = s (T.θ y)) → (∀ u v : Ge T.M, v.1 = s * u.1 * s⁻¹ → T.h v = c (T.h u)) →
      ∃ g : Ge T.M, (∀ y, (g.1⁻¹ * s) y ∈ V ↔ y ∈ V) ∧ IsPadicPower₅ p (x i) (ck p σ) ((T.h g)⁻¹ * c (x i) * T.h g) := by
  have := charZero_of_injective_algebraMap (algebraMap k T.Ω).injective
  have := charZero_of_injective_algebraMap (algebraMap k κ).injective
  have := IsAlgClosure.isAlgClosed k (K := κ)
  have e : IsCompatiblePrimitiveRootSystem₄ p (T.θ ∘ ζ) := T.ep.map T.θ.toRingHom
  obtain ⟨V, t, h, v, j, r, w⟩ := T.can i
  obtain ⟨-, B, A⟩ := ti p k T.Ω T.M T.z _ T.gen T.tr e
  obtain ⟨c1, -, c2⟩ := (A _ (isAlgebraic_algebraMap (a i))).2 V h v
  have f : ∀ (s : T.Ω ≃ₐ[T.M] T.Ω), s (T.z - algebraMap k _ (a i)) = T.z - algebraMap k _ (a i) := fun s => s.commutes (T.z - algebraMap k _ (a i))
  refine ⟨V, h, v, fun σ c s s1 s2 => ?_⟩
  obtain ⟨g, o⟩ := c1 _ (place_comap_algEquiv_symm (s.restrictScalars k) h) (f s ▸ (ac_lt s.toRingEquiv (by simp) _).2 v)
  have o : ∀ y, (g.1⁻¹ * s) y ∈ V ↔ y ∈ V := fun y => by simpa using (o ((g.1⁻¹ * s) y)).symm
  refine ⟨g, o, ?_⟩
  rw [← r, ← s2 t ⟨_, (Ge_normal₃ T.M).1 _ t.2 s⟩ rfl, ← map_inv, ← map_mul, ← map_mul]
  refine c2 Q pp _ T.hc _ _ _ j (((B V h).2 _).1 ((g.1⁻¹ * s).surjective.forall.2 fun y => ?_)) (fun m r b => by rw [((ru p _).2 _ e).1]; exact w m r b)
    fun m => (g.1⁻¹ * s).surjective.forall.2 fun y b => ?_
  · simpa using (o _).trans ((((B V h).2 t).2 j y).trans (o y).symm)
  have := w m y ((g.1⁻¹ * s).injective (by rw [map_pow, b, f]))
  have z := (mem_Ge_iff_fixes_algebraic _ _).1 (g⁻¹).2 _ ((Algebra.IsAlgebraic.isAlgebraic (σ (ζ m))).algHom T.θ)
  simp at z
  simp [this, ← s1, z, ← ((ru p κ).2 ζ T.ep).2.2.2.2 k σ m, ← map_pow]
theorem kummerClassesOfCrossRatios_of_outerActionExists : PW → MarksGenerate → CompatibleRootsOfUnityExist₃ → KummerCharactersInertiaOnLine → G1 → MarkedLineOuterActionExists → KummerClassesOfCrossRatios := fun _ _ ru ti g1 ac p _ Q _ _ _ _ _ _ n x mk pp k κ _ _ _ _ _ ζ a T => by
  obtain ⟨-, g, -, -, -, G⟩ := g1 p Q n x mk pp
  refine ⟨fun j k' l h r o u m => ?_, fun i i' j k' o => ?_⟩
  · obtain ⟨l', b, c⟩ := exists_character_movesRootsByKummerValue_ratio T ru ti j k'
    exact (g j k').unique b h ▸ c u m _ (o m)
  have := charZero_of_injective_algebraMap (algebraMap k κ).injective
  have := IsAlgClosure.isAlgClosed k (K := κ)
  have P : ∀ m, 0 < p ^ m := pow_pos (Fact.out : p.Prime).pos
  obtain ⟨l, b, z⟩ := exists_character_movesRootsByKummerValue_ratio T ru ti j k'
  obtain ⟨f, e⟩ : ∃ f : T.M, f.1 = (T.z - algebraMap k _ (a j)) / (T.z - algebraMap k _ (a k')) := ⟨(T.z - algebraMap k _ (a j)) / (T.z - algebraMap k _ (a k')), rfl⟩
  have f0 : f.1 ≠ 0 := e ▸ div_ne_zero (coordinate_sub_algebraMap_ne_zero T _) (coordinate_sub_algebraMap_ne_zero T _)
  choose r hr using fun m => IsAlgClosed.exists_pow_nat_eq f.1 (P m)
  choose V h v w using exists_stabilizing_conj_padicPow_cyclotomic T ru ti pp
  have al := fun y => (Algebra.IsAlgebraic.isAlgebraic (R := k) y).algHom T.θ
  have d := fun {i j} (o : i ≠ j) => sub_ne_zero.2 (T.inj.ne o)
  have : ∀ i ≠ k', ∀ m, ∃ ρ, (V i).valuation (r m - T.θ ρ) < 1 ∧ ρ ^ p ^ m = algebraMap k κ ((a i - a j) / (a i - a k')) := fun i o m => by
    have q : HasValueAtPlace₄ (V i) f.1 ((a i - a j) / (a i - a k')) := e ▸ HasValueAtPlace₄.div (h i) (by rw [div_mul_cancel₀ _ (d o)]; exact (v i).sub (hasValueAtPlace_algebraMap_const _)) ((v i).sub (hasValueAtPlace_algebraMap_const _)) (d o)
    have s : r m ∈ V i := ((V i).valuation_le_one_iff _).1 ((pow_le_one_iff (P m).ne').1 (by rw [← map_pow, hr]; exact q.le (h i)))
    obtain ⟨c, c1, c2⟩ := ((ti p k T.Ω T.M T.z _ T.gen T.tr (T.ep.map T.θ.toRingHom)).2.1 _ (h i)).1 _ s
    obtain ⟨ε, t⟩ := exists_algEquiv_algebraicClosure_coe_eq T.θ
    obtain ⟨ρ, rfl⟩ : ∃ ρ, T.θ ρ = c := ⟨ε.symm ⟨c, mem_algebraicClosure_iff.2 c1⟩, by simp [← t]⟩
    refine ⟨ρ, c2, T.θ.injective (sub_eq_zero.1 (isAlgebraic_eq_zero_of_valuation_lt_one (h i) ((al _).sub (al _)) ?_))⟩
    obtain ⟨y, u⟩ := sub_dvd_pow_sub_pow (⟨_, s⟩ : V i) ⟨_, (h i).2 _ c1⟩ (p ^ m)
    have u : f.1 - T.θ ρ ^ p ^ m = (r m - T.θ ρ) * y := hr m ▸ congrArg Subtype.val u
    simpa using (V i).valuation.map_sub_lt q (y := f.1 - T.θ ρ ^ p ^ m) (by rw [u, map_mul]; exact mul_lt_one_of_lt_of_le c2 ((V i).valuation_le_one y))
  choose! ρ h1 h2 using this
  have := d o.1; have := d o.2.1; have := d o.2.2.2
  have r0 : ∀ m, ρ i m ≠ 0 := fun m t => (map_ne_zero (algebraMap k κ)).2 (div_ne_zero (d o.1) (d o.2.1)) (by rw [← h2 i o.2.1 m, t, zero_pow (P m).ne'])
  refine ⟨fun m => ρ i' m / ρ i m, fun m => by rw [div_pow, h2 _ o.2.1, h2 _ o.2.2.2, ← map_div₀, cr]; congr 1; field_simp, fun σ c t m => ?_⟩
  obtain ⟨A, B⟩ := ac p Q n x mk pp k κ ζ a T
  obtain ⟨β, -, rfl⟩ := (B σ c).1 t
  obtain ⟨s, s1, s2⟩ := t
  choose u u1 u2 using fun i => w i σ _ s s1 s2
  have f1 : ∀ s : T.Ω ≃ₐ[T.M] T.Ω, s (r m) ^ p ^ m = f := fun s => by rw [← map_pow, hr]; exact s.commutes f
  have r1 : r m ≠ 0 := fun t => f0 (by rw [← hr m, t, zero_pow (P m).ne'])
  have a1 : IsAlgebraic k (s (r m) / r m) := .of_pow (P m) (by rw [div_pow, f1, hr, div_self f0]; exact isAlgebraic_one)
  have E : ∀ i ≠ k', s (r m) / r m * T.θ (ρ i m) = T.θ (ζ m ^ (PadicInt.toZModPow m (l (T.h (u i))).toAdd).val * σ (ρ i m)) := fun i o => by
    have y := (mem_Ge_iff_fixes_algebraic _ _).1 (u i)⁻¹.2 _ (al (σ (ρ i m)))
    have q := z (u i) m _ ((f1 ((u i).1⁻¹ * s)).trans e)
    have t := (ac_lt ((u i).1⁻¹ * s).toRingEquiv (u1 i) _).2 (h1 i o m)
    simp [← s1] at y q t
    rw [y] at t
    have L := fun {c y} (b : IsAlgebraic k c) (d : (V i).valuation y < 1) => ((V i).valuation.map_mul y c).trans_lt (mul_lt_one_of_lt_of_le d (((V i).valuation_le_one_iff _).2 ((h i).2 _ b)))
    refine sub_eq_zero.1 (isAlgebraic_eq_zero_of_valuation_lt_one (h i) ((a1.mul (al _)).sub (al _)) ?_)
    convert (V i).valuation.map_sub_lt (L ((al (ζ m)).pow (PadicInt.toZModPow m (l (T.h (u i))).toAdd).val) t) (L a1 (h1 i o m)) using 2
    rw [map_mul, map_pow, sub_mul, sub_mul, mul_div_cancel₀ _ r1, mul_comm _ (T.θ (ζ m) ^ _), ← q]; ring
  have F := T.θ.injective (((map_mul ..).trans ((congrArg (· * T.θ (ρ i' m)) (E i o.2.1)).symm.trans ((mul_right_comm ..).trans (congrArg (· * T.θ (ρ i m)) (E i' o.2.2.2))))).trans (map_mul ..).symm)
  rw [← sub_add_cancel (l (T.h (u i))).toAdd (l (T.h (u i'))).toAdd, (((ru p κ).2 ζ T.ep).2.1 m _ _).1] at F
  rw [(G i i' j k' o).1 _ _ _ l u2 b, map_div₀, ← mul_div_assoc, div_eq_div_iff ((map_ne_zero σ).2 (r0 m)) (r0 m)]
  exact mul_left_cancel₀ (pow_ne_zero (PadicInt.toZModPow m (l (T.h (u i'))).toAdd).val ((T.ep m).1.ne_zero (P m).ne')) (by linear_combination -F)
end ProPGrothendieck.MarkedLine
