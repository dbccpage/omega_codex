import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.TameInertia
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.PadicPowers

noncomputable section
namespace ProPGrothendieck.MarkedLine
open IntermediateField PadicInt FinitelyGeneratedFields
variable {p : ℕ} [Fact p.Prime] {K Ω : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] {F : IntermediateField K Ω} {D : Set (ValuationSubring F)}
  {U : ValuationSubring Ω} {ζ : ℕ → Ω}
omit [CharZero K] [IsAlgClosed Ω] in
theorem eq_zero_of_isAlgebraic_of_place_valuation_lt_one (v : IsPlaceTrivialOnConstants K U) {x : Ω} (a : IsAlgebraic K x) (l : U.valuation x < 1) : x = 0 := ((valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ U x).1 l).resolve_right (· (v.2 _ a.inv))
omit [CharZero K] [IsAlgClosed Ω] in
theorem mem_geometricGalois_of_inertia (v : IsPlaceTrivialOnConstants K U) {s : Ω ≃ₐ[F] Ω} (i : In U s) : s ∈ Ge F := (hs_mem _).2 fun x a =>
  sub_eq_zero.1 (eq_zero_of_isAlgebraic_of_place_valuation_lt_one v ((a.algHom (s.toAlgHom.restrictScalars K)).sub a) (i x (v.2 x a)))
theorem not_valuation_lt_one_of_inertia_fixes_roots (ru : CompatibleRootsOfUnityExist₃) (cv : Cv F D) (h : IsCompatiblePrimitiveRootSystem₄ p ζ) (v : IsPlaceTrivialOnConstants K U) {a : Ω} (a0 : a ≠ 0)
    (o : ∀ s : Ω ≃ₐ[F] Ω, In U s → ∀ m r, r ^ p ^ m = a → s r = r) : ¬ U.valuation a < 1 := fun l => by
  have := cv.2.2.2.1
  have n : Transcendental K a := fun e => a0 (eq_zero_of_isAlgebraic_of_place_valuation_lt_one v e l)
  have := isAlgebraic_over_simple_adjoin ((hs_tr F).symm.trans cv.2.1) n
  obtain ⟨-, i, e⟩ := kummerCharactersInertiaOnLine_of_padicPowers padicPowers_holds₄ ru p K Ω K⟮a⟯ (AdjoinSimple.gen K a) ζ rfl (mt isAlgebraic_iff.1 n) h
  choose s s1 s2 using ((e 0 isAlgebraic_zero).2 U v (by simpa using l)).2.1
  obtain ⟨T, rfl⟩ := cv.1
  have : FiniteDimensional K⟮a⟯ (adjoin K⟮a⟯ (T : Set Ω)) := finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  obtain ⟨t, u, q, e⟩ := Finite.exists_ne_map_eq_of_infinite fun t => (s t).1.toAlgHom.comp (adjoin K⟮a⟯ (T : Set Ω)).val
  have le : adjoin K (T : Set Ω) ≤ (adjoin K⟮a⟯ (T : Set Ω)).restrictScalars K := adjoin_le_iff.2 (subset_adjoin _ _)
  choose r r1 using fun m => IsAlgClosed.exists_pow_nat_eq a (NeZero.pos (p ^ m))
  have := o (.ofRingEquiv (f := ((s u)⁻¹ * s t).1.toRingEquiv) fun y => (s u).1.symm_apply_eq.2 (DFunLike.congr_fun e ⟨y, le y.2⟩))
    (((i U v).2 ((s u)⁻¹ * s t)).1 fun y => by
      rw [← ((i U v).2 _).2 (s1 u), ← ((i U v).2 _).2 (s1 t) y]
      exact iff_of_eq (congrArg (· ∈ U) ((s u).1.apply_symm_apply _)))
  exact q (hasKummerValue_unique (r := r) (σ := (s u).1) h (fun m z => a0 (by simp [← r1 m, z, NeZero.ne p]))
    (fun m => ((s u).1.symm_apply_eq.1 (this m _ (r1 m))).symm.trans (s2 t m _ (by simp [r1]))) fun m => s2 u m _ (by simp [r1]))
theorem valuation_eq_one_of_inertia_fixes_roots (ru : CompatibleRootsOfUnityExist₃) (cv : Cv F D) (h : IsCompatiblePrimitiveRootSystem₄ p ζ) (v : IsPlaceTrivialOnConstants K U) {a : Ω} (a0 : a ≠ 0)
    (o : ∀ s : Ω ≃ₐ[F] Ω, In U s → ∀ m r, r ^ p ^ m = a → s r = r) : U.valuation a = 1 :=
  le_antisymm (not_lt.1 fun l => not_valuation_lt_one_of_inertia_fixes_roots ru cv h v (inv_ne_zero a0) (fun s i m r e => inv_injective (by rw [← map_inv₀, o s i m _ (by rw [inv_pow, e, inv_inv])]))
    (by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ l)) (not_lt.1 (not_valuation_lt_one_of_inertia_fixes_roots ru cv h v a0 o))
omit [CharZero K] [IsAlgClosed Ω] in
theorem hasValueAtPlace_pow (v : IsPlaceTrivialOnConstants K U) {w : Ω} {d : K} (a : HasValueAtPlace₄ U w d) (n : ℕ) : HasValueAtPlace₄ U (w ^ n) (d ^ n) := by
  induction n with
  | zero => simpa using hasValueAtPlace_algebraMap_const (V := U) (1 : K)
  | succ n o => simpa only [pow_succ] using o.mul v a
theorem exists_pow_eq_of_hasValueAtPlace_pow_of_fixed (dv : RationalPointDecomposition) (cv : Cv F D) (v : LiesOverRationalPointOutside F D U) {w : Ω} {e : K} {n : ℕ} (n0 : n ≠ 0) (a : HasValueAtPlace₄ U (w ^ n) e)
    (o : ∀ (s : Ω ≃ₐ[F] Ω) σ, StabilizesPlaceInducing U s σ → s w = w) : ∃ d, d ^ n = e := by
  have := cv.2.2.2.1
  obtain ⟨d1, d2, -⟩ := dv K Ω F D U cv
  obtain ⟨c, l⟩ := d1 v.1 w ((U.valuation_le_one_iff w).1 ((pow_le_one_iff n0).1 (map_pow U.valuation w n ▸ a.le v.1)))
  obtain ⟨d, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) c).2 fun σ => by
    obtain ⟨s, b⟩ := d2 v σ
    have := U.valuation.map_sub_lt l (valuation_map_eq_of_stabilizes₂ U s b.1 _ ▸ l)
    rw [map_sub s, o s σ b, sub_sub_sub_cancel_left, ← b.2] at this
    exact sub_eq_zero.1 (Subtype.ext (eq_zero_of_isAlgebraic_of_place_valuation_lt_one v.1 (mem_algebraicClosure_iff.1 (σ c - c).2) this))
  exact ⟨d, (hasValueAtPlace_pow v.1 l n).uniq v.1 a⟩
end ProPGrothendieck.MarkedLine
