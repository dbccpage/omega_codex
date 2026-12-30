import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.InvariantRoot

noncomputable section
namespace ProPGrothendieck.MarkedLine
open IntermediateField PadicInt FinitelyGeneratedFields PowerSeries LaurentSeries Filter
theorem integralSeriesToLaurent_C_eq_algebraMap {K : Type} [Field K] (O : ValuationSubring K) (c : O) : io O (C c) = algebraMap K K⸨X⸩ c := by
  simp [io, HahnSeries.algebraMap_apply']
theorem k5_of : CompatibleRootsOfUnityExist₃ → PowerDivisibleElementsFinite → RationalPointDecomposition → DiscChartExists → LL → DifferentialFormOfClass → K5 := by
  intro ru ok dv di ll hy p _ p2 K Ω _ _ _ _ _ _ F D O cv hO V W ζ c b lm ep sum h
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have := cv.2.2.2.1
  obtain ⟨ε, N, ev, ch, cd, inj, val⟩ := di p K Ω F D O cv hO V W lm
  choose r u un km using fun i => ll p K Ω F D O cv hO ε ζ (c i) ch cd ep (h i).1 (h i).2.1
  obtain ⟨fin, -, ok⟩ := ok p K
  have pl := fun m => (lm.1 m).1
  have vl : ∀ m ≥ N, ∀ (f : F) (e : K) a, e ≠ 0 → ε f = algebraMap K _ e * io O a → HasValueAtPlace₄ (V m) f (e * ev m a) := fun m l f e a e0 o => by
    have := (hasValueAtPlace_algebraMap_const e).mul (pl m) (val m l (f / algebraMap K F e) a (by rw [map_div₀, o, ε.commutes, mul_div_cancel_left₀ _ (by simpa using e0)]))
    rwa [show algebraMap K Ω e * (f / algebraMap K F e :) = f from mul_div_cancel₀ _ (by simpa using e0)] at this
  have uu : ∀ a : O⟦X⟧, constantCoeff a = 1 → IsUnit a := fun a o => isUnit_iff_constantCoeff.2 (o ▸ isUnit_one)
  have u0 : ∀ m (a : O⟦X⟧), constantCoeff a = 1 → (ev m a : K) ≠ 0 := fun m a o => by simpa using ((uu a o).map (ev m)).ne_zero
  have ge : ∀ᶠ m in hyperfilter ℕ, N ≤ m := Nat.hyperfilter_le_atTop (eventually_ge_atTop N)
  have g : ∀ i, ∃ γ, ∀ᶠ m in hyperfilter ℕ, b i m = γ * ev m (u i) := fun i => by
    choose f e v f1 e0 v1 f2 using (un i).2
    have b0 := fun m => ((h i).2.2 m).1
    have rt : ∀ m ≥ N, ∀ k, ∃ d, d ^ p ^ k = e k * (ev m (u i) / b i m) := fun m l k => by
      obtain ⟨ρ, r1, r2⟩ := ((h i).2.2 m).2
      obtain ⟨d, o⟩ := exists_pow_eq_of_hasValueAtPlace_pow_of_fixed dv cv (lm.1 m) (w := r i k / ρ k) (e := e k * ev m (u i * v k ^ p ^ k) / b i m) (NeZero.ne (p ^ k))
        (by rw [div_pow, f1, r1]; exact HasValueAtPlace₄.div (pl m) (by rw [div_mul_cancel₀ _ (b0 m)]; exact vl m l _ _ _ (e0 k) (f2 k)) (hasValueAtPlace_algebraMap_const _) (b0 m))
        fun s σ o => by rw [map_div₀, km, r2 s σ o, mul_div_mul_left _ _ (pow_ne_zero _ ((ep k).1.ne_zero (NeZero.ne _)))]
      have := u0 m _ (v1 k)
      exact ⟨d / ev m (v k), by rw [div_pow, o]; simp; field_simp⟩
    obtain ⟨γ, -, o⟩ := Ultrafilter.eq_pure_of_finite_mem (f := (hyperfilter ℕ).map fun m => ev N (u i) / b i N / (ev m (u i) / b i m)) fin (ge.mono fun m l k => by
      obtain ⟨d, d1⟩ := rt N le_rfl k
      obtain ⟨q, q1⟩ := rt m l k
      exact ⟨d / q, by rw [div_pow, d1, q1, mul_div_mul_left _ _ (e0 k)]⟩)
    refine ⟨γ * b i N / ev N (u i), (show ∀ᶠ m in hyperfilter ℕ, ev N (u i) / b i N / (ev m (u i) / b i m) = γ from Ultrafilter.mem_map.1 (o ▸ Ultrafilter.mem_pure.2 (Set.mem_singleton γ) :)).mono fun m l => ?_⟩
    have := u0 m _ (un i).1; have := u0 N _ (un i).1; have := b0 m; have := b0 N
    rw [← l]; field_simp
  choose γ g using g
  have γ0 : γ 0 ≠ 0 := fun z => let ⟨m, o⟩ := (g 0).exists; ((h 0).2.2 m).1 (by simp [o, z])
  obtain ⟨d, o⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors O) γ
  choose α o using o
  replace o : ∀ i, (α i : K) = d.1 * γ i := o
  have d0 : algebraMap K K⸨X⸩ d.1 ≠ 0 := by simp
  have E : C (α 0) * u 0 + C (α 1) * u 1 = C d.1 := sub_eq_zero.1 (by_contra fun n => (Set.Finite.of_finite_image (f := ev) (s := Set.Ici N ∩ _)
    (((ok O hO).2.2.2 _ n).subset (Set.image_inter_subset _ _ _ |>.trans Set.inter_subset_right |>.trans (Set.image_preimage_subset _ _))) (inj.mono Set.inter_subset_left)).notMem_hyperfilter
      ((ge.and ((g 0).and (g 1))).mono fun m l => ⟨l.1, Subtype.ext (by
        have := sum m
        simp [← algebraMap_eq, o, l.2.1, l.2.2] at this ⊢
        linear_combination d.1 * this)⟩))
  choose G G1 using fun i => (hy p p2 K Ω F D O cv hO ε ζ _ _ _ ch ep (h i).2.1 (un i) fun s _ => km i s).1
  have E1 := congrArg (io O) E
  have E2 := congrArg (fun x => io O (PowerSeries.derivative (R := O) x)) E
  simp only [map_add, Derivation.leibniz, derivative_C, smul_eq_mul, map_mul, map_zero, integralSeriesToLaurent_C_eq_algebraMap, o, G1] at E1 E2
  have E3 : ε (G 1) = algebraMap K _ (γ 0) * io O (u 0) * ε (G 1 - G 0) := mul_left_cancel₀ d0 (by rw [map_sub]; linear_combination E2 - ε (G 1) * E1)
  obtain ⟨a, A⟩ : ∃ a, ε a = algebraMap K _ (γ 0) * io O (u 0) := by
    by_cases z : G 1 - G 0 = 0
    · have : u 0 = 1 := derivative.ext ((HahnSeries.ofPowerSeries_injective (Γ := ℤ)).comp (map_injective _ O.subtype_injective)
        ((G1 0).trans (by rw [← sub_eq_zero.1 z, E3, z]; simp))) (by simp [(un 0).1])
      exact ⟨algebraMap K F (γ 0), by simp [this]⟩
    exact ⟨G 1 / (G 1 - G 0), by rw [map_div₀, E3, mul_div_cancel_right₀ _ ((map_ne_zero ε).2 z)]⟩
  have U0 := ((uu _ (un 0).1).map (io O)).ne_zero
  have Γ : algebraMap K K⸨X⸩ (γ 0) ≠ 0 := by simpa using γ0
  have a0 : a ≠ 0 := (map_ne_zero ε).1 (A ▸ mul_ne_zero Γ U0)
  have a1 : a.1 ≠ 0 := by simpa using a0
  obtain ⟨l, -, l1, l2⟩ := exists_kummerCharacter_trivial_on_inertia (M := F) ru ep a a1 fun s => s.1.commutes a
  choose ρ ρ1 using fun m => IsAlgClosed.exists_pow_nat_eq a.1 (NeZero.pos (p ^ m))
  classical
  have k : ∀ s ∈ Ge F, MovesRootsByKummerValue p ζ (c 0 s) s a := fun s m => (l1 ⟨s, m⟩ _).2 (sub_eq_zero.1 ((dif_pos m).symm.trans
    ((hy p p2 K Ω F _ O ⟨cv.1, cv.2.1, cv.2.2.1, ‹_›, cv.2.2.2.2.union ((dv K Ω F D W cv).2.2 a a0)⟩ hO ε ζ (fun s => if m : s ∈ Ge F then c 0 s - (l ⟨s, m⟩).toAdd else 0)
      (fun k => r 0 k / ρ k) 1 ch ep (fun U v n s i => ?_) ⟨map_one _, fun k => ?_⟩ fun s m k => ?_).2 rfl s m)))
  · refine ⟨a, (ge.and (g 0)).mono fun m l => l.2 ▸ vl m l.1 _ _ _ γ0 A, fun U v n => valuation_eq_one_of_inertia_fixes_roots ru cv ep v a1 fun s i m r e => ?_, fun r e s m n => k s m n _ (e n)⟩
    simpa [(h 0).2.1 U v n s i] using k s (mem_geometricGalois_of_inertia v i) m r e
  · have e := not_not.1 (not_and.1 (n ∘ .inr) fun c => v.2 _ (isAlgebraic_algebraMap c))
    beta_reduce
    rw [dif_pos (mem_geometricGalois_of_inertia v i), (h 0).2.1 U v (n ∘ .inl) s i, l2 U v (((U.valuation_le_one_iff _).2 ((ValuationSubring.valuation_le_one_iff _ a).1 e.le)).eq_of_not_lt
      fun l => e.not_lt ((valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ _ a).2 (.inr (((valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ U a.1).1 l).resolve_left a1)))) ⟨s, mem_geometricGalois_of_inertia v i⟩ i]
    simp
  · obtain ⟨f, e, v, f1, e0, v1, f2⟩ := (un 0).2 k
    refine ⟨f / a, e / γ 0, v, by rw [div_pow, f1, ρ1]; rfl, div_ne_zero e0 γ0, v1, ?_⟩
    rw [map_div₀, f2, A, map_mul, map_div₀, one_mul]; field_simp
  have := (((ru p Ω).2 ζ ep).2.1 k (c 0 s - (l ⟨s, m⟩).toAdd) (l ⟨s, m⟩).toAdd).1
  have z := (ep k).1.ne_zero (NeZero.ne _)
  beta_reduce
  rw [dif_pos m, map_div₀, km, (l1 ⟨s, m⟩ _).2 rfl k _ (ρ1 k), ← sub_add_cancel (c 0 s) (l ⟨s, m⟩).toAdd, this, sub_add_cancel]
  field_simp
end ProPGrothendieck.MarkedLine
