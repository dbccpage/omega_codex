import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.MultiplicativeMaps.Multiplicativity
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.AdditiveCharacterCongruences.SeparatingFunctions
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.AdditiveCharacterCongruences.CharacterExpansion

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace PuncturedLineFrobeniusOrbits

variable {l : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem iteratedFwdDiff_eq {A R : Type} [AddCommGroup A] [CommRing R] :
    ∀ (r : ℕ) (h : Fin r → A) (f : A → R), iteratedFwdDiff h f = FunctionFieldLFunctionRoots.iterDiff r h f
  | 0, _, _ => rfl
  | r + 1, h, f => by
    funext x
    have e : iteratedFwdDiff h f = fwdDiff (h 0) (iteratedFwdDiff (fun i : Fin r => h i.succ) f) := by
      unfold iteratedFwdDiff; rw [List.ofFn_succ, List.foldr_cons]
    rw [e, iteratedFwdDiff_eq r]; rfl

theorem mul_mem_riemannRochSpace_add₃ {D D' : B.HDiv ka K} {s t : K} (hs : s ∈ B.LSp D) (ht : t ∈ B.LSp D') :
    s * t ∈ B.LSp (D + D') := by
  rw [FunctionFieldLFunctionRoots.mem_LSp_iff_inL₂] at hs ht ⊢
  intro V u hu
  rw [map_mul, Finsupp.add_apply, neg_add, zpow_add₀ (B.Voc_unif_ne_zero V hu)]
  exact mul_le_mul' (hs V u hu) (ht V u hu)

theorem riemannRochSpace_single_mono (d : AutomorphicLevelData l ka K) {M M' : ℕ} (h : M ≤ M') {s : K}
    (hs : s ∈ B.LSp (Finsupp.single d.x0 (M : ℤ))) : s ∈ B.LSp (Finsupp.single d.x0 (M' : ℤ)) :=
  FunctionFieldLFunctionRoots.LSp_mono (FunctionFieldLFunctionRoots.divisor_single_le_single d.x0 (by exact_mod_cast h)) hs

theorem hasPolesOnlyAtBase_add {d : AutomorphicLevelData l ka K} {s t : K} (hs : hasPolesOnlyAtBase d s) (ht : hasPolesOnlyAtBase d t) :
    hasPolesOnlyAtBase d (s + t) := by
  obtain ⟨M, hM⟩ := hs; obtain ⟨M', hM'⟩ := ht
  exact ⟨M + M', Submodule.add_mem _ (riemannRochSpace_single_mono d (Nat.le_add_right M M') hM)
    (riemannRochSpace_single_mono d (Nat.le_add_left M' M) hM')⟩

theorem hasPolesOnlyAtBase_mul {d : AutomorphicLevelData l ka K} {s t : K} (hs : hasPolesOnlyAtBase d s) (ht : hasPolesOnlyAtBase d t) :
    hasPolesOnlyAtBase d (s * t) := by
  obtain ⟨M, hM⟩ := hs; obtain ⟨M', hM'⟩ := ht
  refine ⟨M + M', ?_⟩
  have := mul_mem_riemannRochSpace_add₃ hM hM'
  rwa [← Finsupp.single_add, ← Nat.cast_add] at this

theorem O_nat (d : AutomorphicLevelData l ka K) (n : ℕ) : hasPolesOnlyAtBase d (n : K) := by
  refine ⟨0, ?_⟩
  have h := nsmul_mem (FunctionFieldLFunctionRoots.one_mem_LSp_of_nonneg (E := Finsupp.single d.x0 ((0 : ℕ) : ℤ))
    (Finsupp.single_nonneg.2 le_rfl)) n
  rwa [nsmul_one] at h

theorem exists_pow_eq_one_algebraicClosure_zmod {p : ℕ} [Fact p.Prime] (c : AlgebraicClosure (ZMod p)) (hc : c ≠ 0) :
    ∃ n : ℕ, 0 < n ∧ c ^ n = 1 := by
  have hi : IsIntegral (ZMod p) c := Algebra.IsIntegral.isIntegral c
  have hfd := IntermediateField.adjoin.finiteDimensional hi
  have : Finite (IntermediateField.adjoin (ZMod p) {c}) := Module.finite_of_finite (ZMod p)
  let _ := Fintype.ofFinite (IntermediateField.adjoin (ZMod p) {c})
  let c' : IntermediateField.adjoin (ZMod p) {c} := ⟨c, IntermediateField.mem_adjoin_simple_self _ c⟩
  have hc' : c' ≠ 0 := fun h => hc (congrArg Subtype.val h)
  refine ⟨Fintype.card (IntermediateField.adjoin (ZMod p) {c}) - 1, ?_, ?_⟩
  · have := Fintype.one_lt_card (α := IntermediateField.adjoin (ZMod p) {c}); omega
  · have := FiniteField.pow_card_sub_one_eq_one c' hc'
    exact congrArg Subtype.val this

theorem reducedCharacterKernel_of_mul_differences_rootsOfUnity (hMu : ReducedCharacterMul) (hDf : ReducedCharacterDifferences) (hAl : ReducedCharacterRootsOfUnity) : ReducedCharacterKernel := by
  intro hMS l _ ka K _ _ _ d H s s' hOs hOs' hvan
  have hok := H.1
  have hb := productFormulaMod_base hok
  have hp : d.p.Prime := hok.1
  have : Fact d.p.Prime := ⟨hp⟩
  have : Finite ka := hok.2.2.2.1
  have : CharP ka d.p := hok.2.2.2.2.1
  have : CharP K d.p := charP_of_injective_algebraMap (algebraMap ka K).injective d.p
  let : Algebra (ZMod d.p) K := ZMod.algebra K d.p
  have : CharP (PadicAlgClValuationResidueField d.v) d.p := charP_padicResidueField hp hok.2.2.1
  let : Algebra (ZMod d.p) (PadicAlgClValuationResidueField d.v) := ZMod.algebra _ d.p
  have hW : FunctionFieldLFunctionRoots.WeilDifferentialData ka K d.g d.K0 d.om := hok.2.2.2.2.2.2.1
  have hfun : B.IsFunField ka K := hok.2.2.2.2.2.1
  have hx0 : d.x0.deg = 1 := hok.2.2.2.2.2.2.2.2.2.1
  obtain ⟨Ms, hMs⟩ := hOs
  obtain ⟨Ms', hMs'⟩ := hOs'
  obtain ⟨Bd, hBd⟩ := hDf l ka K d H
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = Ms + Ms' + (2 * d.g).toNat + 2 := ⟨_, rfl⟩
  have hg2 := Int.self_le_toNat (2 * d.g)
  have hIsLocallyFiniteVector : ((B.LSp (Finsupp.single d.x0 (N : ℤ)) : Set K)).Finite := by
    have : FiniteDimensional ka (B.LSp (Finsupp.single d.x0 (N : ℤ))) := hb.2.1 _
    have : Finite (B.LSp (Finsupp.single d.x0 (N : ℤ))) := Module.finite_of_finite ka
    exact Set.toFinite _
  set A : Subalgebra (ZMod d.p) K :=
    Algebra.adjoin (ZMod d.p) (B.LSp (Finsupp.single d.x0 (N : ℤ)) : Set K) with hA
  have : Algebra.FiniteType (ZMod d.p) A :=
    (Subalgebra.fg_iff_finiteType A).1 ⟨hIsLocallyFiniteVector.toFinset, by rw [Set.Finite.coe_toFinset]⟩
  have hAO : ∀ a : K, a ∈ A → hasPolesOnlyAtBase d a := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem x hx => exact ⟨N, hx⟩
    | algebraMap r => rw [← ZMod.natCast_zmod_val r, map_natCast]; exact O_nat d _
    | add x y _ _ hx hy => exact hasPolesOnlyAtBase_add hx hy
    | mul x y _ _ hx hy => exact hasPolesOnlyAtBase_mul hx hy
  have hk : ∀ a : A, reducedCharacter d (a : K) ∈ algebraicClosure (ZMod d.p) (PadicAlgClValuationResidueField d.v) := by
    intro a
    rw [mem_algebraicClosure_iff]
    rcases hAl l ka K d H a (hAO a a.2) with h | ⟨n, hn, h⟩
    · rw [h]; exact isAlgebraic_zero
    · exact IsAlgebraic.of_pow hn (by rw [h]; exact isAlgebraic_one)
  let chrA : A → algebraicClosure (ZMod d.p) (PadicAlgClValuationResidueField d.v) := fun a => ⟨reducedCharacter d a, hk a⟩
  let j : algebraicClosure (ZMod d.p) (PadicAlgClValuationResidueField d.v) →ₐ[ZMod d.p] AlgebraicClosure (ZMod d.p) :=
    IsAlgClosed.lift
  have hj : Function.Injective j := j.toRingHom.injective
  let La : A → AlgebraicClosure (ZMod d.p) := fun a => j (chrA a)
  have hmul : ∀ x y : A, La (x * y) = La x * La y := by
    intro x y
    have : chrA (x * y) = chrA x * chrA y :=
      Subtype.ext (hMu l ka K d H x y (hAO x x.2) (hAO y y.2))
    simp only [La, this, map_mul]
  have hchr1 : reducedCharacter d 1 = 1 := by
    unfold reducedCharacter; rw [if_neg one_ne_zero, FunctionFieldLFunctionRoots.dvF_one hb]; simp
  have hne : La ≠ 0 := by
    intro h
    have h1 := congrFun h 1
    have : chrA 1 = 1 := Subtype.ext hchr1
    simp only [La, this, map_one, Pi.zero_apply] at h1
    exact one_ne_zero h1
  have hdiff : ∀ h : Fin (Bd + 1) → A, iteratedFwdDiff h La = 0 := by
    intro h
    funext x
    choose Mf hMf using fun a : A => hAO a a.2
    obtain ⟨M, hM⟩ : ∃ M : ℕ, M = Mf x + ∑ i, Mf (h i) + (2 * d.g).toNat + 1 := ⟨_, rfl⟩
    have hMg : 2 * d.g - 2 < (M : ℤ) := by
      have h1 : (2 * d.g).toNat + 1 ≤ M := by rw [hM]; omega
      have h2 : (((2 * d.g).toNat + 1 : ℕ) : ℤ) ≤ (M : ℤ) := by exact_mod_cast h1
      push_cast at h2; omega
    have hxM : (x : K) ∈ B.LSp (Finsupp.single d.x0 (M : ℤ)) :=
      riemannRochSpace_single_mono d (by rw [hM]; omega) (hMf x)
    have hhM : ∀ i, (h i : K) ∈ B.LSp (Finsupp.single d.x0 (M : ℤ)) := by
      intro i
      have : Mf (h i) ≤ ∑ i, Mf (h i) :=
        Finset.single_le_sum (f := fun i => Mf (h i)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      exact riemannRochSpace_single_mono d (by rw [hM]; omega) (hMf (h i))
    have key := hBd M hMg (fun i => (h i : K)) x hhM hxM
    rw [iteratedFwdDiff_eq, FunctionFieldLFunctionRoots.diffSum_holds]
    have hz : (∑ S : Finset (Fin (Bd + 1)), (-1 : algebraicClosure (ZMod d.p) (PadicAlgClValuationResidueField d.v)) ^
        (Bd + 1 - S.card) * chrA (x + ∑ i ∈ S, h i)) = 0 := by
      apply Subtype.ext
      simp only [IntermediateField.coe_mul, IntermediateField.coe_pow,
        IntermediateField.coe_neg, IntermediateField.coe_one, IntermediateField.coe_zero, chrA,
        Subalgebra.coe_add, AddSubmonoidClass.coe_finsetSum]
      exact key
    have e : (∑ S : Finset (Fin (Bd + 1)), (-1 : AlgebraicClosure (ZMod d.p)) ^ (Bd + 1 - S.card) *
        La (x + ∑ i ∈ S, h i)) = j (∑ S : Finset (Fin (Bd + 1)),
          (-1 : algebraicClosure (ZMod d.p) (PadicAlgClValuationResidueField d.v)) ^ (Bd + 1 - S.card) *
            chrA (x + ∑ i ∈ S, h i)) := by
      simp only [La, map_sum, map_mul, map_pow, map_neg, map_one]
    rw [e, hz, map_zero]; rfl
  obtain ⟨m, -, th, hth⟩ := hMS d.p hp A (AlgebraicClosure (ZMod d.p)) La Bd hmul hne hdiff
  have hLa0 : ∀ b : A, (b : K) ≠ 0 →
      (∀ x : B.HPlace ka K, x ≠ d.x0 → reducedPlaceCoefficient d x = 0 → x.1.valuation (b : K) = 1) →
        ∀ i, th i b ≠ 0 := by
    intro b hb0 hbu i hti
    have hc := reducedCharacterNeZero_holds l ka K d H b hb0 (hAO b b.2) hbu
    have h1 : La b = 0 := by rw [hth]; exact Finset.prod_eq_zero (Finset.mem_univ i) hti
    apply hc
    have : chrA b = 0 := hj (by rw [map_zero]; exact h1)
    exact congrArg Subtype.val this
  have hnc : ∃ t : K, t ∈ A ∧ t ∉ Set.range (algebraMap ka K) := by
    have hdeg : 2 * d.g - 2 <
        (Finsupp.single d.x0 (N : ℤ) - Finsupp.single d.x0 1 : B.HDiv ka K).deg := by
      rw [← Finsupp.single_sub, FunctionFieldLFunctionRoots.deg_single_eq_mul_deg₂, hx0]; push_cast; omega
    obtain ⟨t, ht1, ht2⟩ := FunctionFieldLFunctionRoots.exists_mem_LSp_not_mem_sub_single hW hb _ d.x0 hdeg
    refine ⟨t, Algebra.subset_adjoin ht1, ?_⟩
    rintro ⟨c, rfl⟩
    apply ht2
    rw [← Finsupp.single_sub, Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ c (FunctionFieldLFunctionRoots.one_mem_LSp_of_nonneg (Finsupp.single_nonneg.2 (by omega)))
  have hkey : ∀ b : A,
      (∀ x : B.HPlace ka K, x ≠ d.x0 → reducedPlaceCoefficient d x = 0 → x.1.valuation (b : K) < 1) →
        ∀ i, th i b = 0 := by
    intro b hvb i
    by_contra hc
    obtain ⟨n, hn, hcn⟩ := exists_pow_eq_one_algebraicClosure_zmod (th i b) hc
    have hg : th i (1 - b ^ n) = 0 := by rw [map_sub, map_one, map_pow, hcn, sub_self]
    have hco : ((1 - b ^ n : A) : K) = 1 - (b : K) ^ n := by simp
    by_cases hg0 : ((1 - b ^ n : A) : K) = 0
    · have hbn : (b : K) ^ n = 1 := by rw [hco, sub_eq_zero] at hg0; exact hg0.symm
      have hno : ∀ x : B.HPlace ka K, x ≠ d.x0 → reducedPlaceCoefficient d x ≠ 0 := by
        intro x hx hr
        have h1 : x.1.valuation ((b : K) ^ n) < 1 := by
          rw [map_pow]; exact pow_lt_one₀ zero_le (hvb x hx hr) hn.ne'
        rw [hbn, map_one] at h1; exact lt_irrefl _ h1
      obtain ⟨t, htA, htc⟩ := hnc
      have ht0 : t ≠ 0 := fun h => htc ⟨0, by rw [h, map_zero]⟩
      have htt := hLa0 ⟨t, htA⟩ ht0 (fun x hx hr => absurd hr (hno x hx)) i
      obtain ⟨n', hn', hcn'⟩ := exists_pow_eq_one_algebraicClosure_zmod (th i ⟨t, htA⟩) htt
      have hg' : th i (1 - (⟨t, htA⟩ : A) ^ n') = 0 := by
        rw [map_sub, map_one, map_pow, hcn', sub_self]
      have hg'0 : ((1 - (⟨t, htA⟩ : A) ^ n' : A) : K) ≠ 0 := by
        intro h
        have htn : t ^ n' = 1 := by
          have e : ((1 - (⟨t, htA⟩ : A) ^ n' : A) : K) = 1 - t ^ n' := by simp
          rw [e, sub_eq_zero] at h; exact h.symm
        apply htc
        apply hfun.2.2
        exact IsAlgebraic.of_pow hn' (by rw [htn]; exact isAlgebraic_one)
      exact hLa0 _ hg'0 (fun x hx hr => absurd hr (hno x hx)) i hg'
    · apply hLa0 _ hg0 _ i hg
      intro x hx hr
      have h1 : x.1.valuation ((b : K) ^ n) < 1 := by
        rw [map_pow]; exact pow_lt_one₀ zero_le (hvb x hx hr) hn.ne'
      rw [hco]; exact Valuation.map_one_sub_of_lt _ h1
  have hsA : s ∈ A := Algebra.subset_adjoin (riemannRochSpace_single_mono d (by omega) hMs :
    s ∈ B.LSp (Finsupp.single d.x0 (N : ℤ)))
  have hs'A : s' ∈ A := Algebra.subset_adjoin (riemannRochSpace_single_mono d (by omega) hMs' :
    s' ∈ B.LSp (Finsupp.single d.x0 (N : ℤ)))
  have hth_eq : ∀ i, th i ⟨s, hsA⟩ = th i ⟨s', hs'A⟩ := by
    intro i
    have := hkey (⟨s, hsA⟩ - ⟨s', hs'A⟩) (fun x hx hr => by simpa using hvan x hx hr) i
    rwa [map_sub, sub_eq_zero] at this
  have hLa : La ⟨s, hsA⟩ = La ⟨s', hs'A⟩ := by
    rw [hth, hth]; exact Finset.prod_congr rfl fun i _ => hth_eq i
  exact congrArg Subtype.val (hj hLa)

end PuncturedLineFrobeniusOrbits
end G
end PadicSections
