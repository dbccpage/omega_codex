module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaRing.Normalization
public import Gln.AbcConjecture.NumberFields.ThetaHeights.Level.GoodLevel

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex

variable {g : ℕ}

open AbcNumberFields.Preliminaries₃

private def lowSpan (g M N : ℕ) : Submodule ℂ (BaseRing g) :=
  Submodule.span ℂ {F | F ∈ modularRing g M ∧ ∃ e < N, IsFormOfDegree e F}

private theorem lowSpan_mono {M A B : ℕ} (h : A ≤ B) : lowSpan g M A ≤ lowSpan g M B :=
  Submodule.span_mono fun _ ⟨hF, e, he, hd⟩ => ⟨hF, e, he.trans_le h, hd⟩

private theorem mem_lowSpan {M N e : ℕ} {F : BaseRing g} (hF : F ∈ modularRing g M)
    (hd : IsFormOfDegree e F) (he : e < N) : F ∈ lowSpan g M N :=
  Submodule.subset_span ⟨hF, e, he, hd⟩

private theorem lowSpan_zero (g M : ℕ) : lowSpan g M 0 = ⊥ := by
  rw [lowSpan, Submodule.span_eq_bot]
  rintro _ ⟨_, e, he, _⟩
  exact absurd he (Nat.not_lt_zero e)

private theorem lowSpan_succ (g M N : ℕ) : lowSpan g M (N + 1) = lowSpan g M N ⊔ formSpan g M N := by
  rw [lowSpan, lowSpan, formSpan, ← Submodule.span_union]
  congr 1
  ext F
  simp only [Set.mem_ofPred_eq, Set.mem_union]
  constructor
  · rintro ⟨hF, e, he, hd⟩
    rcases Nat.lt_add_one_iff_lt_or_eq.1 he with he | rfl
    · exact Or.inl ⟨hF, e, he, hd⟩
    · exact Or.inr ⟨hF, hd⟩
  · rintro (⟨hF, e, he, hd⟩ | ⟨hF, hd⟩)
    · exact ⟨hF, e, he.trans (Nat.lt_add_one N), hd⟩
    · exact ⟨hF, N, Nat.lt_add_one N, hd⟩

private theorem finrank_lowSpan_le {M C n : ℕ} (hC : ∀ d : ℕ, FiniteDimensional ℂ (formSpan g M d) ∧
      Module.finrank ℂ (formSpan g M d) ≤ C * (d + 1) ^ n) (N : ℕ) :
    FiniteDimensional ℂ (lowSpan g M N) ∧ Module.finrank ℂ (lowSpan g M N) ≤ N * (C * N ^ n) := by
  induction N with
  | zero =>
    rw [lowSpan_zero]
    exact ⟨inferInstance, by simp⟩
  | succ N ih =>
    obtain ⟨hfin, hle⟩ := ih
    obtain ⟨hfin', hle'⟩ := hC N
    rw [lowSpan_succ]
    refine ⟨inferInstance, (Submodule.finrank_add_le_finrank_add_finrank _ _).trans ?_⟩
    have hp : N ^ n ≤ (N + 1) ^ n := Nat.pow_le_pow_left (Nat.le_succ N) n
    calc Module.finrank ℂ (lowSpan g M N) + Module.finrank ℂ (formSpan g M N)
        ≤ N * (C * N ^ n) + C * (N + 1) ^ n := add_le_add hle hle'
      _ ≤ N * (C * (N + 1) ^ n) + C * (N + 1) ^ n := by gcongr
      _ = (N + 1) * (C * (N + 1) ^ n) := by ring

private theorem mul_mem_lowSpan {M A B : ℕ} {F G : BaseRing g} (hF : F ∈ lowSpan g M A)
    (hG : G ∈ lowSpan g M B) : F * G ∈ lowSpan g M (A + B) := by
  have h : lowSpan g M A * lowSpan g M B ≤ lowSpan g M (A + B) := by
    rw [lowSpan, lowSpan, Submodule.span_mul_span]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨F, ⟨hF, e, he, hd⟩, G, ⟨hG, e', he', hd'⟩, rfl⟩
    exact mem_lowSpan (mul_mem hF hG) (hd.mul hd') (by omega)
  exact h (Submodule.mul_mem_mul hF hG)

private theorem one_mem_lowSpan (g M : ℕ) : (1 : BaseRing g) ∈ lowSpan g M 1 :=
  mem_lowSpan (one_mem _) (by simpa using isFormOfDegree_algebraMap (g := g) 1) Nat.zero_lt_one

private theorem prod_mem_lowSpan {M : ℕ} {ι : Type*} (s : Finset ι) (F : ι → BaseRing g) (A : ι → ℕ)
    (h : ∀ i ∈ s, F i ∈ lowSpan g M (A i)) : ∏ i ∈ s, F i ∈ lowSpan g M (∑ i ∈ s, A i + 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_mem_lowSpan g M
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, add_assoc]
    exact mul_mem_lowSpan (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem pow_mem_lowSpan {M D : ℕ} {F : BaseRing g} (hF : F ∈ lowSpan g M D) (a : ℕ) :
    F ^ a ∈ lowSpan g M (D * a + 1) := by
  induction a with
  | zero => simpa using one_mem_lowSpan g M
  | succ a ih =>
    rw [pow_succ]
    have h := mul_mem_lowSpan ih hF
    rwa [show D * a + 1 + D = D * (a + 1) + 1 by ring] at h

private theorem exists_mem_lowSpan {M : ℕ} {F : BaseRing g} (hF : F ∈ modularRing g M) :
    ∃ D, F ∈ lowSpan g M D := by
  obtain ⟨D, G, hG, rfl⟩ := modularGraded g M F hF
  exact ⟨D, Submodule.sum_mem _ fun d hd => mem_lowSpan (hG d).1 (hG d).2 (Finset.mem_range.1 hd)⟩

private theorem exists_mem_lowSpan_of_mem_modularRingC {M : ℕ} {F : BaseRing g} (hF : F ∈ modularRingC g M) :
    ∃ D, F ∈ lowSpan g M D := by
  rw [modularRingC] at hF
  induction hF using Algebra.adjoin_induction with
  | mem F hF => exact exists_mem_lowSpan hF
  | algebraMap c =>
    refine ⟨1, ?_⟩
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ c (one_mem_lowSpan g M)
  | add F G _ _ hF hG =>
    obtain ⟨A, hA⟩ := hF
    obtain ⟨B, hB⟩ := hG
    exact ⟨A + B, add_mem (lowSpan_mono (Nat.le_add_right A B) hA) (lowSpan_mono (Nat.le_add_left B A) hB)⟩
  | mul F G _ _ hF hG =>
    obtain ⟨A, hA⟩ := hF
    obtain ⟨B, hB⟩ := hG
    exact ⟨A + B, mul_mem_lowSpan hA hB⟩

private theorem linearIndependent_monomials {m : ℕ} (k : ℕ) {x : Fin m → BaseRing g}
    (hx : AlgebraicIndependent ℂ x) :
    LinearIndependent ℂ (fun f : Fin m → Fin (k + 1) => ∏ i, x i ^ (f i : ℕ)) := by
  classical
  let e : (Fin m → Fin (k + 1)) → (Fin m →₀ ℕ) := fun f => Finsupp.equivFunOnFinite.symm fun i => (f i : ℕ)
  have he : Function.Injective e := by
    intro f f' h
    funext i
    exact Fin.ext (by simpa [e] using DFunLike.congr_fun h i)
  have h := ((MvPolynomial.basisMonomials (Fin m) ℂ).linearIndependent.comp e he).map'
    (MvPolynomial.aeval x).toLinearMap (LinearMap.ker_eq_bot.2 hx)
  convert h using 1
  funext f
  simp [e, MvPolynomial.coe_basisMonomials, MvPolynomial.aeval_monomial,
    Finsupp.prod_fintype _ _ (fun i => pow_zero _)]

private theorem not_algebraicIndependent {M C n : ℕ}
    (hC : ∀ d : ℕ, FiniteDimensional ℂ (formSpan g M d) ∧
      Module.finrank ℂ (formSpan g M d) ≤ C * (d + 1) ^ n)
    (x : Fin (n + 2) → BaseRing g) (hxR : ∀ i, x i ∈ modularRingC g M) :
    ¬ AlgebraicIndependent ℂ x := by
  intro hx
  choose D hD using fun i => exists_mem_lowSpan_of_mem_modularRingC (hxR i)
  obtain ⟨D', hD'⟩ : ∃ D', D' = ∑ i, D i := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = (n + 2) * (D' + 1) + 1 := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = C * A ^ (n + 1) := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = (n + 2) * (D' * k + 1) + 1 := ⟨_, rfl⟩
  let v : (Fin (n + 2) → Fin (k + 1)) → BaseRing g := fun f => ∏ i, x i ^ (f i : ℕ)
  have hvN : ∀ f, v f ∈ lowSpan g M N := by
    intro f
    have hDi : ∀ i, x i ∈ lowSpan g M D' := fun i =>
      lowSpan_mono (hD'.symm ▸ Finset.single_le_sum (fun j _ => Nat.zero_le (D j)) (Finset.mem_univ i)) (hD i)
    have h1 := prod_mem_lowSpan Finset.univ (fun i => x i ^ (f i : ℕ)) (fun i => D' * (f i : ℕ) + 1)
      (fun i _ => pow_mem_lowSpan (hDi i) _)
    refine lowSpan_mono ?_ h1
    have hf : ∀ i, D' * (f i : ℕ) + 1 ≤ D' * k + 1 := fun i => by
      have := (f i).is_lt
      gcongr
      omega
    calc ∑ i, (D' * (f i : ℕ) + 1) + 1 ≤ ∑ _i : Fin (n + 2), (D' * k + 1) + 1 :=
          Nat.add_le_add_right (Finset.sum_le_sum fun i _ => hf i) 1
      _ = N := by simp [hN]
  have hCx := linearIndependent_monomials k hx
  obtain ⟨hfin, hle⟩ := finrank_lowSpan_le hC N
  have hw : LinearIndependent ℂ (fun f => (⟨v f, hvN f⟩ : lowSpan g M N)) :=
    LinearIndependent.of_comp (lowSpan g M N).subtype hCx
  have hcard := hw.fintype_card_le_finrank
  simp only [Fintype.card_fun, Fintype.card_fin] at hcard
  have hNA : N ≤ A * (k + 1) := by
    rw [hN, hA]
    have : D' * k + 1 ≤ (D' + 1) * (k + 1) := by nlinarith
    nlinarith
  have h2 : N * (C * N ^ n) ≤ A * (k + 1) * (C * (A * (k + 1)) ^ n) := by gcongr
  have h3 : A * (k + 1) * (C * (A * (k + 1)) ^ n) = k * (k + 1) ^ (n + 1) := by
    calc A * (k + 1) * (C * (A * (k + 1)) ^ n) = C * A ^ (n + 1) * (k + 1) ^ (n + 1) := by
          rw [mul_pow]
          ring
      _ = k * (k + 1) ^ (n + 1) := by rw [← hk]
  have hP : 0 < (k + 1) ^ (n + 1) := by positivity
  have h4 : k * (k + 1) ^ (n + 1) < (k + 1) ^ (n + 2) := by
    rw [pow_succ (k + 1) (n + 1)]
    nlinarith
  omega

private theorem ThetaNormalization.form_mem {M : ℕ} (N : ThetaNormalization g M) (i : BaseIndex g) :
    N.form i ∈ modularRingC g M :=
  Subalgebra.sum_mem _ fun a _ => Subalgebra.smul_mem _ (Algebra.subset_adjoin (thetaNull_mem_modularRing M a)) _

theorem ThetaNormalization.isAlgebraic_of_mem_of_levelGood {M : ℕ} {c : ℝ} (hL : LevelGood g c M) :
    ∀ (N : ThetaNormalization g M) (F : BaseRing g), F ∈ modularRingC g M →
      IsAlgebraic (Algebra.adjoin ℂ (Set.range N.form)) F := by
  intro N F hF
  obtain ⟨C, hC⟩ := exists_finrank_formSpan_le_of_levelGood hL
  by_contra hFt
  have hind : AlgebraicIndependent ℂ (fun o : Option (BaseIndex g) => o.elim F N.form) :=
    AlgebraicIndependent.option_iff.2 ⟨N.algebraicIndependent, hFt⟩
  have hcard : Fintype.card (Option (BaseIndex g)) = Fintype.card (SiegelIndex g) + 2 := by
    simp [Fintype.card_option]
  let e := (Fintype.equivFinOfCardEq hcard).symm
  refine not_algebraicIndependent hC (fun i => (e i).elim F N.form) (fun i => ?_) (hind.comp e e.injective)
  rcases e i with _ | j
  · exact hF
  · exact N.form_mem j

theorem ThetaNormalization.isAlgebraic_of_mem (h : ExactReduction) (g : ℕ) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → 0 < M →
    4 ∣ M → ∀ (N : ThetaNormalization g M) (F : BaseRing g), F ∈ modularRingC g M →
      IsAlgebraic (Algebra.adjoin ℂ (Set.range N.form)) F := by
  obtain ⟨c, M₀, hM₀⟩ := exists_levelGood h g
  exact ⟨M₀, fun M hM hM0 h4 => ThetaNormalization.isAlgebraic_of_mem_of_levelGood (hM₀ M hM hM0 h4)⟩

end AbcNumberFields.ThetaHeights
