import Gln.ArtinConjecture.AllFieldsProofs.EveryField.UniformPrimes.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.UniformLevel
open ArtinSoluble ArtinSoluble.L ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFieldsProofs.NewtonLifting
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {R : Type} [CommRing R]

theorem FoxCalculusForcing.finite_quot [CA.IsCNL R] [Finite (IsLocalRing.ResidueField R)] (J : Ideal R) (N : ℕ) :
    Finite (R ⧸ lvl J N) := by
  have : IsNoetherianRing R := CA.IsCNL.isNoetherianRing
  have : Finite (R ⧸ IsLocalRing.maximalIdeal R) := inferInstanceAs (Finite (IsLocalRing.ResidueField R))
  have : Finite (R ⧸ IsLocalRing.maximalIdeal R ^ N) :=
    Ideal.finite_quotient_pow (IsNoetherian.noetherian _) N
  have hle : IsLocalRing.maximalIdeal R ^ N ≤ lvl J N := by
    rw [← IsLocalRing.ringJacobson_eq_maximalIdeal R]; exact le_sup_right
  exact Finite.of_surjective _ (Ideal.Quotient.factor_surjective hle)

def FoxCalculusForcing.cls (J : Ideal R) (k N : ℕ) (Λ : Mat n R →ₗ[R] (Fin k → Mat n R)) :
    Fin (n + 1) → Fin (n + 1) → Fin k → Fin (n + 1) → Fin (n + 1) → R ⧸ lvl J N :=
  fun i j c a b => Ideal.Quotient.mk (lvl J N) (Λ (Matrix.single i j 1) c a b)

theorem FoxCalculusForcing.exists_class_pigeonhole_levels {T : Type} [Finite T] {k : ℕ} (P : ℕ → (Mat n R →ₗ[R] (Fin k → Mat n R)) → Prop)
    (f : (Mat n R →ₗ[R] (Fin k → Mat n R)) → T) (Q : (Mat n R →ₗ[R] (Fin k → Mat n R)) → Prop) (N₀ : ℕ)
    (h : ∀ N ≥ N₀, ∃ Λ, Q Λ ∧ ∀ M ≤ N, P M Λ) :
    ∃ t, ∀ N ≥ N₀, ∃ Λ, f Λ = t ∧ Q Λ ∧ ∀ M ≤ N, P M Λ := by
  by_contra hc
  push Not at hc
  choose B hB0 hB using hc
  have := Fintype.ofFinite T
  obtain ⟨Λ, hQ, hP⟩ := h (N₀ + ∑ t, B t) (Nat.le_add_right _ _)
  obtain ⟨M, hM, hnP⟩ := hB (f Λ) Λ rfl hQ
  exact hnP (hP M (hM.trans ((Finset.single_le_sum (fun t _ => Nat.zero_le (B t))
    (Finset.mem_univ (f Λ))).trans (Nat.le_add_left _ _))))

theorem FoxCalculusForcing.limit [CA.IsCNL R] (J : Ideal R) (d : ∀ N, R ⧸ lvl J N)
    (hd : ∀ N, ∃ r, Ideal.Quotient.mk (lvl J (N + 1)) r = d (N + 1) ∧ Ideal.Quotient.mk (lvl J N) r = d N) :
    ∃ s, ∀ N, Ideal.Quotient.mk (lvl J N) s = d N := by
  have hjac : Ring.jacobson R = IsLocalRing.maximalIdeal R := IsLocalRing.ringJacobson_eq_maximalIdeal R
  have st : ∀ N (s : R), Ideal.Quotient.mk (lvl J N) s = d N →
      ∃ s', Ideal.Quotient.mk (lvl J (N + 1)) s' = d (N + 1) ∧ s' - s ∈ IsLocalRing.maximalIdeal R ^ N := by
    intro N s hs
    obtain ⟨r, hr1, hr0⟩ := hd N
    have hmem : r - s ∈ lvl J N := Ideal.Quotient.eq.1 (hr0.trans hs.symm)
    obtain ⟨j, hj, m, hm, hjm⟩ := Submodule.mem_sup.1 hmem
    refine ⟨s + m, ?_, by rw [← hjac]; simpa using hm⟩
    have e : s + m = r - j := by linear_combination hjm
    rw [e, map_sub, hr1, (Ideal.Quotient.eq_zero_iff_mem (I := lvl J (N + 1))).2
      ((le_sup_left : J ≤ J ⊔ Ring.jacobson R ^ (N + 1)) hj), sub_zero]
  obtain ⟨s₀, hs₀⟩ := Ideal.Quotient.mk_surjective (d 0)
  choose nx hnx hdiff using st
  let sq : ∀ N, {s : R // Ideal.Quotient.mk (lvl J N) s = d N} := fun N =>
    Nat.rec (motive := fun N => {s : R // Ideal.Quotient.mk (lvl J N) s = d N}) ⟨s₀, hs₀⟩
      (fun N s => ⟨nx N s.1 s.2, hnx N s.1 s.2⟩) N
  have hcau : ∀ m n, m ≤ n → (sq n).1 - (sq m).1 ∈ IsLocalRing.maximalIdeal R ^ m := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => simp
    | succ n hmn ih =>
      have e : (sq (n + 1)).1 - (sq m).1 = ((sq (n + 1)).1 - (sq n).1) + ((sq n).1 - (sq m).1) := by ring
      rw [e]
      exact add_mem (Ideal.pow_le_pow_right hmn (hdiff n (sq n).1 (sq n).2)) ih
  have hc : IsPrecomplete (IsLocalRing.maximalIdeal R) R := inferInstance
  obtain ⟨L, hL⟩ := hc.prec (f := fun N => (sq N).1) (fun {m n} hmn => by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, ← neg_sub]
    exact neg_mem (hcau m n hmn))
  refine ⟨L, fun N => ?_⟩
  have h1 := hL N
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at h1
  have h2 : (sq N).1 - L ∈ lvl J N := by
    have : IsLocalRing.maximalIdeal R ^ N ≤ lvl J N := by rw [← hjac]; exact le_sup_right
    exact this h1
  rw [← (sq N).2]
  exact (Ideal.Quotient.eq.2 h2).symm

theorem FoxCalculusForcing.konig [CA.IsCNL R] [Finite (IsLocalRing.ResidueField R)] (J : Ideal R) {k : ℕ}
    (P : ℕ → (Mat n R →ₗ[R] (Fin k → Mat n R)) → Prop)
    (hP : ∀ M (Λ Λ' : Mat n R →ₗ[R] (Fin k → Mat n R)), (∀ x c i j, Λ x c i j - Λ' x c i j ∈ lvl J M) →
      P M Λ → P M Λ')
    (h : ∀ N, ∃ Λ, ∀ M ≤ N, P M Λ) : ∃ Λ, ∀ M, P M Λ := by
  have hfin : ∀ N, Finite (R ⧸ lvl J N) := FoxCalculusForcing.finite_quot J
  let Cl : ℕ → Type := fun N => Fin (n + 1) → Fin (n + 1) → Fin k → Fin (n + 1) → Fin (n + 1) → R ⧸ lvl J N
  let good : ∀ N, Cl N → Prop := fun N c => ∀ N' ≥ N, ∃ Λ, FoxCalculusForcing.cls J k N Λ = c ∧ ∀ M ≤ N', P M Λ
  have base : ∃ c, good 0 c := by
    have := hfin 0
    obtain ⟨t, ht⟩ := FoxCalculusForcing.exists_class_pigeonhole_levels P (FoxCalculusForcing.cls J k 0) (fun _ => True) 0
      (fun N _ => (h N).imp fun Λ hΛ => ⟨trivial, hΛ⟩)
    exact ⟨t, fun N' hN' => (ht N' hN').imp fun Λ hΛ => ⟨hΛ.1, hΛ.2.2⟩⟩
  have step : ∀ N (c : Cl N), good N c → ∃ c' : Cl (N + 1), good (N + 1) c' ∧
      ∃ Λ, FoxCalculusForcing.cls J k (N + 1) Λ = c' ∧ FoxCalculusForcing.cls J k N Λ = c := by
    intro N c hc
    have := hfin (N + 1)
    obtain ⟨t, ht⟩ := FoxCalculusForcing.exists_class_pigeonhole_levels P (FoxCalculusForcing.cls J k (N + 1)) (fun Λ => FoxCalculusForcing.cls J k N Λ = c) (N + 1)
      (fun N' hN' => hc N' (by omega))
    refine ⟨t, fun N' hN' => (ht N' hN').imp fun Λ hΛ => ⟨hΛ.1, hΛ.2.2⟩, ?_⟩
    obtain ⟨Λ, h1, h2, -⟩ := ht (N + 1) le_rfl
    exact ⟨Λ, h1, h2⟩
  obtain ⟨c₀, h₀⟩ := base
  choose nx hnx hcomp using step
  let seq : ∀ N, {c : Cl N // good N c} := fun N =>
    Nat.rec (motive := fun N => {c : Cl N // good N c}) ⟨c₀, h₀⟩ (fun N s => ⟨nx N s.1 s.2, hnx N s.1 s.2⟩) N
  have hseq : ∀ N, ∃ Λ, FoxCalculusForcing.cls J k (N + 1) Λ = (seq (N + 1)).1 ∧ FoxCalculusForcing.cls J k N Λ = (seq N).1 :=
    fun N => hcomp N (seq N).1 (seq N).2
  have hcoord : ∀ i j c a b, ∃ s : R, ∀ N, Ideal.Quotient.mk (lvl J N) s = (seq N).1 i j c a b := by
    intro i j c a b
    refine FoxCalculusForcing.limit J (fun N => (seq N).1 i j c a b) (fun N => ?_)
    obtain ⟨Λ, h1, h0⟩ := hseq N
    exact ⟨Λ (Matrix.single i j 1) c a b, congrArg (fun f => f i j c a b) h1, congrArg (fun f => f i j c a b) h0⟩
  choose L hL using hcoord
  let Λ : Mat n R →ₗ[R] (Fin k → Mat n R) :=
    { toFun := fun x c => Matrix.of fun a b => ∑ i, ∑ j, x i j * L i j c a b
      map_add' := fun x y => by
        ext c a b; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r x => by
        ext c a b; simp [Finset.mul_sum, mul_assoc] }
  refine ⟨Λ, fun M => ?_⟩
  obtain ⟨Λ₀, hc₀, hP₀⟩ := (seq M).2 M le_rfl
  refine hP M Λ₀ Λ (fun x c a b => ?_) (hP₀ M le_rfl)
  refine Ideal.Quotient.eq.1 ?_
  have hx : x = ∑ i, ∑ j, x i j • (Matrix.single i j 1 : Mat n R) := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single x]
    simp [Matrix.smul_single]
  have hΛ₀ : Λ₀ x c a b = ∑ i, ∑ j, x i j * Λ₀ (Matrix.single i j 1) c a b := by
    conv_lhs => rw [hx]
    simp only [map_sum, map_smul, Finset.sum_apply, Matrix.sum_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
  have hΛ : Λ x c a b = ∑ i, ∑ j, x i j * L i j c a b := rfl
  rw [hΛ₀, hΛ, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_mul]
  congr 1
  exact (congrArg (fun f => f i j c a b) hc₀).trans (hL i j c a b M).symm

end ArtinAllFieldsProofs.UniformLevel
