import Gln.Functoriality.SmallRank.Algebra.Ultrapatching.Statement
import Mathlib
section

namespace Ultrapatching
open IsLocalRing Filter

theorem pow_smul_eq_bot {R P : Type*} [CommRing R] [IsLocalRing R] [AddCommGroup P] [Module R P]
    [Finite P] {N : ℕ} (hN : Nat.card P ≤ N) : (maximalIdeal R ^ N • ⊤ : Submodule R P) = ⊥ := by
  have key : ∀ k, (maximalIdeal R ^ k • ⊤ : Submodule R P) = ⊥ ∨
      Nat.card (maximalIdeal R ^ k • ⊤ : Submodule R P) + k ≤ Nat.card P := by
    intro k
    induction k with
    | zero => right; exact Nat.card_le_card_of_injective _ Subtype.val_injective
    | succ k ih =>
      rw [pow_succ', mul_smul]
      rcases ih with h | h
      · left; rw [h]; simp
      · set K : Submodule R P := maximalIdeal R ^ k • ⊤
        by_cases h2 : K ≤ maximalIdeal R • K
        · left
          rw [Submodule.eq_bot_of_le_smul_of_le_jacobson_bot _ K (Module.Finite.iff_fg.1
            inferInstance) h2 (maximalIdeal_le_jacobson _)]
          simp
        · right
          have h3 : ((maximalIdeal R • K : Submodule R P) : Set P) ⊂ K :=
            ⟨Submodule.smul_le_right, h2⟩
          have := Set.ncard_lt_ncard h3 (Set.toFinite _)
          change Nat.card ((maximalIdeal R • K : Submodule R P) : Set P) + _ ≤ _
          change Nat.card (K : Set P) + _ ≤ _ at h
          rw [Nat.card_coe_set_eq] at h ⊢
          omega
  rcases key N with h | h
  · exact h
  · have : 0 < Nat.card (maximalIdeal R ^ N • ⊤ : Submodule R P) := Nat.card_pos
    omega

theorem map_pow_eq_zero {R B : Type*} [CommRing R] [IsLocalRing R] [Ring B] [Finite B]
    (f : R →+* B) {N : ℕ} (hN : Nat.card B ≤ N) {x : R} (hx : x ∈ maximalIdeal R ^ N) :
    f x = 0 := by
  letI : Module R B := Module.compHom B f
  have h : x • (1 : B) ∈ (maximalIdeal R ^ N • ⊤ : Submodule R B) :=
    Submodule.smul_mem_smul hx trivial
  rw [pow_smul_eq_bot hN, Submodule.mem_bot] at h
  exact (mul_one _).symm.trans h

theorem IsCNL.finite_quot {A : Type*} [CommRing A] [IsLocalRing A] (h : IsCNL A) (n : ℕ) :
    Finite (A ⧸ maximalIdeal A ^ n) :=
  have := h.noeth
  have : Finite (A ⧸ maximalIdeal A) := h.finite
  Ideal.finite_quotient_pow (IsNoetherian.noetherian _) n

variable (U : Ultrafilter ℕ)

def IsLim {A : Type*} [CommRing A] (I : Ideal A) (a : ℕ → A) (x : A) : Prop :=
  ∀ n, ∀ᶠ j in (U : Filter ℕ), x - a j ∈ I ^ n

theorem exists_isLim {A : Type*} [CommRing A] (I : Ideal A) [IsAdicComplete I A]
    (hf : ∀ n, Finite (A ⧸ I ^ n)) (a : ℕ → A) : ∃ x, IsLim U I a x := by
  have h1 : ∀ n, ∃ y : A, ∀ᶠ j in (U : Filter ℕ), y - a j ∈ I ^ n := by
    intro n
    have := hf n
    obtain ⟨y, hy⟩ := Ultrafilter.eventually_exists_iff.1
      (Eventually.of_forall (f := (U : Filter ℕ)) fun j =>
        (⟨_, rfl⟩ : ∃ y : A ⧸ I ^ n, y = Ideal.Quotient.mk _ (a j)))
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨y, hy.mono fun j hj => Ideal.Quotient.eq.1 hj⟩
  choose y hy using h1
  obtain ⟨x, hx⟩ := IsPrecomplete.prec' (I := I) y fun {m n} hmn => by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
    obtain ⟨j, h2, h3⟩ := ((hy m).and (hy n)).exists
    simpa using sub_mem h2 (Ideal.pow_le_pow_right hmn h3)
  refine ⟨x, fun n => (hy n).mono fun j hj => ?_⟩
  have := hx n
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at this
  simpa using sub_mem hj this

theorem IsLim.unique {A : Type*} [CommRing A] {I : Ideal A} [IsHausdorff I A] {a : ℕ → A}
    {x y : A} (hx : IsLim U I a x) (hy : IsLim U I a y) : x = y := by
  rw [← sub_eq_zero]
  refine IsHausdorff.haus (I := I) inferInstance _ fun n => ?_
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
  obtain ⟨j, h2, h3⟩ := ((hx n).and (hy n)).exists
  simpa using sub_mem h2 h3

theorem exists_limHom {A : Type*} [CommRing A] [IsLocalRing A] (h : IsCNL A) :
    ∃ lam : (ℕ → A) →+* A, (∀ a, IsLim U (maximalIdeal A) a (lam a)) ∧
      (∀ x, lam (fun _ => x) = x) ∧
      ∀ a, (∀ n, ∀ᶠ j in (U : Filter ℕ), a j ∈ maximalIdeal A ^ n) → lam a = 0 := by
  have := h.complete
  choose f hf using exists_isLim U (maximalIdeal A) h.finite_quot
  have hc : ∀ x, f (fun _ => x) = x := fun x =>
    (hf _).unique U fun n => Eventually.of_forall fun j => by simp
  refine ⟨{ toFun := f, map_one' := hc 1, map_zero' := hc 0, map_mul' := fun a b => ?_,
            map_add' := fun a b => ?_ }, hf, hc, fun a ha => ?_⟩
  · refine (hf _).unique U fun n => ((hf a n).and (hf b n)).mono fun j hj => ?_
    have := add_mem (Ideal.mul_mem_right (f b) _ hj.1) (Ideal.mul_mem_left _ (a j) hj.2)
    convert this using 1
    simp only [Pi.mul_apply]; ring
  · refine (hf _).unique U fun n => ((hf a n).and (hf b n)).mono fun j hj => ?_
    convert add_mem hj.1 hj.2 using 1
    simp only [Pi.add_apply]; ring
  · exact (hf _).unique U fun n => (ha n).mono fun j hj => by simpa using hj

theorem transport {R S : Type*} {A : ℕ → Type*} [CommRing R] [CommRing S] [∀ j, CommRing (A j)]
    (I : Ideal R) (μ : (∀ j, A j) →+* S) (J : ℕ → ∀ j, Ideal (A j))
    (hμ : ∀ c, (∀ n, ∀ᶠ j in (U : Filter ℕ), c j ∈ J n j) → μ c = 0)
    (f : ∀ j, R →+ A j) (hf : ∀ n, ∃ N, ∀ j, ∀ x ∈ I ^ N, f j x ∈ J n j)
    {r : ℕ → R} {x : R} (hx : IsLim U I r x) :
    μ (fun j => f j x) = μ (fun j => f j (r j)) := by
  rw [← sub_eq_zero, ← map_sub]
  refine hμ _ fun n => ?_
  obtain ⟨N, hN⟩ := hf n
  refine (hx N).mono fun j hj => ?_
  simpa using hN j _ hj

theorem cont_ring {R B : Type*} [CommRing R] [IsLocalRing R] [CommRing B] (J : Ideal B)
    [Finite (B ⧸ J)] (f : R →+* B) {x : R} (hx : x ∈ maximalIdeal R ^ Nat.card (B ⧸ J)) :
    f x ∈ J :=
  Ideal.Quotient.eq_zero_iff_mem.1 (map_pow_eq_zero ((Ideal.Quotient.mk J).comp f) le_rfl hx)

theorem cont_matrix {R S B : Type*} [CommRing R] [IsLocalRing R] [CommRing S] [CommRing B]
    (J : Ideal S) [Finite (S ⧸ J)] (θ : S →+* B) (hθ : Function.Surjective θ) {s : ℕ}
    (f : R →+* Matrix (Fin s) (Fin s) B) {x : R}
    (hx : x ∈ maximalIdeal R ^ Nat.card (Matrix (Fin s) (Fin s) (S ⧸ J))) (a b : Fin s) :
    f x a b ∈ J.map θ := by
  let q : S ⧸ J →+* B ⧸ J.map θ := Ideal.quotientMap _ θ Ideal.le_comap_map
  have hq : Function.Surjective q := Ideal.quotientMap_surjective hθ
  have hq2 : Function.Surjective fun m : Matrix (Fin s) (Fin s) (S ⧸ J) => m.map q :=
    fun m => ⟨m.map (Function.surjInv hq), by
      ext a b; simp [Function.surjInv_eq hq]⟩
  have : Finite (Matrix (Fin s) (Fin s) (B ⧸ J.map θ)) := Finite.of_surjective _ hq2
  have h := map_pow_eq_zero ((Ideal.Quotient.mk (J.map θ)).mapMatrix.comp f)
    (Nat.card_le_card_of_surjective _ hq2) hx
  exact Ideal.Quotient.eq_zero_iff_mem.1 (congrFun (congrFun h a) b)

end Ultrapatching
end
section

namespace Ultrapatching
open IsLocalRing Filter

noncomputable def matLim {S : Type*} {A : ℕ → Type*} [CommRing S] [∀ j, CommRing (A j)]
    (μ : (∀ j, A j) →+* S) (s : ℕ) :
    (∀ j, Matrix (Fin s) (Fin s) (A j)) →+* Matrix (Fin s) (Fin s) S :=
  μ.mapMatrix.comp (Matrix.piRingEquiv (n := Fin s) (β := A)).symm.toRingHom

theorem matLim_apply {S : Type*} {A : ℕ → Type*} [CommRing S] [∀ j, CommRing (A j)]
    (μ : (∀ j, A j) →+* S) (s : ℕ) (m : ∀ j, Matrix (Fin s) (Fin s) (A j)) (a b : Fin s) :
    matLim μ s m a b = μ fun j => m j a b := rfl

def entry {R B : Type*} [CommRing R] [CommRing B] {s : ℕ} (f : R →+* Matrix (Fin s) (Fin s) B)
    (a b : Fin s) : R →+ B where
  toFun x := f x a b
  map_zero' := by simp
  map_add' x y := by simp

theorem core {S R RS O : Type*} [CommRing S] [IsLocalRing S] [CommRing R] [IsLocalRing R]
    [CommRing RS] [IsLocalRing RS] [CommRing O] [IsLocalRing O]
    (hS : IsCNL S) (hR : IsCNL R) (hRS : IsCNL RS) (hO : IsCNL O) {s : ℕ} (ε : S →+* O)
    (A : ℕ → Type*) [∀ j, CommRing (A j)] (θ : ∀ j, S →+* A j)
    (hθ : ∀ j, Function.Surjective (θ j)) (hker : ∀ j, RingHom.ker (θ j) ≤ maximalIdeal S ^ j)
    (εj : ∀ j, A j →+* O) (hε : ∀ j a, εj j (θ j a) = ε a)
    (ψj : ℕ → S →+* R) (φj : ℕ → R →+* RS) (hφ : ∀ j, Function.Surjective (φj j))
    (ρj : ∀ j, R →+* Matrix (Fin s) (Fin s) (A j))
    (hρ : ∀ j a, ρj j (ψj j a) = Matrix.scalar _ (θ j a))
    (σ : RS →+* Matrix (Fin s) (Fin s) O) (Hj : ℕ → Matrix (Fin s) (Fin s) O)
    (hu : ∀ j, IsUnit (Hj j))
    (hH : ∀ j r, Hj j * (ρj j r).map (εj j) = σ (φj j r) * Hj j) :
    ∃ (ψ : S →+* R) (φ : R →+* RS) (ρ : R →+* Matrix (Fin s) (Fin s) S)
      (H : Matrix (Fin s) (Fin s) O), Function.Surjective φ ∧
      (∀ a r, (∀ j, ψj j a = r) → ψ a = r) ∧ (∀ r t, (∀ j, φj j r = t) → φ r = t) ∧
      (∀ a, (∀ j, φj j (ψj j a) = 0) → φ (ψ a) = 0) ∧ (∀ a, ρ (ψ a) = Matrix.scalar _ a) ∧
      IsUnit H ∧ ∀ r, H * (ρ r).map ε = σ (φ r) * H := by
  let U := hyperfilter ℕ
  obtain ⟨lS, S1, S2, S3⟩ := exists_limHom U hS
  obtain ⟨lR, R1, R2, -⟩ := exists_limHom U hR
  obtain ⟨lT, T1, T2, T3⟩ := exists_limHom U hRS
  obtain ⟨lO, -, O2, O3⟩ := exists_limHom U hO
  have fS := hS.finite_quot
  have fT := hRS.finite_quot
  have fO := hO.finite_quot
  let Θ : (ℕ → S) →+* ∀ j, A j := RingHom.pi fun j => (θ j).comp (Pi.evalRingHom _ j)
  have hΘ : Function.Surjective Θ := fun c =>
    ⟨fun j => Function.surjInv (hθ j) (c j), funext fun j => Function.surjInv_eq (hθ j) _⟩
  have hkill : ∀ a : ℕ → S,
      (∀ n, ∀ᶠ j in (U : Filter ℕ), θ j (a j) ∈ (maximalIdeal S ^ n).map (θ j)) → lS a = 0 := by
    intro a ha
    refine S3 a fun n => ((ha n).and
      (Nat.hyperfilter_le_atTop (eventually_ge_atTop n))).mono fun j hj => ?_
    have h1 : a j ∈ ((maximalIdeal S ^ n).map (θ j)).comap (θ j) := hj.1
    rw [Ideal.comap_map_of_surjective _ (hθ j)] at h1
    exact (sup_le le_rfl ((hker j).trans (Ideal.pow_le_pow_right hj.2))) h1
  have hΘk : RingHom.ker Θ ≤ RingHom.ker lS := fun a ha => hkill a fun n =>
    Eventually.of_forall fun j => by
      have : θ j (a j) = 0 := congrFun ha j
      rw [this]; exact zero_mem _
  let μ : (∀ j, A j) →+* S := Θ.liftOfSurjective hΘ ⟨lS, hΘk⟩
  have μ1 : ∀ a : ℕ → S, μ (fun j => θ j (a j)) = lS a := fun a =>
    RingHom.liftOfRightInverse_comp_apply Θ _ _ ⟨lS, hΘk⟩ a
  have μ2 : ∀ c : ∀ j, A j,
      (∀ n, ∀ᶠ j in (U : Filter ℕ), c j ∈ (maximalIdeal S ^ n).map (θ j)) → μ c = 0 := by
    intro c hc
    obtain ⟨a, rfl⟩ := hΘ c
    exact (μ1 a).trans (hkill a hc)
  have tφ : ∀ r : ℕ → R, lT (fun j => φj j (lR r)) = lT fun j => φj j (r j) := fun r =>
    transport U (A := fun _ => RS) _ lT (fun n _ => maximalIdeal RS ^ n) T3
      (fun j => (φj j).toAddMonoidHom) (fun n => ⟨_, fun j _ hx => cont_ring _ (φj j) hx⟩) (R1 r)
  have tρ : ∀ r : ℕ → R, matLim μ s (fun j => ρj j (lR r)) = matLim μ s fun j => ρj j (r j) :=
    fun r => Matrix.ext fun a b =>
      transport U _ μ (fun n j => (maximalIdeal S ^ n).map (θ j)) μ2
        (fun j => entry (ρj j) a b)
        (fun n => ⟨_, fun j _ hx => cont_matrix _ (θ j) (hθ j) (ρj j) hx a b⟩) (R1 r)
  have tε : ∀ c, ε (μ c) = lO fun j => εj j (c j) := by
    intro c
    obtain ⟨a, rfl⟩ := hΘ c
    have := transport U (A := fun _ => O) _ lO (fun n _ => maximalIdeal O ^ n) O3
      (fun _ => ε.toAddMonoidHom) (fun n => ⟨_, fun j _ hx => cont_ring _ ε hx⟩) (S1 a)
    refine (congrArg ε (μ1 a)).trans ((O2 _).symm.trans (this.trans ?_))
    exact congrArg lO (funext fun j => (hε j (a j)).symm)
  have tσ : ∀ t : ℕ → RS, σ (lT t) = matLim (A := fun _ => O) lO s fun j => σ (t j) :=
    fun t => Matrix.ext fun a b => (O2 _).symm.trans <|
      transport U (A := fun _ => O) _ lO (fun n _ => maximalIdeal O ^ n) O3
        (fun _ => entry σ a b) (fun n => ⟨_, fun j _ hx => by
          have := cont_matrix (maximalIdeal O ^ n) (RingHom.id O) Function.surjective_id σ hx a b
          rwa [Ideal.map_id] at this⟩) (T1 t)
  refine ⟨lR.comp (RingHom.pi ψj), lT.comp (RingHom.pi φj), (matLim μ s).comp (RingHom.pi ρj),
    matLim (A := fun _ => O) lO s Hj, fun t => ?_, fun a r h => ?_, fun r t h => ?_,
    fun a h => ?_, fun a => ?_, IsUnit.map _ (Pi.isUnit_iff.2 hu), fun r => ?_⟩
  · choose r hr using fun j => hφ j t
    exact ⟨lR r, (tφ r).trans ((congrArg lT (funext hr)).trans (T2 t))⟩
  · exact (congrArg lR (funext h)).trans (R2 r)
  · exact (congrArg lT (funext h)).trans (T2 t)
  · exact (tφ _).trans ((congrArg lT (funext h)).trans (T2 0))
  · refine (tρ _).trans ((congrArg (matLim μ s) (funext fun j => hρ j a)).trans ?_)
    ext i k
    rw [matLim_apply]
    have : ∀ j, Matrix.scalar (Fin s) (θ j a) i k = θ j (Matrix.scalar (Fin s) a i k) := by
      intro j; by_cases h : i = k <;> simp [Matrix.diagonal_apply, h]
    simp only [this]
    exact (μ1 _).trans (S2 _)
  · have h1 := congrArg (matLim (A := fun _ => O) lO s) (funext fun j => hH j r)
    have h2 := map_mul (matLim (A := fun _ => O) lO s) Hj fun j => (ρj j r).map (εj j)
    have h3 := map_mul (matLim (A := fun _ => O) lO s) (fun j => σ (φj j r)) Hj
    rw [← tσ] at h3
    refine Eq.trans ?_ (h2.symm.trans (h1.trans h3))
    congr 1
    ext a b
    exact tε _

end Ultrapatching
end
section

namespace Ultrapatching
open MvPowerSeries IsLocalRing

variable {σ A : Type*} [CommRing A] [Finite σ]

noncomputable abbrev VariablesIdeal₅ (σ A : Type*) [CommRing A] : Ideal (MvPowerSeries σ A) :=
  Ideal.span (Set.range X)

omit [Finite σ] in
theorem monomial_mem_pow (m : σ →₀ ℕ) (a : A) :
    (monomial m a : MvPowerSeries σ A) ∈ VariablesIdeal₅ σ A ^ m.degree := by
  classical
  induction m using Finsupp.induction_linear generalizing a with
  | zero => simp
  | add f g hf hg =>
    rw [map_add, pow_add, ← one_mul a, ← monomial_mul_monomial]
    exact Ideal.mul_mem_mul (hf 1) (hg a)
  | single i k =>
    have : (monomial (Finsupp.single i k) a : MvPowerSeries σ A) = C a * X i ^ k := by
      rw [X_pow_eq, ← monomial_zero_eq_C_apply, monomial_mul_monomial]; simp
    rw [this, Finsupp.degree_single]
    exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self i)) k)

theorem mem_variablesIdeal_pow_of_coeff_eq_zero {n : ℕ} {f : MvPowerSeries σ A}
    (hf : ∀ d : σ →₀ ℕ, d.degree < n → coeff d f = 0) : f ∈ VariablesIdeal₅ σ A ^ n := by
  classical
  have hc : ∀ d : σ →₀ ℕ, ∃ c : σ →₀ ℕ, n ≤ d.degree → c ≤ d ∧ c.degree = n := by
    intro d
    by_cases h : n ≤ d.degree
    · obtain ⟨c, h1, h2⟩ := Finsupp.exists_le_degree_eq d n h
      exact ⟨c, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose c hc using hc
  have hfin : {m : σ →₀ ℕ | m.degree = n}.Finite :=
    (Finsupp.finite_of_degree_le n).subset fun m hm => le_of_eq hm
  let g : (σ →₀ ℕ) → MvPowerSeries σ A := fun m e =>
    if c (e + m) = m then coeff (e + m) f else 0
  have : f = ∑ m ∈ hfin.toFinset, monomial m 1 * g m := by
    ext d
    rw [map_sum]
    simp only [coeff_monomial_mul, one_mul]
    by_cases h : n ≤ d.degree
    · obtain ⟨h1, h2⟩ := hc d h
      rw [Finset.sum_eq_single (c d)]
      · rw [if_pos h1]
        change _ = if c (d - c d + c d) = c d then coeff (d - c d + c d) f else 0
        rw [tsub_add_cancel_of_le h1, if_pos rfl]
      · intro m _ hm
        split_ifs with h3
        · change (if c (d - m + m) = m then coeff (d - m + m) f else 0) = 0
          rw [tsub_add_cancel_of_le h3, if_neg (Ne.symm hm)]
        · rfl
      · intro h3; exact absurd (by simpa using h2) h3
    · rw [hf d (by omega)]
      refine (Finset.sum_eq_zero fun m hm => ?_).symm
      have hm' : m.degree = n := by simpa using hm
      rw [if_neg]
      intro h3
      exact h (hm' ▸ Finsupp.degree_mono h3)
  rw [this]
  refine Ideal.sum_mem _ fun m hm => Ideal.mul_mem_right _ _ ?_
  have hm' : m.degree = n := by simpa using hm
  exact hm' ▸ monomial_mem_pow m 1

theorem sub_trunc_mem (n : ℕ) (f : MvPowerSeries σ A) :
    f - (truncTotal n f : MvPolynomial σ A) ∈ VariablesIdeal₅ σ A ^ n :=
  mem_variablesIdeal_pow_of_coeff_eq_zero fun d hd => by
    rw [map_sub, MvPolynomial.coeff_coe, coeff_truncTotal _ hd, sub_self]

theorem ker_constantCoeff : RingHom.ker (constantCoeff (σ := σ) (R := A)) = VariablesIdeal₅ σ A := by
  apply le_antisymm
  · intro f hf
    rw [← pow_one (VariablesIdeal₅ σ A)]
    refine mem_variablesIdeal_pow_of_coeff_eq_zero fun d hd => ?_
    have : d = 0 := by
      rw [← Finsupp.degree_eq_zero_iff]; omega
    subst this; simpa using hf
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    simp

theorem ringHom_ext_of_hausdorff {B : Type*} [CommRing B] (J : Ideal B) [IsHausdorff J B]
    {f g : MvPowerSeries σ A →+* B} (hC : ∀ a, f (C a) = g (C a)) (hX : ∀ i, f (X i) = g (X i))
    (hJ : ∀ i, f (X i) ∈ J) : f = g := by
  have hp : ∀ p : MvPolynomial σ A, f p = g p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => simpa using hC a
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp => simp [hp, hX]
  have key : ∀ h : MvPowerSeries σ A →+* B, (∀ i, h (X i) ∈ J) → ∀ n, ∀ x ∈ VariablesIdeal₅ σ A ^ n,
      h x ∈ J ^ n := by
    intro h hh n x hx
    have : (VariablesIdeal₅ σ A).map h ≤ J := by
      rw [Ideal.map_span, Ideal.span_le]
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      exact hh i
    have h2 := Ideal.mem_map_of_mem h hx
    rw [Ideal.map_pow] at h2
    exact Ideal.pow_right_mono this n h2
  ext x
  rw [← sub_eq_zero]
  refine IsHausdorff.haus ‹IsHausdorff J B› _ fun n => ?_
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
  have h1 := key f hJ n _ (sub_trunc_mem n x)
  have h2 := key g (fun i => hX i ▸ hJ i) n _ (sub_trunc_mem n x)
  have := sub_mem h1 h2
  rwa [map_sub, map_sub, hp, sub_sub_sub_cancel_right] at this

theorem exists_lift {B : Type*} [CommRing B] (J : Ideal B) [IsAdicComplete J B]
    (c : A →+* B) (x : σ → B) (hx : ∀ i, x i ∈ J) :
    ∃ f : MvPowerSeries σ A →+* B, (∀ a, f (C a) = c a) ∧ ∀ i, f (X i) = x i := by
  have hk : ∀ n, ∀ p ∈ MvPolynomial.idealOfVars σ A ^ n,
      (Ideal.Quotient.mk (J ^ n)).comp (MvPolynomial.eval₂Hom c x) p = 0 := by
    intro n p hp
    have : (MvPolynomial.idealOfVars σ A).map (MvPolynomial.eval₂Hom c x) ≤ J := by
      rw [MvPolynomial.idealOfVars, Ideal.map_span, Ideal.span_le]
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      simpa using hx i
    have h2 := Ideal.mem_map_of_mem (MvPolynomial.eval₂Hom c x) hp
    rw [Ideal.map_pow] at h2
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.pow_right_mono this n h2)
  let F : ∀ n, MvPowerSeries σ A →+* B ⧸ J ^ n := fun n =>
    (Ideal.Quotient.lift _ _ (hk n)).comp (truncTotalAlgHom σ A n).toRingHom
  have hF : ∀ {m n : ℕ} (hle : m ≤ n), (Ideal.Quotient.factorPow J hle).comp (F n) = F m := by
    intro m n hle
    ext f
    have := hk m _ (truncTotal_sub_truncTotal_mem_pow_idealOfVars hle le_rfl f)
    rw [map_sub, sub_eq_zero] at this
    exact this
  have hP : ∀ p : MvPolynomial σ A,
      IsAdicComplete.liftRingHom J F hF p = MvPolynomial.eval₂Hom c x p := by
    intro p
    rw [← sub_eq_zero]
    refine IsHausdorff.haus (I := J) inferInstance _ fun n => ?_
    rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, ← Ideal.Quotient.eq,
      IsAdicComplete.mk_liftRingHom]
    have := (truncTotalAlgHom σ A n).commutes p
    change Ideal.Quotient.lift _ _ (hk n) (truncTotalAlgHom σ A n (algebraMap _ _ p)) = _
    rw [this]
    rfl
  refine ⟨IsAdicComplete.liftRingHom J F hF, fun a => ?_, fun i => ?_⟩
  · simpa using hP (MvPolynomial.C a)
  · simpa using hP (MvPolynomial.X i)

end Ultrapatching
end
section

namespace Ultrapatching
open MvPowerSeries IsLocalRing

variable {σ A : Type*} [CommRing A] [Finite σ]

theorem mem_pow_comap_iff (I : Ideal A) (n : ℕ) (f : MvPowerSeries σ A) :
    f ∈ (I.comap (constantCoeff (σ := σ))) ^ n ↔ ∀ d, coeff d f ∈ I ^ (n - d.degree) := by
  classical
  set N : Ideal (MvPowerSeries σ A) := I.comap (constantCoeff (σ := σ)) with hN
  have hXN : VariablesIdeal₅ σ A ≤ N := by
    rw [← ker_constantCoeff]; exact Ideal.ker_le_comap _
  constructor
  · intro hf
    induction n generalizing f with
    | zero => simp
    | succ n ih =>
      rw [pow_succ] at hf
      refine Submodule.mul_induction_on hf (fun a ha b hb d => ?_) (fun a b ha hb d => ?_)
      · rw [coeff_mul]
        refine Ideal.sum_mem _ fun p hp => ?_
        have hd : p.1.degree + p.2.degree = d.degree := by
          rw [← map_add, Finset.HasAntidiagonal.mem_antidiagonal.1 hp]
        by_cases h0 : p.2 = 0
        · have h2 : coeff p.2 b ∈ I := by rw [h0]; simpa [hN] using hb
          have h3 := Ideal.mul_mem_mul (ih a ha p.1) h2
          rw [← pow_succ] at h3
          exact Ideal.pow_le_pow_right (by omega) h3
        · have : p.2.degree ≠ 0 := fun h => h0 (Finsupp.degree_eq_zero_iff _ |>.1 h)
          exact Ideal.mul_mem_right _ _ (Ideal.pow_le_pow_right (by omega) (ih a ha p.1))
      · rw [map_add]; exact add_mem (ha d) (hb d)
  · intro hf
    have h1 := Ideal.pow_right_mono hXN n (sub_trunc_mem n f)
    suffices h : ((truncTotal n f : MvPolynomial σ A) : MvPowerSeries σ A) ∈ N ^ n by
      simpa using add_mem h1 h
    rw [(truncTotal n f).as_sum]
    change MvPolynomial.coeToMvPowerSeries.ringHom _ ∈ _
    rw [map_sum]
    refine Ideal.sum_mem _ fun d _ => ?_
    rw [MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_monomial]
    by_cases hd : d.degree < n
    · rw [coeff_truncTotal _ hd]
      have e : (monomial d (coeff d f) : MvPowerSeries σ A) = C (coeff d f) * monomial d 1 := by
        rw [← monomial_zero_eq_C_apply, monomial_mul_monomial]; simp
      have hC : I.map (C (σ := σ)) ≤ N := by
        rw [Ideal.map_le_iff_le_comap]; intro a ha; simpa [hN] using ha
      have h2 := Ideal.mem_map_of_mem (C (σ := σ)) (hf d)
      rw [Ideal.map_pow] at h2
      have h3 := Ideal.mul_mem_mul (Ideal.pow_right_mono hC _ h2)
        (Ideal.pow_right_mono hXN _ (monomial_mem_pow d (1 : A)))
      rwa [← pow_add, Nat.sub_add_cancel hd.le, ← e] at h3
    · rw [coeff_truncTotal_eq_zero _ (by omega)]; simp

omit [Finite σ] in
theorem maximalIdeal_eq [IsLocalRing A] :
    maximalIdeal (MvPowerSeries σ A) = (maximalIdeal A).comap (constantCoeff (σ := σ)) := by
  ext f
  simp [mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_constantCoeff]

theorem complete_ps [IsLocalRing A] [IsNoetherianRing A] [IsAdicComplete (maximalIdeal A) A] :
    IsAdicComplete (maximalIdeal (MvPowerSeries σ A)) (MvPowerSeries σ A) where
  prec' f hf := by
    rw [maximalIdeal_eq] at hf ⊢
    have h1 : ∀ d : σ →₀ ℕ, ∃ L : A, ∀ n,
        coeff d (f (n + d.degree)) ≡ L [SMOD (maximalIdeal A ^ n • ⊤ : Submodule A A)] := by
      intro d
      refine IsPrecomplete.prec' _ fun {m n} hmn => ?_
      have := hf (show m + d.degree ≤ n + d.degree by omega)
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at this ⊢
      simpa using (mem_pow_comap_iff _ _ _).1 this d
    choose Lm hL using h1
    obtain ⟨F, hF⟩ : ∃ F : MvPowerSeries σ A, ∀ d, coeff d F = Lm d := ⟨Lm, fun _ => rfl⟩
    refine ⟨F, fun n => ?_⟩
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, mem_pow_comap_iff]
    intro d
    by_cases hd : d.degree ≤ n
    · have := hL d (n - d.degree)
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Nat.sub_add_cancel hd] at this
      rw [map_sub, hF]; exact this
    · rw [show n - d.degree = 0 by omega]; simp

omit [Finite σ] in
theorem finite_residue_ps [IsLocalRing A] [Finite (ResidueField A)] :
    Finite (ResidueField (MvPowerSeries σ A)) := by
  refine Finite.of_surjective (fun a : ResidueField A =>
    residue (MvPowerSeries σ A) (C (Quotient.out a))) fun y => ?_
  obtain ⟨f, rfl⟩ := residue_surjective y
  refine ⟨residue A (constantCoeff f), ?_⟩
  refine Ideal.Quotient.eq.2 ?_
  rw [maximalIdeal_eq, Ideal.mem_comap, map_sub, constantCoeff_C]
  exact Ideal.Quotient.eq.1 (Quotient.out_eq _)

omit [Finite σ] in
theorem ker_map_eq (P : Ideal A) (hP : P.FG) :
    RingHom.ker (MvPowerSeries.map (σ := σ) (Ideal.Quotient.mk P)) = P.map (C (σ := σ)) := by
  classical
  apply le_antisymm
  · obtain ⟨s, rfl⟩ := hP
    intro f hf
    have : ∀ d, ∃ c : s → A, ∑ i, c i • (i : A) = coeff d f := by
      intro d
      have h1 : coeff d f ∈ Ideal.span (s : Set A) := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, ← coeff_map, (RingHom.mem_ker).1 hf]; simp
      exact (Submodule.mem_span_finset' ..).1 h1
    choose c hc using this
    let g : s → MvPowerSeries σ A := fun i d => c d i
    have : f = ∑ i : s, g i * C (i : A) := by
      ext d
      rw [map_sum, ← hc d]
      simp only [coeff_mul_C, smul_eq_mul]
      rfl
    rw [this]
    exact Ideal.sum_mem _ fun i _ =>
      Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (Ideal.subset_span i.2))
  · rw [Ideal.map_le_iff_le_comap]
    intro a ha
    simp [RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem.2 ha]

omit [Finite σ] in
theorem minimal_ps [IsNoetherianRing A] {Q : Ideal (MvPowerSeries σ A)}
    (hQ : Q ∈ minimalPrimes (MvPowerSeries σ A)) :
    ∃ P ∈ minimalPrimes A, Q = P.map (C (σ := σ)) := by
  have := hQ.1.1
  obtain ⟨P, hP, hle⟩ := Ideal.exists_minimalPrimes_le
    (I := ⊥) (J := Q.comap (C (σ := σ))) bot_le
  have := hP.1.1
  have hp : (P.map (C (σ := σ))).IsPrime := by
    rw [← ker_map_eq P (IsNoetherian.noetherian P)]
    haveI : IsDomain (MvPowerSeries σ (A ⧸ P)) := NoZeroDivisors.to_isDomain _
    exact RingHom.ker_isPrime _
  have h2 : P.map (C (σ := σ)) ≤ Q := Ideal.map_le_iff_le_comap.2 hle
  exact ⟨P, hP, le_antisymm (hQ.2 ⟨hp, bot_le⟩ h2) h2⟩

theorem dim_ps_le [IsLocalRing A] [IsNoetherianRing A] :
    ringKrullDim (MvPowerSeries σ A) ≤ ringKrullDim A + Nat.card σ := by
  classical
  cases nonempty_fintype σ
  let s : Finset (MvPowerSeries σ A) := Finset.univ.image X
  have hs : (s : Set (MvPowerSeries σ A)) = Set.range X := by simp [s]
  have h := ringKrullDim_le_ringKrullDim_quotient_add_card s (by
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal, hs, maximalIdeal_eq]; rintro _ ⟨i, rfl⟩; simp)
  rw [hs] at h
  have e : ringKrullDim (MvPowerSeries σ A ⧸ VariablesIdeal₅ σ A) = ringKrullDim A := by
    rw [← ker_constantCoeff]
    exact ringKrullDim_eq_of_ringEquiv
      (RingHom.quotientKerEquivOfSurjective (fun a => ⟨C a, by simp⟩))
  rw [e] at h
  refine h.trans ?_
  gcongr
  simpa [s] using Finset.card_image_le (s := Finset.univ) (f := (X : σ → MvPowerSeries σ A))

theorem le_dim_ps : ringKrullDim A + Nat.card σ ≤ ringKrullDim (MvPowerSeries σ A) := by
  have h : ∀ n : ℕ, ringKrullDim A + n ≤ ringKrullDim (MvPowerSeries (Fin n) A) := by
    intro n
    induction n with
    | zero => simp [ringKrullDim_eq_of_ringEquiv (isEmptyEquiv (Fin 0) A).toRingEquiv]
    | succ n ih =>
      rw [ringKrullDim_eq_of_ringEquiv (MvPowerSeries.finSuccEquiv A n).toRingEquiv]
      refine le_trans ?_ ringKrullDim_succ_le_ringKrullDim_powerseries
      rw [Nat.cast_add, ← add_assoc, Nat.cast_one]
      gcongr
  rw [ringKrullDim_eq_of_ringEquiv (renameEquiv A (Finite.equivFin σ)).toRingEquiv]
  exact h _

theorem dim_ps [IsLocalRing A] [IsNoetherianRing A] :
    ringKrullDim (MvPowerSeries σ A) = ringKrullDim A + Nat.card σ :=
  le_antisymm dim_ps_le le_dim_ps

end Ultrapatching
end
section

universe u
namespace Ultrapatching
open IsLocalRing MvPowerSeries

theorem one_add_pow_sub_one_mem {A : Type*} [CommRing A] (I : Ideal A) {l : ℕ} (hl : (l : A) ∈ I)
    {y : A} (hy : y ∈ I) (j : ℕ) : (1 + y) ^ l ^ j - 1 ∈ I ^ (j + 1) := by
  induction j with
  | zero => simpa using hy
  | succ j ih =>
    rw [pow_succ l, pow_mul, ← geom_sum_mul, pow_succ' I]
    refine Ideal.mul_mem_mul ?_ ih
    rw [← Ideal.Quotient.eq_zero_iff_mem] at hl hy ⊢
    rw [map_natCast] at hl
    simp [hy, hl]

theorem exists_char {G : Type*} [AddCommGroup G] {l q j : ℕ} (hl : l ≠ 0) (e : Fin q → ℕ)
    (he : ∀ i, j ≤ e i) (δ : Fin q → Delta l e) (hδ : AddSubgroup.closure (Set.range δ) = ⊤)
    (w : Fin q → G) (hw : ∀ i, l ^ j • w i = 0) : ∃ χ : Delta l e →+ G, ∀ i, χ (δ i) = w i := by
  have : NeZero (l ^ j) := ⟨pow_ne_zero _ hl⟩
  let red : Delta l e →+* (Fin q → ZMod (l ^ j)) := RingHom.pi fun i =>
    (ZMod.castHom (pow_dvd_pow l (he i)) (ZMod (l ^ j))).comp (Pi.evalRingHom _ i)
  have hred : Function.Surjective red := fun v => by
    choose x hx using fun i => ZMod.castHom_surjective (pow_dvd_pow l (he i)) (v i)
    exact ⟨x, funext hx⟩
  let τ := Fintype.linearCombination (ZMod (l ^ j)) fun i => red (δ i)
  have hτ1 : ∀ i, τ (Pi.single i 1) = red (δ i) := fun i => by simp [τ]
  have hτ : Function.Surjective τ := by
    intro v
    obtain ⟨x, rfl⟩ := hred v
    have : AddSubgroup.closure (Set.range δ) ≤
        (LinearMap.range τ).toAddSubgroup.comap red.toAddMonoidHom := by
      rw [AddSubgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      exact ⟨_, hτ1 i⟩
    exact this (hδ ▸ AddSubgroup.mem_top x)
  let E := LinearEquiv.ofBijective τ ⟨Finite.injective_iff_surjective.2 hτ, hτ⟩
  let v : Fin q → (ZMod (l ^ j) →+ G) := fun i =>
    ZMod.lift (l ^ j) ⟨zmultiplesHom G (w i), by
      rw [zmultiplesHom_apply, natCast_zsmul]; exact hw i⟩
  have hv : ∀ i, v i 1 = w i := fun i => by
    have := ZMod.lift_coe (l ^ j) ⟨zmultiplesHom G (w i), by
      rw [zmultiplesHom_apply, natCast_zsmul]; exact hw i⟩ 1
    simpa using this
  refine ⟨(∑ i, (v i).comp (Pi.evalAddMonoidHom _ i)).comp
    (E.symm.toAddEquiv.toAddMonoidHom.comp red.toAddMonoidHom), fun i => ?_⟩
  have h1 : E.symm (red (δ i)) = Pi.single i 1 := by
    rw [LinearEquiv.symm_apply_eq]; exact (hτ1 i).symm
  change (∑ i, (v i).comp (Pi.evalAddMonoidHom _ i)) (E.symm (red (δ i))) = _
  rw [h1, AddMonoidHom.finsetSum_apply, Finset.sum_eq_single i]
  · simpa using hv i
  · intro k _ hk; simp [hk]
  · simp

theorem ext_local {σ A B : Type*} [Finite σ] [CommRing A] [CommRing B] [IsLocalRing B]
    [IsNoetherianRing B] {f g : MvPowerSeries σ A →+* B} (hC : ∀ a, f (C a) = g (C a))
    (hX : ∀ i, f (X i) = g (X i)) (hJ : ∀ i, ¬ IsUnit (f (X i))) : f = g :=
  ringHom_ext_of_hausdorff (maximalIdeal B) hC hX hJ

variable {O Rloc RS M : Type u} [CommRing O] [CommRing Rloc] [CommRing RS] [AddCommGroup M]
  [Algebra O Rloc] [Algebra Rloc RS] [Module RS M] {l b q g s j : ℕ}
  (D : Level O Rloc RS M l b q g s j)

noncomputable def cIdeal (O : Type u) [CommRing O] (b q l j : ℕ) : Ideal (PatchingPowerSeriesRing O b q) :=
  Ideal.span (Set.range fun i : Fin q => (1 + X (Sum.inr i)) ^ l ^ j - 1)

theorem Level.θ_C (o : O) : D.θ (C o) = algebraMap O _ o := by
  have := D.θ_T (C o)
  rw [rename_C] at this
  exact this

theorem Level.θ_surj (hl : l ≠ 0) : Function.Surjective D.θ := by
  have : ∀ i, NeZero (l ^ D.e i) := fun i => ⟨pow_ne_zero _ hl⟩
  have h1 : ∀ x : Delta l D.e, AddMonoidAlgebra.single x (1 : Tr O b) ∈ D.θ.range := by
    intro x
    have hx : x ∈ AddSubmonoid.closure (Set.range D.δ) := by
      rw [← AddSubgroup.closure_toAddSubmonoid_of_finite, D.δ_gen]; trivial
    induction hx using AddSubmonoid.closure_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact ⟨_, D.θ_y i⟩
    | zero => exact one_mem _
    | add x y _ _ hx hy => simpa [AddMonoidAlgebra.single_mul_single] using mul_mem hx hy
  intro x
  change x ∈ D.θ.range
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => exact zero_mem _
  | add x y hx hy => exact add_mem hx hy
  | single m t =>
    have h2 : AddMonoidAlgebra.single 0 t ∈ D.θ.range := ⟨_, D.θ_T t⟩
    simpa [AddMonoidAlgebra.single_mul_single] using mul_mem h2 (h1 m)

theorem cIdeal_le_a : cIdeal O b q l j ≤ aIdeal O b q := by
  rw [cIdeal, Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  change _ ∈ VariablesIdeal₅ _ _
  rw [← ker_constantCoeff]
  simp [RingHom.mem_ker]

theorem cIdeal_le_pow [IsLocalRing O] (hl : (l : O) ∈ maximalIdeal O) :
    cIdeal O b q l j ≤ maximalIdeal (PatchingPowerSeriesRing O b q) ^ j := by
  rw [cIdeal, Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  refine Ideal.pow_le_pow_right (Nat.le_succ j) (one_add_pow_sub_one_mem _ ?_ ?_ j)
  · rw [maximalIdeal_eq]; simpa using hl
  · rw [maximalIdeal_eq]; simp

theorem Level.ker_θ [IsLocalRing O] [IsNoetherianRing O] (hl : l ≠ 0) :
    RingHom.ker D.θ ≤ cIdeal O b q l j := by
  set I := cIdeal O b q l j
  have hI : I ≤ maximalIdeal _ := cIdeal_le_a.trans (by
    change VariablesIdeal₅ _ _ ≤ _
    rw [← ker_constantCoeff, maximalIdeal_eq]; exact Ideal.ker_le_comap _)
  have : Nontrivial (PatchingPowerSeriesRing O b q ⧸ I) := Ideal.Quotient.nontrivial_iff.2
    (ne_top_of_le_ne_top (maximalIdeal.isMaximal _).ne_top hI)
  have : IsLocalRing (PatchingPowerSeriesRing O b q ⧸ I) := .of_surjective' _ Ideal.Quotient.mk_surjective
  have hloc : IsLocalHom (Ideal.Quotient.mk I) := .of_surjective _ Ideal.Quotient.mk_surjective
  have hu : ∀ i : Fin q, IsUnit (Ideal.Quotient.mk I (1 + X (Sum.inr i))) := fun i =>
    IsUnit.map _ (isUnit_iff_constantCoeff.2 (by simp))
  obtain ⟨χ, hχ⟩ := exists_char (G := Additive (PatchingPowerSeriesRing O b q ⧸ I)ˣ) hl D.e D.le_e D.δ D.δ_gen
    (fun i => Additive.ofMul (hu i).unit) fun i => by
      rw [← ofMul_pow, ofMul_eq_zero]
      ext
      rw [Units.val_pow_eq_pow_val, IsUnit.unit_spec, ← map_pow]
      exact Ideal.Quotient.eq.2 (Ideal.subset_span ⟨i, rfl⟩)
  let κ : GroupAlgebraOverPowerSeries O b l D.e →+* PatchingPowerSeriesRing O b q ⧸ I := AddMonoidAlgebra.liftNCRingHom
    ((Ideal.Quotient.mk I).comp (rename Sum.inl : Tr O b →ₐ[O] PatchingPowerSeriesRing O b q).toRingHom)
    ((Units.coeHom _).comp (AddMonoidHom.toMultiplicativeLeft χ)) fun _ _ => Commute.all _ _
  have k1 : ∀ t : Tr O b, κ (D.θ (rename Sum.inl t)) = Ideal.Quotient.mk I (rename Sum.inl t) := by
    intro t
    rw [D.θ_T]
    simp [κ]
  have k2 : ∀ i, κ (D.θ (1 + X (Sum.inr i))) = Ideal.Quotient.mk I (1 + X (Sum.inr i)) := by
    intro i
    rw [D.θ_y]
    simp [κ, hχ]
  have : Ideal.Quotient.mk I = κ.comp D.θ := by
    refine ext_local (fun a => ?_) (fun i => ?_) fun i h => ?_
    · simpa using (k1 (C a)).symm
    · rcases i with i | i
      · simpa using (k1 (X i)).symm
      · simpa using (k2 i).symm
    · simpa [isUnit_iff_constantCoeff] using hloc.map_nonunit _ h
  intro x hx
  rw [← Ideal.Quotient.eq_zero_iff_mem, this, RingHom.comp_apply, (RingHom.mem_ker).1 hx, map_zero]

end Ultrapatching
end
section

universe u
namespace Ultrapatching
open IsLocalRing MvPowerSeries Matrix

theorem exists_matrix_rep {A B N : Type*} [CommRing A] [CommRing B] [AddCommGroup N] [Module B N]
    (α : A →+* B) {s : ℕ} (b : Fin s → N)
    (hb : Function.Bijective fun c : Fin s → A => ∑ i, α (c i) • b i) :
    ∃ ρ : B →+* Matrix (Fin s) (Fin s) A, (∀ a, ρ (α a) = Matrix.scalar _ a) ∧
      ∀ r (c : Fin s → A), r • ∑ i, α (c i) • b i = ∑ i, α ((ρ r *ᵥ c) i) • b i := by
  letI : Algebra A B := α.toAlgebra
  letI : Module A N := Module.compHom N α
  haveI : IsScalarTower A B N := ⟨fun a r m => mul_smul (α a) r m⟩
  let E : (Fin s → A) ≃ₗ[A] N := LinearEquiv.ofBijective (Fintype.linearCombination A b) hb
  let F : B →ₐ[A] Matrix (Fin s) (Fin s) A :=
    (LinearMap.toMatrixAlgEquiv' : _ ≃ₐ[A] _).toAlgHom.comp
      ((E.symm.conjAlgEquiv A).toAlgHom.comp (Algebra.lsmul A A N))
  refine ⟨F.toRingHom, fun a => F.commutes a, fun r c => ?_⟩
  change r • E c = E (LinearMap.toMatrix' (E.symm.conjAlgEquiv A (Algebra.lsmul A A N r)) *ᵥ c)
  rw [LinearMap.toMatrix'_mulVec]
  simp [LinearEquiv.conjAlgEquiv_apply]

variable {O Rloc RS M : Type u} [CommRing O] [CommRing Rloc] [CommRing RS] [AddCommGroup M]
  [Algebra O Rloc] [Algebra Rloc RS] [Module RS M] {l b q g s j : ℕ}
  (D : Level O Rloc RS M l b q g s j)

theorem Level.παθ (a : PatchingPowerSeriesRing O b q) :
    D.π (D.α (D.θ a)) = algebraMap Rloc RS (algebraMap O Rloc (constantCoeff a)) := by
  have h1 : VariablesIdeal₅ _ O ≤ RingHom.ker (D.π.toRingHom.comp (D.α.comp D.θ)) := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact D.π_a i
  have h2 : a - C (constantCoeff a) ∈ VariablesIdeal₅ _ O := by
    rw [← ker_constantCoeff]; simp [RingHom.mem_ker]
  have h3 := h1 h2
  rw [RingHom.mem_ker, map_sub, sub_eq_zero] at h3
  refine h3.trans ?_
  change D.π (D.α (D.θ _)) = _
  rw [D.θ_C, D.α_O, D.π.commutes]

theorem Level.exists_ψ [IsLocalRing Rloc] [Nontrivial RS] (hR : IsCNL Rloc) :
    ∃ ψ : PatchingPowerSeriesRing O b q →+* PatchedDeformationRing Rloc g, (∀ o, ψ (C o) = algebraMap O _ o) ∧
      ∀ a, D.φ (ψ a) = D.α (D.θ a) := by
  have := hR.noeth
  have := hR.complete
  have := complete_ps (σ := Fin g) (A := Rloc)
  choose x hx using fun i => D.φ_surj (D.α (D.θ (X i)))
  have hn : ∀ i, ¬ IsUnit (D.φ (x i)) := fun i h => by
    have := h.map D.π
    rw [hx, D.π_a] at this
    exact not_isUnit_zero this
  obtain ⟨ψ, h1, h2⟩ := exists_lift (maximalIdeal (PatchedDeformationRing Rloc g)) (algebraMap O _) x
    fun i h => hn i (h.map D.φ)
  have : Nontrivial D.RT := D.π_surj.nontrivial
  have : IsLocalRing D.RT := .of_surjective' D.φ.toRingHom D.φ_surj
  have : IsNoetherianRing D.RT := isNoetherianRing_of_surjective _ _ D.φ.toRingHom D.φ_surj
  have h : D.φ.toRingHom.comp ψ = D.α.comp D.θ := by
    refine ext_local (fun a => ?_) (fun i => ?_) fun i => ?_
    · change D.φ (ψ _) = D.α (D.θ _)
      rw [h1, D.θ_C, D.α_O, IsScalarTower.algebraMap_apply O Rloc (PatchedDeformationRing Rloc g), D.φ.commutes]
    · change D.φ (ψ _) = _
      rw [h2, hx]; rfl
    · change ¬ IsUnit (D.φ (ψ _))
      rw [h2]; exact hn i
  exact ⟨ψ, h1, fun a => RingHom.congr_fun h a⟩

theorem Level.matrices [IsLocalRing O] [IsNoetherianRing O] [Algebra O RS]
    [IsScalarTower O Rloc RS] [Module O M] [IsScalarTower O RS M] (hl : l ≠ 0)
    (E : (Fin s → O) ≃ₗ[O] M) (σ : RS →+* Matrix (Fin s) (Fin s) O)
    (hσ : ∀ t v, t • E v = E (σ t *ᵥ v)) :
    ∃ (ε : GroupAlgebraOverPowerSeries O b l D.e →+* O) (ρ : D.RT →+* Matrix (Fin s) (Fin s) (GroupAlgebraOverPowerSeries O b l D.e))
      (H : Matrix (Fin s) (Fin s) O), (∀ a, ε (D.θ a) = constantCoeff a) ∧
      (∀ a, ρ (D.α a) = Matrix.scalar _ a) ∧ IsUnit H ∧
      ∀ r, H * (ρ r).map ε = σ (D.π r) * H := by
  have hk : RingHom.ker D.θ ≤ RingHom.ker (constantCoeff : PatchingPowerSeriesRing O b q →+* O) := by
    rw [ker_constantCoeff]; exact (D.ker_θ hl).trans cIdeal_le_a
  let ε := D.θ.liftOfSurjective (D.θ_surj hl) ⟨_, hk⟩
  have hε : ∀ a, ε (D.θ a) = constantCoeff a := fun a =>
    RingHom.liftOfRightInverse_comp_apply D.θ _ _ ⟨_, hk⟩ a
  have hπ : ∀ a, D.π (D.α a) = algebraMap O RS (ε a) := by
    intro a
    obtain ⟨a, rfl⟩ := D.θ_surj hl a
    rw [D.παθ, hε, IsScalarTower.algebraMap_apply O Rloc RS]
  obtain ⟨ρ, h1, h2⟩ := exists_matrix_rep D.α D.basis D.free
  let H : Matrix (Fin s) (Fin s) O := Matrix.of fun i k => E.symm (D.η (D.basis k)) i
  have hH : ∀ c : Fin s → GroupAlgebraOverPowerSeries O b l D.e,
      D.η (∑ i, D.α (c i) • D.basis i) = E (H *ᵥ (ε ∘ c)) := by
    intro c
    rw [← LinearEquiv.symm_apply_eq, map_sum, map_sum]
    ext i
    simp [D.η_smul, hπ, H, mulVec, dotProduct, mul_comm]
  have hc : ∀ v : Fin s → O, ε ∘ (fun i => D.θ (C (v i))) = v := fun v => by
    ext i; simp [hε]
  refine ⟨ε, ρ, H, hε, h1, mulVec_surjective_iff_isUnit.1 fun v => ?_, fun r => ?_⟩
  · obtain ⟨m, hm⟩ := D.η_surj (E v)
    obtain ⟨c, rfl⟩ := D.free.2 m
    exact ⟨_, E.injective ((hH c).symm.trans hm)⟩
  · refine mulVec_injective (funext fun v => E.injective ?_)
    have h3 := congrArg D.η (h2 r fun i => D.θ (C (v i)))
    rw [D.η_smul, hH, hH, hc, hσ] at h3
    rw [← mulVec_mulVec, ← mulVec_mulVec, h3]
    congr 2
    ext i
    rw [Function.comp_apply, RingHom.map_mulVec, hc]

end Ultrapatching
end
section

universe u
namespace Ultrapatching
open IsLocalRing

theorem dim_le_of_integral {S B : Type*} [CommRing S] [CommRing B] [Algebra S B]
    [Algebra.IsIntegral S B] (h : Function.Injective (algebraMap S B)) :
    ringKrullDim S ≤ ringKrullDim B := by
  have : FaithfulSMul S B := (faithfulSMul_iff_algebraMap_injective S B).2 h
  refine iSup_le fun l => ?_
  obtain ⟨P, hP, hlo⟩ := Ideal.nonempty_primesOver (S := B) l.head.asIdeal
  obtain ⟨L, hL, -⟩ := Ideal.exists_ltSeries_of_hasGoingUp l P
  rw [← hL]
  exact Order.LTSeries.length_le_krullDim L

theorem assoc_minimal {S R M : Type*} [CommRing S] [IsDomain S] [IsNoetherianRing S] [CommRing R]
    [IsNoetherianRing R] [AddCommGroup M] [Module R M] (ψ : S →+* R) {s : ℕ} (b : Fin s → M)
    (hb : Function.Bijective fun c : Fin s → S => ∑ i, ψ (c i) • b i)
    {n : ℕ} (hS : ringKrullDim S = n) (hR : ringKrullDim R ≤ n)
    {Q : Ideal R} (hQ : Q ∈ associatedPrimes R M) : Q ∈ minimalPrimes R := by
  letI : Algebra S R := ψ.toAlgebra
  letI : Module S M := Module.compHom M ψ
  haveI : IsScalarTower S R M := ⟨fun a r m => mul_smul (ψ a) r m⟩
  obtain ⟨hp, f, hf⟩ := (isAssociatedPrime_iff_exists_injective_linearMap Q M).1 hQ
  haveI : Module.Finite S M :=
    Module.Finite.of_surjective (Fintype.linearCombination S b) hb.2
  haveI : Module.Finite S (R ⧸ Q) := Module.Finite.of_injective (f.restrictScalars S) hf
  have hinj : Function.Injective (algebraMap S (R ⧸ Q)) := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    by_contra h0
    obtain ⟨c, hc⟩ := hb.2 (f 1)
    have h1 : ψ a • f 1 = 0 := by
      rw [← map_smul, Algebra.smul_def, mul_one]
      exact (congrArg f ha).trans (map_zero f)
    have h2 : a • c = 0 := hb.1 (by
      simp only at hc ⊢
      simp only [Pi.smul_apply, smul_eq_mul, map_mul, mul_smul, ← Finset.smul_sum, hc, h1]
      simp)
    have h3 : c = 0 := (smul_eq_zero.1 h2).resolve_left h0
    subst h3
    have : f 1 = f 0 := by simp [← hc]
    exact one_ne_zero (hf this)
  have h1 := dim_le_of_integral hinj
  obtain ⟨P, hP, hle⟩ := Ideal.exists_minimalPrimes_le (I := ⊥) (J := Q) bot_le
  by_contra hne
  have hlt : P < Q := lt_of_le_of_ne hle (fun h => hne (h ▸ hP))
  obtain ⟨r, hrQ, hrP⟩ := SetLike.exists_of_lt hlt
  have := hP.1.1
  have h2 := ringKrullDim_succ_le_of_surjective (Ideal.Quotient.factor hle)
    (Ideal.Quotient.factor_surjective hle) (r := Ideal.Quotient.mk P r)
    (mem_nonZeroDivisors_of_ne_zero (by rwa [Ne, Ideal.Quotient.eq_zero_iff_mem]))
    (by simpa [Ideal.Quotient.eq_zero_iff_mem] using hrQ)
  have h3 := ringKrullDim_le_of_surjective (Ideal.Quotient.mk P) Ideal.Quotient.mk_surjective
  have h4 : (n : WithBot ℕ∞) + 1 ≤ n := by
    refine le_trans ?_ (h2.trans (h3.trans hR))
    gcongr
    exact hS ▸ h1
  norm_cast at h4
  omega

variable {O Rloc RS M : Type u} [CommRing O] [CommRing Rloc] [CommRing RS] [AddCommGroup M]
  [Algebra O Rloc] [Algebra Rloc RS] [Module RS M] {b q g s : ℕ}

theorem Patched.finite (P : Patched O Rloc RS M b q g s) : Module.Finite (PatchedDeformationRing Rloc g) P.Minf := by
  refine Module.Finite.of_surjective (Fintype.linearCombination _ P.basis) fun m => ?_
  obtain ⟨c, hc⟩ := P.free.2 m
  exact ⟨fun i => P.ψ (c i), hc⟩

theorem supportUnion : SupportUnion.{u} := by
  intro O Rloc RS M _ _ _ _ _ _ _ _ _ _ _ _ b q g s N t d hd hg hb P
  have hS : ringKrullDim (PatchingPowerSeriesRing O b q) = ((1 + (b + q) : ℕ) : WithBot ℕ∞) := by
    rw [dim_ps, IsDiscreteValuationRing.ringKrullDim_eq_one]; simp
  have hR : ringKrullDim (PatchedDeformationRing Rloc g) = ((1 + (b + q) : ℕ) : WithBot ℕ∞) := by
    rw [dim_ps, hd]
    have : 1 + (b + q) = 1 + N ^ 2 * t + d + g := by nlinarith
    rw [this]; simp
  have : IsDomain (PatchingPowerSeriesRing O b q) := NoZeroDivisors.to_isDomain _
  have hA : ∀ Q ∈ associatedPrimes (PatchedDeformationRing Rloc g) P.Minf, Q ∈ minimalPrimes (PatchedDeformationRing Rloc g) :=
    fun Q hQ => assoc_minimal P.ψ.toRingHom P.basis P.free hS hR.le hQ
  refine ⟨hR.trans hS.symm, hA, fun p hp => ?_⟩
  have := P.finite
  rw [Module.mem_support_iff_of_finite] at hp
  obtain ⟨Q, hQ, hle⟩ := Ideal.exists_minimalPrimes_le hp
  exact ⟨⟨Q, hQ.1.1⟩, Module.mem_support_iff_of_finite.2 hQ.1.2,
    hA Q (Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes _ _ hQ), hle⟩

theorem Patched.supp_iff (P : Patched O Rloc RS M b q g s) (x : PrimeSpectrum (PatchedDeformationRing Rloc g)) :
    (∀ r, (∀ m : M, P.φ r • m = 0) → r ∈ x.asIdeal) ↔
      x ∈ Module.support (PatchedDeformationRing Rloc g) P.Minf ∧ (aIdeal O b q).map P.ψ ≤ x.asIdeal := by
  have := P.finite
  have h := Module.support_quotient (R := PatchedDeformationRing Rloc g) (M := P.Minf) ((aIdeal O b q).map P.ψ)
  have h2 := Set.ext_iff.1 h x
  rw [Set.mem_inter_iff, PrimeSpectrum.mem_zeroLocus, Module.mem_support_iff_of_finite] at h2
  refine Iff.trans ?_ h2
  refine forall_congr' fun r => imp_congr_left ?_
  rw [Module.mem_annihilator]
  constructor
  · intro H m
    obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective _ m
    rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, ← P.η_ker, P.η_smul, H]
  · intro H m
    obtain ⟨m, rfl⟩ := P.η_surj m
    rw [← P.η_smul, P.η_ker, ← Submodule.Quotient.mk_eq_zero]
    exact H (Submodule.Quotient.mk m)

theorem endOfProof : EndOfProof.{u} := by
  intro O Rloc RS M _ _ _ _ _ _ _ _ _ T Rv _ 𝕋 _ _ b q g s P D hU
  have := D.faithful
  have ann : ∀ a : RS, (∀ m : M, a • m = 0) → D.τ a = 0 := fun a h =>
    FaithfulSMul.eq_of_smul_eq_smul (α := M) fun m => by rw [D.τ_smul, h, zero_smul]
  let x' : PrimeSpectrum (PatchedDeformationRing Rloc g) :=
    ⟨RingHom.ker ((D.f'.comp D.τ).comp P.φ.toRingHom), RingHom.ker_isPrime _⟩
  let x : PrimeSpectrum (PatchedDeformationRing Rloc g) :=
    ⟨RingHom.ker (D.r.comp P.φ.toRingHom), RingHom.ker_isPrime _⟩
  have hφC : ∀ a : Rloc, P.φ (MvPowerSeries.C a) = algebraMap Rloc RS a := fun a =>
    P.φ.commutes a
  have h1 := ((P.supp_iff x').1 fun r hr => by
    change D.f' (D.τ (P.φ r)) = 0
    rw [ann _ hr, map_zero]).1
  obtain ⟨Q, hQ, hmin, hle⟩ := hU x' h1
  obtain ⟨P0, hP0, hQP⟩ := minimal_ps hmin
  obtain ⟨p, hp, rfl⟩ := D.minimal P0 hP0
  have hle' : Q.asIdeal ≤ x'.asIdeal := hle
  have hQx : Q.asIdeal ≤ x.asIdeal := by
    rw [hQP, Ideal.map_le_iff_le_comap, iSup_le_iff] at hle' ⊢
    intro v
    obtain ⟨C, hC, hC', hCx⟩ := D.common v
    have hv := Ideal.map_le_iff_le_comap.1 (hle' v)
    have e : p v = C := (D.unique v).unique ⟨hp v, fun a ha => by
      have : D.f' (D.τ (P.φ (MvPowerSeries.C (D.i v a)))) = 0 := hv ha
      rwa [hφC] at this⟩ ⟨hC, hC'⟩
    rw [Ideal.map_le_iff_le_comap, e]
    intro a ha
    change D.r (P.φ (MvPowerSeries.C (D.i v a))) = 0
    rw [hφC]
    exact hCx ha
  have h2 := (P.supp_iff x).2 ⟨Module.mem_support_mono hQx hQ, by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    change D.r (P.φ (P.ψ a)) = 0
    rw [P.φψ_a a ha, map_zero]⟩
  have hker : RingHom.ker D.τ ≤ RingHom.ker D.r := by
    intro a ha
    obtain ⟨a, rfl⟩ := P.φ_surj a
    exact h2 a fun m => by rw [← D.τ_smul, (RingHom.mem_ker).1 ha, zero_smul]
  exact ⟨D.τ.liftOfSurjective D.τ_surj ⟨D.r, hker⟩,
    RingHom.liftOfRightInverse_comp _ _ _ _⟩

end Ultrapatching
end
section

universe u
namespace Ultrapatching
open IsLocalRing MvPowerSeries Matrix

theorem patched_of_matrices {O Rloc RS M : Type u} [CommRing O] [CommRing Rloc] [CommRing RS]
    [AddCommGroup M] [Algebra O Rloc] [Algebra Rloc RS] [Module RS M] [Module O M] {b q g s : ℕ}
    (E : (Fin s → O) ≃ₗ[O] M) (σ : RS →+* Matrix (Fin s) (Fin s) O)
    (hσ : ∀ t v, t • E v = E (σ t *ᵥ v))
    (ψ : PatchingPowerSeriesRing O b q →ₐ[O] PatchedDeformationRing Rloc g) (φ : PatchedDeformationRing Rloc g →ₐ[Rloc] RS)
    (ρ : PatchedDeformationRing Rloc g →+* Matrix (Fin s) (Fin s) (PatchingPowerSeriesRing O b q)) (H : Matrix (Fin s) (Fin s) O)
    (hφ : Function.Surjective φ) (ha : ∀ a ∈ aIdeal O b q, φ (ψ a) = 0)
    (hρ : ∀ a, ρ (ψ a) = Matrix.scalar _ a) (hu : IsUnit H)
    (hH : ∀ r, H * (ρ r).map constantCoeff = σ (φ r) * H) :
    Nonempty (Patched O Rloc RS M b q g s) := by
  letI mod : Module (PatchedDeformationRing Rloc g) (Fin s → PatchingPowerSeriesRing O b q) := Module.compHom _
    ((Matrix.toLinAlgEquiv' (R := PatchingPowerSeriesRing O b q) (n := Fin s)).toRingEquiv.toRingHom.comp ρ)
  have hs : ∀ (r : PatchedDeformationRing Rloc g) (v : Fin s → PatchingPowerSeriesRing O b q), r • v = ρ r *ᵥ v := fun _ _ => rfl
  have hb : ∀ c : Fin s → PatchingPowerSeriesRing O b q,
      ∑ i, ψ (c i) • (Pi.single i 1 : Fin s → PatchingPowerSeriesRing O b q) = c := by
    intro c
    ext1 k
    simp [hs, hρ, Finset.sum_apply, Pi.single_apply, diagonal_apply]
  let η : (Fin s → PatchingPowerSeriesRing O b q) →+ M := E.toAddEquiv.toAddMonoidHom.comp
    ((mulVecLin H).toAddMonoidHom.comp
      (AddMonoidHom.compLeft (constantCoeff : PatchingPowerSeriesRing O b q →+* O).toAddMonoidHom _))
  have hη : ∀ v, η v = E (H *ᵥ (constantCoeff ∘ v)) := fun _ => rfl
  have hsm : ∀ (r : PatchedDeformationRing Rloc g) (v : Fin s → PatchingPowerSeriesRing O b q), η (r • v) = φ r • η v := by
    intro r v
    rw [hη, hη, hσ, mulVec_mulVec, ← hH, ← mulVec_mulVec, hs]
    congr 2
    ext i
    rw [Function.comp_apply, RingHom.map_mulVec]
  refine ⟨{ ψ := ψ, φ := φ, φ_surj := hφ, φψ_a := ha, Minf := Fin s → PatchingPowerSeriesRing O b q, mod := mod
            basis := fun i => Pi.single i 1, free := ?_, η := η, η_surj := fun m => ?_
            η_smul := hsm, η_ker := fun v => ⟨fun h => ?_, fun h => ?_⟩ }⟩
  · simp only [hb]
    exact Function.bijective_id
  · obtain ⟨v, hv⟩ := mulVec_surjective_iff_isUnit.2 hu (E.symm m)
    refine ⟨fun i => C (v i), ?_⟩
    rw [hη, ← LinearEquiv.eq_symm_apply, ← hv]
    congr 1
  · rw [hη, LinearEquiv.map_eq_zero_iff] at h
    have h2 : constantCoeff ∘ v = 0 :=
      Matrix.mulVec_injective_of_isUnit hu (h.trans (mulVec_zero _).symm)
    rw [← hb v]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem_smul (Ideal.mem_map_of_mem _ ?_) trivial
    change v i ∈ VariablesIdeal₅ _ O
    rw [← ker_constantCoeff]
    exact congrFun h2 i
  · refine Submodule.smul_induction_on h (fun r hr m _ => ?_) fun x y hx hy => ?_
    · have : (aIdeal O b q).map ψ ≤ RingHom.ker φ := by
        rw [Ideal.map_le_iff_le_comap]; exact ha
      rw [hsm, (RingHom.mem_ker).1 (this hr), zero_smul]
    · rw [map_add, hx, hy, add_zero]

theorem IsCNL.ps {A : Type u} [CommRing A] [IsLocalRing A] (h : IsCNL A) {σ : Type} [Finite σ] :
    IsCNL (MvPowerSeries σ A) :=
  have := h.noeth
  have := h.complete
  have := h.finite
  ⟨inferInstance, complete_ps, finite_residue_ps⟩

theorem patching : Patching.{u} := by
  intro O Rloc RS M _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ l b q g hl hlO hO hR hN hC hD
  set s := Module.finrank O M
  have D : ∀ j, Level O Rloc RS M l b q g s (j + 1) := fun j => (hD (j + 1) (by omega)).some
  let φj : ℕ → PatchedDeformationRing Rloc g →+* RS := fun j => (D j).π.toRingHom.comp (D j).φ.toRingHom
  have hφ : ∀ j, Function.Surjective (φj j) := fun j => (D j).π_surj.comp (D j).φ_surj
  have hRS : IsCNL RS := ⟨hN, hC, by
    have := (hR.ps (σ := Fin g)).finite
    have : IsLocalHom (φj 0) := .of_surjective _ (hφ 0)
    refine Finite.of_surjective (ResidueField.map (φj 0)) fun y => ?_
    obtain ⟨y, rfl⟩ := residue_surjective y
    obtain ⟨y, rfl⟩ := hφ 0 y
    exact ⟨residue _ y, rfl⟩⟩
  let e := Module.finBasis O M
  let E := e.equivFun.symm
  have hE : ∀ c, E c = ∑ i, algebraMap O RS (c i) • e i := fun c => by simp [E]
  obtain ⟨σ, -, hσ⟩ := exists_matrix_rep (algebraMap O RS) e (by
    simp only [← hE]; exact E.bijective)
  simp only [← hE] at hσ
  choose ψj h1 h2 using fun j => (D j).exists_ψ hR
  choose εj ρj Hj h3 h4 h5 h6 using fun j => (D j).matrices hl.ne_zero E σ hσ
  obtain ⟨ψ, φ, ρ, H, c1, c2, c3, c4, c5, c6, c7⟩ := core (hO.ps (σ := Fin b ⊕ Fin q))
    (hR.ps (σ := Fin g)) hRS hO constantCoeff (fun j => GroupAlgebraOverPowerSeries O b l (D j).e) (fun j => (D j).θ)
    (fun j => (D j).θ_surj hl.ne_zero)
    (fun j => ((D j).ker_θ hl.ne_zero).trans
      ((cIdeal_le_pow hlO).trans (Ideal.pow_le_pow_right (Nat.le_succ j))))
    εj h3 ψj φj hφ (fun j => (ρj j).comp (D j).φ.toRingHom)
    (fun j a => (congrArg (ρj j) (h2 j a)).trans (h4 j _)) σ Hj h5 fun j r => h6 j _
  refine patched_of_matrices E σ hσ
    { ψ with commutes' := fun o => c2 _ _ fun j => h1 j o }
    { φ with commutes' := fun a => c3 _ _ fun j => ((D j).π.comp (D j).φ).commutes a }
    ρ H c1 (fun a ha => c4 a fun j => ?_) c5 c6 c7
  change (D j).π ((D j).φ (ψj j a)) = 0
  have : constantCoeff a = 0 := by
    rw [← RingHom.mem_ker, ker_constantCoeff]; exact ha
  rw [h2, Level.παθ, this, map_zero, map_zero]

theorem steps34 : FactorsThroughHeckeOfFiniteLevel.{u} := by
  intro O Rloc RS M _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T _ Rv _ 𝕋 _ _ D l b q g N d
    hl hlO hO hR hN hC hd hg hb hD
  obtain ⟨P⟩ := patching O Rloc RS M l b q g hl hlO hO hR hN hC hD
  have := hR.noeth
  have : Nontrivial M := by
    have := D.f'.domain_nontrivial
    have := D.faithful
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact zero_ne_one (FaithfulSMul.eq_of_smul_eq_smul (M := 𝕋) (α := M)
      fun m => Subsingleton.elim _ _)
  exact endOfProof O Rloc RS M T Rv 𝕋 b q g _ P D
    (supportUnion O Rloc RS M b q g _ N _ d hd hg hb P).2.2

end Ultrapatching

end
section

universe u
namespace Ultrapatching
open IsLocalRing MvPowerSeries

theorem precomplete_of_finite {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    (I : Ideal R) [IsPrecomplete I R] [Module.Finite R M] : IsPrecomplete I M := by
  rw [← AdicCompletion.of_surjective_iff]
  intro y
  obtain ⟨x, rfl⟩ := AdicCompletion.ofTensorProduct_surjective_of_finite I M y
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | add a b ha hb =>
    obtain ⟨a, ha⟩ := ha
    obtain ⟨b, hb⟩ := hb
    exact ⟨a + b, by simp [ha, hb]⟩
  | tmul r m =>
    obtain ⟨r, rfl⟩ := AdicCompletion.of_surjective I R r
    refine ⟨r • m, ?_⟩
    rw [AdicCompletion.ofTensorProduct_tmul, map_smul]
    exact (algebraMap_smul (AdicCompletion I R) r _).symm

theorem complete_radical {B : Type*} [CommRing B] [IsNoetherianRing B] (I : Ideal B)
    [IsAdicComplete I B] : IsAdicComplete I.radical B := by
  obtain ⟨k, hk⟩ := I.exists_radical_pow_le_of_fg (IsNoetherian.noetherian _)
  have h : ∀ n, I.radical ^ ((k + 1) * n) ≤ I ^ n := fun n => by
    rw [pow_mul]
    exact Ideal.pow_right_mono ((Ideal.pow_le_pow_right (Nat.le_succ k)).trans hk) n
  refine { haus' := fun x hx => IsHausdorff.haus (I := I) inferInstance x fun n => ?_
           prec' := fun f hf => ?_ }
  · exact (hx _).mono (Submodule.smul_mono_left (h n))
  · obtain ⟨L, hL⟩ := IsPrecomplete.prec' (I := I) (fun n => f ((k + 1) * n)) fun {m n} hmn =>
      (hf (Nat.mul_le_mul_left _ hmn)).mono (Submodule.smul_mono_left (h m))
    exact ⟨L, fun n => (hf (by nlinarith)).trans
      ((hL n).mono (Submodule.smul_mono_left (Ideal.pow_right_mono Ideal.le_radical n)))⟩

theorem exists_ideal {A : Type u} [CommRing A] [IsLocalRing A] (hA : IsCNL A) {l q : ℕ}
    (hl : l.Prime) (hlA : (l : A) ∈ maximalIdeal A) (e : Fin q → ℕ) :
    ∃ J : Ideal (AddMonoidAlgebra A (Delta l e)), IsAdicComplete J (AddMonoidAlgebra A (Delta l e)) ∧
      (∀ a ∈ maximalIdeal A, AddMonoidAlgebra.single 0 a ∈ J) ∧
      ∀ x, AddMonoidAlgebra.single x 1 - 1 ∈ J := by
  have := hA.noeth
  have := hA.complete
  have := Fact.mk hl
  set B := AddMonoidAlgebra A (Delta l e)
  have : Module.Finite A B := inferInstance
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing A B
  have := precomplete_of_finite (M := B) (maximalIdeal A)
  have h1 : IsAdicComplete (maximalIdeal A) B := {}
  set I := (maximalIdeal A).map (algebraMap A B)
  have : IsAdicComplete I B := (IsAdicComplete.map_algebraMap_iff _ _).2 h1
  refine ⟨I.radical, complete_radical I, fun a ha => Ideal.le_radical (Ideal.mem_map_of_mem _ ha),
    fun x => ⟨l ^ ∑ i, e i, ?_⟩⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  rcases subsingleton_or_nontrivial (B ⧸ I) with h | h
  · exact Subsingleton.elim _ _
  have : CharP (B ⧸ I) l := (CharP.charP_iff_prime_eq_zero hl).2 (by
    have := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem (algebraMap A B) hlA)
    simpa using this)
  have hx : l ^ (∑ i, e i) • x = 0 := by
    ext i
    rw [Pi.smul_apply, nsmul_eq_mul, (ZMod.natCast_eq_zero_iff _ _).2 (pow_dvd_pow l
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))), zero_mul]
    rfl
  rw [map_pow, map_sub, sub_pow_char_pow, ← map_pow, AddMonoidAlgebra.single_pow, hx]
  simp [← AddMonoidAlgebra.one_def]

theorem exists_θ {O : Type u} [CommRing O] [IsLocalRing O] (hO : IsCNL O) {l q : ℕ} (b : ℕ)
    (hl : l.Prime) (hlO : (l : O) ∈ maximalIdeal O) (e : Fin q → ℕ) (δ : Fin q → Delta l e) :
    ∃ θ : PatchingPowerSeriesRing O b q →+* GroupAlgebraOverPowerSeries O b l e,
      (∀ t : Tr O b, θ (rename Sum.inl t) = AddMonoidAlgebra.single 0 t) ∧
      ∀ i, θ (1 + X (Sum.inr i)) = AddMonoidAlgebra.single (δ i) 1 := by
  obtain ⟨J, hJ, h1, h2⟩ := exists_ideal (hO.ps (σ := Fin b)) hl
    (by rw [maximalIdeal_eq]; simpa using hlO) e
  have hX : ∀ i, AddMonoidAlgebra.single 0 (X i) ∈ J := fun i =>
    h1 _ (by rw [maximalIdeal_eq]; simp)
  obtain ⟨θ, h3, h4⟩ := exists_lift (σ := Fin b ⊕ Fin q) J (algebraMap O _)
    (Sum.elim (fun i => AddMonoidAlgebra.single 0 (X i)) fun i =>
      AddMonoidAlgebra.single (δ i) 1 - 1) (by rintro (i | i); exacts [hX i, h2 _])
  refine ⟨θ, fun t => ?_, fun i => by simp [h4]⟩
  have : algebraMap (Tr O b) (GroupAlgebraOverPowerSeries O b l e) =
      θ.comp (rename Sum.inl : Tr O b →ₐ[O] PatchingPowerSeriesRing O b q).toRingHom :=
    ringHom_ext_of_hausdorff J (fun a => by simp [h3]; rfl) (fun i => by simp [h4]) hX
  exact (RingHom.congr_fun this t).symm

@[reducible] noncomputable def augAlg (O : Type u) [CommRing O] (b : ℕ) : Algebra (Tr O b) O :=
  (constantCoeff : Tr O b →+* O).toAlgebra

theorem level_nonempty {O : Type u} [CommRing O] [IsLocalRing O] (hO : IsCNL O) {l : ℕ}
    (hl : l.Prime) (hlO : (l : O) ∈ maximalIdeal O) (b q j : ℕ) :
    Nonempty (@Level O (Tr O b) O O _ _ _ _ _ (augAlg O b) _ l b q q 1 j) := by
  letI := augAlg O b
  have := Fact.mk hl
  let e : Fin q → ℕ := fun _ => j
  let δ : Fin q → Delta l e := fun i => Pi.single i 1
  have hδ : ∀ x, x ∈ AddSubmonoid.closure (Set.range δ) := fun x => by
    rw [← Finset.univ_sum_single x]
    refine sum_mem fun i _ => ?_
    have : (Pi.single i (x i) : Delta l e) = (x i).val • δ i := by
      simp [δ, ← Pi.single_smul]
    rw [this]
    exact nsmul_mem (AddSubmonoid.subset_closure (Set.mem_range_self i)) _
  obtain ⟨θ, h1, h2⟩ := exists_θ hO b hl hlO e δ
  obtain ⟨J, hJ, -, h3⟩ := exists_ideal (hO.ps (σ := Fin b)) hl
    (by rw [maximalIdeal_eq]; simpa using hlO) e
  obtain ⟨φ, h4, h5⟩ := exists_lift (σ := Fin q) J (algebraMap (Tr O b) _)
    (fun i => AddMonoidAlgebra.single (δ i) 1 - 1) fun i => h3 _
  let π : GroupAlgebraOverPowerSeries O b l e →ₐ[Tr O b] O := AddMonoidAlgebra.lift _ _ _ 1
  have hπ : Function.Surjective π := fun o => ⟨algebraMap _ _ (C o : Tr O b), by
    rw [π.commutes]; exact constantCoeff_C o⟩
  refine ⟨{ e := e, le_e := fun _ => le_rfl, δ := δ, δ_gen := ?_, θ := θ, θ_T := h1, θ_y := h2
            RT := GroupAlgebraOverPowerSeries O b l e, α := RingHom.id _, α_O := fun _ => rfl
            φ := { φ with commutes' := h4 }, φ_surj := fun x => ?_, π := π, π_surj := hπ
            π_a := ?_, MT := GroupAlgebraOverPowerSeries O b l e, basis := fun _ => 1, free := ?_
            η := π.toRingHom.toAddMonoidHom, η_surj := hπ, η_smul := fun r m => map_mul π r m }⟩
  · rw [eq_top_iff]
    exact fun x _ => AddSubgroup.le_closure_toAddSubmonoid _ (hδ x)
  · have h6 : ∀ x : Delta l e, AddMonoidAlgebra.single x (1 : Tr O b) ∈ φ.range := by
      intro x
      induction hδ x using AddSubmonoid.closure_induction with
      | mem x hx => obtain ⟨i, rfl⟩ := hx; exact ⟨1 + X i, by simp [h5]⟩
      | zero => exact one_mem _
      | add x y _ _ hx hy => simpa [AddMonoidAlgebra.single_mul_single] using mul_mem hx hy
    change x ∈ φ.range
    induction x using AddMonoidAlgebra.induction_linear with
    | zero => exact zero_mem _
    | add x y hx hy => exact add_mem hx hy
    | single m t =>
      have h7 : AddMonoidAlgebra.single 0 t ∈ φ.range := ⟨_, h4 t⟩
      simpa [AddMonoidAlgebra.single_mul_single] using mul_mem h7 (h6 m)
  · rintro (i | i)
    · have := h1 (X i)
      rw [rename_X] at this
      rw [this]
      exact (π.commutes (X i)).trans (constantCoeff_X i)
    · have := congrArg π (h2 i)
      simpa [π] using this
  · simpa using (Equiv.funUnique (Fin 1) (GroupAlgebraOverPowerSeries O b l e)).bijective

theorem endData_nonempty {O : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    (b : ℕ) : Nonempty (@EndData O (Tr O b) O O _ _ _ _ (augAlg O b) _ Unit (fun _ => Tr O b) _ O _ _)
      ∧ ringKrullDim (Tr O b) = ((1 + b : ℕ) : WithBot ℕ∞) := by
  letI := augAlg O b
  have : IsDomain (Tr O b) := NoZeroDivisors.to_isDomain _
  have hm := IsDomain.minimalPrimes_eq_singleton_bot (Tr O b)
  refine ⟨⟨{ i := fun _ => RingHom.id _, minimal := fun P hP => ⟨fun _ => P, fun _ => hP, by simp⟩
             τ := RingHom.id _, τ_surj := Function.surjective_id, τ_smul := fun _ _ => rfl
             faithful := inferInstance, f' := RingHom.id _, r := RingHom.id _
             unique := fun _ => ⟨⊥, ⟨by simp [hm], bot_le⟩, fun C hC => by simpa [hm] using hC.1⟩
             common := fun _ => ⟨⊥, by simp [hm], bot_le, bot_le⟩ }⟩, ?_⟩
  rw [dim_ps, IsDiscreteValuationRing.ringKrullDim_eq_one]; simp

end Ultrapatching

end
