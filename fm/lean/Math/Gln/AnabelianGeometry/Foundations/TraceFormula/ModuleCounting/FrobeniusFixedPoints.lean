import Gln.AnabelianGeometry.Foundations.Statements.BaseChange.SumsInFreeVariables
noncomputable section
open Classical MvPolynomial
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics _root_.PadicSections.G.HE
variable {K : Type} [Field K] {C : CoordinateChart K} {σ τ ρ μ ν : Type} {e e' n : ℕ}

variable (C) in
def FrobeniusFixedPoints (n : ℕ) : Finset (Cl K) := (Polynomial.X ^ C.p ^ (C.f * n) - Polynomial.X : Polynomial (Cl K)).roots.toFinset
variable (C) in
def FixedPointSum (n : ℕ) (μ : Type) [Fintype μ] (G : (μ → Cl K) → HR.Qb) : HR.Qb := ∑ z ∈ Fintype.piFinset fun _ : μ => FrobeniusFixedPoints C n, G z

theorem fixedPointSum_sum_type [Fintype μ] [Fintype ν] (G : (μ ⊕ ν → Cl K) → HR.Qb) :
    FixedPointSum C n (μ ⊕ ν) G = FixedPointSum C n μ fun z => FixedPointSum C n ν fun w => G (Sum.elim z w) := by
  simp only [FixedPointSum]
  rw [← Finset.sum_product']
  refine Finset.sum_equiv (Equiv.sumArrowEquivProdArrow _ _ _) (fun z => ?_) fun z _ => ?_
  · simp [Equiv.sumArrowEquivProdArrow]
  · congr 1; ext (i | i) <;> rfl

theorem fixedPointSum_comp_equiv [Fintype μ] [Fintype ν] (ε : μ ≃ ν) (G : (μ → Cl K) → HR.Qb) :
    FixedPointSum C n ν (fun z => G (z ∘ ε)) = FixedPointSum C n μ G := by
  refine Finset.sum_equiv (ε.symm.arrowCongr (Equiv.refl _)) (fun z => ?_) fun z _ => rfl
  simp only [Fintype.mem_piFinset]
  exact ⟨fun h i => h _, fun h i => by simpa using h (ε.symm i)⟩

variable [Fact C.p.Prime]
theorem mem_frobeniusFixedPoints_iff (hf : 1 ≤ C.f) (hn : 1 ≤ n) (x : Cl K) : x ∈ FrobeniusFixedPoints C n ↔ Fx C n x := by
  have h1 : 1 < C.p ^ (C.f * n) := Nat.one_lt_pow (Nat.mul_pos hf hn).ne' (Fact.out : C.p.Prime).one_lt
  simp only [FrobeniusFixedPoints, Multiset.mem_toFinset, Polynomial.mem_roots (FiniteField.X_pow_card_sub_X_ne_zero _ h1), Polynomial.IsRoot,
    Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
  exact sub_eq_zero

theorem finsum_fixed_eq_fixedPointSum (hf : 1 ≤ C.f) (hn : 1 ≤ n) [Fintype μ] (G : (μ → Cl K) → HR.Qb) :
    ∑ᶠ (z : μ → Cl K) (_ : ∀ i, Fx C n (z i)), G z = FixedPointSum C n μ G :=
  finsum_cond_eq_sum_of_cond_iff _ fun {z} _ => by simp only [Fintype.mem_piFinset, mem_frobeniusFixedPoints_iff hf hn]

omit [Fact C.p.Prime] in
theorem frobeniusFixed_of_dvd (h : e ∣ n) {x : Cl K} (hx : Fx C e x) : Fx C n x := by
  obtain ⟨d, rfl⟩ := h
  unfold Fx at *
  induction d with
  | zero => simp
  | succ d ih => rw [mul_add, mul_add, pow_add, pow_mul x, ih, mul_one, hx]

variable (C) in
def IsCharacterProduct (e : ℕ) (ρ : Type) (F : ℕ → (ρ → Cl K) → HR.Qb) : Prop :=
  ∃ L : List (AddChar (WittVector C.p (Cl K)) HR.Qb × MvPolynomial ρ (Cl K)),
    (∀ x ∈ L, (∃ j, ∀ w, x.1 ((C.p ^ j) • w) = 1) ∧ ∀ u, Fx C e (x.2.coeff u)) ∧ ∀ n w, F n w =
    (L.map fun y => y.1 (∑ i ∈ Finset.range (C.f * n), WittVector.teichmuller C.p ((MvPolynomial.eval w y.2) ^ (C.p ^ i)))).prod

theorem isCharacterProduct_mul {F G} (h : IsCharacterProduct C e ρ F) (h' : IsCharacterProduct C e ρ G) : IsCharacterProduct C e ρ fun n w => F n w * G n w := by
  obtain ⟨L, a, b⟩ := h
  obtain ⟨L', a', b'⟩ := h'
  exact ⟨L ++ L', fun x hx => (List.mem_append.1 hx).elim (a x) (a' x), fun n w => by rw [List.map_append, List.prod_append, ← b, ← b']⟩

variable [CharP (Cl K) C.p]
theorem fx_coeff_iff_map_iterateFrobenius_eq (f : MvPolynomial σ (Cl K)) : (∀ u, Fx C e (f.coeff u)) ↔ map (iterateFrobenius (Cl K) C.p (C.f * e)) f = f := by
  simp only [MvPolynomial.ext_iff, coeff_map, iterateFrobenius_def, Fx]

theorem fixed_coeff_X (i : σ) : ∀ u, Fx C e ((X i : MvPolynomial σ (Cl K)).coeff u) := (fx_coeff_iff_map_iterateFrobenius_eq _).2 (map_X _ _)

theorem frobeniusFixed_eval {f : MvPolynomial σ (Cl K)} (h : ∀ u, Fx C n (f.coeff u)) {x : σ → Cl K} (hx : ∀ i, Fx C n (x i)) : Fx C n (eval x f) := by
  have := map_eval (iterateFrobenius (Cl K) C.p (C.f * n)) x f
  rw [(fx_coeff_iff_map_iterateFrobenius_eq _).1 h, show iterateFrobenius (Cl K) C.p (C.f * n) ∘ x = x from funext hx] at this
  exact this

theorem isCharacterProduct_comp_eval {F} (h : IsCharacterProduct C e ρ F) (f : ρ → MvPolynomial τ (Cl K)) (hf : ∀ i u, Fx C e ((f i).coeff u)) :
    IsCharacterProduct C e τ fun n w => F n fun i => eval w (f i) := by
  obtain ⟨L, a, b⟩ := h
  refine ⟨L.map fun y => (y.1, bind₁ f y.2), fun x hx => ?_, fun n w => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    refine ⟨(a y hy).1, (fx_coeff_iff_map_iterateFrobenius_eq _).2 ?_⟩
    simp only [map_bind₁, (fx_coeff_iff_map_iterateFrobenius_eq _).1 (a y hy).2, fun i => (fx_coeff_iff_map_iterateFrobenius_eq _).1 (hf i)]
  · have : ∀ p, eval w (bind₁ f p) = eval (fun i => eval w (f i)) p := fun p => eval₂Hom_bind₁ _ _ _ _
    simp only [b, List.map_map, Function.comp_def, this]

theorem isCharacterProduct_rename {F} (h : IsCharacterProduct C e ρ F) (f : ρ → τ) : IsCharacterProduct C e τ fun n w => F n (w ∘ f) := by
  simpa only [eval_X, Function.comp_def] using isCharacterProduct_comp_eval h (fun i => X (f i)) fun i => fixed_coeff_X _

variable (C) in
def IsTermSum (e : ℕ) (σ : Type) (h : ℕ → (σ → Cl K) → HR.Qb) : Prop :=
  ∃ L : List (Term C e σ), ∀ n, 1 ≤ n → e ∣ n → ∀ x, h n x = (L.map fun T => T.val n x).sum

theorem isTermSum_of_eq_mul_fixedPointSum (hf : 1 ≤ C.f) [Fintype μ] {a} (ha : Cyc a) (g : HR.Qbˣ) {F} (hF : IsCharacterProduct C e (σ ⊕ μ) F) {h : ℕ → (σ → Cl K) → HR.Qb}
    (H : ∀ n, 1 ≤ n → e ∣ n → ∀ x, h n x = a * (g : HR.Qb) ^ (n / e) * FixedPointSum C n μ fun z => F n (Sum.elim x z)) : IsTermSum C e σ h := by
  obtain ⟨L, p, q⟩ := isCharacterProduct_rename hF (Sum.map id (Fintype.equivFin μ))
  refine ⟨[⟨a, g, _, L, ha, p⟩], fun n hn he x => ?_⟩
  simp only [List.map_singleton, List.sum_singleton, Term.val, ← q, finsum_fixed_eq_fixedPointSum hf hn, H n hn he, Sum.elim_comp_map, Function.comp_id]
  rw [fixedPointSum_comp_equiv _ fun z => F n (Sum.elim x z)]

omit [CharP (Cl K) C.p]
theorem exists_isCharacterProduct_fixedPointSum (hf : 1 ≤ C.f) (T : Term C e σ) : ∃ F, IsCharacterProduct C e (σ ⊕ Fin T.M) F ∧ ∀ n, 1 ≤ n → ∀ x,
    T.val n x = T.a * (T.ga : HR.Qb) ^ (n / e) * FixedPointSum C n _ fun z => F n (Sum.elim x z) :=
  ⟨_, ⟨T.L, T.hL, fun _ _ => rfl⟩, fun n hn x => by rw [Term.val, finsum_fixed_eq_fixedPointSum hf hn]⟩

theorem isTermSum_congr {h h'} (H : IsTermSum C e σ h) (q : ∀ n, 1 ≤ n → e ∣ n → ∀ x, h' n x = h n x) : IsTermSum C e σ h' :=
  H.imp fun _ a n b c x => (q n b c x).trans (a n b c x)

theorem isTermSum_add {h h'} (H : IsTermSum C e σ h) (H' : IsTermSum C e σ h') : IsTermSum C e σ fun n x => h n x + h' n x := by
  obtain ⟨L, a⟩ := H
  obtain ⟨L', a'⟩ := H'
  exact ⟨L ++ L', fun n b c x => by rw [List.map_append, List.sum_append, ← a n b c, ← a' n b c]⟩

theorem isTermSum_map_of_terms (he : e ∣ e') (Φ : ℕ → ((τ → Cl K) → HR.Qb) → (σ → Cl K) → HR.Qb) (h0 : ∀ n x, Φ n (fun _ => 0) x = 0)
    (h1 : ∀ n u v x, Φ n (fun y => u y + v y) x = Φ n u x + Φ n v x) (h2 : ∀ T : Term C e τ, IsTermSum C e' σ fun n => Φ n (T.val n))
    {h} (H : IsTermSum C e τ h) : IsTermSum C e' σ fun n => Φ n (h n) := by
  obtain ⟨L, a⟩ := H
  refine isTermSum_congr (h := fun n => Φ n fun x => (L.map fun T => T.val n x).sum) ?_ fun n b c x => by rw [funext (a n b (he.trans c))]
  clear a
  induction L with
  | nil => exact ⟨[], fun n _ _ x => h0 n x⟩
  | cons T L ih => exact isTermSum_congr (isTermSum_add (h2 T) ih) fun n _ _ x => h1 _ _ _ _

variable [CharP (Cl K) C.p] (hf : 1 ≤ C.f)
include hf
theorem isTermSum_mul {h h'} (H : IsTermSum C e σ h) (H' : IsTermSum C e σ h') : IsTermSum C e σ fun n x => h n x * h' n x := by
  refine isTermSum_map_of_terms dvd_rfl (fun n u x => u x * h' n x) (by simp) (fun _ _ _ _ => add_mul _ _ _) (fun T => ?_) H
  refine isTermSum_map_of_terms dvd_rfl (fun n u x => T.val n x * u x) (by simp) (fun _ _ _ _ => mul_add _ _ _) (fun T' => ?_) H'
  obtain ⟨F, a, b⟩ := exists_isCharacterProduct_fixedPointSum hf T
  obtain ⟨F', a', b'⟩ := exists_isCharacterProduct_fixedPointSum hf T'
  refine isTermSum_of_eq_mul_fixedPointSum hf (mul_mem T.ha T'.ha) (T.ga * T'.ga) (isCharacterProduct_mul (isCharacterProduct_rename a (Sum.map id Sum.inl)) (isCharacterProduct_rename a' (Sum.map id Sum.inr))) fun n hn _ x => ?_
  simp only [b n hn, b' n hn, fixedPointSum_sum_type, Sum.elim_comp_map, Function.comp_id, Sum.elim_comp_inl, Sum.elim_comp_inr, Units.val_mul, mul_pow]
  simp only [FixedPointSum, ← Finset.sum_mul_sum]
  ring

theorem isTermSum_const_mul_pow {a} (ha : Cyc a) (g : HR.Qbˣ) : IsTermSum C e σ fun n _ => a * (g : HR.Qb) ^ (n / e) :=
  isTermSum_of_eq_mul_fixedPointSum (μ := Empty) hf ha g ⟨[], by simp, fun _ _ => rfl⟩ fun n _ _ x => by simp [FixedPointSum]

theorem isTermSum_comp_eval {h} (H : IsTermSum C e τ h) (f : τ → MvPolynomial σ (Cl K)) (hc : ∀ i u, Fx C e ((f i).coeff u)) :
    IsTermSum C e σ fun n x => h n fun i => eval x (f i) := by
  refine isTermSum_map_of_terms dvd_rfl (fun n u x => u fun i => eval x (f i)) (by simp) (fun _ _ _ _ => rfl) (fun T => ?_) H
  obtain ⟨F, a, b⟩ := exists_isCharacterProduct_fixedPointSum hf T
  refine isTermSum_of_eq_mul_fixedPointSum hf T.ha T.ga (isCharacterProduct_comp_eval a (Sum.elim (fun i => rename Sum.inl (f i)) fun j => X (Sum.inr j)) ?_) fun n hn _ x => ?_
  · rintro (i | i)
    · exact (fx_coeff_iff_map_iterateFrobenius_eq _).2 (by rw [Sum.elim_inl, map_rename, (fx_coeff_iff_map_iterateFrobenius_eq _).1 (hc i)])
    · exact fixed_coeff_X _
  · rw [b n hn]
    congr 2; funext z; congr 1
    ext (i | i) <;> simp [eval_rename]

theorem isTermSum_rename {h} (H : IsTermSum C e τ h) (f : τ → σ) : IsTermSum C e σ fun n x => h n fun i => x (f i) := by
  simpa only [eval_X] using isTermSum_comp_eval hf H (fun i => X (f i)) fun i => fixed_coeff_X _

theorem isTermSum_fixedPointSum [Fintype τ] {h} (H : IsTermSum C e (σ ⊕ τ) h) : IsTermSum C e σ fun n x => FixedPointSum C n τ fun z => h n (Sum.elim x z) := by
  refine isTermSum_map_of_terms dvd_rfl (fun n u x => FixedPointSum C n τ fun z => u (Sum.elim x z)) (by simp [FixedPointSum]) (fun _ _ _ _ => Finset.sum_add_distrib) (fun T => ?_) H
  obtain ⟨F, a, b⟩ := exists_isCharacterProduct_fixedPointSum hf T
  refine isTermSum_of_eq_mul_fixedPointSum hf T.ha T.ga (isCharacterProduct_rename a (Equiv.sumAssoc _ _ _)) fun n hn _ x => ?_
  simp only [b n hn, fixedPointSum_sum_type]
  rw [FixedPointSum, ← Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun w _ => congrArg (F n) ?_
  ext ((i | i) | i) <;> rfl

theorem isTermSum_of_one {h} (H : IsTermSum C 1 σ h) : IsTermSum C e σ h := by
  refine isTermSum_map_of_terms (one_dvd e) (fun _ u => u) (fun _ _ => rfl) (fun _ _ _ _ => rfl) (fun T => ?_) H
  obtain ⟨F, ⟨L, a, a'⟩, b⟩ := exists_isCharacterProduct_fixedPointSum hf T
  refine isTermSum_of_eq_mul_fixedPointSum hf T.ha (T.ga ^ e) ⟨L, fun x hx => ⟨(a x hx).1, fun u => frobeniusFixed_of_dvd (one_dvd e) ((a x hx).2 u)⟩, a'⟩ fun n hn he x => ?_
  rw [b n hn, Units.val_pow_eq_pow_val, ← pow_mul, Nat.mul_div_cancel' he, Nat.div_one]
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
