import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.WittGrids.TeichmullerLifts

open MvPolynomial Matrix WittVector Fintype
noncomputable section
namespace MumfordTateTateForms.AW
open MumfordTateTateForms.AS (hd)
variable {q : ℕ} [hq : Fact q.Prime] {w : ℕ} {R S : Type} [CommRing R] [CommRing S] {d : ℕ → AddSubgroup R}

def rees (hd : Fil d) : Subring (Polynomial R) where
  carrier := {p | ∀ i, p.coeff i ∈ d i}
  mul_mem' := fun {a b} ha hb i => by
    rw [Polynomial.coeff_mul]
    exact sum_mem fun c hc => Finset.HasAntidiagonal.mem_antidiagonal.1 hc ▸ hd.2.2 _ _ _ (ha _) _ (hb _)
  one_mem' := fun i => by
    rw [Polynomial.coeff_one]
    split_ifs with h
    · exact h ▸ hd.2.1
    · exact zero_mem _
  add_mem' := fun {a b} ha hb i => by rw [Polynomial.coeff_add]; exact add_mem (ha i) (hb i)
  zero_mem' := fun i => zero_mem _
  neg_mem' := fun {a} ha i => by rw [Polynomial.coeff_neg]; exact neg_mem (ha i)

theorem FD_iff (hd : Fil d) {δ : ℕ} {x : WittVector q R} : FD q w d δ x ↔ ∃ y : WittVector q (rees hd),
    WittVector.truncate w (WittVector.map (rees hd).subtype y) =
      WittVector.truncate w (teichmuller q (Polynomial.X ^ δ) * WittVector.map Polynomial.C x) := by
  have e : ∀ i, (teichmuller q (Polynomial.X ^ δ) * WittVector.map Polynomial.C x).coeff i = Polynomial.monomial (δ * q ^ i) (x.coeff i) :=
    fun i => by rw [teich_mul, map_coeff, ← pow_mul, mul_comm, Polynomial.C_mul_X_pow_eq_monomial]
  simp only [← RingHom.sub_mem_ker_iff]
  change _ ↔ ∃ y, _ ∈ VI q _ w
  simp only [sub_mem_verschiebungIdeal_iff, e, map_coeff]
  refine ⟨fun h => ⟨.mk q fun i => if hi : i < w then ⟨Polynomial.monomial (δ * q ^ i) (x.coeff i), fun k => ?_⟩ else 0, fun i hi => by simp [hi]⟩,
    fun ⟨y, hy⟩ i hi => ?_⟩
  · rw [Polynomial.coeff_monomial]
    split_ifs with hk
    · exact hk ▸ h i hi
    · exact zero_mem _
  · have := (y.coeff i).2 (δ * q ^ i)
    rw [show ((y.coeff i : rees hd) : Polynomial R) = _ from hy i hi] at this
    simpa using this
theorem FD.add (hd : Fil d) {δ : ℕ} {x y : WittVector q R} (hx : FD q w d δ x) (hy : FD q w d δ y) : FD q w d δ (x + y) := by
  rw [FD_iff hd] at *
  obtain ⟨a, ha⟩ := hx; obtain ⟨b, hb⟩ := hy
  exact ⟨a + b, by rw [map_add, map_add, ha, hb, map_add, mul_add, map_add]⟩
theorem FD.sub (hd : Fil d) {δ : ℕ} {x y : WittVector q R} (hx : FD q w d δ x) (hy : FD q w d δ y) : FD q w d δ (x - y) := by
  rw [FD_iff hd] at *
  obtain ⟨a, ha⟩ := hx; obtain ⟨b, hb⟩ := hy
  exact ⟨a - b, by rw [map_sub, map_sub, ha, hb, map_sub, mul_sub, map_sub]⟩
theorem FD.mul (hd : Fil d) {δ δ' : ℕ} {x y : WittVector q R} (hx : FD q w d δ x) (hy : FD q w d δ' y) : FD q w d (δ + δ') (x * y) := by
  rw [FD_iff hd] at *
  obtain ⟨a, ha⟩ := hx; obtain ⟨b, hb⟩ := hy
  exact ⟨a * b, by rw [map_mul, map_mul, ha, hb, ← map_mul, pow_add, map_mul (teichmuller q), map_mul (WittVector.map _), mul_mul_mul_comm]⟩
theorem FD.int (hd : Fil d) (n : ℤ) : FD q w d 0 (n : WittVector q R) :=
  (FD_iff hd).2 ⟨n, by simp⟩
theorem FD.mono (hd : Fil d) {δ δ' : ℕ} {x : WittVector q R} (h : δ ≤ δ') (hx : FD q w d δ x) : FD q w d δ' x :=
  fun i hi => hd.1 (Nat.mul_le_mul_right _ h) (hx i hi)
theorem FD.sum (hd : Fil d) {δ : ℕ} {ι : Type} (s : Finset ι) {x : ι → WittVector q R} (hx : ∀ i ∈ s, FD q w d δ (x i)) :
    FD q w d δ (∑ i ∈ s, x i) :=
  Finset.sum_induction x _ (fun _ _ => FD.add hd) (fun i _ => by simp) hx
theorem Fil.pow (hd : Fil d) {a : ℕ} {x : R} (hx : x ∈ d a) (n : ℕ) : x ^ n ∈ d (n * a) := by
  induction n with
  | zero => simpa using hd.2.1
  | succ n ih => rw [pow_succ, Nat.succ_mul]; exact hd.2.2 _ _ _ ih _ hx
theorem Fil.prod (hd : Fil d) {ι : Type} (s : Finset ι) {a : ι → ℕ} {x : ι → R} (hx : ∀ i ∈ s, x i ∈ d (a i)) :
    ∏ i ∈ s, x i ∈ d (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hd.2.1
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact hd.2.2 _ _ _ (hx i (by simp)) _ (ih fun j hj => hx j (by simp [hj]))
theorem Fil.nat (_ : Fil d) {a : ℕ} {x : R} (hx : x ∈ d a) (n k : ℕ) : (n : R) ^ k * x ∈ d a := by
  rw [← Nat.cast_pow, ← nsmul_eq_mul]; exact nsmul_mem hx _
variable (q w) in
def fdS (hd : Fil d) (δ : ℕ) : AddSubgroup (WittVector q R) where
  carrier := {x | FD q w d δ x}
  add_mem' := FD.add hd
  zero_mem' := fun i _ => by simp
  neg_mem' := fun {x} h => by simpa using FD.sub hd (x := 0) (fun i _ => by simp) h
theorem isFiltration_wittDegreeSubgroup (hd : Fil d) : Fil (fdS q w hd) :=
  ⟨fun _ _ h _ => FD.mono hd h, show FD q w d 0 1 by simpa using FD.int (q := q) (w := w) hd 1, fun _ _ _ hx _ hy => FD.mul hd hx hy⟩
theorem FD.aeval (hd : Fil d) {τ : Type} (g : MvPolynomial τ ℤ) (x : τ → WittVector q R) (δ : ℕ) (hx : ∀ i, FD q w d δ (x i)) :
    FD q w d (δ * g.totalDegree) (aeval x g) := by
  rw [aeval_def, eval₂_eq]
  refine FD.sum hd _ fun m hm => FD.mono hd ?_ (FD.mul hd (FD.int hd _)
    ((isFiltration_wittDegreeSubgroup hd).prod m.support (a := fun i => m i * δ) fun i _ => (isFiltration_wittDegreeSubgroup hd).pow (hx i) _))
  rw [zero_add, ← Finset.sum_mul, mul_comm]
  exact Nat.mul_le_mul_left _ (le_totalDegree hm)
theorem FD.of_gh (hd : Fil d) (h : ∀ i y, (q : R) * y ∈ d i → y ∈ d i) (δ : ℕ) (x : WittVector q R)
    (hx : ∀ l < w, ghostComponent l x ∈ d (δ * q ^ l)) : FD q w d δ x := by
  have hp : ∀ i k y, (q : R) ^ k * y ∈ d i → y ∈ d i := fun i k => by
    induction k with
    | zero => simp
    | succ k ih => exact fun y hy => ih y (h _ _ (by rwa [pow_succ', mul_assoc] at hy))
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    have := hx i hi
    rw [gh_eq] at this
    refine hp _ i _ ((add_mem_cancel_left (sum_mem fun j hj => hd.nat ?_ _ _)).1 this)
    have hj := Finset.mem_range.1 hj
    have := hd.pow (ih j hj (hj.trans hi)) (q ^ (i - j))
    rwa [mul_left_comm, ← pow_add, Nat.sub_add_cancel hj.le] at this
theorem FD.gh (hd : Fil d) {δ : ℕ} {x : WittVector q R} (hx : FD q w d δ x) {l : ℕ} (hl : l < w) : ghostComponent l x ∈ d (δ * q ^ l) := by
  rw [gh_eq]
  refine add_mem (sum_mem fun j hj => hd.nat ?_ _ _) (hd.nat (hx l hl) _ _)
  have hj := Finset.mem_range.1 hj
  have := hd.pow (hx j (hj.trans hl)) (q ^ (l - j))
  rwa [mul_left_comm, ← pow_add, Nat.sub_add_cancel hj.le] at this

theorem vStmt : PartsDef39 q w := fun _ _ =>
  ⟨fun _ _ => mem_verschiebungIdeal_iff, gh_lift, mem_verschiebungIdeal_of_ghost_eq_zero, fun h => ⟨verschiebungIdeal_mul_le h, natCast_mem_verschiebungIdeal_one h⟩, fun _ _ _ f ε j hf => exists_lift_ghostComponent_mem_span f ε j hf, fun _ hd =>
    ⟨fun _ _ _ _ hx => ⟨fun hy => ⟨hx.add hd hy, hx.sub hd hy⟩, hx.mul hd⟩, fun _ => FD.aeval hd, FD.of_gh hd⟩⟩

theorem eval_hasseDeriv_eq_coeff_taylor {A τ : Type} [CommRing A] (φ : A →+* S) (x : τ → S) (g : MvPolynomial τ A) (α : τ →₀ ℕ) :
    eval₂ φ x (hd α g) = (eval₂Hom (C.comp φ) (fun i => C (x i) + X i) g : MvPolynomial τ S).coeff α := by
  have : (MvPolynomial.map (eval₂Hom φ x)).comp (aeval (R := A) (fun i => (C (X i) + X i : MvPolynomial τ (MvPolynomial τ A)))).toRingHom =
      eval₂Hom (C.comp φ) (fun i => C (x i) + X i) := by
    refine ringHom_ext (fun a => ?_) fun i => ?_ <;> simp [MvPolynomial.algebraMap_apply]
  rw [← this, RingHom.comp_apply, coeff_map]
  rfl

theorem tay_gen {A τ : Type} [CommRing A] (φ : A →+* S) (I : ℕ → Ideal S) (h0 : I 0 = ⊤) (ha : Antitone I)
    (hm : ∀ i j, I i * I j ≤ I (i + j)) (g : MvPolynomial τ A) (x y : τ → S) (j : ℕ) (hxy : ∀ i, x i - y i ∈ I 1)
    (h : ∀ α, eval₂ φ y (hd α g) ∈ I (j - α.degree)) (β : τ →₀ ℕ) : eval₂ φ x (hd β g) ∈ I (j - β.degree) := by
  classical
  let T : ℕ → MvPolynomial τ S → Prop := fun n p => ∀ α, p.coeff α ∈ I (n - α.degree)
  have Tm : ∀ a b p p', T a p → T b p' → T (a + b) (p * p') := fun a b p p' hp hp' α => by
    rw [coeff_mul]
    refine sum_mem fun c hc => ha ?_ (hm _ _ (Ideal.mul_mem_mul (hp c.1) (hp' c.2)))
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hc, map_add]; omega
  have T0 : ∀ p, T 0 p := fun p α => by simp [h0]
  have TC : ∀ n c, c ∈ I n → T n (C c) := fun n c hc α => by
    rw [coeff_C]
    split_ifs
    · exact ha (Nat.sub_le _ _) hc
    · exact zero_mem _
  have T1 : ∀ i, T 1 (C (x i - y i) + X i) := fun i α => by
    rw [MvPolynomial.coeff_add]
    refine add_mem (TC _ _ (hxy i) α) ?_
    rw [coeff_X]
    split_ifs with e
    · simp [← e, h0]
    · exact zero_mem _
  have Tp : ∀ i n, T n ((C (x i - y i) + X i) ^ n) := fun i n => by
    induction n with
    | zero => exact T0 _
    | succ n ih => rw [pow_succ]; exact Tm _ _ _ _ ih (T1 i)
  have Tq : ∀ (m : τ →₀ ℕ) (s : Finset τ), T (∑ i ∈ s, m i) (∏ i ∈ s, (C (x i - y i) + X i) ^ m i) := fun m s => by
    induction s using Finset.induction_on with
    | empty => exact T0 _
    | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi]; exact Tm _ _ _ _ (Tp i _) ih
  have e : eval₂Hom (C.comp φ) (fun i => (C (x i) + X i : MvPolynomial τ S)) =
      (eval₂Hom C (fun i => C (x i - y i) + X i)).comp (eval₂Hom (C.comp φ) (fun i => C (y i) + X i)) := by
    refine ringHom_ext (fun a => by simp) fun i => ?_
    simp only [RingHom.comp_apply, eval₂Hom_X', map_add, eval₂Hom_C, map_sub]; ring
  simp only [eval_hasseDeriv_eq_coeff_taylor] at h ⊢
  rw [e, RingHom.comp_apply, coe_eval₂Hom C, eval₂_eq, coeff_sum]
  refine sum_mem fun m _ => ha ?_ (Tm _ _ _ _ (TC _ _ (h m)) (Tq m m.support) β)
  rw [← Finsupp.degree_apply]; omega

theorem sup_aux {I J K N : Ideal S} (h : I * J ≤ K) : (I ⊔ N) * (J ⊔ N) ≤ K ⊔ N := by
  refine Ideal.mul_le.2 fun x hx y hy => ?_
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
  obtain ⟨c, hc, e, he, rfl⟩ := Submodule.mem_sup.1 hy
  exact Submodule.mem_sup.2 ⟨a * c, h (Ideal.mul_mem_mul ha hc), a * e + (c + e) * b,
    add_mem (N.mul_mem_left _ he) (N.mul_mem_left _ hb), by ring⟩

theorem tay : TayStmt q := by
  intro A R τ _ _ _ φ N g x y j hq hxy h
  refine tay_gen φ (fun i => VI q R i ⊔ N) (by simp [verschiebungIdeal_zero]) (fun _ _ e => sup_le_sup_right (verschiebungIdeal_antitone e) _) (fun i j => ?_) g x y j hxy fun α => ?_
  · exact sup_aux (verschiebungIdeal_mul_le hq i j)
  · by_cases e : α.degree < j
    · exact h α e
    · simp [Nat.sub_eq_zero_of_le (not_lt.1 e), verschiebungIdeal_zero]
end MumfordTateTateForms.AW
