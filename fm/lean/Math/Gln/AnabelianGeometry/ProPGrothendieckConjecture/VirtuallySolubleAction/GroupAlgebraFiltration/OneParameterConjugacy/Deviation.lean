import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.Unipotent

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open Finset Module
theorem exists_one_add_mul_pow_sub_pow_eq {R : Type} [CommRing R] {p : ℕ} (o : Odd p) (Y Z : R) (n : ℕ) : ∃ r, (1 + p * Y) ^ p ^ n - (1 + p * Z) ^ p ^ n = p ^ n * (1 + p * r) * (1 + p * Y - (1 + p * Z)) := by
  have pw : ∀ (Y : R) k, ∃ s, (1 + p * Y) ^ k = 1 + p * s := fun Y k => ((Dvd.intro _ (add_sub_cancel_left _ _).symm).trans (sub_one_dvd_pow_sub_one (1 + p * Y) k)).imp fun s e => eq_add_of_sub_eq' e
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨r, e⟩ := ih
    obtain ⟨Y', e1⟩ := pw Y (p ^ n)
    obtain ⟨Z', e2⟩ := pw Z (p ^ n)
    obtain ⟨s, e3⟩ := pw Z' (p - 1)
    obtain ⟨t, e4⟩ := odd_sq_dvd_geom_sum₂_sub (1 + p * Z') (Y' - Z') o
    rw [show 1 + p * Z' + p * (Y' - Z') = 1 + p * Y' by ring, e3, sub_eq_iff_eq_add] at e4
    refine ⟨r + (s + t) + p * r * (s + t), ?_⟩
    rw [pow_succ, pow_mul, pow_mul, ← geom_sum₂_mul, e, e1, e2, e4]; ring
theorem exists_geom_sum_one_add_mul_eq {E : Type} [Ring E] {p : ℕ} (o : Odd p) (R : Subring E) {Y Z : E} (y : Y ∈ R) (z : Z ∈ R) (c : Commute Y Z) (n : ℕ) :
    ∃ r ∈ R, ∑ i ∈ range (p ^ n), (1 + p * Y) ^ i * (1 + p * Z) ^ (p ^ n - 1 - i) = p ^ n * (1 + p * r) := by
  obtain ⟨r, e⟩ := exists_one_add_mul_pow_sub_pow_eq (R := Polynomial (Polynomial ℤ)) o .X (.C .X) n
  rw [← geom_sum₂_mul] at e
  replace e := mul_right_cancel₀ (fun h => o.pos.ne' (by simpa using congrArg (Polynomial.coeff · 1) h)) e
  let f : Polynomial (Polynomial ℤ) →+* R := Polynomial.eval₂RingHom' (Polynomial.aeval (⟨Z, z⟩ : R)).toRingHom ⟨Y, y⟩ fun a => by
    induction a using Polynomial.induction_on' with
    | add a b s t => rw [map_add]; exact s.add_left t
    | monomial k a => simpa using (Int.cast_commute a _).mul_left ((show Commute (⟨Z, z⟩ : R) ⟨Y, y⟩ from Subtype.ext c.symm).pow_left k)
  have f1 : (R.subtype.comp f) .X = Y := congrArg Subtype.val (Polynomial.eval₂_X _ _)
  have f2 : (R.subtype.comp f) (.C .X) = Z := congrArg Subtype.val ((Polynomial.eval₂_C _ _).trans (Polynomial.aeval_X _))
  exact ⟨R.subtype.comp f r, (f r).2, by simpa only [map_sum, map_mul, map_pow, map_add, map_one, map_natCast, f1, f2] using congrArg (R.subtype.comp f) e⟩
variable {p : ℕ} [hp : Fact p.Prime]
theorem exists_norm_le_of_fg {M : Type} [AddCommGroup M] [Module ℤ_[p] M] {Λ : Submodule ℤ_[p] M} (h : Λ.FG) (f : M →ₗ[ℤ_[p]] ℚ_[p]) : ∃ C, ∀ y ∈ Λ, ‖f y‖ ≤ C := by
  obtain ⟨s, rfl⟩ := h
  refine ⟨∑ t ∈ s, ‖f t‖, fun y m => ?_⟩
  induction m using Submodule.span_induction with
  | mem t m => exact single_le_sum (f := fun t => ‖f t‖) (fun _ _ => norm_nonneg _) m
  | zero => rw [map_zero, norm_zero]; positivity
  | add a b _ _ u v => rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le u v)
  | smul c a _ u => rw [map_smul, Algebra.smul_def, norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) c.2).trans u
theorem tendsto_norm_p_pow_mul_zero (C : ℝ) : Filter.Tendsto (fun n : ℕ => ‖(p : ℚ_[p])‖ ^ n * C) Filter.atTop (nhds 0) := by
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg (p : ℚ_[p])) Padic.norm_p_lt_one).mul_const C
variable {M : Type} [AddCommGroup M] [Module ℚ_[p] M] {V : Submodule ℚ_[p] M}
theorem mem_of_forall_nat_mem_of_continuous_dual {f : ℤ_[p] → M} (c : ∀ g : Dual ℚ_[p] M, Continuous fun t => g (f t)) (h : ∀ s : ℕ, f s ∈ V) (t) : f t ∈ V := (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff V _).1 fun g m =>
  PadicInt.denseRange_natCast.induction_on (p := fun t => g (f t) = 0) t (isClosed_eq (c g) continuous_const) fun s => (Submodule.mem_dualAnnihilator _).1 m _ (h s)
def scaledDeviationFromOne (Φ : End ℚ_[p] M) : End ℚ_[p] M := (p : ℚ_[p])⁻¹ • (Φ - 1)
theorem padic_natCast_prime_ne_zero₂ : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
theorem one_add_mul_scaledDeviationFromOne (Φ : End ℚ_[p] M) : 1 + p * scaledDeviationFromOne Φ = Φ := by
  rw [scaledDeviationFromOne, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℚ_[p], smul_inv_smul₀ padic_natCast_prime_ne_zero₂, add_sub_cancel]
theorem pow_mul_one_add_mul_apply (k : ℕ) (r : End ℚ_[p] M) (y : M) : ((p : End ℚ_[p] M) ^ k * (1 + p * r)) y = (p : ℚ_[p]) ^ k • (y + p • r y) := by
  rw [← Nat.cast_pow, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul, End.mul_apply, End.natCast_apply]; simp
variable [Module ℤ_[p] M] [IsScalarTower ℤ_[p] ℚ_[p] M] {Λ : Submodule ℤ_[p] M}
variable (V Λ) in
def bistabilizerSubring : Subring (End ℚ_[p] M) where
  carrier := {f | (∀ y ∈ Λ, f y ∈ Λ) ∧ ∀ y ∈ V, f y ∈ V}
  mul_mem' a b := ⟨fun y m => a.1 _ (b.1 y m), fun y m => a.2 _ (b.2 y m)⟩
  one_mem' := ⟨fun _ m => m, fun _ m => m⟩
  add_mem' a b := ⟨fun y m => add_mem (a.1 y m) (b.1 y m), fun y m => add_mem (a.2 y m) (b.2 y m)⟩
  zero_mem' := ⟨fun _ _ => zero_mem _, fun _ _ => zero_mem _⟩
  neg_mem' a := ⟨fun y m => neg_mem (a.1 y m), fun y m => neg_mem (a.2 y m)⟩
omit [IsScalarTower ℤ_[p] ℚ_[p] M] in
theorem pow_prime_pow_apply_eq_add_smul (o : Odd p) {Φ : End ℚ_[p] M} (h : ∀ y ∈ Λ, scaledDeviationFromOne Φ y ∈ Λ) {y} (m : y ∈ Λ) (n : ℕ) : ∃ z ∈ Λ, (Φ ^ p ^ n) y = y + (p : ℚ_[p]) ^ n • z := by
  obtain ⟨r, a, e⟩ := exists_geom_sum_one_add_mul_eq o (bistabilizerSubring ⊤ Λ) (Y := scaledDeviationFromOne Φ) ⟨h, fun _ _ => trivial⟩ (zero_mem _) (.zero_right _) n
  simp only [mul_zero, add_zero, one_pow, mul_one, one_add_mul_scaledDeviationFromOne] at e
  have k : (Φ - 1) y ∈ Λ := by rw [← one_add_mul_scaledDeviationFromOne Φ, add_sub_cancel_left]; simpa using nsmul_mem (h y m) p
  exact ⟨_, add_mem k (nsmul_mem (a.1 _ k) p), by rw [← pow_mul_one_add_mul_apply, ← e, ← End.mul_apply, geom_sum_mul]; simp⟩
theorem mem_of_geom_sum_apply_sub_mem (o : Odd p) (fg : Λ.FG) {a b : End ℚ_[p] M} (ha : ∀ y ∈ Λ, scaledDeviationFromOne a y ∈ Λ) (hb : ∀ y ∈ Λ, scaledDeviationFromOne b y ∈ Λ) (va : ∀ y ∈ V, a y ∈ V) (vb : ∀ y ∈ V, b y ∈ V) (c : Commute a b) {w} (m : w ∈ Λ)
    (h : ∀ n : ℕ, ∃ z ∈ Λ, ∃ k, (∑ i ∈ range (p ^ k), a ^ i * b ^ (p ^ k - 1 - i)) w - (p : ℚ_[p]) ^ k • p ^ n • z ∈ V) : w ∈ V := by
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff V _).1 fun g q => ?_
  obtain ⟨C, hC⟩ := exists_norm_le_of_fg fg (g.restrictScalars ℤ_[p])
  refine norm_le_zero_iff.1 (ge_of_tendsto' (tendsto_norm_p_pow_mul_zero (p := p) C) fun n => ?_)
  obtain ⟨z, mz, k, e⟩ := h n
  obtain ⟨r, s, t⟩ := exists_geom_sum_one_add_mul_eq o (bistabilizerSubring V Λ) (Y := scaledDeviationFromOne a) (Z := scaledDeviationFromOne b) ⟨ha, fun y m => V.smul_mem _ (sub_mem (va y m) m)⟩ ⟨hb, fun y m => V.smul_mem _ (sub_mem (vb y m) m)⟩
    ((((c.sub_right (.one_right _)).sub_left (.one_left _)).smul_left _).smul_right _) k
  rw [one_add_mul_scaledDeviationFromOne, one_add_mul_scaledDeviationFromOne] at t
  rw [t, pow_mul_one_add_mul_apply, ← smul_sub, V.smul_mem_iff (pow_ne_zero _ padic_natCast_prime_ne_zero₂)] at e
  have : ∀ j ≤ n, ∃ z ∈ Λ, w - p ^ j • z ∈ V := fun j l => by
    induction j with
    | zero => exact ⟨w, m, by simp⟩
    | succ j ih =>
      obtain ⟨z', a1, a2⟩ := ih (by omega)
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le l
      refine ⟨p ^ d • z - r z', sub_mem (nsmul_mem mz _) (s.1 _ a1), ?_⟩
      convert sub_mem e (nsmul_mem (s.2 _ a2) p) using 1
      rw [map_sub, map_nsmul]; module
  obtain ⟨z, a1, a2⟩ := this n le_rfl
  have := (Submodule.mem_dualAnnihilator _).1 q _ a2
  rw [map_sub, sub_eq_zero, map_nsmul, nsmul_eq_mul, Nat.cast_pow] at this
  rw [this, norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left (hC z a1) (by positivity)
theorem exists_fg_stable_superlattice (𝒴 : Set (End ℚ_[p] M)) (F : ℕ → Submodule ℚ_[p] M) (L : ℕ → Submodule ℤ_[p] M) (fg : ∀ j, (L j).FG) {c : ℕ} (h0 : F 0 = ⊤) (hc : F c = ⊥) (sp : ∀ j, F j ≤ Submodule.span _ (L j) ⊔ F (j + 1))
    (bd : ∀ j, ∃ G : Submodule ℤ_[p] M, G.FG ∧ ∀ Y ∈ 𝒴, ∀ y ∈ L j, Y y ∈ G) (st : ∀ j, ∀ Y ∈ 𝒴, ∀ y ∈ L j, ∃ l ∈ L j, Y y - l ∈ F (j + 1)) (h : Λ.FG) : ∃ Λ' ≥ Λ, Λ'.FG ∧ ∀ Y ∈ 𝒴, ∀ y ∈ Λ', Y y ∈ Λ' := by
  let P (Λ' : Submodule ℤ_[p] M) := Λ'.FG ∧ ∀ Y ∈ 𝒴, Λ' ≤ Λ'.comap (Y.restrictScalars ℤ_[p])
  have su : ∀ A B, P A → P B → P (A ⊔ B) := fun A B a b => ⟨a.1.sup b.1, fun Y m => sup_le ((a.2 Y m).trans (Submodule.comap_mono le_sup_left)) ((b.2 Y m).trans (Submodule.comap_mono le_sup_right))⟩
  have bo : P ⊥ := ⟨Submodule.fg_bot, fun _ _ => bot_le⟩
  let T : Submodule ℚ_[p] M := ⟨⟨⟨{y | ∃ A, P A ∧ y ∈ A}, fun ⟨A, a, u⟩ ⟨B, b, v⟩ => ⟨_, su A B a b, Submodule.add_mem_sup u v⟩⟩, ⊥, bo, zero_mem _⟩, fun s y ⟨A, a, u⟩ =>
    ⟨A.map ((s • LinearMap.id : End ℚ_[p] M).restrictScalars ℤ_[p]), ⟨a.1.map _, fun Y m => by rintro _ ⟨z, v, rfl⟩; exact ⟨Y z, a.2 Y m v, (map_smul Y s z).symm⟩⟩, y, u, rfl⟩⟩
  have up : ∀ A : Submodule ℤ_[p] M, A.FG → (∀ y ∈ A, y ∈ T) → ∃ A' ≥ A, P A' := by
    rintro _ ⟨s, rfl⟩ k
    choose! f f1 f2 using fun y (m : y ∈ s) => k y (Submodule.subset_span m)
    exact ⟨s.sup f, Submodule.span_le.2 fun y m => le_sup (f := f) m (f2 y m), sup_induction bo (fun A a B b => su A B a b) f1⟩
  refine up Λ h fun y _ => Nat.decreasingInduction (motive := fun j _ => F j ≤ T) (fun j _ ih => (sp j).trans (sup_le (Submodule.span_le.2 fun y m => ?_) ih)) (hc ▸ bot_le) c.zero_le (h0.ge trivial)
  obtain ⟨G, g1, g2⟩ := bd j
  obtain ⟨A, a1, a2⟩ := up ((G ⊔ L j) ⊓ (F (j + 1)).restrictScalars _) ((g1.sup (fg j)).of_le inf_le_left) fun y m => ih m.2
  refine ⟨L j ⊔ A, ⟨(fg j).sup a2.1, fun Y n => sup_le (fun y m => ?_) ((a2.2 Y n).trans (Submodule.comap_mono le_sup_right))⟩, Submodule.mem_sup_left m⟩
  obtain ⟨l, l1, l2⟩ := st j Y n y m
  simpa using Submodule.add_mem_sup l1 (a1 ⟨sub_mem (Submodule.mem_sup_left (g2 Y n y m)) (Submodule.mem_sup_right l1), l2⟩)
def isBoundedSequence (p : ℕ) [Fact p.Prime] {M : Type} [AddCommGroup M] [Module ℤ_[p] M] (f : ℕ → M) : Prop := ∃ Λ : Submodule ℤ_[p] M, Λ.FG ∧ ∀ n, f n ∈ Λ
theorem isBoundedSequence.map {f : ℕ → M} (h : isBoundedSequence p f) (g : End ℚ_[p] M) : isBoundedSequence p fun n => g (f n) := h.elim fun A a => ⟨A.map (g.restrictScalars _), a.1.map _, fun n => ⟨_, a.2 n, rfl⟩⟩
omit [Module ℚ_[p] M] [IsScalarTower ℤ_[p] ℚ_[p] M] in
theorem isBoundedSequence.sub {f g : ℕ → M} (h : isBoundedSequence p f) (k : isBoundedSequence p g) : isBoundedSequence p fun n => f n - g n := h.elim fun A a => k.elim fun B b => ⟨A ⊔ B, a.1.sup b.1, fun n => Submodule.sub_mem_sup (a.2 n) (b.2 n)⟩
theorem isBoundedSequence.mul {B : Type} [Ring B] [Algebra ℤ_[p] B] {f g : ℕ → B} (h : isBoundedSequence p f) (k : isBoundedSequence p g) : isBoundedSequence p fun n => f n * g n := h.elim fun A a => k.elim fun B b => ⟨A * B, a.1.mul b.1, fun n => Submodule.mul_mem_mul (a.2 n) (b.2 n)⟩
end ProPGrothendieck.VirtuallySolubleAction
