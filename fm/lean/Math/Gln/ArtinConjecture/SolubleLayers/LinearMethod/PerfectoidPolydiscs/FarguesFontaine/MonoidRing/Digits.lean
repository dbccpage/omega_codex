import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.LocalFields.Main
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces.Far.GaussMonoidRing
open C.Rec (Unif)
open C.Rec.LF (O)
variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] [IsUltrametricDist K]
  (U : Unif p K) {A B : Type} [CommRing A] [CommRing B] [Algebra K B] (ρ : O K →+* A)
open MonoidAlgebra (single)

def ϖ : O K := ⟨U.π, U.lt.le⟩
theorem ϖ_dvd {a : O K} (h : ‖a.1‖ < 1) : ϖ U ∣ a :=
  ⟨⟨a / U.π, C.Rec.LF.mem_O.2 (by rw [norm_div]; exact div_le_one_of_le₀ (U.max _ h) (norm_nonneg _))⟩, Subtype.ext (mul_div_cancel₀ _ U.ne).symm⟩
theorem tendsto_π : Tendsto (‖U.π‖ ^ · : ℕ → ℝ) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) U.lt
theorem ev_int (k : K) : ∀ᶠ n : ℕ in atTop, ∃ o : O K, o = U.π ^ n * k :=
  (((tendsto_π U).mul_const ‖k‖).eventually_le_const (u := 1) (by simp)).mono fun n h => ⟨⟨_, C.Rec.LF.mem_O.2 (by simpa)⟩, rfl⟩
include U in
theorem finite_res : Finite (IsLocalRing.ResidueField (O K)) := Nat.finite_of_card_ne_zero (by rw [C.Rec.LF.card_residue U]; exact NeZero.ne _)
theorem pow_res (x : IsLocalRing.ResidueField (O K)) : x ^ p ^ U.f = x := by
  have := @Fintype.ofFinite _ (finite_res U)
  rw [← C.Rec.LF.card_residue U, Nat.card_eq_fintype_card, FiniteField.pow_card]
theorem two_le : 2 ≤ p ^ U.f := Nat.one_lt_pow U.f_pos.ne' hp.out.one_lt

variable (K A) in
def Λ : Type := MonoidAlgebra (O K) A
instance : CommRing (Λ K A) := inferInstanceAs (CommRing (MonoidAlgebra (O K) A))
def sc : O K →+* Λ K A := MonoidAlgebra.singleOneRingHom
def br : A →* Λ K A := MonoidAlgebra.of _ _
def lift (f : O K →+* B) (m : A →* B) : Λ K A →+* B := MonoidAlgebra.liftNCRingHom f m fun _ _ => .all _ _
omit [Algebra K B] in
@[simp] theorem lift_sc (f : O K →+* B) (m : A →* B) (o) : lift f m (sc o) = f o := (MonoidAlgebra.liftNCRingHom_single f m _ 1 o).trans (by simp)
omit [Algebra K B] in
@[simp] theorem lift_bracket (f : O K →+* B) (m : A →* B) (a) : lift f m (br a) = m a := (MonoidAlgebra.liftNCRingHom_single f m _ a 1).trans (by simp)
@[elab_as_elim] theorem ind {P : Λ K A → Prop} (x) (mon : ∀ o a, P (sc o * br a)) (add : ∀ x y, P x → P y → P (x + y)) : P x :=
  MonoidAlgebra.induction_linear x (show P 0 by simpa using mon 0 1) add fun a o =>
    (show sc o * br a = single a o from (MonoidAlgebra.single_mul_single 1 a o 1).trans (by simp)) ▸ mon o a
abbrev ev (m : A →* B) : Λ K A →+* B := lift ((algebraMap K B).comp (O K).subtype) m
theorem ev_inj : Function.Injective (ev (K := K) (MonoidAlgebra.of K A)) := by
  have : ∀ (x : MonoidAlgebra (O K) A) a, (MonoidAlgebra.liftNCRingHom ((algebraMap K _).comp (O K).subtype) (MonoidAlgebra.of K A) (fun _ _ => .all _ _) x).coeff a =
      x.coeff a := fun x a => by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ a b => simp [a, b]
    | single b o => by_cases h : b = a <;> simp [h]
  exact fun x y h => MonoidAlgebra.ext (Finsupp.ext fun a => Subtype.ext ((this x a).symm.trans ((congrArg (·.coeff a) h).trans (this y a))))
attribute [irreducible] sc br lift

def J : Ideal (Λ K A) := (nilradical A).comap (lift ρ (.id A))
theorem mem_J {x} : x ∈ J ρ ↔ IsNilpotent (lift ρ (.id A) x) := .rfl

local notation "ϖ'" => sc (ϖ U)
theorem add_q (x y : Λ K A) : ∃ r, (x + y) ^ p ^ U.f = x ^ p ^ U.f + y ^ p ^ U.f + ϖ' * (r * y) := by
  obtain ⟨r, h⟩ := exists_add_pow_prime_pow_eq hp.out x y U.f
  obtain ⟨o, e⟩ := ϖ_dvd U (a := p) (C.Rec.LF.norm_p_lt p K)
  exact ⟨sc o * x * r, by rw [h, ← map_natCast sc, e, map_mul]; ring⟩

abbrev fr : Λ K A →+* Λ K A := lift sc (br.comp (powMonoidHom (p ^ U.f)))
theorem exists_δ (x : Λ K A) : ∃ d, fr U x = x ^ p ^ U.f + ϖ' * d := by
  refine ind x (fun o a => ?_) fun x y ⟨a, h⟩ ⟨b, k⟩ => (add_q U x y).elim fun r e => ⟨a + b - r * y, by rw [map_add, h, k, e]; ring⟩
  obtain ⟨d, h⟩ := ϖ_dvd U ((C.Rec.LF.residue_eq_zero (o - o ^ p ^ U.f)).1 (by rw [map_sub, map_pow, pow_res, sub_self]))
  exact ⟨sc d * br a ^ p ^ U.f, by rw [← mul_assoc, ← map_mul, ← h]; simp; ring⟩

theorem ϖ_mem (h0 : (p : A) = 0) : ϖ' ∈ J ρ := by
  obtain ⟨n, o, h⟩ := (ev_int U (p : K)⁻¹).exists
  exact (mem_J ρ).2 ⟨n, by rw [lift_sc, ← map_pow, show ϖ U ^ n = o * p from Subtype.ext (by simp [ϖ, h, C.Rec.LF.p_ne p K])]; simp [h0]⟩

theorem digits (h0 : (p : A) = 0) (hA : ∀ a : A, ∃ b, b ^ p = a) {I : Type} [Fintype I] (k : I → K) (a : I → A) : ∃ κ : K, ∀ n : ℕ, ∃ (s : Finset ℤ) (c : ℤ → A),
    ∃ y ∈ J ρ ^ n, ∀ (B : Type) [CommRing B] [Algebra K B] (m : A →* B), ∑ i, k i • m (a i) - ∑ i ∈ s, U.π ^ i • m (c i) = κ • ev m y := by
  have red : ∀ n, ∀ y ∈ J ρ, ∃ w, y - ϖ' * w ∈ J ρ ^ n := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      intro y hy
      obtain ⟨z, rfl⟩ : ∃ z, fr U z = y := ind y (fun o a => (Function.Surjective.iterate hA U.f a).elim fun b h => ⟨sc o * br b, by simp [← h]⟩)
        fun _ _ ⟨a, h⟩ ⟨b, k⟩ => ⟨a + b, by rw [map_add, h, k]⟩
      obtain ⟨d, e⟩ := exists_δ U z
      rw [e, Ideal.add_mem_iff_left _ (Ideal.mul_mem_right _ _ (ϖ_mem U ρ h0)), mem_J, map_pow] at hy
      obtain ⟨w, hw⟩ := ih z hy.of_pow
      obtain ⟨q, hq⟩ := exists_add_of_le (two_le U)
      exact ⟨d + w * z * z ^ q, Set.mem_of_eq_of_mem (by rw [e, hq]; ring) (Ideal.mul_mem_right (z ^ q) _ (Ideal.mul_mem_mul hw ((mem_J ρ).2 hy.of_pow)))⟩
  have dig : ∀ N n x, ∃ (c : ℕ → A) (w : _), x - ∑ i ∈ .range n, ϖ' ^ i * br (c i) - ϖ' ^ n * w ∈ J ρ ^ N := fun N n => by
    induction n with
    | zero => exact fun x => ⟨0, x, by simp⟩
    | succ n ih =>
      intro x
      obtain ⟨y, hy⟩ := red N (x - br (lift ρ (.id A) x)) (by simp [mem_J])
      obtain ⟨c, w, h⟩ := ih y
      exact ⟨fun | 0 => lift ρ (.id A) x | i + 1 => c i, w, Set.mem_of_eq_of_mem
        (by simp only [Finset.sum_range_succ', pow_succ', mul_assoc, ← Finset.mul_sum]; ring) (add_mem hy (Ideal.mul_mem_left _ ϖ' h))⟩
  obtain ⟨j, h⟩ := (eventually_all.2 fun i => ev_int U (k i)).exists
  choose o ho using h
  refine ⟨(U.π ^ j)⁻¹, fun n => ?_⟩
  obtain ⟨c, w, h⟩ := dig n n (∑ i, sc (o i) * br (a i))
  refine ⟨(Finset.range n).image fun i : ℕ => i - j, fun i => c (i + j).toNat, _,
    (Submodule.sub_mem_iff_left _ (Ideal.mul_mem_right w _ (Ideal.pow_mem_pow (ϖ_mem U ρ h0) n))).1 h, fun B _ _ m => ?_⟩
  rw [Finset.sum_image fun _ _ _ _ h => by simpa using h]
  simp only [map_sub, map_sum, map_mul, ← map_pow, lift_sc, lift_bracket, RingHom.comp_apply, ← Algebra.smul_def, smul_sub, Finset.smul_sum, smul_smul]
  simp [ho, U.ne, ϖ, zpow_sub₀, div_eq_inv_mul]

theorem le_pow (μ : AbsoluteValue B ℝ) (na : IsNonarchimedean μ) (c : ∀ k, μ (algebraMap K B k) = ‖k‖) (m : A →* B) (m0 : m 0 = 0) (m1 : ∀ a, μ (m a) ≤ 1) {e : ℝ}
    (add : ∀ x y, μ (m (x + y) - m x - m y) ≤ e) (res : ∀ o, μ (m (ρ o) - algebraMap K B o) ≤ e) (n : ℕ) : ∀ y ∈ J ρ ^ n, μ (ev m y) ≤ e ^ n := by
  have : Nontrivial B := ⟨algebraMap K _ 1, 0, μ.ne_zero_iff.1 (by rw [c]; simp)⟩
  have ad : ∀ {x y r}, μ x ≤ r → μ y ≤ r → μ (x + y) ≤ r := fun a b => (na _ _).trans (max_le a b)
  induction n with
  | zero => exact fun y _ => ind y (fun o a => by simpa [c] using mul_le_one₀ (C.Rec.LF.mem_O.1 o.2) (μ.nonneg _) (m1 a)) fun x y a b => by rw [map_add]; exact ad a b
  | succ n ih =>
    refine fun y hy => Submodule.mul_induction_on hy (fun x hx y hy => ?_) fun x y a b => by rw [map_add]; exact ad a b
    have : μ (m (lift ρ (.id A) y) - ev m y) ≤ e := ind y (fun o a => by simpa [← sub_mul] using (mul_le_of_le_one_right (μ.nonneg _) (m1 a)).trans (res o))
      fun x y a b => le_of_eq_of_le (congrArg μ (by simp only [map_add]; ring)) (ad (ad a b) (add (lift ρ (.id A) x) (lift ρ (.id A) y)))
    obtain ⟨i, hi⟩ := (mem_J ρ).1 hy
    rw [(μ.eq_zero (x := m _)).1 (eq_zero_of_pow_eq_zero (n := i) (by rw [← μ.map_pow, ← map_pow, hi, m0, map_zero])), zero_sub, μ.map_neg] at this
    rw [map_mul, map_mul]; exact mul_le_mul (ih x hx) this (μ.nonneg _) ((μ.nonneg _).trans (ih x hx))

def del (I : Ideal (Λ K A)) : Ideal (Λ K A) where
  carrier := {x | x ∈ I ∧ ∃ d ∈ I, fr U x = x ^ p ^ U.f + ϖ' * d}
  zero_mem' := ⟨I.zero_mem, 0, by simp [NeZero.ne]⟩
  add_mem' := fun {x y} ⟨hx, a, ha, h⟩ ⟨hy, b, hb, k⟩ => (add_q U x y).elim fun r e =>
    ⟨add_mem hx hy, _, sub_mem (add_mem ha hb) (I.mul_mem_left r hy), by rw [map_add, h, k, e]; ring⟩
  smul_mem' := fun y x ⟨hx, a, ha, h⟩ => (exists_δ U y).elim fun b k => ⟨I.mul_mem_left y hx, _,
    add_mem (I.mul_mem_left (fr U y) ha) (I.mul_mem_left b (I.pow_mem_of_mem hx (p ^ U.f) (NeZero.pos _))), by rw [smul_eq_mul, map_mul, h, k]; ring⟩

theorem pow_le_del {I : Ideal (Λ K A)} (h : ϖ' ∈ I) (n : ℕ) : I ^ (n + 1) ≤ del U (I ^ n) := by
  induction n with
  | zero => exact fun x _ => ⟨by simp, by simpa using exists_δ U x⟩
  | succ n ih =>
    refine Ideal.mul_le.2 fun x hx y hy => ?_
    obtain ⟨-, a, ha, e⟩ := ih hx
    obtain ⟨b, k⟩ := exists_δ U y
    exact ⟨Ideal.mul_mem_right _ _ hx, _, Ideal.add_mem _ (Ideal.mul_mem_mul ha (add_mem (I.pow_mem_of_mem hy (p ^ U.f) (NeZero.pos _)) (I.mul_mem_right b h)))
      (Ideal.mul_mem_left _ b (Ideal.pow_mem_of_mem _ hx (p ^ U.f) (NeZero.pos _))), by rw [map_mul, e, k]; ring⟩

omit [Algebra K B] in
theorem not_mem [IsReduced B] (f : A →+* B) (inj : Function.Injective f) (h0 : (p : B) = 0) {M : Ideal A} (hM : 1 ∉ M) (n : ℕ) :
    ∀ x ∈ Ideal.span (br '' M), ∀ y ∈ J (f.comp ρ) ^ (n + 1), lift sc (br.comp f.toMonoidHom) x + y ≠ ϖ' ^ n := by
  induction n with
  | zero =>
    intro x hx y hy e
    have m : lift ρ (.id A) x ∈ M := (Ideal.span_le (I := M.comap (lift ρ (.id A)))).2 (by rintro _ ⟨a, h, rfl⟩; simpa using h) hx
    refine hM (Set.mem_of_eq_of_mem (inj ?_) m)
    replace e := congrArg (lift (f.comp ρ) (.id B)) e
    rw [zero_add, pow_one, mem_J] at hy
    rw [map_add, hy.eq_zero, add_zero, pow_zero, map_one] at e
    rw [map_one, ← e]; exact ind x (by simp) (by simp +contextual)
  | succ n ih =>
    intro x hx y hy e
    have le : Ideal.span (br '' (M : Set A)) ≤ del U (.span (br '' (M : Set A))) := Ideal.span_le.2 fun z h => ⟨Ideal.subset_span h, 0, by obtain ⟨a, -, rfl⟩ := h; simp⟩
    obtain ⟨-, a, ha, ea⟩ := le hx
    obtain ⟨hy, b, hb, eb⟩ := pow_le_del U (ϖ_mem U _ h0) _ hy
    obtain ⟨r, hr⟩ := add_q U (lift sc (br.comp f.toMonoidHom) x) y
    obtain ⟨q, hq⟩ := exists_add_of_le (two_le U)
    have c : fr U (lift sc (br.comp f.toMonoidHom) x) = lift sc (br.comp f.toMonoidHom) (fr U x) := ind x (by simp) (by simp +contextual)
    have reg : ∀ x y : Λ K B, ϖ' * x = ϖ' * y → x = y := fun x y h => ev_inj ((U.ne.isUnit.map (algebraMap K _)).mul_left_cancel (by
      have := congrArg (ev (MonoidAlgebra.of K B)) h
      rwa [map_mul, map_mul, lift_sc] at this))
    refine ih a ha _ (add_mem (sub_mem hb (Ideal.mul_mem_left _ r hy)) (Ideal.mul_mem_left _ (ϖ' ^ (n + (n + 1) * q)) (Ideal.pow_mem_pow (ϖ_mem U _ h0) _))) (reg _ _ ?_)
    have e' := congrArg (fr U) e
    rw [map_add, c, ea, eb] at e'; rw [e] at hr
    simp only [map_add, map_pow, map_mul, lift_sc, hq] at e' hr
    linear_combination e' + hr

end ArtinSoluble.L.BerkovichSpaces.Far.GaussMonoidRing
