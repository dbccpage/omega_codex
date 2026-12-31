import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Statements.Part04

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.G
open ProPGrothendieck.CuspidalExtension Module Multiplicative Filter Topology Function AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal IntermediateField
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open ProPGrothendieck.IR (ContinuousTwistedCocycles)
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime] {h M : ℕ} {θ : ℂ_[p]}
theorem k2_tw (t : IsPrimitiveRoot θ (p ^ M)) (x : ℤ_[p]) (n : ℤ) : θ ^ x.appr M = θ ^ n ↔ (p : ℤ_[p]) ^ M ∣ x - n := by
  have z : θ ≠ 0 := t.ne_zero (pow_ne_zero _ hp.out.ne_zero)
  have s := Ideal.mem_span_singleton.1 (PadicInt.appr_spec M x)
  rw [← zpow_natCast, ← div_eq_one_iff_eq (zpow_ne_zero _ z), ← zpow_sub₀ z, t.zpow_eq_one_iff_dvd, Nat.cast_pow, ← PadicInt.pow_p_dvd_int_iff]
  have e : x - n = (x - x.appr M) + (((x.appr M : ℤ) - n : ℤ) : ℤ_[p]) := by push_cast; ring
  rw [e, dvd_add_right s]
theorem k2_eq (t : IsPrimitiveRoot θ (p ^ M)) (x y : ℤ_[p]) : θ ^ x.appr M = θ ^ y.appr M ↔ (p : ℤ_[p]) ^ M ∣ x - y := by
  have s := Ideal.mem_span_singleton.1 (PadicInt.appr_spec M y)
  have e : x - ((y.appr M : ℤ) : ℤ_[p]) = (y - y.appr M) + (x - y) := by push_cast; ring
  rw [← zpow_natCast θ (y.appr M), k2_tw t, e, dvd_add_right s]
theorem k2_add (t : IsPrimitiveRoot θ (p ^ M)) (x y : ℤ_[p]) : θ ^ (x + y).appr M = θ ^ x.appr M * θ ^ y.appr M := by
  rw [← pow_add, ← zpow_natCast θ (_ + _), k2_tw t]
  have e : x + y - (((x.appr M + y.appr M : ℕ) : ℤ) : ℤ_[p]) = (x - x.appr M) + (y - y.appr M) := by push_cast; ring
  rw [e]
  exact dvd_add (Ideal.mem_span_singleton.1 (PadicInt.appr_spec M x)) (Ideal.mem_span_singleton.1 (PadicInt.appr_spec M y))
section
variable {ω : PadicCoordinateGroup p h →* ℂ_[p]} {E : Fin h → ℕ}
theorem k2_nat (v : ∀ i, ω (ofAdd (Pi.single i 1)) = θ ^ E i) (n : Fin h → ℕ) : ω (ofAdd fun i => (n i : ℤ_[p])) = θ ^ ∑ i, E i * n i := by
  have e : (fun i => (n i : ℤ_[p])) = ∑ i, n i • (Pi.single i 1 : Fin h → ℤ_[p]) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [e, ofAdd_sum, map_prod, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_congr rfl fun i _ => by rw [ofAdd_nsmul, map_pow, v, pow_mul]
theorem k2_ord (t : IsPrimitiveRoot θ (p ^ M)) (c : ω ∈ VirtuallySolubleAction.FiniteOrderCharacters₂ p _) (v : ∀ i, ω (ofAdd (Pi.single i 1)) = θ ^ E i) : ω ^ p ^ M = 1 := by
  refine MonoidHom.ext fun x => ?_
  have d := DenseRange.piMap fun _ : Fin h => PadicInt.denseRange_natCast (p := p)
  have k : ∀ y : Fin h → ℤ_[p], ω (ofAdd y) ^ p ^ M = 1 := fun y => d.induction_on y (isClosed_eq (((IsLocallyConstant.continuous c).comp continuous_ofAdd).pow _) continuous_const) fun n => by
    have := k2_nat v n
    change ω (ofAdd fun i => (n i : ℤ_[p])) ^ _ = 1
    rw [this, ← pow_mul, mul_comm, pow_mul, t.pow_eq_one, one_pow]
  exact k x.toAdd
theorem k2_kill (o : ω ^ p ^ M = 1) (x : PadicCoordinateGroup p h) (d : ∀ i, (p : ℤ_[p]) ^ M ∣ x.toAdd i) : ω x = 1 := by
  choose w hw using d
  have e : x = ofAdd w ^ p ^ M := by
    rw [← ofAdd_nsmul]
    exact congrArg ofAdd (funext fun i => (hw i).trans (by simp))
  rw [e, map_pow]
  exact DFunLike.congr_fun o _
theorem k2_val (t : IsPrimitiveRoot θ (p ^ M)) (c : ω ∈ VirtuallySolubleAction.FiniteOrderCharacters₂ p _) (v : ∀ i, ω (ofAdd (Pi.single i 1)) = θ ^ E i) (x : PadicCoordinateGroup p h) : ω x = θ ^ (∑ i, (E i : ℤ_[p]) * x.toAdd i).appr M := by
  have s := fun i => Ideal.mem_span_singleton.1 (PadicInt.appr_spec M (x.toAdd i))
  have e : x = (x / ofAdd fun i => ((x.toAdd i).appr M : ℤ_[p])) * ofAdd fun i => ((x.toAdd i).appr M : ℤ_[p]) := (div_mul_cancel _ _).symm
  refine (congrArg ω e).trans ?_
  rw [map_mul, k2_kill (k2_ord t c v) (x / ofAdd fun i => ((x.toAdd i).appr M : ℤ_[p])) s, one_mul, k2_nat v, ← zpow_natCast, eq_comm, k2_tw t]
  push_cast
  rw [← Finset.sum_sub_distrib]
  exact Finset.dvd_sum fun i _ => by rw [← mul_sub]; exact (s i).mul_left _
end
theorem k2_sep (f : ℕ → ℤ_[p]) (i : Injective f) (A : Finset ℕ) : ∀ᶠ m in atTop, ∀ s ∈ A, ∀ s' ∈ A, (p : ℤ_[p]) ^ (m + 1) ∣ f s - f s' → s = s' := by
  refine (eventually_all_finset _).2 fun s _ => (eventually_all_finset _).2 fun s' _ => (eventually_ge_atTop (f s - f s').valuation).mono fun m a d => ?_
  by_contra n
  have := (PadicInt.mem_span_pow_iff_le_valuation _ (sub_ne_zero.2 (i.ne n)) _).1 (Ideal.mem_span_singleton.2 d)
  omega
theorem k2_lin {R : Type} [CommRing R] (e t : Fin h → ℕ) (q : ℕ) (i : Fin h) (s : ℕ) (y : Fin h → R) :
    ∑ j, ((e j + q * update t i s j : ℕ) : R) * y j = ∑ j, (e j : R) * y j + q * (∑ j, ((update t i 0 j : ℕ) : R) * y j + s * y i) := by
  have : ∀ j, ((e j + q * update t i s j : ℕ) : R) * y j = e j * y j + q * (((update t i 0 j : ℕ) : R) * y j + if j = i then s * y i else 0) := fun j => by
    by_cases k : j = i
    · subst k; simp; ring
    · simp [k]; ring
  simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ, if_true]
theorem k2_wall {R : (PadicCoordinateGroup p h →* ℂ_[p]) → Prop} (w : VirtuallySolubleAction.HoldsOffFinitelyManyWalls {1} 1 R) (e : Fin h → ℕ) (c : ℕ) : CharacterFamilyCondition e c R := by
  intro θ 𝓖 t cf
  obtain ⟨S, s1, s2⟩ := w
  have : ∀ y ∈ S, ∀ᶠ z in 𝓖, ∀ ω ∈ VirtuallySolubleAction.FiniteOrderCharacters₂ p _, (∀ i, ω (ofAdd (Pi.single i 1)) = θ z.1 ^ (e i + p ^ c * z.2 i)) → ω y ≠ 1 := fun y m => by
    obtain ⟨i, hi⟩ : ∃ i, y.toAdd i ≠ 0 := by
      by_contra n
      push Not at n
      exact s1 y m (toAdd.injective (funext n))
    refine cf.2 _ i 1 fun τ A a => (k2_sep (fun s => ∑ j, ((e j + p ^ c * update τ i s j : ℕ) : ℤ_[p]) * y.toAdd j) (fun s s' u => ?_) A).mono fun m k => ?_
    · simp only [k2_lin] at u
      simpa [hi, hp.out.ne_zero] using u
    · by_contra n
      push Not at n
      obtain ⟨s, hs, s', hs', ne⟩ := Finset.one_lt_card.1 a
      obtain ⟨ω, a1, a2, a3⟩ := n s hs
      obtain ⟨ω', b1, b2, b3⟩ := n s' hs'
      exact ne (k s hs s' hs' ((k2_eq (t m) _ _).1 (by rw [← k2_val (t m) a1 a2, ← k2_val (t m) b1 b2, a3, b3])))
  exact ((eventually_all_finset _).2 this).mono fun z k ω c v => s2 ω c (by simp) fun y m => k y m ω c v
variable (p) in
def padicArrayCondition (n : ℤ → ℤ → ℤ_[p]) (v : ℕ) : Prop := ∀ (a b : ℤ) c, ¬ (p : ℤ) ∣ a → emultiplicity (p : ℤ) (a + b) = v → v < c → ∀ᶠ t : ℤ in cofinite, ∀ᶠ c' in atTop, ∀ a' s s' : ℤ,
  n (a + p ^ c' * a') (b + p ^ c * t + p ^ c' * s) = n (a + p ^ c' * a') (b + p ^ c * t + p ^ c' * s') → s = s'
def k2S (u : Fin h → ℤ) (E : Fin h → ℕ) : ℤ := ∑ j, (E j : ℤ) * u j
variable (p) in
def injectiveOnLines (N : (Fin h → ℕ) → ℤ_[p]) (i : Fin h) (E : Fin h → ℕ) (c : ℕ) : Prop := ∀ w, Injective fun s => N fun j => E j + p ^ c * update w i s j
theorem k2_shift {N : (Fin h → ℕ) → ℤ_[p]} {i E c c'} (a : injectiveOnLines p N i E c) (le : c ≤ c') (w : Fin h → ℕ) : injectiveOnLines p N i (fun j => E j + p ^ c * w j) c' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le le
  intro u s s' k
  have e : ∀ s, (fun j => E j + p ^ c * w j + p ^ (c + d) * update u i s j) = fun j => E j + p ^ c * update (fun j => w j + p ^ d * u j) i (w i + p ^ d * s) j := fun s => funext fun j => by
    by_cases k : j = i
    · subst k; simp; ring
    · simp [k]; ring
  simp only [e] at k
  simpa [hp.out.ne_zero] using a _ k
theorem k2_core {n : ℤ → ℤ → ℤ_[p]} {v c : ℕ} (kn : padicArrayCondition p n v) {u w : Fin h → ℤ} {i} (ui : u i = 0) (wi : w i ≠ 0) {E} (a : ¬ (p : ℤ) ∣ k2S u E) (b : emultiplicity (p : ℤ) (k2S u E + k2S w E) = v) (vc : v < c) :
    ∃ t : Fin h → ℕ, ∀ᶠ c' in atTop, injectiveOnLines p (fun E => n (k2S u E) (k2S w E)) i (fun j => E j + p ^ c * t j) c' := by
  have j : Injective fun x : ℕ => (x : ℤ) * w i := fun x y k => by simpa [wi] using k
  obtain ⟨x, hx⟩ := (j.tendsto_cofinite.eventually (kn _ _ c a b vc)).exists
  refine ⟨update 0 i x, hx.mono fun c' k z s s' q => ?_⟩
  simp only [k2S, k2_lin, ui] at q k
  simp only [show update (0 : Fin h → ℕ) i 0 = 0 from update_eq_self i _, Pi.zero_apply, Nat.cast_zero, zero_mul, Finset.sum_const_zero, mul_zero, add_zero, zero_add, Nat.cast_pow] at q
  simpa [wi] using k _ _ _ q
omit hp in
theorem isBelyiFunction_add_pow_mul {a : Fin 2 → Fin h → ℤ} {v c E} (b : IntegerPairExponentCondition p a v E) (vc : v < c) (t : Fin h → ℕ) : IntegerPairExponentCondition p a v fun j => E j + p ^ c * t j := by
  have e : ∀ k, ∑ i, a k i * ((E i + p ^ c * t i : ℕ) : ℤ) = p ^ c * ∑ i, a k i * t i + ∑ i, a k i * E i := fun k => by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by push_cast; ring
  refine ⟨fun k => ?_, ?_⟩
  · rw [e, dvd_add_right ((dvd_pow_self _ (by omega)).mul_right _)]
    exact b.1 k
  · simp only [e]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, emultiplicity_add_of_gt, b.2]
    rw [b.2]
    exact lt_of_lt_of_le (by exact_mod_cast vc) (le_emultiplicity_of_pow_dvd (dvd_mul_right _ _))
omit hp in
theorem not_dvd_and_emultiplicity_add_eq_of_bl {a : Fin 2 → Fin h → ℤ} {v E} (b : IntegerPairExponentCondition p a v E) : ¬ (p : ℤ) ∣ k2S (a 0) E ∧ ¬ (p : ℤ) ∣ k2S (a 1) E ∧ emultiplicity (p : ℤ) (k2S (a 0) E + k2S (a 1) E) = v := by
  have e : ∀ k, k2S (a k) E = ∑ i, a k i * E i := fun k => Finset.sum_congr rfl fun i _ => mul_comm _ _
  simp only [e]
  exact ⟨b.1 0, b.1 1, by rw [← b.2, Fin.sum_univ_two]⟩
theorem k2_step {n : ℤ → ℤ → ℤ_[p]} {v c : ℕ} (kn : padicArrayCondition p n v) (kn' : padicArrayCondition p (fun a b => n b a) v) {a : Fin 2 → Fin h → ℤ} {i} (ai : |a 0 i| + |a 1 i| = 1) {E} (b : IntegerPairExponentCondition p a v E) (vc : v < c) :
    ∃ t : Fin h → ℕ, ∀ᶠ c' in atTop, injectiveOnLines p (fun E => n (k2S (a 0) E) (k2S (a 1) E)) i (fun j => E j + p ^ c * t j) c' := by
  obtain ⟨b0, b1, b2⟩ := not_dvd_and_emultiplicity_add_eq_of_bl b
  by_cases z : a 0 i = 0
  · exact k2_core kn z (fun o => by simp [z, o] at ai) b0 b2 vc
  · have := Int.one_le_abs z
    have := abs_nonneg (a 1 i)
    exact k2_core kn' (abs_eq_zero.1 (by omega)) z b1 (by rwa [add_comm]) vc
theorem k2_two {n : Fin 2 → ℤ → ℤ → ℤ_[p]} {v c : ℕ} (kn : ∀ k, padicArrayCondition p (n k) v ∧ padicArrayCondition p (fun a b => n k b a) v) {a : Fin 2 → Fin h → ℤ} {i : Fin 2 → Fin h} (ai : ∀ k, |a 0 (i k)| + |a 1 (i k)| = 1) {E} (b : IntegerPairExponentCondition p a v E) (vc : v < c) :
    ∃ t : Fin h → ℕ, ∀ᶠ c' in atTop, ∀ t' : Fin h → ℕ, ∀ k, injectiveOnLines p (fun E => n k (k2S (a 0) E) (k2S (a 1) E)) (i k) (fun j => E j + p ^ c * t j + p ^ c' * t' j) c' := by
  obtain ⟨t, ht⟩ := k2_step (kn 0).1 (kn 0).2 (ai 0) b vc
  obtain ⟨c₁, h1, le⟩ := (ht.and (eventually_ge_atTop c)).exists
  obtain ⟨s, hs⟩ := k2_step (kn 1).1 (kn 1).2 (ai 1) (isBelyiFunction_add_pow_mul b vc t) (vc.trans_le le)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le le
  have e : ∀ j, E j + p ^ c * (t j + p ^ d * s j) = E j + p ^ c * t j + p ^ (c + d) * s j := fun j => by ring
  refine ⟨fun j => t j + p ^ d * s j, (hs.and (eventually_ge_atTop (c + d))).mono fun c' k t' => ?_⟩
  simp only [e]
  exact Fin.forall_fin_two.2 ⟨k2_shift (k2_shift h1 k.2 s) le_rfl t', k2_shift k.1 le_rfl t'⟩
end ProPGrothendieck.MotivicMarkedExtensions.G
