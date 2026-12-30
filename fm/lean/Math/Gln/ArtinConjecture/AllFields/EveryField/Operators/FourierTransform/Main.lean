import Gln.ArtinConjecture.AllFields.EveryField.Operators.FourierTransform.ConstantTerm
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Op.FourierTransform₂
open Filter Topology Function Tm
open NumberField ArtinAllFields.Cx ArtinAllFields.Cx.Lc
open ArtinAllFields.Kron (IsTest)
open ArtinSoluble.Z.K.Ad (val val_alg val_eq ev_idem ev_ext)
open ArtinSoluble.L.Op (away)
variable {K C : Type} [Field K] [NumberField K] [Field C] [CharZero C] {p j a b N n m : ℕ} [hp : Fact p.Prime] [hj : Fact j.Prime] {T T' : Set (Pl K)} {r : ℚ}
open ArtinSoluble.L.Op (Good Miss Kill)
variable {W : Subring C} (e : AddChar ℚ W) {Y : Set (Mat K N N)}

def chr : AddChar ℚ C := W.subtype.toMonoidHom.compAddChar e

variable (p j) in
def four (Y : Set (Mat K N N)) (l : SquareMatrix₁₃ N K) : W := Classical.epsilon fun w => ∀ᶠ m : ℕ in atTop, (w : C) =
  ∑ c : Dir K N N → Fin (j ^ (2 * m)),
    let ξ : SquareMatrix₁₃ N K := ∑ d, ((c d : ℕ) / (j : ℚ) ^ m) • Matrix.single d.1 d.2.1 (integralBasis K d.2.2)
    if qt p j l ξ⁻¹ ∈ Y then (j : C) ^ (N * padicValRat j (Algebra.norm ℚ ξ.det) - m * Fintype.card (Dir K N N)) * e (Algebra.trace ℚ K (ξ * l).trace) else 0

theorem coe_zpow (u : IsUnit (j : W)) (z : ℤ) : ((u.unit ^ z).val : C) = j ^ z := by simpa using map_zpow (W.subtype.toMonoidHom.comp (Units.coeHom W)) u.unit z

variable {e} (cop : ¬ p ∣ j) (ker : ∀ x, e x = 1 ↔ ¬ j ∣ x.den) (u : IsUnit (j : W))
include cop ker

theorem big_chr (t : IsTest (dom p j K N) Y) : ∀ᶠ n in big p, Big p j n (chr e) Y := big_big cop (fun x => OneMemClass.coe_eq_one.trans ((ker x).trans mem_integralAtPrimeSubring_iff.symm)) t

theorem eventually_fou_eq_rs (t : IsTest (dom p j K N) Y) (l) : ∀ᶠ m in atTop, fou p j (chr e) Y l = rs j (dirs K N N) m fun ξ => den C p j Y l ξ * chr e (pr ξ l) :=
  have := big_neBot p
  (big_chr cop ker t).exists.elim fun _ h => (h.sch l).eventually_ft_eq_rs h.he l

include u

theorem coe_four (t : IsTest (dom p j K N) Y) (l) : (four p j e Y l : C) = fou p j (chr e) Y l := by
  have {s : ℕ → C} {x} (mem : ∀ m, s m ∈ W) (h : ∀ᶠ m in atTop, x = s m) : (Classical.epsilon fun w : W => ∀ᶠ m in atTop, (w : C) = s m).1 = x := by
    obtain ⟨m, rfl⟩ := h.exists
    obtain ⟨_, a, b⟩ := ((Classical.epsilon_spec (p := fun w : W => ∀ᶠ m in atTop, (w : C) = s m) ⟨⟨_, mem m⟩, h⟩).and h).exists
    exact a.trans b.symm
  refine this (fun m => sum_mem fun c _ => ite_mem.2 ⟨fun _ => mul_mem (by rw [← coe_zpow u]; exact SetLike.coe_mem _) (SetLike.coe_mem _), fun _ => zero_mem _⟩)
    ((eventually_fou_eq_rs cop ker t l).mono fun m h => ?_)
  rw [h, rs, Finset.sum_div]
  refine Finset.sum_congr rfl fun c _ => ?_
  extract_lets ξ
  rw [show node j (dirs K N N) m c = ξ by simp only [node, dirs_eq_single_integralBasis, ξ], den]
  split_ifs with y; swap; · simp
  have d := (Matrix.isUnit_nonsing_inv_det_iff.1 (det_ne_zero_of_qt_mem_dom cop (t.3 y)).isUnit).ne_zero
  rw [detModulus_eq_modulus_norm, modulus_eq_zpow_padicValRat (Algebra.norm_ne_zero_iff.2 d), zpow_sub₀ (NeZero.ne _), zpow_mul', zpow_mul, mul_div_right_comm]
  simp only [zpow_natCast]; rfl

theorem good_four {k : Type} [Field k] [NumberField k] [Algebra k K] [NeZero N] (t : IsTest (dom p j K N) Y) {𝒰 : Set (Submodule k (SquareMatrix₁₃ N K))} (ch : IsChain (· ≤ ·) 𝒰)
    (g : ∀ U ∈ 𝒰, U = ⊥ ∨ GoodOn p j U Y) : Good ⟨j, j, dvd_rfl, cop⟩ 𝒰 (four p j e Y) := by
  have := big_neBot p
  obtain ⟨n, h⟩ := (big_chr cop ker t).exists
  obtain ⟨⟨_, _⟩, _, _, _⟩ := h.good t.3 ch g
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩ <;> simpa only [Miss, Kill, Periodic, Ne, Subtype.ext_iff, AddSubmonoidClass.coe_finset_sum, coe_four cop ker u t]

theorem integ_four {f : Mat K N N → W} (s : IsSch (dom p j K N) f) (l) :
    ∀ᶠ m in atTop, ((integ (four p j e · l) f : W) : C) = rs j (dirs K N N) m fun ξ => nd C j ξ ^ N * chr e (pr ξ l) * f (qt p j l ξ⁻¹) := by
  have z : four p j e ∅ l = 0 := Subtype.ext ((coe_four cop ker u .empty l).trans (by_contra fun z => (exists_ne_zero_of_fourierTransform_ne_zero z).elim fun _ z => den_ne z))
  have (w : W) : ∀ᶠ m in atTop, ((four p j e (f ⁻¹' {w}) l • w : W) : C) = rs j (dirs K N N) m fun ξ => w * (den C p j (f ⁻¹' {w}) l ξ * chr e (pr ξ l)) := by
    rcases eq_or_ne w 0 with rfl | w0; · simp [rs]
    exact (eventually_fou_eq_rs cop ker (s.fibre w0) l).mono fun m h => by rw [riemannSum_const_mul₂, ← h, ← coe_four cop ker u (s.fibre w0), mul_comm]; rfl
  filter_upwards [s.finite.toFinset.eventually_all.2 fun w _ => this w] with m h
  rw [s.integ_eq z, AddSubmonoidClass.coe_finset_sum, Finset.sum_congr rfl h, ← riemannSum_sum₂]
  refine congrArg _ (funext fun ξ => ?_)
  rw [Finset.sum_eq_single_of_mem (f (qt p j l ξ⁻¹)) (by simp) fun w _ ne => by simp [den, ne.symm], mul_comm]
  simp [den]

variable (K) in
theorem term_four : ∃ c : Wˣ, ∀ (a b : ℕ) [NeZero a] [NeZero b] Y, IsTest (dom p j K (a + b)) Y → ∀ᶠ n : ℕ in big p, ∀ l,
    (cosetSum {w : Mx K a b | ∀ r c, ∃ (i : ℕ) (x : 𝓞 K), p ^ i * w r c = n * x} fun w => four p j e Y (tri l w)) =
      c ^ (a * b) * integ (four p j e · l.1) fun y₁ => integ (four p j e · l.2) fun y₂ => (tameTerm p n Y (y₁, y₂) : W) := by
  refine ⟨(u.unit ^ padicValRat j (dual₁ K).toLinearMap.det)⁻¹, fun a b _ _ Y t => (big_chr cop ker t).mono fun n h l => ?_⟩
  obtain ⟨s₁, s₂⟩ := isSch_tameTerm n t
  have s := s₁.comp (fun f => integ (four p j e · l.2) fun y => (f y : W)) <| Subtype.ext <| by
    obtain ⟨m, h⟩ := (integ_four cop ker u .zero l.2).exists
    simpa [rs] using h
  have s' f (h : f ∈ Set.range fun x y => tameTerm p n Y (x, y)) : IsSch (dom p j K b) fun y => (f y : W) := h.elim fun x e => e ▸ (s₂ x).comp Int.cast Int.cast_zero
  obtain ⟨m, L, R, R'⟩ := ((h.term l).and ((integ_four cop ker u s l.1).and (s₁.finite.eventually_all.2 fun f m => integ_four cop ker u (s' f m) l.2))).exists
  rw [Set.forall_mem_range] at R'
  rw [← Units.val_pow_eq_pow_val, inv_pow, Units.eq_inv_mul_iff_mul_eq]
  refine Subtype.ext (.trans ?_ R.symm)
  simp only [R', SubringClass.coe_intCast]
  rw [← L _ away_lt, Units.val_pow_eq_pow_val, Subring.coe_mul, Subring.coe_pow, coe_zpow, modulus_eq_zpow_padicValRat (dual₁ K).isUnit_det'.ne_zero]
  simp only [← coe_four cop ker u t]
  exact congrArg _ (map_cosetSum W.subtype.toAddMonoidHom Subtype.val_injective _ _)

end ArtinAllFields.EF.Op.FourierTransform₂
