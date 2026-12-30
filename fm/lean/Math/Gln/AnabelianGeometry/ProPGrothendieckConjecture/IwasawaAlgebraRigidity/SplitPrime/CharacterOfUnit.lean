import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IwasawaAlgebraRigidity.SplitPrime.CyclotomicFixedUnits
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.LocalFields.CrossedHomomorphisms

noncomputable section
namespace ProPGrothendieck.FreeQuotientUniqueCurveFinGen.A
open Polynomial ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.ForallProSigmaSurfaceQuotients IsUltrametricDist Multiplicative
variable {p : ℕ} [hp : Fact p.Prime]
theorem encard_inf_le_prime_mul_encard_inf {V : Type} [AddCommGroup V] [Module (ZMod p) V] (E K K' : Submodule (ZMod p) V) (β : V) (h : ∀ x ∈ K, ∃ c : ZMod p, x - c • β ∈ K') :
    ((E ⊓ K : Submodule _ V) : Set V).encard ≤ p * ((E ⊓ K' : Submodule _ V) : Set V).encard := by
  obtain ⟨γ, e, k⟩ : ∃ γ ∈ E, ∀ x ∈ E ⊓ K, ∃ c : ZMod p, x - c • γ ∈ K' := by
    by_cases a : E ⊓ K ≤ K'
    · exact ⟨0, zero_mem _, fun x m => ⟨0, by simpa using a m⟩⟩
    obtain ⟨γ, a, b⟩ := SetLike.not_le_iff_exists.1 a
    obtain ⟨c, d⟩ := h γ a.2
    have : c ≠ 0 := fun o => b (by simpa [o] using d)
    refine ⟨γ, a.1, fun x m => ?_⟩
    obtain ⟨e, f⟩ := h x m.2
    exact ⟨e / c, by simpa [smul_sub, smul_smul, this] using sub_mem f (K'.smul_mem (e / c) d)⟩
  refine (Set.encard_le_encard fun x m => ?_).trans ((Set.encard_image_le (fun z : ZMod p × V => z.2 + z.1 • γ) (Set.univ ×ˢ (E ⊓ K' : Submodule _ V))).trans_eq (by
    rw [Set.encard_prod, Set.encard_univ, ENat.card_eq_coe_fintype_card, ZMod.card]))
  obtain ⟨c, d⟩ := k x m
  exact ⟨(c, x - c • γ), ⟨trivial, sub_mem m.1 (E.smul_mem c e), d⟩, sub_add_cancel ..⟩
variable {ζ : Qb p} (hζ : IsPrimitiveRoot ζ p) {H : Subgroup (G0 p)}
def isKummerCharacterOf₂ (f : H → ZMod p) (α : Qb p) : Prop := α ≠ 0 ∧ ∀ u : H, u.1 α = AddChar.zmodChar p hζ.pow_eq_one (f u) * α
variable {hζ} {f g : H → ZMod p} {α β : Qb p}
theorem isKummerCharacterOf₂.mul (a : isKummerCharacterOf₂ hζ f α) (b : isKummerCharacterOf₂ hζ g β) : isKummerCharacterOf₂ hζ (f + g) (α * β) :=
  ⟨mul_ne_zero a.1 b.1, fun u => by rw [map_mul, a.2, b.2, Pi.add_apply, AddChar.map_add_eq_mul, mul_mul_mul_comm]⟩
theorem isKummerCharacterOf₂.zpow (a : isKummerCharacterOf₂ hζ f α) (n : ℤ) : isKummerCharacterOf₂ hζ ((n : ZMod p) • f) (α ^ n) :=
  ⟨zpow_ne_zero _ a.1, fun u => by rw [map_zpow₀, a.2, Int.cast_smul_eq_zsmul, Pi.smul_apply, AddChar.map_zsmul_eq_zpow, mul_zpow]⟩
theorem isKummerCharacterOf₂.pow (a : isKummerCharacterOf₂ hζ f α) (n : ℕ) : isKummerCharacterOf₂ hζ ((n : ZMod p) • f) (α ^ n) := by simpa using a.zpow n
theorem isKummerCharacterOf₂.div (a : isKummerCharacterOf₂ hζ f α) (b : isKummerCharacterOf₂ hζ g β) : isKummerCharacterOf₂ hζ (f - g) (α / β) := by simpa [sub_eq_add_neg, div_eq_mul_inv] using a.mul (b.zpow (-1))
theorem isKummerCharacterOf₂.fix (a : isKummerCharacterOf₂ hζ f α) (u : H) : u.1 (α ^ p) = α ^ p := by rw [map_pow, a.2, mul_pow, AddChar.zmodChar_apply, pow_right_comm, hζ.pow_eq_one, one_pow, one_mul]
variable (hζ) in
theorem exists_kummerCharacter_of_fixed {b : Qb p} (o : b ≠ 0) (h : ∀ u : H, u.1 b = b) : ∃ (f : H → ZMod p) (α : Qb p), isKummerCharacterOf₂ hζ f α ∧ α ^ p = b := by
  obtain ⟨α, rfl⟩ := IsAlgClosed.exists_pow_nat_eq b hp.out.pos
  have a := ne_zero_pow hp.out.ne_zero o
  choose i _ hi using fun u : H => hζ.eq_pow_of_pow_eq_one (ξ := u.1 α / α) (by rw [div_pow, ← map_pow, h, div_self o])
  exact ⟨fun u => i u, α, ⟨a, fun u => by rw [AddChar.zmodChar_apply', hi, div_mul_cancel₀ _ a]⟩, rfl⟩
theorem norm_primitiveRoot_sub_one_pow_le_one (hζ : IsPrimitiveRoot ζ p) (k : ℕ) : ‖ζ - 1‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg _) (norm_primitiveRoot_sub_one_lt_one₂ hζ).le
variable (hζ H) in
def unitCharacterFiltration (i : ℕ) : Submodule (ZMod p) (H → ZMod p) where
  carrier := {f | ∃ α, isKummerCharacterOf₂ hζ f α ∧ ∀ k, i = k + 1 → ‖α ^ p - 1‖ < ‖ζ - 1‖ ^ k}
  zero_mem' := ⟨1, ⟨one_ne_zero, fun u => by simp⟩, fun k _ => by simpa using pow_pos (norm_primitiveRoot_sub_one_pos₂ hζ) k⟩
  add_mem' := fun ⟨α, a, b⟩ ⟨β, c, d⟩ => ⟨_, a.mul c, fun k e => by
    rw [show (α * β) ^ p - 1 = α ^ p * (β ^ p - 1) + (α ^ p - 1) by ring]
    exact padicAlgCl_norm_add_lt (padicAlgCl_norm_mul_lt_of_le_one (norm_eq_one_of_norm_sub_one_lt_one₅ ((b k e).trans_le (norm_primitiveRoot_sub_one_pow_le_one hζ k))).le (d k e)) (b k e)⟩
  smul_mem' := fun c f ⟨α, a, b⟩ => ⟨_, by simpa using a.pow c.val, fun k e => by
    rw [pow_right_comm]
    exact (norm_pow_sub_one_le₃ ((b k e).trans_le (norm_primitiveRoot_sub_one_pow_le_one hζ k)) _).trans_lt (b k e)⟩
theorem sub_mem_unitCharacterFiltration_succ (a : isKummerCharacterOf₂ hζ f α) (b : isKummerCharacterOf₂ hζ g β) {k : ℕ} (c : ‖β ^ p‖ = 1) (d : ‖α ^ p - β ^ p‖ < ‖ζ - 1‖ ^ k) : f - g ∈ unitCharacterFiltration hζ H (k + 1) :=
  ⟨_, a.div b, by
    rintro _ ⟨⟩
    rwa [div_pow, div_sub_one (pow_ne_zero _ b.1), norm_div, c, div_one]⟩
variable (hH : ∀ u, u ∈ H ↔ u ζ = ζ)
include hH
theorem sub_mem_unitCharacterFiltration_one (a : isKummerCharacterOf₂ hζ f α) (b : isKummerCharacterOf₂ hζ g β) (c : ‖α ^ p‖ = ‖β ^ p‖) : f - g ∈ unitCharacterFiltration hζ H 1 := by
  refine (Submodule.smul_mem_iff _ (s := ((p - 1 : ℕ) : ZMod p)) (by simp [Nat.cast_sub hp.out.one_le])).1 ⟨_, (a.div b).pow _, ?_⟩
  rintro _ ⟨⟩
  rw [pow_right_comm, pow_zero]
  exact norm_pow_pred_sub_one_lt_one_of_fixed hζ (fun u o => (a.div b).fix ⟨u, (hH u).2 o⟩) (by rw [div_pow, norm_div, c, div_self (norm_ne_zero_iff.2 (pow_ne_zero _ b.1))])
theorem eq_zero_of_mem_unitCharacterFiltration_prime_succ (m : f ∈ unitCharacterFiltration hζ H (p + 1)) : f = 0 := by
  obtain ⟨α, a, b⟩ := m
  replace b := b p rfl
  have o : ‖α‖ = 1 := l1_n1 hp.out.ne_zero (by rw [← norm_pow, norm_eq_one_of_norm_sub_one_lt_one₅ (b.trans_le (norm_primitiveRoot_sub_one_pow_le_one hζ p))])
  have q := congrArg (eval α) (X_pow_sub_C_eq_prod hζ (α := 1) (a := 1) hp.out.pos (one_pow _))
  simp only [eval_sub, eval_pow, eval_X, eval_C, eval_prod, mul_one] at q
  obtain ⟨i, c⟩ : ∃ i, ‖α - ζ ^ i‖ < ‖ζ - 1‖ := by_contra fun c => b.not_ge (by
    rw [q, norm_prod]
    simpa using Finset.prod_le_prod₀ (s := Finset.range p) (fun _ _ => norm_nonneg (ζ - 1)) fun i _ => not_lt.1 (not_exists.1 c i))
  funext u
  have := padicAlgCl_norm_sub_lt ((l1_iso u.1 _).trans_lt c) c
  rw [map_sub, map_pow, (hH _).1 u.2, sub_sub_sub_cancel_right, a.2, ← sub_one_mul, norm_mul, o, mul_one, AddChar.zmodChar_apply] at this
  rw [← ZMod.natCast_zmod_val (f u)]
  exact (ZMod.natCast_eq_zero_iff _ _).2 (by_contra fun n => this.ne (norm_primitiveRoot_pow_sub_one₂ hζ n))
theorem exists_digit_pow_sub_one (a : isKummerCharacterOf₂ hζ f α) {k : ℕ} (b : ‖α ^ p - 1‖ < ‖ζ - 1‖ ^ k) : ∃ (y : Qb p) (c : ℕ), α ^ p - 1 = (ζ - 1) ^ (k + 1) * y ∧ ‖y‖ ≤ 1 ∧ ‖y - c‖ < 1 := by
  have r0 := norm_primitiveRoot_sub_one_pos₂ hζ
  have fx : ∀ u : G0 p, u ζ = ζ → u ((α ^ p - 1) / (ζ - 1) ^ (k + 1)) = (α ^ p - 1) / (ζ - 1) ^ (k + 1) := fun u o => by
    rw [map_div₀, map_sub, a.fix ⟨u, (hH u).2 o⟩, map_pow, map_sub, o, map_one]
  have e := (mul_div_cancel₀ (α ^ p - 1) (pow_ne_zero (k + 1) (norm_pos_iff.1 r0))).symm
  generalize (α ^ p - 1) / (ζ - 1) ^ (k + 1) = y at fx e
  have : ‖y‖ ≤ 1 := by
    rcases eq_or_ne y 0 with rfl | o
    · simp
    obtain ⟨n, hn⟩ := exists_norm_eq_zpow_of_fixed hζ fx o
    rw [e, norm_mul, norm_pow, hn, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ r0.ne', zpow_lt_zpow_iff_right_of_lt_one₀ r0 (norm_primitiveRoot_sub_one_lt_one₂ hζ)] at b
    exact hn ▸ zpow_le_one₀ r0 (norm_primitiveRoot_sub_one_lt_one₂ hζ).le (by omega)
  exact ⟨y, (exists_nat_norm_sub_lt_one_of_fixed hζ fx this).imp fun c o => ⟨e, this, o⟩⟩
theorem unitCharacterFiltration_quotient_cyclic (i : ℕ) : ∃ g, ∀ f ∈ unitCharacterFiltration hζ H i, ∃ c : ZMod p, f - c • g ∈ unitCharacterFiltration hζ H (i + 1) := by
  have r0 := norm_primitiveRoot_sub_one_pos₂ hζ
  have fx : ∀ u : H, u.1 (ζ - 1) = ζ - 1 := fun u => by rw [map_sub, map_one, (hH _).1 u.2]
  rcases i with _ | k
  · obtain ⟨g, β, b, c⟩ := exists_kummerCharacter_of_fixed hζ (norm_pos_iff.1 r0) fx
    refine ⟨g, fun f ⟨α, a, _⟩ => ?_⟩
    obtain ⟨n, hn⟩ := exists_norm_eq_zpow_of_fixed hζ (fun u o => a.fix ⟨u, (hH u).2 o⟩) (pow_ne_zero _ a.1)
    exact ⟨n, sub_mem_unitCharacterFiltration_one hH a (b.zpow n) (by rw [hn, ← norm_zpow, ← c, ← zpow_natCast, ← zpow_natCast, zpow_comm])⟩
  have s1 := pow_lt_one₀ r0.le (norm_primitiveRoot_sub_one_lt_one₂ hζ) k.succ_ne_zero
  have s : ‖1 + (ζ - 1) ^ (k + 1) - 1‖ ≤ ‖ζ - 1‖ ^ (k + 1) := by simp
  have o := norm_eq_one_of_norm_sub_one_lt_one₅ (s.trans_lt s1)
  obtain ⟨g, β, b, c⟩ := exists_kummerCharacter_of_fixed (H := H) hζ (norm_ne_zero_iff.1 (o ▸ one_ne_zero)) fun u => by rw [map_add, map_one, map_pow, fx]
  refine ⟨g, fun f ⟨α, a, d⟩ => ?_⟩
  obtain ⟨y, n, e, -, h⟩ := exists_digit_pow_sub_one hH a (d k rfl)
  refine ⟨n, sub_mem_unitCharacterFiltration_succ a (b.pow n) (by rw [pow_right_comm, c, norm_pow, o, one_pow]) ?_⟩
  have := padicAlgCl_norm_sub_lt (x := (ζ - 1) ^ (k + 1) * (y - (n : Qb p))) (by rw [norm_mul, norm_pow]; exact mul_lt_of_lt_one_right (pow_pos r0 _) h) (norm_pow_sub_one_sub_mul_lt (pow_pos r0 _) s1 s n)
  rw [pow_right_comm, c]
  convert this using 2
  linear_combination e
theorem mem_unitCharacterFiltration_succ_of_weight_ne (d : G0 p) {w : ℕ} (hw : d ζ = ζ ^ w) {μ : ZMod p} (hf : ∀ u : H, ∃ v : H, u.1 * d = d * v ∧ w * f v = μ * f u) (i : ℕ) (n : μ ≠ w ^ i) (m : f ∈ unitCharacterFiltration hζ H i) : f ∈ unitCharacterFiltration hζ H (i + 1) := by
  obtain ⟨α, a, b⟩ := m
  have r0 := norm_primitiveRoot_sub_one_pos₂ hζ
  have a' : isKummerCharacterOf₂ hζ (μ • f) (d α) := ⟨(map_ne_zero d).2 a.1, fun u => by
    obtain ⟨v, e, q⟩ := hf u
    rw [← AlgEquiv.mul_apply, e, AlgEquiv.mul_apply, a.2, map_mul, Pi.smul_apply, smul_eq_mul, ← q, ← nsmul_eq_mul, AddChar.map_nsmul_eq_pow, AddChar.zmodChar_apply, map_pow, hw, pow_right_comm]⟩
  rw [← Submodule.smul_mem_iff _ (sub_ne_zero.2 n), sub_smul, ← Nat.cast_pow]
  rcases i with _ | k
  · exact sub_mem_unitCharacterFiltration_one hH a' (a.pow _) (by rw [← map_pow, l1_iso, pow_zero, pow_one])
  obtain ⟨y, c, e, y1, h⟩ := exists_digit_pow_sub_one hH a (b k rfl)
  have s0 := pow_pos r0 (k + 1)
  have s1 := pow_lt_one₀ r0.le (norm_primitiveRoot_sub_one_lt_one₂ hζ) k.succ_ne_zero
  have s : ‖α ^ p - 1‖ ≤ ‖ζ - 1‖ ^ (k + 1) := by rw [e, norm_mul, norm_pow]; exact mul_le_of_le_one_right s0.le y1
  refine sub_mem_unitCharacterFiltration_succ a' (a.pow _) (by rw [pow_right_comm, norm_pow, norm_eq_one_of_norm_sub_one_lt_one₅ (s.trans_lt s1), one_pow]) ?_
  obtain ⟨ρ, q⟩ : ∃ ρ, d (ζ - 1) = ρ * (ζ - 1) := ⟨_, (div_mul_cancel₀ _ (norm_pos_iff.1 r0)).symm⟩
  have q1 : ‖ρ‖ = 1 := (mul_eq_right₀ r0.ne').1 (by rw [← norm_mul, ← q, l1_iso])
  have q2 : ‖ρ - w‖ < 1 := (mul_lt_iff_lt_one_left r0).1 (by
    rw [← norm_mul, sub_mul, ← q, map_sub, map_one, hw]
    exact norm_pow_sub_one_sub_mul_lt r0 (norm_primitiveRoot_sub_one_lt_one₂ hζ) le_rfl w)
  have q3 := padicAlgCl_norm_sub_lt ((l1_iso d _).trans_lt h) h
  rw [map_sub, map_natCast, sub_sub_sub_cancel_right] at q3
  have q4 := padicAlgCl_norm_add_lt (padicAlgCl_norm_mul_lt_of_le_one ((l1_iso d y).trans_le y1) (norm_pow_sub_pow_lt_one q1.le (norm_natCast_le_one _ w) q2 (k + 1))) (padicAlgCl_norm_mul_lt_of_le_one (norm_natCast_le_one _ (w ^ (k + 1))) q3)
  have q5 := mul_lt_of_lt_one_right s0 q4
  nth_rw 1 [← norm_pow, ← norm_mul] at q5
  have := padicAlgCl_norm_sub_lt q5 (norm_pow_sub_one_sub_mul_lt s0 s1 s (w ^ (k + 1)))
  have e' := congrArg d e
  rw [map_sub, map_one, map_mul, map_pow, map_pow, q, mul_pow] at e'
  rw [pow_right_comm]
  convert this using 2
  push_cast
  linear_combination e' - (w : Qb p) ^ (k + 1) * e
omit hH
theorem localCyclotomicSurjectiveBound_holds : LocalCyclotomicSurjectiveBound := by
  intro p hp p2
  refine ⟨local_cyclotomicCharacter_surjective, fun j hj => ?_⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Qb p) p
  let ω := (Units.map (PadicInt.toZMod (p := p)).toMonoidHom).comp (cy p ℚ_[p] (Qb p))
  have ac : ∀ u : G0 p, u ζ = ζ ^ (ω u : ZMod p).val := fun u => map_root_of_unity_eq_pow_cyclotomicCharacter u hζ.pow_eq_one
  have hH : ∀ u, u ∈ ω.ker ↔ u ζ = ζ := fun u => ⟨fun o => by rw [ac, show ω u = 1 from o, Units.val_one, ZMod.val_one, pow_one], fun o =>
    Units.ext (ZMod.val_injective _ (hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) (by rw [← ac, o, Units.val_one, ZMod.val_one, pow_one])))⟩
  obtain ⟨γ, hγ⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  rw [Nat.card_eq_fintype_card, ZMod.card_units] at hγ
  obtain ⟨d, rfl⟩ : ∃ d, ω d = γ := by
    obtain ⟨d, e⟩ := local_cyclotomicCharacter_surjective (p := p) (PadicInt.isUnit_iff.2 ((PadicInt.norm_natCast_eq_one_iff (n := γ.1.val)).2 (ZMod.val_coe_unit_coprime γ).symm)).unit
    exact ⟨d, Units.ext (by simp [ω, e])⟩
  let E : Submodule (ZMod p) (ω.ker → ZMod p) :=
    { carrier := {f | ∀ u v : ω.ker, u.1 = d * v * d⁻¹ → f u = (ω d : ZMod p) ^ j * f v}
      zero_mem' := fun _ _ _ => by simp
      add_mem' := fun a b u v e => by simp [a u v e, b u v e, mul_add]
      smul_mem' := fun c f a u v e => by simp [a u v e, mul_left_comm] }
  let T : Finset ℕ := if j ≤ 1 then {1 - j, p - j} else {p - j}
  have st : ∀ n ≤ p + 1, (SetLike.coe (E ⊓ unitCharacterFiltration hζ ω.ker 0)).encard ≤ p ^ (T.filter (· < n)).card * (SetLike.coe (E ⊓ unitCharacterFiltration hζ ω.ker n)).encard := fun n => by
    induction n with
    | zero => simp
    | succ n i =>
      intro o
      refine (i (by omega)).trans ?_
      by_cases t : n ∈ T
      · obtain ⟨g, hg⟩ := unitCharacterFiltration_quotient_cyclic (hζ := hζ) hH n
        rw [show T.filter (· < n + 1) = insert n (T.filter (· < n)) by ext; grind, Finset.card_insert_of_notMem (by simp), pow_succ, mul_assoc]
        exact mul_le_mul' le_rfl (encard_inf_le_prime_mul_encard_inf E _ _ g hg)
      rw [show T.filter (· < n + 1) = T.filter (· < n) by ext; grind]
      refine mul_le_mul' le_rfl (Set.encard_le_encard fun f m => ⟨m.1, mem_unitCharacterFiltration_succ_of_weight_ne hH d (ac d) (μ := (ω d * (ω d ^ j)⁻¹ : (ZMod p)ˣ)) (fun u => ?_) n (fun e => t ?_) m.2⟩)
      · refine ⟨⟨d⁻¹ * u * d, ω.normal_ker.conj_mem' _ u.2 d⟩, by simp [mul_assoc], ?_⟩
        rw [m.1 u ⟨d⁻¹ * u * d, ω.normal_ker.conj_mem' _ u.2 d⟩ (by simp [mul_assoc])]
        simp [mul_assoc]
      rw [ZMod.natCast_zmod_val, ← Units.val_pow_eq_pow_val, Units.val_inj, mul_inv_eq_iff_eq_mul, ← pow_add, ← pow_one (ω d), ← pow_mul, one_mul, pow_eq_pow_iff_modEq, hγ] at e
      have p3 := hp.out.two_le
      have : n + j = 1 ∨ n + j = p := by
        rcases lt_or_ge (n + j) (p - 1) with a | a
        · exact .inl (e.eq_of_lt_of_lt (by omega) a).symm
        obtain ⟨c, hc⟩ := (Nat.modEq_iff_dvd' (by omega)).1 e
        rcases c with _ | _ | c
        · omega
        · omega
        · rw [add_assoc, mul_add] at hc
          omega
      simp only [T]
      split_ifs <;> simp <;> omega
  refine (Set.encard_le_encard_of_injOn (f := fun φ u => toAdd (φ u)) (t := SetLike.coe (E ⊓ unitCharacterFiltration hζ ω.ker 0)) (fun φ m => ⟨m.2 d, ?_⟩) fun _ _ _ _ e => MonoidHom.ext (congrFun e)).trans ((st _ le_rfl).trans ?_)
  · have z : ∀ x, AddChar.zmodChar p hζ.pow_eq_one x ≠ 0 := fun x => pow_ne_zero _ (hζ.ne_zero hp.out.ne_zero)
    have lc : IsLocallyConstant φ := (IsLocallyConstant.iff_eventually_eq _).2 fun x =>
      Filter.mem_of_superset ((IsOpen.preimage (continuous_const_mul x⁻¹) m.1).mem_nhds (by simp)) fun y (o : φ (x⁻¹ * y) = 1) => by
        rw [map_mul, map_inv, inv_mul_eq_one] at o
        exact o.symm
    obtain ⟨α, a, b⟩ := exists_coboundary_of_locallyConstant_crossedMap ω.ker (fun u => .mk0 _ (z (toAdd (φ u)))) (lc.comp fun x => Units.mk0 _ (z (toAdd x))) fun x y => by
      simp only [Units.val_mk0]
      rw [show φ (x * y) = φ x * φ y from map_mul φ x y, toAdd_mul, AddChar.map_add_eq_mul, AddChar.zmodChar_apply _ (toAdd (φ y)), map_pow, (hH _).1 x.2]
    exact ⟨α, ⟨a, b⟩, nofun⟩
  refine (mul_le_mul' (pow_le_pow_right₀ (by exact_mod_cast hp.out.one_le) (Finset.card_filter_le _ _)) (Set.encard_le_one_iff.2 fun a b s t => (eq_zero_of_mem_unitCharacterFiltration_prime_succ hH s.2).trans (eq_zero_of_mem_unitCharacterFiltration_prime_succ hH t.2).symm)).trans ?_
  simp only [T, mul_one]
  split_ifs
  · exact pow_le_pow_right₀ (by exact_mod_cast hp.out.one_le) Finset.card_le_two
  · simp
end ProPGrothendieck.FreeQuotientUniqueCurveFinGen.A
