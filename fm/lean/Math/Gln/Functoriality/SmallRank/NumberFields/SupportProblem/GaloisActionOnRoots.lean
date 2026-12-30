import Gln.Functoriality.SmallRank.NumberFields.SupportProblem.KummerDescent
import Gln.Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.LucasSequences
section
open scoped NumberField Classical ComplexConjugate
open CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace ModularityOverCMFields.GaloisOnPowerRoots

lemma fix_pow {σ : G} {x : Qb} (h : σ x = x) (e : ℕ) : (σ ^ e) x = x := by
  induction e with
  | zero => rfl
  | succ e ih => rw [pow_succ', AlgEquiv.mul_apply, ih, h]

lemma pow_apply_eq_pow_mul {σ : G} {δ z : Qb} (hδ : σ δ = δ) (h : σ z = δ * z) (m : ℕ) : (σ ^ m) z = δ ^ m * z := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_pow, hδ, h, pow_succ]; ring

lemma ratio {σ : G} {r : ℕ} (hμ : ∀ ξ : Qb, ξ ^ r = 1 → σ ξ = ξ) {w : Qb} (hw0 : w ≠ 0)
    (hw : σ (w ^ r) = w ^ r) : (σ w * w⁻¹) ^ r = 1 ∧ σ (σ w * w⁻¹) = σ w * w⁻¹ ∧ σ w = (σ w * w⁻¹) * w := by
  have h1 : (σ w * w⁻¹) ^ r = 1 := by
    rw [mul_pow, ← map_pow, hw, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hw0)]
  exact ⟨h1, hμ _ h1, by field_simp⟩

lemma pow_apply_eq_self_of_fixes_pow {σ : G} {r : ℕ} (hμ : ∀ ξ : Qb, ξ ^ r = 1 → σ ξ = ξ) {w : Qb}
    (hw : σ (w ^ r) = w ^ r) : (σ ^ r) w = w := by
  by_cases hw0 : w = 0
  · rw [hw0, map_zero]
  obtain ⟨h1, h2, h3⟩ := ratio hμ hw0 hw
  rw [pow_apply_eq_pow_mul h2 h3, h1, one_mul]

lemma lift {r : ℕ} (n : ℕ) : ∀ {σ : G}, (∀ ξ : Qb, ξ ^ r = 1 → σ ξ = ξ) → ∀ {w : Qb},
    σ (w ^ r ^ n) = w ^ r ^ n → (σ ^ r ^ n) w = w := by
  induction n with
  | zero => intro σ _ w hw; simpa using hw
  | succ n ih =>
    intro σ hμ w hw
    have e : (σ ^ r ^ n) (w ^ r) = w ^ r := ih hμ (by rw [← pow_mul, ← pow_succ']; exact hw)
    rw [pow_succ, pow_mul]
    exact pow_apply_eq_self_of_fixes_pow (fun ξ hξ => fix_pow (hμ ξ hξ) _) e

lemma mv_pow {σ : G} {r : ℕ} (hr : r.Prime) (hμ : ∀ ξ : Qb, ξ ^ r = 1 → σ ξ = ξ) {z : Qb}
    (hz : σ (z ^ r) = z ^ r) (hm : σ z ≠ z) {e : ℕ} (he : ¬ r ∣ e) : (σ ^ e) z ≠ z := by
  have hz0 : z ≠ 0 := fun h => hm (by rw [h, map_zero])
  obtain ⟨h1, h2, h3⟩ := ratio hμ hz0 hz
  set δ := σ z * z⁻¹
  have hδ : δ ≠ 1 := fun h => hm (by rw [h3, h, one_mul])
  have ho : orderOf δ = r := by have := Fact.mk hr; exact orderOf_eq_prime h1 hδ
  rw [pow_apply_eq_pow_mul h2 h3]
  intro c
  have : δ ^ e = 1 := by
    have := mul_right_cancel₀ hz0 (c.trans (one_mul z).symm)
    exact this
  exact he (ho ▸ orderOf_dvd_of_pow_eq_one this)

lemma tower {r : ℕ} {a : ℕ → Qb} (h : ∀ n, a (n + 1) ^ r = a n) (n m : ℕ) : a (n + m) ^ r ^ m = a n := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ', pow_mul, ← Nat.add_assoc, h, ih]

lemma ex_tower {r : ℕ} (hr : 0 < r) (x : Qb) : ∃ a : ℕ → Qb, a 0 = x ∧ ∀ n, a (n + 1) ^ r = a n := by
  have st : ∀ x : Qb, ∃ y : Qb, y ^ r = x := fun x => IsAlgClosed.exists_pow_nat_eq x hr
  choose f hf using st
  exact ⟨fun n => Nat.rec x (fun _ x => f x) n, rfl, fun n => hf _⟩

lemma ex_prim {r : ℕ} (hr : 0 < r) : ∃ ξ : Qb, IsPrimitiveRoot ξ r := by
  obtain ⟨ξ, hξ⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic r Qb)
    (Polynomial.degree_cyclotomic_pos r Qb hr).ne'
  exact ⟨ξ, (Polynomial.isRoot_cyclotomic_iff_charZero hr).1 hξ⟩

lemma unit_tower {r : ℕ} (hr : r.Prime) : ∃ z : ℕ → Qb, (∀ n, z (n + 1) ^ r = z n) ∧
    ∀ n, IsPrimitiveRoot (z n) (r ^ (n + 1)) := by
  obtain ⟨ξ, hξ⟩ := ex_prim hr.pos
  obtain ⟨z, z0, hz⟩ := ex_tower hr.pos ξ
  refine ⟨z, hz, fun n => ?_⟩
  have e := tower hz 0 n
  rw [zero_add, z0] at e
  have ho : orderOf (z n) = r ^ (n + 1) := by
    have := Fact.mk hr
    refine orderOf_eq_prime_pow (by rw [e]; exact hξ.ne_one hr.one_lt) ?_
    rw [pow_succ, pow_mul, e, hξ.pow_eq_one]
  exact ho ▸ IsPrimitiveRoot.orderOf (z n)

end ModularityOverCMFields.GaloisOnPowerRoots
end
end
section
open scoped NumberField Classical ComplexConjugate
open CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace ModularityOverCMFields.GaloisOnPowerRoots

lemma not_all_z {r : ℕ} (hr : r.Prime) {z : ℕ → Qb} (hp : ∀ n, IsPrimitiveRoot (z n) (r ^ (n + 1))) (K : Fld)
    [FiniteDimensional ℚ K] : ∃ n, z n ∉ K := by
  by_contra! hc
  set n := Module.finrank ℚ K
  have hm := Polynomial.cyclotomic_eq_minpoly_rat (hp n) (by have := hr.pos; positivity)
  have hd : (minpoly ℚ (z n)).natDegree ≤ n := by
    have e : minpoly ℚ (z n) = minpoly ℚ (⟨z n, hc n⟩ : K) :=
      minpoly.algebraMap_eq (algebraMap K Qb).injective ⟨z n, hc n⟩
    rw [e]; exact minpoly.natDegree_le (A := ℚ) (⟨z n, hc n⟩ : K)
  rw [← hm, Polynomial.natDegree_cyclotomic, Nat.totient_prime_pow_succ hr] at hd
  have h1 : n < r ^ n := Nat.lt_pow_self hr.one_lt
  have h2 : 1 ≤ r - 1 := by have := hr.two_le; omega
  have h3 : r ^ n ≤ r ^ n * (r - 1) := Nat.le_mul_of_pos_right _ h2
  omega

lemma not_all_a {r : ℕ} (hr : r.Prime) {a : ℕ → Qb} {q : ℕ} (hq : 1 < q) (h0 : a 0 = q)
    (h : ∀ n, a (n + 1) ^ r = a n) (K : Fld) [FiniteDimensional ℚ K] : ∃ n, a n ∉ K := by
  by_contra! hc
  set D := Module.finrank ℚ K
  have hD : 0 < D := Module.finrank_pos
  have hn := Nat.lt_two_pow_self (n := q ^ D)
  set n := q ^ D
  let y : K := ⟨a n, hc n⟩
  have e1 : y ^ r ^ n = algebraMap ℚ K q := by
    apply Subtype.ext
    simp only [y]
    have := tower h 0 n
    rw [zero_add, h0] at this
    simpa using this
  have e2 : (Algebra.norm ℚ y) ^ r ^ n = (n : ℚ) := by
    rw [← map_pow, e1, Algebra.norm_algebraMap]
    simp [n, D]
  have hr0 : 0 < r ^ n := pow_pos hr.pos n
  have hi : IsIntegral ℤ (Algebra.norm ℚ y) := by
    refine IsIntegral.of_pow (n := r ^ n) hr0 ?_
    have e0 : (n : ℚ) = algebraMap ℤ ℚ (n : ℤ) := by simp
    rw [e2, e0]; exact isIntegral_algebraMap
  obtain ⟨t, ht⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hi
  have e3 : t ^ r ^ n = (n : ℤ) := by
    have : ((t ^ r ^ n : ℤ) : ℚ) = ((n : ℤ) : ℚ) := by
      push_cast; rw [← e2, ← ht]; simp
    exact_mod_cast this
  have n1 : 1 < n := Nat.one_lt_pow hD.ne' hq
  have t2 : 2 ≤ |t| := by
    by_contra! c
    have : |t| = 0 ∨ |t| = 1 := by have := abs_nonneg t; omega
    have e4 : |t| ^ r ^ n = (n : ℤ) := by rw [← abs_pow, e3]; simp
    rcases this with c | c <;> rw [c] at e4
    · rw [zero_pow hr0.ne'] at e4; omega
    · rw [one_pow] at e4; omega
  have e5 : (2 : ℤ) ^ r ^ n ≤ (n : ℤ) := by
    have := pow_le_pow_left₀ (by norm_num) t2 (r ^ n)
    rwa [← abs_pow, e3, Nat.abs_cast] at this
  have e6 : (n : ℤ) < 2 ^ n := by exact_mod_cast hn
  have e7 : (2 : ℤ) ^ n ≤ 2 ^ r ^ n := pow_le_pow_right₀ (by norm_num) (Nat.lt_pow_self hr.one_lt).le
  omega

def IsRootOfUnityAnyOrder (x : Qb) : Prop := ∃ n : ℕ, 0 < n ∧ x ^ n = 1

lemma IsRootOfUnityAnyOrder.inv {x : Qb} (h : IsRootOfUnityAnyOrder x) : IsRootOfUnityAnyOrder x⁻¹ := by
  obtain ⟨n, hn, e⟩ := h; exact ⟨n, hn, by rw [inv_pow, e, inv_one]⟩

lemma IsRootOfUnityAnyOrder.map {x : Qb} (h : IsRootOfUnityAnyOrder x) (g : G) : IsRootOfUnityAnyOrder (g x) := by
  obtain ⟨n, hn, e⟩ := h; exact ⟨n, hn, by rw [← map_pow, e, map_one]⟩

lemma conj_rootOfUnity_eq_inv {ι : Qb →+* ℂ} {c : G} (h : ∀ x, ι (c x) = conj (ι x)) {x : Qb} (hx : IsRootOfUnityAnyOrder x) : c x = x⁻¹ := by
  obtain ⟨n, hn, e⟩ := hx
  apply ι.injective
  have e1 : ι x ^ n = 1 := by rw [← map_pow, e, map_one]
  have e2 : ‖ι x‖ = 1 := Complex.norm_eq_one_of_pow_eq_one e1 hn.ne'
  rw [h, map_inv₀, Complex.inv_eq_conj e2]

lemma app_inv (g : G) (x : Qb) : g (g⁻¹ x) = x := g.apply_symm_apply x

lemma comm_fix {c : G} (hc : ∀ x, IsRootOfUnityAnyOrder x → c x = x⁻¹) (g : G) {x : Qb} (hx : IsRootOfUnityAnyOrder x) :
    (g * (c * g * c⁻¹)⁻¹) x = x := by
  set g' := c * g * c⁻¹
  have hy : IsRootOfUnityAnyOrder (g'⁻¹ x) := hx.map _
  have e1 : ∀ w, IsRootOfUnityAnyOrder w → c⁻¹ w = w⁻¹ := fun w hw => TotallyRealModularity.TwoPowerRootsOfUnity.inv_app c (by rw [hc _ hw.inv, inv_inv])
  have cs : (c * g * c⁻¹) (g'⁻¹ x) = g (g'⁻¹ x) := by
    change c (g (c⁻¹ _)) = _
    rw [e1 _ hy, map_inv₀, hc _ (hy.map g).inv, inv_inv]
  change g (g'⁻¹ x) = x
  rw [← cs]
  exact app_inv g' x

lemma comm_y {c : G} (hc : ∀ x, IsRootOfUnityAnyOrder x → c x = x⁻¹) (g : G) {y : Qb} (hy : c y = y) (hy0 : y ≠ 0)
    (hζ : IsRootOfUnityAnyOrder (g y * y⁻¹)) : (g * (c * g * c⁻¹)⁻¹) y = (g y * y⁻¹) ^ 2 * y := by
  set ζ := g y * y⁻¹
  have gy : g y = ζ * y := by simp [ζ, hy0]
  have e0 : (c * g * c⁻¹)⁻¹ = c * g⁻¹ * c⁻¹ := by group
  have e1 : c⁻¹ y = y := TotallyRealModularity.TwoPowerRootsOfUnity.inv_app c hy
  have e2 : g⁻¹ y = (g⁻¹ ζ)⁻¹ * y := by
    apply g.injective
    rw [app_inv, map_mul, map_inv₀, app_inv, gy, inv_mul_cancel_left₀ (by
      intro h; rw [h, zero_mul] at gy; exact hy0 (g.injective (by rw [gy, map_zero])))]
  have e3 : c ((g⁻¹ ζ)⁻¹ * y) = g⁻¹ ζ * y := by
    rw [map_mul, hy, map_inv₀, hc _ (hζ.map _), inv_inv]
  rw [e0, AlgEquiv.mul_apply, AlgEquiv.mul_apply, AlgEquiv.mul_apply, e1, e2, e3, map_mul, app_inv, gy]
  ring

end ModularityOverCMFields.GaloisOnPowerRoots
end
end
section
open scoped NumberField Classical ComplexConjugate
open CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace ModularityOverCMFields.GaloisOnPowerRoots

lemma pos_step {ι : Qb →+* ℂ} {r : ℕ} (hr : r.Prime) {ξ : Qb} (hξ : IsPrimitiveRoot ξ r) {x : Qb} {t : ℝ}
    (ht : 0 < t) (hx : ι x = t) : ∃ y : Qb, y ^ r = x ∧ ∃ s : ℝ, 0 < s ∧ ι y = s := by
  obtain ⟨y0, hy0⟩ := IsAlgClosed.exists_pow_nat_eq x hr.pos
  set s : ℝ := t ^ (r⁻¹ : ℝ)
  have hs : 0 < s := Real.rpow_pos_of_pos ht _
  have hsr : s ^ r = t := Real.rpow_inv_natCast_pow ht.le hr.ne_zero
  have hs0 : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have e1 : (ι y0 / s) ^ r = 1 := by
    rw [div_pow, ← map_pow, hy0, hx, ← Complex.ofReal_pow, hsr, div_self (by exact_mod_cast ht.ne')]
  have := NeZero.of_pos hr.pos
  obtain ⟨i, -, hi⟩ := (hξ.map_of_injective ι.injective).eq_pow_of_pow_eq_one e1
  have hy00 : ι y0 ≠ 0 := by
    intro h; rw [h, zero_div, zero_pow hr.ne_zero] at e1; exact zero_ne_one e1
  refine ⟨y0 * (ξ ^ i)⁻¹, ?_, s, hs, ?_⟩
  · rw [mul_pow, inv_pow, ← pow_mul, mul_comm i, pow_mul, hξ.pow_eq_one, one_pow, inv_one, mul_one, hy0]
  · rw [map_mul, map_inv₀, map_pow, hi]; field_simp

lemma pos_tower {ι : Qb →+* ℂ} {c : G} (hι : ∀ x, ι (c x) = conj (ι x)) {r : ℕ} (hr : r.Prime) (q : ℕ)
    (hq : 0 < q) : ∃ a : ℕ → Qb, a 0 = q ∧ (∀ n, a (n + 1) ^ r = a n) ∧ ∀ n, c (a n) = a n ∧ a n ≠ 0 := by
  obtain ⟨ξ, hξ⟩ := ex_prim hr.pos
  let S := {x : Qb // ∃ t : ℝ, 0 < t ∧ ι x = t}
  have st : ∀ x : S, ∃ y : S, y.1 ^ r = x.1 := fun ⟨x, t, ht, e⟩ => by
    obtain ⟨y, hy, s, hs, e2⟩ := pos_step (ι := ι) hr hξ ht e
    exact ⟨⟨y, s, hs, e2⟩, hy⟩
  choose f hf using st
  let s0 : S := ⟨q, (q : ℝ), by exact_mod_cast hq, by simp⟩
  let a : ℕ → S := fun n => Nat.rec s0 (fun _ x => f x) n
  refine ⟨fun n => (a n).1, rfl, fun n => hf (a n), fun n => ?_⟩
  obtain ⟨t, ht, e⟩ := (a n).2
  refine ⟨ι.injective (by rw [hι, e, Complex.conj_ofReal]), fun h => ?_⟩
  change (a n).1 = 0 at h
  rw [h, map_zero] at e
  have : t = 0 := by exact_mod_cast e.symm
  exact ht.ne' this

lemma quot_pow (σ : G) (w : Qb) (n : ℕ) : (σ w * w⁻¹) ^ n = σ (w ^ n) * (w ^ n)⁻¹ := by
  rw [mul_pow, map_pow, inv_pow]

lemma isRootOfUnityAnyOrder_of_pow_eq_one {x : Qb} {n : ℕ} (hn : 0 < n) (h : x ^ n = 1) : IsRootOfUnityAnyOrder x := ⟨n, hn, h⟩

end ModularityOverCMFields.GaloisOnPowerRoots
end
end
section
open scoped NumberField Classical ComplexConjugate
open CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace ModularityOverCMFields.GaloisOnPowerRoots

lemma lev_pow {r k : ℕ} {z : ℕ → Qb} (hz : ∀ n, z (n + 1) ^ r = z n)
    (hzp : ∀ n, IsPrimitiveRoot (z n) (r ^ (n + 1))) (hr : 0 < r) {M : Fld} (h2 : ∀ ξ : Qb, ξ ^ (r ^ 2) = 1 → ξ ∈ M)
    {g₀ : G} (hg : g₀ ∈ Gal M) {ε : Qb} (hε : ε ^ r = 1) (h0 : g₀ (z k) = ε * z k) (j : ℕ) :
    (g₀ ^ r ^ j) (z (k + j)) = ε * z (k + j) := by
  induction j with
  | zero => simpa using h0
  | succ j ih =>
    set τ := g₀ ^ r ^ j
    have hτ : τ ∈ Gal M := (Gal M).pow_mem hg _
    set w := z (k + j + 1)
    have hw0 : w ≠ 0 := (hzp _).ne_zero (by positivity)
    set δ := τ w * w⁻¹
    have hδ : δ ^ r = ε := by
      rw [quot_pow, hz, ih, mul_inv_cancel_right₀ ((hzp _).ne_zero (by positivity))]
    have hδM : τ δ = δ := mem_Gal.1 hτ _ (h2 _ (by rw [pow_two, pow_mul, hδ, hε]))
    have e : τ w = δ * w := by simp [δ, hw0]
    rw [pow_succ, pow_mul, ← Nat.add_assoc]
    change (τ ^ r) w = ε * w
    rw [pow_apply_eq_pow_mul hδM e, hδ]

end ModularityOverCMFields.GaloisOnPowerRoots
end
end
section
open scoped NumberField Classical ComplexConjugate
open CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace ModularityOverCMFields.GaloisOnPowerRoots

theorem core_odd (Q r : ℕ) (hQ : 1 < Q) (hr : r.Prime) (ho : r ≠ 2) (N : Fld) [FiniteDimensional ℚ N] :
    ∃ (b : ℕ) (z y : Qb) (σ : G), σ ∈ Gal N ∧ IsPrimitiveRoot z (r ^ (b + 1)) ∧ y ^ r ^ b = Q ∧
      σ (z ^ r) = z ^ r ∧ σ y = y ∧ σ z ≠ z := by
  have hr0 := hr.pos
  obtain ⟨ι, c, hι⟩ := TotallyRealModularity.TwoPowerRootsOfUnity.conj_ex
  have hc : ∀ x, IsRootOfUnityAnyOrder x → c x = x⁻¹ := fun x hx => conj_rootOfUnity_eq_inv hι hx
  obtain ⟨z, hz, hzp⟩ := unit_tower hr
  obtain ⟨a, a0, ha, hca⟩ := pos_tower hι hr Q (by omega)
  have fA : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {z 1}) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (z 1))
  obtain ⟨M, fM, hNM, hM⟩ := exists_normal (N ⊔ IntermediateField.adjoin ℚ {z 1})
  have hz1 : z 1 ∈ M := hNM (le_sup_right (a := N) (IntermediateField.mem_adjoin_simple_self ℚ (z 1)))
  have h2 : ∀ ξ : Qb, ξ ^ (r ^ 2) = 1 → ξ ∈ M := fun ξ hξ => by
    have := NeZero.of_pos (pow_pos hr0 2)
    obtain ⟨i, -, hi⟩ := (hzp 1).eq_pow_of_pow_eq_one hξ
    rw [← hi]; exact pow_mem hz1 i
  have h1 : ∀ ξ : Qb, ξ ^ r = 1 → ξ ∈ M := fun ξ hξ => h2 ξ (by rw [pow_two, pow_mul, hξ, one_pow])
  have hGN : Gal M ≤ Gal N := Gal_anti (le_sup_left.trans hNM)
  have hex := not_all_z hr hzp M
  set k := Nat.find hex
  have hk : z k ∉ M := Nat.find_spec hex
  have hk2 : 2 ≤ k := by
    by_contra hc2
    have : k = 0 ∨ k = 1 := by omega
    rcases this with e | e <;> rw [e] at hk
    · exact hk (h1 _ (by rw [← hz, ← pow_mul, ← pow_two]; exact (hzp 1).pow_eq_one))
    · exact hk hz1
  have hk1 : z (k - 1) ∈ M := not_not.1 (Nat.find_min hex (by omega))
  obtain ⟨g₀, hg₀, hgm⟩ : ∃ g ∈ Gal M, g (z k) ≠ z k := by
    by_contra! c2; exact hk (mem_of_fixed c2)
  have hzk : (z k) ^ r = z (k - 1) := by
    have := hz (k - 1); rwa [show k - 1 + 1 = k by omega] at this
  have hzk0 : z k ≠ 0 := (hzp k).ne_zero (by positivity)
  obtain ⟨hε1, -, hε3⟩ := ratio (fun ξ hξ => mem_Gal.1 hg₀ _ (h1 ξ hξ)) hzk0
    (by rw [hzk]; exact mem_Gal.1 hg₀ _ hk1)
  set ε := g₀ (z k) * (z k)⁻¹
  have hε : ε ≠ 1 := fun h => hgm (by rw [hε3, h, one_mul])
  have hexa := not_all_a hr hQ a0 ha M
  set W := Nat.find hexa
  have hW : a W ∉ M := Nat.find_spec hexa
  have hW0 : W ≠ 0 := fun e => hW (by rw [e, a0]; exact M.natCast_mem Q)
  obtain ⟨V, hV⟩ : ∃ V, W = V + 1 := ⟨W - 1, by omega⟩
  have hVM : a V ∈ M := not_not.1 (Nat.find_min hexa (by omega))
  rw [hV] at hW
  obtain ⟨g₁, hg₁, hgn⟩ : ∃ g ∈ Gal M, g (a (V + 1)) ≠ a (V + 1) := by
    by_contra! c2; exact hW (mem_of_fixed c2)
  set u := g₁ * (c * g₁ * c⁻¹)⁻¹
  have huM : u ∈ Gal M := (Gal M).mul_mem hg₁ ((Gal M).inv_mem (hM c g₁ hg₁))
  have hu : ∀ x, IsRootOfUnityAnyOrder x → u x = x := fun x hx => comm_fix hc g₁ hx
  obtain ⟨hζ1, -, hζ3⟩ := ratio (fun ξ hξ => mem_Gal.1 hg₁ _ (h1 ξ hξ)) (hca _).2
    (by rw [ha]; exact mem_Gal.1 hg₁ _ hVM)
  set ζ := g₁ (a (V + 1)) * (a (V + 1))⁻¹
  have hζ : ζ ≠ 1 := fun h => hgn (by rw [hζ3, h, one_mul])
  have hζ2 : ζ ^ 2 ≠ 1 := by
    intro h
    have := Fact.mk hr
    have hor : orderOf ζ = r := orderOf_eq_prime hζ1 hζ
    have : r ∣ 2 := hor ▸ orderOf_dvd_of_pow_eq_one h
    exact ho ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 this)
  have hum : u (a (V + 1)) ≠ a (V + 1) := by
    rw [comm_y hc g₁ (hca _).1 (hca _).2 (isRootOfUnityAnyOrder_of_pow_eq_one hr0 hζ1)]
    intro h
    exact hζ2 (mul_right_cancel₀ (hca _).2 (h.trans (one_mul _).symm))
  set b := k + V with hb
  set y := a b
  have hy0 : y ≠ 0 := (hca b).2
  have hyQ : y ^ r ^ b = Q := by have := tower ha 0 b; rwa [zero_add, a0] at this
  set τ := g₀ ^ r ^ V
  have hτM : τ ∈ Gal M := (Gal M).pow_mem hg₀ _
  have hτz : τ (z b) = ε * z b := lev_pow hz hzp hr0 h2 hg₀ hε1 hε3 V
  have hyV : y ^ r ^ k = a V := by have := tower ha V k; rwa [show V + k = b by omega] at this
  have hyW : y ^ r ^ (k - 1) = a (V + 1) := by
    have := tower ha (V + 1) (k - 1); rwa [show V + 1 + (k - 1) = b by omega] at this
  set ε' := u y * y⁻¹
  have e1 : ε' ^ r ^ k = 1 := by rw [quot_pow, hyV, mem_Gal.1 huM _ hVM, mul_inv_cancel₀ (hca V).2]
  have e2 : ¬ ε' ^ r ^ (k - 1) = 1 := by
    rw [quot_pow, hyW]; intro h; exact hum ((mul_inv_eq_one₀ (hca _).2).1 h)
  have hp : IsPrimitiveRoot ε' (r ^ k) := by
    have := Fact.mk hr
    have ho : orderOf ε' = r ^ (k - 1 + 1) := orderOf_eq_prime_pow e2 (by rwa [show k - 1 + 1 = k by omega])
    rw [show k - 1 + 1 = k by omega] at ho
    exact ho ▸ IsPrimitiveRoot.orderOf ε'
  set ξ := τ y * y⁻¹
  have e3 : ξ ^ r ^ k = 1 := by rw [quot_pow, hyV, mem_Gal.1 hτM _ hVM, mul_inv_cancel₀ (hca V).2]
  have := NeZero.of_pos (pow_pos hr0 k)
  obtain ⟨i, hi, hi'⟩ := hp.eq_pow_of_pow_eq_one e3
  have hRu' : IsRootOfUnityAnyOrder ε' := isRootOfUnityAnyOrder_of_pow_eq_one (pow_pos hr0 k) e1
  have hRuξ : IsRootOfUnityAnyOrder ξ := isRootOfUnityAnyOrder_of_pow_eq_one (pow_pos hr0 k) e3
  have huy : u y = ε' * y := by simp [ε', hy0]
  have hτy : τ y = ξ * y := by simp [ξ, hy0]
  have hzb : IsRootOfUnityAnyOrder (z b) := isRootOfUnityAnyOrder_of_pow_eq_one (pow_pos hr0 _) (hzp b).pow_eq_one
  have hzbr : IsRootOfUnityAnyOrder (z b ^ r) := isRootOfUnityAnyOrder_of_pow_eq_one (pow_pos hr0 _) (by rw [← pow_mul, mul_comm, pow_mul, (hzp b).pow_eq_one, one_pow])
  have hεu : IsRootOfUnityAnyOrder ε := isRootOfUnityAnyOrder_of_pow_eq_one hr0 hε1
  refine ⟨b, z b, y, u ^ (r ^ k - i) * τ, hGN ((Gal M).mul_mem ((Gal M).pow_mem huM _) hτM), hzp b, hyQ,
    ?_, ?_, ?_⟩
  · rw [AlgEquiv.mul_apply, map_pow τ, hτz, mul_pow, hε1, one_mul, fix_pow (hu _ hzbr)]
  · rw [AlgEquiv.mul_apply, hτy, map_mul, fix_pow (hu _ hRuξ), pow_apply_eq_pow_mul (hu _ hRu') huy, ← mul_assoc, ← hi',
      ← pow_add, Nat.add_sub_cancel' hi.le, e1, one_mul]
  · rw [AlgEquiv.mul_apply, hτz, map_mul, fix_pow (hu _ hεu), fix_pow (hu _ hzb)]
    intro h; exact hε (mul_right_cancel₀ ((hzp b).ne_zero (by positivity)) (h.trans (one_mul _).symm))

end ModularityOverCMFields.GaloisOnPowerRoots
end
end
section
open scoped NumberField Classical ComplexConjugate
open CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace ModularityOverCMFields.GaloisOnPowerRoots

theorem core_any (Q r : ℕ) (hQ : 1 < Q) (hr : r.Prime) (N : Fld) [FiniteDimensional ℚ N] :
    ∃ (b : ℕ) (z y : Qb) (σ : G), σ ∈ Gal N ∧ IsPrimitiveRoot z (r ^ (b + 1)) ∧ y ^ r ^ b = Q ∧
      σ (z ^ r) = z ^ r ∧ σ y = y ∧ σ z ≠ z := by
  by_cases ho : r = 2
  · subst ho
    obtain ⟨b, z, a, σ, hσ, e1, e2, e3, e4⟩ := TotallyRealModularity.TwoPowerRootsOfUnity.core Q hQ N inferInstance
    have ne : (-1 : Qb) ≠ 1 := by norm_num
    have ho : orderOf z = 2 ^ (b + 1) := orderOf_eq_prime_pow (p := 2) (by rw [e1]; exact ne)
      (by rw [pow_succ, pow_mul, e1]; norm_num)
    have hz0 : z ≠ 0 := fun h => by rw [h, zero_pow (by positivity)] at e1; norm_num at e1
    refine ⟨b, z, a, σ, hσ, ho ▸ IsPrimitiveRoot.orderOf z, e2, by rw [map_pow, e3, neg_sq], e4, ?_⟩
    rw [e3]; intro h
    exact hz0 (by linear_combination (-(1 : Qb) / 2) * h)
  · exact core_odd Q r hQ hr ho N

def AdjoinPairField (z y : Qb) : Fld := IntermediateField.adjoin ℚ {z} ⊔ IntermediateField.adjoin ℚ {y}

lemma fdF (z y : Qb) : FiniteDimensional ℚ (AdjoinPairField z y) := by
  have := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := ℚ) z)
  have := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := ℚ) y)
  unfold AdjoinPairField; infer_instance

lemma left_mem_adjoinPairField (z y : Qb) : z ∈ AdjoinPairField z y := le_sup_left (b := IntermediateField.adjoin ℚ {y})
  (IntermediateField.mem_adjoin_simple_self ℚ z)

lemma right_mem_adjoinPairField (z y : Qb) : y ∈ AdjoinPairField z y := le_sup_right (a := IntermediateField.adjoin ℚ {z})
  (IntermediateField.mem_adjoin_simple_self ℚ y)

end ModularityOverCMFields.GaloisOnPowerRoots
end
end
section
open scoped NumberField Classical ComplexConjugate
open CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace ModularityOverCMFields.Z
open ModularityOverCMFields.GaloisOnPowerRoots

theorem kg : KummerTwoPrimes := by
  intro Q r₁ r₂ N hQ hr₁ hr₂ fN
  by_cases he : r₁ = r₂
  · subst he
    obtain ⟨b, z, y, σ, hσ, h1, h2, h3, h4, h5⟩ := core_any Q r₁ hQ hr₁ N
    exact ⟨σ, AdjoinPairField z y, hσ, fdF z y, ⟨b, z, y, h1, h2, h3, h4, h5, left_mem_adjoinPairField z y, right_mem_adjoinPairField z y⟩,
      ⟨b, z, y, h1, h2, h3, h4, h5, left_mem_adjoinPairField z y, right_mem_adjoinPairField z y⟩⟩
  have h1p := hr₁.pos
  have h2p := hr₂.pos
  have fc := fd_cyc (n := r₁ * r₂) (Nat.mul_pos h1p h2p)
  set N₁ := N ⊔ cyc (r₁ * r₂)
  obtain ⟨b₁, z₁, y₁, σ₁, hσ₁, p₁, q₁, c₁, d₁, m₁⟩ := core_any Q r₁ hQ hr₁ N₁
  have := fdF z₁ y₁
  obtain ⟨b₂, z₂, y₂, σ₂, hσ₂, p₂, q₂, c₂, d₂, m₂⟩ := core_any Q r₂ hQ hr₂ (N₁ ⊔ AdjoinPairField z₁ y₁)
  have hσ₂' := mem_Gal_sup.1 hσ₂
  have hN₁ : ∀ {g : G}, g ∈ Gal N₁ → g ∈ Gal N ∧ ∀ ξ : Qb, ξ ^ (r₁ * r₂) = 1 → g ξ = ξ :=
    fun hg => ⟨(mem_Gal_sup.1 hg).1, mem_Gal_cyc.1 (mem_Gal_sup.1 hg).2⟩
  have μ1 : ∀ {g : G}, g ∈ Gal N₁ → ∀ ξ : Qb, ξ ^ r₁ = 1 → g ξ = ξ :=
    fun hg ξ hξ => (hN₁ hg).2 ξ (by rw [pow_mul, hξ, one_pow])
  have μ2 : ∀ {g : G}, g ∈ Gal N₁ → ∀ ξ : Qb, ξ ^ r₂ = 1 → g ξ = ξ :=
    fun hg ξ hξ => (hN₁ hg).2 ξ (by rw [mul_comm, pow_mul, hξ, one_pow])
  set e := r₂ ^ (b₂ + 1)
  have f1 : (σ₁ ^ e) z₂ = z₂ := lift (b₂ + 1) (μ2 hσ₁) (by rw [p₂.pow_eq_one, map_one])
  have f2 : (σ₁ ^ e) y₂ = y₂ := by
    have := lift b₂ (μ2 hσ₁) (w := y₂) (by rw [q₂, map_natCast])
    rw [show e = r₂ ^ b₂ * r₂ from pow_succ r₂ b₂, pow_mul]; exact fix_pow this _
  have hF : ∀ x ∈ AdjoinPairField z₁ y₁, σ₂ x = x := fun x hx => mem_Gal.1 hσ₂'.2 x hx
  have hz₂ : z₂ ≠ 0 := p₂.ne_zero (by positivity)
  obtain ⟨δ1, -, δ3⟩ := ratio (μ2 hσ₂'.1) hz₂ c₂
  set δ := σ₂ z₂ * z₂⁻¹
  have hδ : δ ≠ 1 := fun h => m₂ (by rw [δ3, h, one_mul])
  have := fdF z₂ y₂
  refine ⟨σ₁ ^ e * σ₂, AdjoinPairField z₁ y₁ ⊔ AdjoinPairField z₂ y₂,
    (Gal N).mul_mem ((Gal N).pow_mem (hN₁ hσ₁).1 _) (hN₁ hσ₂'.1).1, inferInstance,
    ⟨b₁, z₁, y₁, p₁, q₁, ?_, ?_, ?_, ?_, ?_⟩, ⟨b₂, z₂, y₂, p₂, q₂, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [AlgEquiv.mul_apply, hF _ (pow_mem (left_mem_adjoinPairField z₁ y₁) _), fix_pow c₁]
  · rw [AlgEquiv.mul_apply, hF _ (right_mem_adjoinPairField z₁ y₁), fix_pow d₁]
  · rw [AlgEquiv.mul_apply, hF _ (left_mem_adjoinPairField z₁ y₁)]
    exact mv_pow hr₁ (μ1 hσ₁) c₁ m₁
      (fun h => he ((Nat.prime_dvd_prime_iff_eq hr₁ hr₂).1 (hr₁.dvd_of_dvd_pow h)))
  · exact le_sup_left (b := AdjoinPairField z₂ y₂) (left_mem_adjoinPairField z₁ y₁)
  · exact le_sup_left (b := AdjoinPairField z₂ y₂) (right_mem_adjoinPairField z₁ y₁)
  · rw [AlgEquiv.mul_apply, c₂, map_pow, f1]
  · rw [AlgEquiv.mul_apply, d₂, f2]
  · rw [AlgEquiv.mul_apply, δ3, map_mul, fix_pow (μ2 hσ₁ δ δ1), f1]
    intro h; exact hδ (mul_right_cancel₀ hz₂ (h.trans (one_mul _).symm))
  · exact le_sup_right (a := AdjoinPairField z₁ y₁) (left_mem_adjoinPairField z₂ y₂)
  · exact le_sup_right (a := AdjoinPairField z₁ y₁) (right_mem_adjoinPairField z₂ y₂)

theorem kummerTwoPowerRootMoved_holds : KummerTwoPowerRootMoved := by
  intro Q N hQ fN
  obtain ⟨ι, c, hι⟩ := TotallyRealModularity.TwoPowerRootsOfUnity.conj_ex
  obtain ⟨a, a0, ha, hr⟩ := TotallyRealModularity.TwoPowerRootsOfUnity.pos_roots ι Q hQ
  have hc : ∀ x, TotallyRealModularity.TwoPowerRootsOfUnity.IsTwoPowerRootOfUnity x → c x = x⁻¹ := fun x hx => TotallyRealModularity.TwoPowerRootsOfUnity.complexConj_rootOfUnity_eq_inv hι hx
  have hca : ∀ n, c (a n) = a n := fun n => by
    obtain ⟨r, -, e⟩ := hr n
    apply ι.injective
    rw [hι, e, Complex.conj_ofReal]
  obtain ⟨M, fM, hNM, hM⟩ := exists_normal N
  obtain ⟨n, hn⟩ := TotallyRealModularity.TwoPowerRootsOfUnity.not_all_a hQ a0 ha M
  obtain ⟨g₁, hg₁, hgn⟩ : ∃ g ∈ Gal M, g (a n) ≠ a n := by
    by_contra! c2; exact hn (mem_of_fixed c2)
  obtain ⟨u, huM, hu, hum⟩ := TotallyRealModularity.TwoPowerRootsOfUnity.moved hc hQ a0 ha hca hM hg₁ hgn
  exact ⟨n + 1, a (n + 1), u, Gal_anti hNM huM, by rw [TotallyRealModularity.TwoPowerRootsOfUnity.pow_tower ha, a0], hum,
    fun b z hz => hu z ⟨b, hz⟩⟩

end ModularityOverCMFields.Z

end
end
