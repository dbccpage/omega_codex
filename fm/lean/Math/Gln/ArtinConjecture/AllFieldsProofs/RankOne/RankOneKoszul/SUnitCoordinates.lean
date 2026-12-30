import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.RankOneChains.WangSequence
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.RankOneKoszulBockstein
open ArtinAllFields.Zeta.RankOneChains.Wang

theorem pow_mod_of {M : Type} [Monoid M] {x : M} {N : ℕ} (hN : x ^ N = 1) (n : ℕ) : x ^ (n % N) = x ^ n := by
  conv_rhs => rw [← Nat.mod_add_div n N, pow_add, pow_mul, hN, one_pow, mul_one]

section Geom
variable {R : Type} [CommRing R]

def pw {N : ℕ} (x : Rˣ) (k : ZMod N) : Rˣ := x ^ k.val
def gs {N : ℕ} (x : R) (k : ZMod N) : R := ∑ i ∈ Finset.range k.val, x ^ i

variable {N : ℕ} [NeZero N] {x : Rˣ} (hN : x ^ N = 1) (hS : ∑ i ∈ Finset.range N, (x : R) ^ i = 0)
include hN

theorem zmodPow_add₂ (k l : ZMod N) : pw x (k + l) = pw x k * pw x l := by
  simp only [pw, ZMod.val_add, pow_mod_of hN, pow_add]

omit hN in
theorem zmodPow_zero₂ : pw x (0 : ZMod N) = 1 := by simp [pw]

theorem zmodPow_neg (k : ZMod N) : pw x (-k) = (pw x k)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← zmodPow_add₂ hN, neg_add_cancel, zmodPow_zero₂])

omit hN in
theorem sub_one_mul_geometricSum (k : ZMod N) : ((x : R) - 1) * gs (x : R) k = ((pw x k : Rˣ) : R) - 1 := by
  rw [mul_comm, gs, geom_sum_mul, pw, Units.val_pow_eq_pow_val]

include hS

theorem sum_mul_zero (m : ℕ) : ∑ i ∈ Finset.range (N * m), (x : R) ^ i = 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, zero_add]
    have : ∀ i, (x : R) ^ (N * m + i) = (x : R) ^ i := fun i => by
      rw [pow_add, pow_mul, ← Units.val_pow_eq_pow_val, hN, Units.val_one, one_pow, one_mul]
    simp only [this, hS]

theorem sum_mod (n : ℕ) : ∑ i ∈ Finset.range (n % N), (x : R) ^ i = ∑ i ∈ Finset.range n, (x : R) ^ i := by
  conv_rhs => rw [← Nat.mod_add_div n N, Finset.sum_range_add]
  have : ∑ i ∈ Finset.range (N * (n / N)), (x : R) ^ (n % N + i) = 0 := by
    simp only [pow_add, ← Finset.mul_sum, sum_mul_zero hN hS, mul_zero]
  rw [this, add_zero]

theorem geometricSum_zmod_add (k l : ZMod N) : gs (x : R) (k + l) = gs (x : R) k + ((pw x k : Rˣ) : R) * gs (x : R) l := by
  simp only [gs, pw, ZMod.val_add, sum_mod hN hS, Finset.sum_range_add, pow_add, Units.val_pow_eq_pow_val, Finset.mul_sum]

end Geom

section Letters
variable {R I ι : Type} [CommRing R] {N : ℕ} [NeZero N]

def k0 (X : ι → Rˣ) (n : ι → I → ZMod N) (a : ι) (v : I) : R := ((pw (X a) (-(n a v)) : Rˣ) : R)
def k1 (X : ι → Rˣ) (n : ι → I → ZMod N) (a : ι) (v w : I) : R := ((pw (X a) (-(n a v)) : Rˣ) : R) * gs (X a : R) (n a v - n a w)

variable (X : ι → Rˣ) (n : ι → I → ZMod N) (hN : ∀ a, X a ^ N = 1) (hS : ∀ a, ∑ i ∈ Finset.range N, (X a : R) ^ i = 0)
include hN

theorem k0_d (a : ι) (v w : I) : k0 X n a w - k0 X n a v = ((X a : R) - 1) * k1 X n a v w := by
  simp only [k0, k1]
  rw [mul_left_comm, sub_one_mul_geometricSum, mul_sub, mul_one, ← Units.val_mul, ← zmodPow_add₂ (hN a)]
  congr 3; ring

include hS in
theorem k1_cocycle (a : ι) (u v w : I) : k1 X n a v w - k1 X n a u w + k1 X n a u v = 0 := by
  simp only [k1]
  have e : n a u - n a w = (n a u - n a v) + (n a v - n a w) := by ring
  rw [e, geometricSum_zmod_add (hN a) (hS a)]
  have h2 : ((pw (X a) (-n a u) : Rˣ) : R) * ((pw (X a) (n a u - n a v) : Rˣ) : R) = ((pw (X a) (-n a v) : Rˣ) : R) := by
    rw [← Units.val_mul, ← zmodPow_add₂ (hN a)]; congr 2; ring
  linear_combination (-(gs (X a : R) (n a v - n a w))) * h2

theorem k0_act {U : Type} (act : U → I → I) (ν : ι → U → ZMod N) (h : ∀ a u v, n a (act u v) = ν a u + n a v) (a : ι) (u : U) (v : I) :
    k0 X n a (act u v) * ((pw (X a) (ν a u) : Rˣ) : R) = k0 X n a v := by
  simp only [k0, h, ← Units.val_mul, ← zmodPow_add₂ (hN a)]
  congr 3; ring

theorem k1_act {U : Type} (act : U → I → I) (ν : ι → U → ZMod N) (h : ∀ a u v, n a (act u v) = ν a u + n a v) (a : ι) (u : U) (v w : I) :
    k1 X n a (act u v) (act u w) * ((pw (X a) (ν a u) : Rˣ) : R) = k1 X n a v w := by
  simp only [k1, h]
  have e1 : ν a u + n a v - (ν a u + n a w) = n a v - n a w := by ring
  have e2 : ((pw (X a) (-(ν a u + n a v)) : Rˣ) : R) * ((pw (X a) (ν a u) : Rˣ) : R) = ((pw (X a) (-n a v) : Rˣ) : R) := by
    rw [← Units.val_mul, ← zmodPow_add₂ (hN a)]; congr 2; ring
  rw [e1, mul_right_comm, e2]

end Letters

section Coords
variable {G R : Type} [CommGroup G] [CommRing R] {r q p : ℕ} [Fact p.Prime] [NeZero q]

theorem coords_unique (w : Fin r → G) (free : ∀ a (n : ℤ), w a ^ n ∈ Subgroup.closure (w '' {a}ᶜ) → n = 0)
    {c c' : Fin r → ℤ} (h : ∏ a, w a ^ c a = ∏ a, w a ^ c' a) : c = c' := by
  funext a
  have ha := free a (c a - c' a) (by
    have e : w a ^ (c a - c' a) = ∏ b ∈ Finset.univ.erase a, w b ^ (c' b - c b) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a), ← Finset.mul_prod_erase _ (fun b => w b ^ c' b) (Finset.mem_univ a)] at h
      have h1 := eq_mul_inv_of_mul_eq h
      rw [Finset.prod_congr rfl (fun b _ => zpow_sub (w b) (c' b) (c b)), Finset.prod_mul_distrib, Finset.prod_inv_distrib, zpow_sub, h1,
        mul_assoc (w a ^ c' a), mul_inv_cancel_comm]
    rw [e]
    exact Subgroup.prod_mem _ fun b hb => zpow_mem (Subgroup.subset_closure (Set.mem_image_of_mem w (show b ∈ ({a}ᶜ : Set (Fin r)) by simpa using Finset.ne_of_mem_erase hb))) _)
  omega

theorem zpow_congr {M : Type} [Group M] {x : M} {N : ℕ} (hN : x ^ N = 1) {a b : ℤ} (h : (a : ZMod N) = b) : x ^ a = x ^ b := by
  have hN' : x ^ (N : ℤ) = 1 := by rw [zpow_natCast, hN]
  rw [ZMod.intCast_eq_intCast_iff'] at h
  rw [zpow_eq_zpow_emod a hN', zpow_eq_zpow_emod b hN', h]

theorem exists_nu (U : Subgroup G) (τ0 : G →* Multiplicative (ZMod q)) (u0 : G) (hu0 : u0 ∈ U) (τu0 : (τ0 u0).toAdd = 1)
    (u0q : u0 ^ q = 1) (w : Fin r → G) (t : Fin r → G →* Multiplicative (ZMod p))
    (hd : IsDual (U ⊓ τ0.ker) w t) (t0 : ∀ a, t a u0 = 1)
    (χ : G →* Rˣ) (e : ℕ) (he : ∀ g, χ g ^ p ^ e = 1) (hχ0 : χ u0 = 1) (hnil : IsNilpotent (p : R)) :
    ∃ (N : ℕ) (_ : NeZero N) (hpN : p ∣ N) (ν : Fin r → G → ZMod N),
      (∀ a, χ (w a) ^ N = 1) ∧ (∀ a, ∑ i ∈ Finset.range N, ((χ (w a) : Rˣ) : R) ^ i = 0) ∧
      (∀ a, ∀ y ∈ U, ∀ z ∈ U, ν a (y * z) = ν a y + ν a z) ∧
      (∀ y ∈ U, χ y = ∏ a, pw (χ (w a)) (ν a y)) ∧
      (∀ a, ∀ y ∈ U, ZMod.castHom hpN (ZMod p) (ν a y) = (t a y).toAdd) := by
  have hp := (Fact.out : p.Prime)
  set V := U ⊓ τ0.ker with hV
  set H := Subgroup.closure (Set.range w) with hH
  set m := H.relIndex V with hm
  have mp : ((m : ℕ) : ZMod p) ≠ 0 := hd.index
  have cop : Nat.Coprime m p := Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).2 fun h => mp ((ZMod.natCast_eq_zero_iff m p).2 h))
  have pm : ∀ y ∈ V, y ^ m ∈ H := by
    intro y hy
    have := Subgroup.normal_of_isMulCommutative (H.subgroupOf V)
    have := Subgroup.pow_index_mem (H.subgroupOf V) (⟨y, hy⟩ : V)
    rw [Subgroup.mem_subgroupOf] at this
    have h2 : y ^ (H.subgroupOf V).index ∈ H := by simpa using this
    exact h2
  have ex : ∀ y ∈ V, ∃ c : Fin r → ℤ, y ^ m = ∏ a, w a ^ c a := fun y hy => Subgroup.mem_closure_range_iff_of_fintype.1 (pm y hy)
  let y' : G → G := fun y => y * (u0 ^ (τ0 y).toAdd.val)⁻¹
  have y'V : ∀ y ∈ U, y' y ∈ V := by
    intro y hy
    refine Subgroup.mem_inf.2 ⟨U.mul_mem hy (U.inv_mem (U.pow_mem hu0 _)), MonoidHom.mem_ker.2 ?_⟩
    rw [map_mul, map_inv, map_pow]
    apply Multiplicative.toAdd.injective
    simp [τu0, ZMod.natCast_zmod_val]
  have y'mul : ∀ y z, y' (y * z) = y' y * y' z := by
    intro y z
    simp only [y', map_mul, toAdd_mul, ZMod.val_add, pow_mod_of u0q, pow_add, mul_inv]
    exact mul_mul_mul_comm _ _ _ _
  choose! c hc using fun y (hy : y ∈ U) => ex (y' y) (y'V y hy)
  have cadd : ∀ y ∈ U, ∀ z ∈ U, c (y * z) = c y + c z := by
    intro y hy z hz
    apply coords_unique w hd.free
    rw [← hc _ (U.mul_mem hy hz), y'mul, mul_pow, hc y hy, hc z hz, ← Finset.prod_mul_distrib]
    simp [zpow_add]
  obtain ⟨j, hj⟩ := hnil
  set N := p ^ e * p ^ (j + 1) with hNdef
  have Npos : NeZero N := ⟨mul_ne_zero (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hp.ne_zero)⟩
  have hpN : p ∣ N := Dvd.dvd.mul_left (dvd_pow_self p (Nat.succ_ne_zero j)) _
  have cN : Nat.Coprime m N := Nat.Coprime.mul_right (Nat.Coprime.pow_right _ cop) (Nat.Coprime.pow_right _ cop)
  let ν : Fin r → G → ZMod N := fun a y => (c y a : ZMod N) * ((m : ZMod N))⁻¹
  have minv : (m : ZMod N) * (m : ZMod N)⁻¹ = 1 := ZMod.coe_mul_inv_eq_one m cN
  have xN : ∀ g, χ g ^ N = 1 := fun g => by rw [hNdef, pow_mul, he, one_pow]
  have gsum : ∀ g, ∑ i ∈ Finset.range N, ((χ g : Rˣ) : R) ^ i = 0 := by
    intro g
    have h1 : ∀ k, ∑ i ∈ Finset.range (p ^ e * k), ((χ g : Rˣ) : R) ^ i = (k : R) * ∑ i ∈ Finset.range (p ^ e), ((χ g : Rˣ) : R) ^ i := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.mul_succ, Finset.sum_range_add, ih]
        have : ∀ i, ((χ g : Rˣ) : R) ^ (p ^ e * k + i) = ((χ g : Rˣ) : R) ^ i := fun i => by
          rw [pow_add, pow_mul, ← Units.val_pow_eq_pow_val, he, Units.val_one, one_pow, one_mul]
        simp only [this]; push_cast; ring
    rw [hNdef, h1]
    simp [Nat.cast_pow, pow_succ, hj]
  refine ⟨N, Npos, hpN, ν, fun a => xN _, fun a => gsum _, ?_, ?_, ?_⟩
  · intro a y hy z hz
    simp only [ν, cadd y hy z hz, Pi.add_apply, Int.cast_add, add_mul]
  · intro y hy
    have ey : χ y = χ (y' y) := by simp [y', hχ0]
    rw [ey]
    set P := ∏ a, pw (χ (w a)) (ν a y) with hP
    have D1 : (χ (y' y) * P⁻¹) ^ (p ^ e) = 1 := by
      rw [mul_pow, inv_pow, he, one_mul, inv_eq_one, hP, ← Finset.prod_pow]
      refine Finset.prod_eq_one fun a _ => ?_
      simp only [pw]; rw [← pow_mul, mul_comm, pow_mul, he, one_pow]
    have D2 : (χ (y' y) * P⁻¹) ^ m = 1 := by
      rw [mul_pow, inv_pow, mul_inv_eq_one, ← map_pow, hc y hy, map_prod, hP, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun a _ => ?_
      rw [map_zpow]; simp only [pw]; rw [← pow_mul, ← zpow_natCast]
      apply zpow_congr (xN (w a))
      push_cast
      simp only [ν, ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀] 
      rw [mul_comm ((m : ZMod N))⁻¹, minv, mul_one]
    have D := pow_gcd_eq_one.2 ⟨D2, D1⟩
    rw [Nat.Coprime.pow_right e cop, pow_one, mul_inv_eq_one] at D
    exact D
  · intro a y hy
    have ty : t a y = t a (y' y) := by simp [y', t0]
    have key : (m : ZMod p) * (t a (y' y)).toAdd = (c y a : ZMod p) := by
      have := congrArg (fun g => (t a g).toAdd) (hc y hy)
      simp only [map_pow, toAdd_pow, map_prod, map_zpow, toAdd_prod, toAdd_zpow, nsmul_eq_mul, zsmul_eq_mul] at this
      rw [this, Finset.sum_eq_single a]
      · rw [hd.one a, mul_one]
      · intro b _ hb; rw [hd.zero a b (Ne.symm hb), toAdd_one, mul_zero]
      · simp
    rw [ty]
    have mne : (m : ZMod p) ≠ 0 := mp
    have cm : ZMod.castHom hpN (ZMod p) ((m : ZMod N))⁻¹ = ((m : ZMod p))⁻¹ := by
      apply eq_inv_of_mul_eq_one_right
      rw [← map_natCast (ZMod.castHom hpN (ZMod p)) m, ← map_mul, minv, map_one]
    simp only [ν, map_mul, map_intCast, cm]
    rw [← key]; field_simp

theorem exists_frame {I : Type} [MulAction G I] (U : Subgroup G) (g : I → G) (hg : ∀ (γ : G) v, g (γ • v) = γ * g v) :
    ∃ π : I → G, (∀ v, π v ∈ U) ∧ ∀ u ∈ U, ∀ v, π (u • v) = u * π v := by
  refine ⟨fun v => g v * ((g v : G ⧸ U).out)⁻¹, fun v => ?_, fun u hu v => ?_⟩
  · obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul U (g v)
    simp only [hh, mul_inv_rev, mul_comm (h : G)⁻¹, ← mul_assoc, mul_inv_cancel, one_mul]
    exact U.inv_mem h.2
  · have : ((g (u • v) : G) : G ⧸ U) = (g v : G ⧸ U) := by
      rw [hg, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff u).2 hu, one_mul]
    simp only [hg] at this ⊢
    rw [this, mul_assoc]

end Coords

end ArtinAllFieldsProofs.RankOneKoszulBockstein
