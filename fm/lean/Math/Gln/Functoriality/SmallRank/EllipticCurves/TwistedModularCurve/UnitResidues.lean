import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.LocalPointsDefs
import Gln.Functoriality.SmallRank.Curves.DiagonalCurves.PlacesAndInertia
import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.Completions
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial
open EllipticTateModule (IsValuationRingOf)
noncomputable section
namespace TotallyRealModularity.P.H
variable {l : ℕ} {O : ValuationSubring Qb} {P : Ideal Zb}

theorem valuation_integer_le_one_of_centered (hO : IsValuationRingOf O P) (x : Zb) : O.valuation (x : Qb) ≤ 1 :=
  (ValuationSubring.valuation_le_one_iff O _).2 (hO x).1

theorem valuation_prime_lt_one_of_Ctr (hO : IsValuationRingOf O P) (hl : (l : Zb) ∈ P) : O.valuation (l : Qb) < 1 := by
  have := ((hO (l : Zb)).2.1 hl)
  simpa using this

theorem nat_one (hO : IsValuationRingOf O P) (hP : P.IsMaximal) (hp : l.Prime) (hl : (l : Zb) ∈ P) {c : ℕ} (hc : ¬ l ∣ c) :
    O.valuation (c : Qb) = 1 := by
  have h1 : O.valuation (c : Qb) ≤ 1 := by simp
  refine le_antisymm h1 (not_lt.1 fun h => ?_)
  have hcP : (c : Zb) ∈ P := (hO (c : Zb)).2.2 (by simpa using h)
  obtain ⟨a, b, e⟩ := Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hp).2 hc)
  have e' : (a : Zb) * (l : Zb) + (b : Zb) * (c : Zb) = 1 := by exact_mod_cast congrArg (Int.cast (R := Zb)) e
  exact hP.ne_top ((Ideal.eq_top_iff_one _).2 (e' ▸ P.add_mem (P.mul_mem_left _ hl) (P.mul_mem_left _ hcP)))

theorem low (hO : IsValuationRingOf O P) (hP : P.IsMaximal) (hp : l.Prime) (hl : (l : Zb) ∈ P) {z : Qb} (hz : z ≠ 0) :
    ∃ e : ℕ, O.valuation (l : Qb) ^ e ≤ O.valuation z := by
  have alg : IsAlgebraic ℤ z := (IsFractionRing.isAlgebraic_iff ℤ ℚ Qb).2 (Algebra.IsAlgebraic.isAlgebraic z)
  obtain ⟨c, c0, hc⟩ := alg.exists_integral_multiple
  let x : Zb := ⟨c • z, hc⟩
  have x0 : x ≠ 0 := fun h => by
    have : c • z = 0 := congrArg (fun t : Zb => (t : Qb)) h
    rw [zsmul_eq_mul, mul_eq_zero] at this
    exact this.elim (fun h => c0 (by exact_mod_cast h)) hz
  have hx : IsIntegral ℤ x := Algebra.IsIntegral.isIntegral x
  have := Ideal.comap_ne_bot_of_integral_mem (I := Ideal.span {x}) x0 (Ideal.mem_span_singleton_self x) hx
  obtain ⟨a, ha, a0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot this
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.1 (Ideal.mem_comap.1 ha)
  have n0 : a.natAbs ≠ 0 := Int.natAbs_ne_zero.2 a0
  obtain ⟨e, m, hm, hn⟩ := Nat.exists_eq_pow_mul_and_not_dvd n0 l hp.ne_one
  refine ⟨e, ?_⟩
  have hv : O.valuation (a : Qb) = O.valuation (l : Qb) ^ e := by
    have : O.valuation (a : Qb) = O.valuation (a.natAbs : Qb) := by
      rcases Int.natAbs_eq a with h | h
      · conv_lhs => rw [h]
        simp
      · conv_lhs => rw [h]
        simp [Valuation.map_neg]
    rw [this, hn]
    push_cast
    rw [map_mul, map_pow, nat_one hO hP hp hl hm, mul_one]
  have hq : (a : Qb) = (w : Qb) * (c * z) := by
    have h2 : ((w * x : Zb) : Qb) = ((algebraMap ℤ Zb a : Zb) : Qb) := congrArg _ hw
    have h3 : ((w * x : Zb) : Qb) = (w : Qb) * (c • z) := rfl
    rw [h3, eq_intCast, zsmul_eq_mul] at h2
    rw [h2]; simp
  have hc1 : O.valuation (c : Qb) ≤ 1 := by simp
  rw [← hv, hq, map_mul, map_mul]
  calc _ ≤ 1 * (1 * O.valuation z) := by gcongr; exact valuation_integer_le_one_of_centered hO w
    _ = _ := by simp

theorem eq_of_zpow_eq_zpow_of_lt_one₂ {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {L : Γ} (h0 : L ≠ 0) (h1 : L < 1) {a b : ℤ}
    (h : L ^ a = L ^ b) : a = b := by
  have key : ∀ n : ℕ, 0 < n → L ^ n ≠ 1 := fun n hn => (pow_lt_one₀ zero_le h1 hn.ne').ne
  by_contra hne
  rcases lt_or_gt_of_ne hne with c | c
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 c.le)
    refine key n (by omega) ?_
    rw [← zpow_natCast, ← hn, zpow_sub₀ h0, h, div_self (zpow_ne_zero _ h0)]
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 c.le)
    refine key n (by omega) ?_
    rw [← zpow_natCast, ← hn, zpow_sub₀ h0, h, div_self (zpow_ne_zero _ h0)]

theorem exists_valuation_eq_zpow_of_inertia_fixed (hO : IsValuationRingOf O P) (hP : P.IsMaximal) (hp : l.Prime) (hl : (l : Zb) ∈ P)
    (hU : ∀ z : Qb, (∀ g ∈ Ine P, g z = z) → O.valuation z < 1 → O.valuation z ≤ O.valuation (l : Qb))
    {z : Qb} (hz : z ≠ 0) (hf : ∀ g ∈ Ine P, g z = z) : ∃ k : ℤ, O.valuation z = O.valuation (l : Qb) ^ k := by
  set v := O.valuation
  set L := v (l : Qb) with hL
  have L1 : L < 1 := valuation_prime_lt_one_of_Ctr hO hl
  have l0 : (l : Qb) ≠ 0 := by exact_mod_cast hp.ne_zero
  have L0 : L ≠ 0 := (Valuation.ne_zero_iff _).2 l0
  obtain ⟨e, he⟩ := low hO hP hp hl hz
  obtain ⟨f, hf'⟩ := low hO hP hp hl (inv_ne_zero hz)
  have anti : ∀ a b : ℤ, a ≤ b → L ^ b ≤ L ^ a := fun a b h => by
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 h) |>.imp fun n hn => (sub_eq_iff_eq_add'.1 hn)
    rw [zpow_add₀ L0, zpow_natCast]
    exact mul_le_of_le_one_right' (pow_le_one₀ zero_le L1.le)
  have strict : ∀ a : ℤ, L ^ (a + 1) < L ^ a := fun a => by
    rw [zpow_add₀ L0, zpow_one]
    simpa using mul_lt_mul_of_pos_left L1 (zero_lt_iff.2 (zpow_ne_zero a L0))
  obtain ⟨k, hk, hmax⟩ := Int.exists_greatest_of_bdd (P := fun k : ℤ => v z ≤ L ^ k)
    ⟨e, fun k hk => by
      by_contra c
      have : L ^ k ≤ L ^ ((e : ℤ) + 1) := anti _ _ (by omega)
      have := (hk.trans this).trans_lt (strict e)
      rw [zpow_natCast] at this
      exact absurd he (not_le.2 this)⟩
    ⟨-(f : ℤ), by
      rw [map_inv₀] at hf'
      rw [zpow_neg, zpow_natCast]
      exact (le_inv_comm₀ (zero_lt_iff.2 (pow_ne_zero _ L0)) (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hz))).1 hf'⟩
  refine ⟨k, le_antisymm hk (not_lt.1 fun c => ?_)⟩
  have lk : ((l : Qb) ^ k) ≠ 0 := zpow_ne_zero _ l0
  have vk : v ((l : Qb) ^ k) = L ^ k := map_zpow₀ v _ k
  have hw : v (z / (l : Qb) ^ k) < 1 := by
    rw [map_div₀, vk]
    exact (div_lt_one₀ (zero_lt_iff.2 (zpow_ne_zero _ L0))).2 c
  have := hU (z / (l : Qb) ^ k) (fun g hg => by simp [hf g hg]) hw
  rw [map_div₀, vk, div_le_iff₀ (zero_lt_iff.2 (zpow_ne_zero _ L0)), ← zpow_one_add₀ L0, add_comm] at this
  have := hmax (k + 1) this
  omega

theorem res_pow (hp : l.Prime) (hl : O.valuation (l : Qb) < 1) {z : Qb} (hz : O.valuation z = 1) :
    ∃ n : ℕ, 0 < n ∧ ¬ l ∣ n ∧ O.valuation (z ^ n - 1) < 1 := by
  have : Fact l.Prime := ⟨hp⟩
  let κ := IsLocalRing.ResidueField O
  let res : O →+* κ := IsLocalRing.residue O
  have memO : ∀ {x : Qb}, O.valuation x ≤ 1 → x ∈ O := fun h => (ValuationSubring.valuation_le_one_iff O _).1 h
  have res0 : ∀ x : O, res x = 0 ↔ O.valuation (x : Qb) < 1 := fun x => by
    rw [← ValuationSubring.valuation_lt_one_iff O x]
    exact IsLocalRing.residue_eq_zero_iff x
  let zO : O := ⟨z, memO hz.le⟩
  let zb : κ := res zO
  have : CharP κ l := (CharP.charP_iff_prime_eq_zero hp).2 (by
    have := (res0 (l : O)).2 (by simpa using hl)
    simpa using this)
  let : Algebra (ZMod l) κ := ZMod.algebra κ l
  have alg : IsAlgebraic ℤ z := (IsFractionRing.isAlgebraic_iff ℤ ℚ Qb).2 (Algebra.IsAlgebraic.isAlgebraic z)
  obtain ⟨p, p0, pz⟩ := alg
  set f := p.primPart with hf
  have fz : f.eval₂ (Int.castRingHom Qb) z = 0 := by
    have e : p.eval₂ (Int.castRingHom Qb) z = 0 := by
      rw [aeval_def, show algebraMap ℤ Qb = Int.castRingHom Qb from RingHom.ext_int _ _] at pz; exact pz
    rw [p.eq_C_content_mul_primPart, eval₂_mul, eval₂_C, mul_eq_zero] at e
    refine e.resolve_left fun h => ?_
    have : p.content = 0 := by simpa using h
    exact p0 (content_eq_zero_iff.1 this)
  have e0 : f.eval₂ (Int.castRingHom O) zO = 0 := by
    apply Subtype.val_injective
    have := hom_eval₂ f (Int.castRingHom O) O.subtype zO
    rw [show O.subtype.comp (Int.castRingHom O) = Int.castRingHom Qb from RingHom.ext_int _ _] at this
    exact this.trans fz
  have e1 : f.eval₂ (Int.castRingHom κ) zb = 0 := by
    have := hom_eval₂ f (Int.castRingHom O) res zO
    rw [show res.comp (Int.castRingHom O) = Int.castRingHom κ from RingHom.ext_int _ _, e0, map_zero] at this
    exact this.symm
  have f0 : f.map (Int.castRingHom (ZMod l)) ≠ 0 := fun h => by
    have dv : C (l : ℤ) ∣ f := (C_dvd_iff_dvd_coeff _ _).2 fun i => by
      have := congrArg (fun q => q.coeff i) h
      simp only [coeff_map, coeff_zero, eq_intCast] at this
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 this
    have := p.isPrimitive_primPart _ dv
    exact hp.ne_one (by simpa using Int.isUnit_iff_natAbs_eq.1 this)
  have ialg : IsAlgebraic (ZMod l) zb := ⟨_, f0, by
    rw [aeval_def, eval₂_map, show (algebraMap (ZMod l) κ).comp (Int.castRingHom (ZMod l)) = Int.castRingHom κ from
      RingHom.ext_int _ _]
    exact e1⟩
  let E := IntermediateField.adjoin (ZMod l) {zb}
  have : FiniteDimensional (ZMod l) E := IntermediateField.adjoin.finiteDimensional ialg.isIntegral
  have : Finite E := Module.finite_of_finite (ZMod l)
  let : Fintype E := Fintype.ofFinite E
  let x : E := ⟨zb, IntermediateField.mem_adjoin_simple_self _ _⟩
  have x0 : x ≠ 0 := fun h => by
    have h' : zb = 0 := congrArg Subtype.val h
    have := (res0 zO).1 h'
    exact absurd hz this.ne
  have hx := FiniteField.pow_card_sub_one_eq_one x x0
  have : CharP E l := charP_of_injective_algebraMap (algebraMap (ZMod l) E).injective l
  obtain ⟨m, -, hc⟩ := FiniteField.card E l
  have mpos : 0 < (m : ℕ) := m.pos
  have big : 1 < l ^ (m : ℕ) := Nat.one_lt_pow mpos.ne' hp.one_lt
  refine ⟨Fintype.card E - 1, by omega, ?_, ?_⟩
  · intro d
    rw [hc] at d
    have d2 : l ∣ l ^ (m : ℕ) := dvd_pow_self _ mpos.ne'
    have := (Nat.dvd_sub_iff_right big.le d2).1 d
    exact hp.one_lt.ne' (Nat.dvd_one.1 this)
  · have h1 : zb ^ (Fintype.card E - 1) = 1 := congrArg Subtype.val hx
    have h2 : res (zO ^ (Fintype.card E - 1) - 1) = 0 := by rw [map_sub, map_pow, map_one]; exact sub_eq_zero.2 h1
    simpa using (res0 _).1 h2
end TotallyRealModularity.P.H
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial
open EllipticTateModule (IsValuationRingOf)
noncomputable section
namespace TotallyRealModularity.P.H

def rs (N : Fld) (g : G) : N →ₐ[ℚ] Qb := (g : Qb →ₐ[ℚ] Qb).comp N.val

theorem h90 {H : Subgroup G} {N : Fld} (hN : FiniteDimensional ℚ N) {c : G → Qb} (c0 : ∀ h ∈ H, c h ≠ 0)
    (hc : ∀ g ∈ H, ∀ h ∈ H, c (g * h) = c g * g (c h)) (hk : ∀ g ∈ H ⊓ Gal N, c g = 1) :
    ∃ y : Qb, y ≠ 0 ∧ ∀ h ∈ H, h y = c h * y := by
  have wd : ∀ g₁ ∈ H, ∀ g₂ ∈ H, rs N g₁ = rs N g₂ → c g₁ = c g₂ := fun g₁ h₁ g₂ h₂ e => by
    have k : g₁⁻¹ * g₂ ∈ H ⊓ Gal N := Subgroup.mem_inf.2 ⟨mul_mem (inv_mem h₁) h₂, mem_Gal.2 fun x hx => by
      have : g₁ x = g₂ x := DFunLike.congr_fun e (⟨x, hx⟩ : N)
      show g₁⁻¹ (g₂ x) = x
      rw [← this]; exact g₁.symm_apply_apply x⟩
    have := hc g₁ h₁ _ (Subgroup.mem_inf.1 k).1
    rw [mul_inv_cancel_left, hk _ k, map_one, mul_one] at this
    exact this.symm
  let S : Finset (N →ₐ[ℚ] Qb) := (Set.toFinite {f | ∃ g ∈ H, rs N g = f}).toFinset
  have memS : ∀ f, f ∈ S ↔ ∃ g ∈ H, rs N g = f := fun f => by simp [S]
  let pk : (N →ₐ[ℚ] Qb) → G := fun f => if h : ∃ g ∈ H, rs N g = f then h.choose else 1
  have pkH : ∀ f ∈ S, pk f ∈ H ∧ rs N (pk f) = f := fun f hf => by
    have h := (memS f).1 hf
    simp only [pk, dif_pos h]
    exact h.choose_spec
  let C : (N →ₐ[ℚ] Qb) → Qb := fun f => c (pk f)
  let Y : N → Qb := fun x => ∑ f ∈ S, C f * f x
  have li := (linearIndependent_monoidHom N Qb).comp (fun f : N →ₐ[ℚ] Qb => (f : N →* Qb)) fun a b e =>
    AlgHom.ext fun x => DFunLike.congr_fun e x
  have one : rs N 1 ∈ S := (memS _).2 ⟨1, one_mem _, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, Y x ≠ 0 := by
    by_contra hall
    push Not at hall
    have := linearIndependent_iff'.1 li S C (funext fun x => by
      simpa [Finset.sum_apply] using hall x) _ one
    exact c0 _ (pkH _ one).1 this
  refine ⟨(Y x)⁻¹, inv_ne_zero hx, fun h hh => ?_⟩
  have hY : h (Y x) = (c h)⁻¹ * Y x := by
    have T : ∀ f ∈ S, (h : Qb →ₐ[ℚ] Qb).comp f ∈ S := fun f hf => (memS _).2
      ⟨h * pk f, mul_mem hh (pkH f hf).1, by
        conv_rhs => rw [← (pkH f hf).2]
        rfl⟩
    have T' : ∀ f ∈ S, ((h⁻¹ : G) : Qb →ₐ[ℚ] Qb).comp f ∈ S := fun f hf => (memS _).2
      ⟨h⁻¹ * pk f, mul_mem (inv_mem hh) (pkH f hf).1, by
        conv_rhs => rw [← (pkH f hf).2]
        rfl⟩
    simp only [Y, map_sum, Finset.mul_sum]
    refine Finset.sum_nbij' (fun f => (h : Qb →ₐ[ℚ] Qb).comp f) (fun f => ((h⁻¹ : G) : Qb →ₐ[ℚ] Qb).comp f) T T'
      (fun f _ => AlgHom.ext fun x => h.symm_apply_apply _) (fun f _ => AlgHom.ext fun x => h.apply_symm_apply _) ?_
    intro f hf
    have e : C ((h : Qb →ₐ[ℚ] Qb).comp f) = c h * h (C f) := by
      rw [← hc h hh _ (pkH f hf).1]
      refine wd _ (pkH _ (T f hf)).1 _ (mul_mem hh (pkH f hf).1) ?_
      rw [(pkH _ (T f hf)).2]
      conv_lhs => rw [← (pkH f hf).2]
      rfl
    rw [e, mul_assoc, inv_mul_cancel_left₀ (c0 h hh), map_mul]
    rfl
  rw [map_inv₀, hY, mul_inv, inv_inv]

section z
variable {l : ℕ} [Fact l.Prime] {ζ : Qb}

def zp (ζ : Qb) (a : ZMod l) : Qb := ζ ^ a.val

theorem zmodPow_natCast (h : ζ ^ l = 1) (n : ℕ) : zp ζ (n : ZMod l) = ζ ^ n := by
  rw [zp, ZMod.val_natCast, ← pow_eq_pow_mod _ h]

theorem zmodPow_add (h : ζ ^ l = 1) (a b : ZMod l) : zp ζ (a + b) = zp ζ a * zp ζ b := by
  rw [← ZMod.natCast_zmod_val a, ← ZMod.natCast_zmod_val b, ← Nat.cast_add, zmodPow_natCast h, zmodPow_natCast h, zmodPow_natCast h, pow_add]

theorem zmodPow_mul₂ (h : ζ ^ l = 1) (a b : ZMod l) : zp ζ (a * b) = zp ζ a ^ b.val := by
  conv_lhs => rw [← ZMod.natCast_zmod_val a, ← ZMod.natCast_zmod_val b, ← Nat.cast_mul, zmodPow_natCast h]
  rw [zp, pow_mul]

theorem zp_natCast_mul_eq_pow (h : ζ ^ l = 1) (a : ZMod l) (n : ℕ) : zp ζ ((n : ZMod l) * a) = zp ζ a ^ n := by
  conv_lhs => rw [← ZMod.natCast_zmod_val a, ← Nat.cast_mul, zmodPow_natCast h]
  rw [zp, ← pow_mul, mul_comm]

theorem zmodPow_zero : zp ζ (0 : ZMod l) = 1 := by simp [zp]

omit [Fact l.Prime] in
theorem zmodPow_pow_eq_one (h : ζ ^ l = 1) (a : ZMod l) : zp ζ a ^ l = 1 := by
  rw [zp, ← pow_mul, mul_comm, pow_mul, h, one_pow]

theorem zmodPow_ne_zero (h : ζ ^ l = 1) (a : ZMod l) : zp ζ a ≠ 0 := fun e => by
  have := zmodPow_pow_eq_one h a
  rw [e, zero_pow (Fact.out : l.Prime).ne_zero] at this
  exact zero_ne_one this

theorem act_z (g : G) (h : ζ ^ l = 1) : g ζ = zp ζ (eb l g) := by
  have hs : g ζ = _ := cyclotomicCharacter.spec l (L := Qb) (n := 1) g.toRingEquiv ζ (by simpa using h)
  rw [hs, zp, pow_eq_pow_mod _ h, pow_eq_pow_mod (eb l g).val h]
  congr 1
  have e : (((cyclotomicCharacter Qb l g.toRingEquiv).val.toZModPow 1).val : ZMod l) = eb l g := by
    show _ = PadicInt.toZMod (cyclotomicCharacter Qb l g.toRingEquiv).val
    rw [← MoretBaillyTheory.WeierstrassNormalFormTorsion.val_toZModPow_one]
  rw [← e, ZMod.val_natCast]
  simp

theorem galois_zmodPow_eq_modCyclotomic_mul (g : G) (h : ζ ^ l = 1) (a : ZMod l) : g (zp ζ a) = zp ζ (eb l g * a) := by
  rw [zmodPow_mul₂ h, ← act_z g h, zp, map_pow]
end z
end TotallyRealModularity.P.H
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial
open EllipticTateModule (IsValuationRingOf)
noncomputable section
namespace TotallyRealModularity.P.H
variable {l : ℕ} [Fact l.Prime] {O : ValuationSubring Qb} {P : Ideal Zb} {H : Subgroup G} {b : G → ZMod l} {ζ : Qb}

theorem fix_z (hζ : ζ ^ l = 1) {ψ : G} {t s : ZMod l}
    (hn : ∀ h ∈ H, ψ⁻¹ * h * ψ ∈ H ∧ eb l ψ * b (ψ⁻¹ * h * ψ) = t * b h + (1 - eb l h) * s)
    {y : Qb} (y0 : y ≠ 0) (hy : ∀ h ∈ H, h y = zp ζ (b h) * y) :
    ∃ z : Qb, z ≠ 0 ∧ (∀ h ∈ H, h z = z) ∧ ψ (y ^ l) = z ^ l * (y ^ l) ^ t.val := by
  have py : ψ y ≠ 0 := (map_ne_zero ψ).2 y0
  have yt : y ^ t.val ≠ 0 := pow_ne_zero _ y0
  refine ⟨ψ y * zp ζ s / y ^ t.val, div_ne_zero (mul_ne_zero py (zmodPow_ne_zero hζ s)) yt, fun h hh => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := hn h hh
    have e1 : h (ψ y) = zp ζ (t * b h + (1 - eb l h) * s) * ψ y := by
      have : h (ψ y) = ψ ((ψ⁻¹ * h * ψ) y) := by
        show (h * ψ) y = (ψ * (ψ⁻¹ * h * ψ)) y
        congr 1; group
      rw [this, hy _ h1, map_mul, galois_zmodPow_eq_modCyclotomic_mul _ hζ, h2]
    have e2 : zp ζ (t * b h + (1 - eb l h) * s) * zp ζ (eb l h * s) = zp ζ (b h * t) * zp ζ s := by
      rw [← zmodPow_add hζ, ← zmodPow_add hζ]; congr 1; ring
    rw [map_div₀, map_mul, map_pow, e1, hy h hh, galois_zmodPow_eq_modCyclotomic_mul _ hζ, mul_pow, ← zmodPow_mul₂ hζ,
      mul_right_comm, e2, mul_right_comm, mul_assoc, mul_div_mul_left _ _ (zmodPow_ne_zero hζ _)]
  · rw [div_pow, mul_pow, ← pow_mul, mul_comm t.val, pow_mul, zmodPow_pow_eq_one hζ, mul_one, ← pow_mul,
      div_mul_cancel₀ _ (pow_ne_zero _ y0), map_pow]

theorem div_l (hO : IsValuationRingOf O P) (hP : P.IsMaximal) (hl : (l : Zb) ∈ P) (HI : Ine P ≤ H)
    (hU : ∀ z : Qb, (∀ g ∈ Ine P, g z = z) → O.valuation z < 1 → O.valuation z ≤ O.valuation (l : Qb))
    (hζ : ζ ^ l = 1) {ψ : G} (hψ : ∀ z, O.valuation (ψ z) = O.valuation z) {t s : ZMod l} (t1 : t ≠ 1)
    (hn : ∀ h ∈ H, ψ⁻¹ * h * ψ ∈ H ∧ eb l ψ * b (ψ⁻¹ * h * ψ) = t * b h + (1 - eb l h) * s)
    {y : Qb} (y0 : y ≠ 0) (hy : ∀ h ∈ H, h y = zp ζ (b h) * y) :
    ∃ m : ℤ, O.valuation (y ^ l) = O.valuation (l : Qb) ^ (m * l) := by
  have hp : l.Prime := Fact.out
  obtain ⟨z, z0, hz, e⟩ := fix_z hζ hn y0 hy
  have hu : ∀ g ∈ Ine P, g (y ^ l) = y ^ l := fun g hg => by
    rw [map_pow, hy g (HI hg), mul_pow, zmodPow_pow_eq_one hζ, one_mul]
  obtain ⟨a, ha⟩ := exists_valuation_eq_zpow_of_inertia_fixed hO hP hp hl hU (pow_ne_zero l y0) hu
  obtain ⟨k, hk⟩ := exists_valuation_eq_zpow_of_inertia_fixed hO hP hp hl hU z0 fun g hg => hz g (HI hg)
  have L1 := valuation_prime_lt_one_of_Ctr hO hl
  have L0 : O.valuation (l : Qb) ≠ 0 := (Valuation.ne_zero_iff _).2 (by exact_mod_cast hp.ne_zero)
  have e1 := hψ (y ^ l)
  rw [e, map_mul, map_pow, map_pow, hk, ha, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul,
    ← zpow_add₀ L0] at e1
  have e2 := eq_of_zpow_eq_zpow_of_lt_one₂ L0 L1 e1
  have e3 : (a : ZMod l) * (1 - t) = 0 := by
    have := congrArg (Int.cast (R := ZMod l)) e2
    push_cast at this
    simp only [ZMod.natCast_val, ZMod.cast_id', id, CharP.cast_eq_zero, mul_zero, zero_add] at this
    rw [mul_sub, mul_one, sub_eq_zero]
    exact this.symm
  have e4 : (a : ZMod l) = 0 := (mul_eq_zero.1 e3).resolve_right fun h => t1 (sub_eq_zero.1 h).symm
  obtain ⟨m, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd a l).1 e4
  exact ⟨m, by rw [ha, mul_comm]⟩

theorem core (hO : IsValuationRingOf O P) (hP : P.IsMaximal) (hl : (l : Zb) ∈ P) (HI : Ine P ≤ H)
    (hU : ∀ z : Qb, (∀ g ∈ Ine P, g z = z) → O.valuation z < 1 → O.valuation z ≤ O.valuation (l : Qb))
    (hζ : ζ ^ l = 1) {N : Fld} (hN : FiniteDimensional ℚ N) (hb : ∀ g ∈ H, ∀ h ∈ H, b (g * h) = b g + eb l g * b h)
    (hk : ∀ g ∈ H ⊓ Gal N, b g = 0) {ψ : G} (hψ : ∀ z, O.valuation (ψ z) = O.valuation z) {t s : ZMod l} (t1 : t ≠ 1)
    (hn : ∀ h ∈ H, ψ⁻¹ * h * ψ ∈ H ∧ eb l ψ * b (ψ⁻¹ * h * ψ) = t * b h + (1 - eb l h) * s) :
    ∃ (n : ℕ) (y : Qb), ¬ l ∣ n ∧ (∀ h ∈ H, h y = zp ζ ((n : ZMod l) * b h) * y) ∧ O.valuation ((y ^ l - 1) / l) ≤ 1 := by
  have hp : l.Prime := Fact.out
  obtain ⟨y₁, y0, hy⟩ := h90 (c := fun g => zp ζ (b g)) (H := H) hN (fun h _ => zmodPow_ne_zero hζ _)
    (fun g hg h hh => by rw [hb g hg h hh, zmodPow_add hζ, galois_zmodPow_eq_modCyclotomic_mul g hζ])
    (fun g hg => by simp only [hk g hg, zmodPow_zero])
  obtain ⟨m, hm⟩ := div_l hO hP hl HI hU hζ hψ t1 hn y0 hy
  have l0 : (l : Qb) ≠ 0 := by exact_mod_cast hp.ne_zero
  have L1 := valuation_prime_lt_one_of_Ctr hO hl
  have L0 : O.valuation (l : Qb) ≠ 0 := (Valuation.ne_zero_iff _).2 l0
  set y₂ := y₁ / (l : Qb) ^ m with hy₂
  have lm : (l : Qb) ^ m ≠ 0 := zpow_ne_zero _ l0
  have y20 : y₂ ≠ 0 := div_ne_zero y0 lm
  have hy2 : ∀ h ∈ H, h y₂ = zp ζ (b h) * y₂ := fun h hh => by
    rw [hy₂, map_div₀, hy h hh, map_zpow₀, map_natCast, mul_div_assoc]
  have v2 : O.valuation (y₂ ^ l) = 1 := by
    rw [hy₂, div_pow, map_div₀, hm, map_pow, map_zpow₀, ← zpow_natCast, ← zpow_mul]
    exact div_self (zpow_ne_zero _ L0)
  obtain ⟨n, n0, nl, hv⟩ := res_pow hp L1 v2
  refine ⟨n, y₂ ^ n, nl, fun h hh => ?_, ?_⟩
  · rw [map_pow, hy2 h hh, mul_pow, zp_natCast_mul_eq_pow hζ]
  · have e : (y₂ ^ n) ^ l = (y₂ ^ l) ^ n := pow_right_comm _ _ _
    have hf : ∀ g ∈ Ine P, g ((y₂ ^ l) ^ n - 1) = (y₂ ^ l) ^ n - 1 := fun g hg => by
      rw [map_sub, map_pow, map_pow, hy2 g (HI hg), mul_pow, zmodPow_pow_eq_one hζ, one_mul, map_one]
    rw [e, map_div₀]
    exact (div_le_one₀ (zero_lt_iff.2 L0)).2 (hU _ hf hv)
end TotallyRealModularity.P.H
end
end
