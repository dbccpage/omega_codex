import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.LimitFields.Group
noncomputable section
namespace ArtinSoluble
open Filter Topology

def Qb.toC : Qb →+* ℂ := (IsAlgClosed.lift : Qb →ₐ[ℚ] ℂ).toRingHom

def Qb.zeta (n : ℕ) : Qb := Function.invFun Qb.toC (Complex.exp (2 * Real.pi * Complex.I / n))

def Qb.root (p : ℕ) [hp : Fact p.Prime] (a : Qb) : ℕ → Qb
  | 0 => a
  | n + 1 => (IsAlgClosed.exists_pow_nat_eq (Qb.root p a n) hp.out.pos).choose

def Qb.kummer (p : ℕ) [Fact p.Prime] (ℓ : ℕ) (g : GQ) : ℤ_[p] :=
  Classical.epsilon fun a : ℤ_[p] => ∀ n,
    g (Qb.root p ℓ n) = Qb.zeta (p ^ n) ^ (PadicInt.toZModPow n a).val * Qb.root p ℓ n

def Qb.conj : GQ := Classical.epsilon fun c : GQ => ∀ x, Qb.toC (c x) = starRingEnd ℂ (Qb.toC x)

namespace Qb
open PadicInt

theorem toComplex_conj (x : Qb) : toC (Qb.conj x) = starRingEnd ℂ (toC x) :=
  Classical.epsilon_spec (FrobeniusInertiaGalois₂.exists_conj toC) x

theorem toComplex_zeta (n : ℕ) [NeZero n] : toC (zeta n) = Complex.exp (2 * Real.pi * Complex.I / n) := by
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb n
  obtain ⟨i, -, hi⟩ := (hz.map_of_injective toC.injective).eq_pow_of_pow_eq_one
    (Complex.isPrimitiveRoot_exp n (NeZero.ne n)).pow_eq_one
  exact Function.invFun_eq ⟨z ^ i, by rw [map_pow, hi]⟩

theorem zeta_prim (n : ℕ) [NeZero n] : IsPrimitiveRoot (zeta n) n :=
  .of_map_of_injective (f := toC) (by rw [toComplex_zeta]; exact Complex.isPrimitiveRoot_exp n (NeZero.ne n))
    toC.injective

theorem zeta_mul_pow (n k : ℕ) [NeZero n] [NeZero k] : zeta (n * k) ^ k = zeta n := by
  apply toC.injective
  have : (k : ℂ) ≠ 0 := NeZero.ne _
  rw [map_pow, toComplex_zeta, toComplex_zeta, ← Complex.exp_nat_mul]
  congr 1; push_cast; field_simp

theorem zeta_pow_eq_iff (n : ℕ) [NeZero n] {a b : ℕ} : zeta n ^ a = zeta n ^ b ↔ (a : ZMod n) = b := by
  rw [((zeta_prim n).isOfFinOrder (NeZero.ne n)).pow_eq_pow_iff_modEq, ← (zeta_prim n).eq_orderOf,
    ZMod.natCast_eq_natCast_iff]

theorem exists_zeta_mul {n : ℕ} [NeZero n] {x y : Qb} (h : y ^ n = x ^ n) : ∃ k : ℕ, y = zeta n ^ k * x := by
  by_cases hx : x = 0
  · exact ⟨0, by simpa [hx, NeZero.ne n] using h⟩
  obtain ⟨i, -, hi⟩ := (zeta_prim n).eq_pow_of_pow_eq_one (ξ := y / x)
    (by rw [div_pow, h, div_self (pow_ne_zero _ hx)])
  exact ⟨i, by rw [hi, div_mul_cancel₀ _ hx]⟩

variable {p : ℕ} [hp : Fact p.Prime] {ℓ : ℕ}

theorem root_succ_pow (a : Qb) (n : ℕ) : root p a (n + 1) ^ p = root p a n :=
  (IsAlgClosed.exists_pow_nat_eq (root p a n) hp.out.pos).choose_spec

theorem root_pow (a : Qb) (n : ℕ) : root p a n ^ p ^ n = a := by
  induction n with
  | zero => simp [root]
  | succ n ih => rw [pow_succ', pow_mul, root_succ_pow, ih]

theorem root_ne_zero (h : ℓ ≠ 0) (n : ℕ) : root p ℓ n ≠ 0 :=
  ne_zero_pow (NeZero.ne (p ^ n)) (by rw [root_pow]; exact_mod_cast h)

theorem isLocallyConstant_toZModPow (n : ℕ) : IsLocallyConstant (toZModPow (p := p) n) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have : (0 : ℝ) < (p : ℝ) ^ (-n : ℤ) := zpow_pos (by exact_mod_cast hp.out.pos) _
  filter_upwards [Metric.closedBall_mem_nhds x this] with y hy
  rwa [← RingHom.sub_mem_ker_iff, ker_toZModPow, ← norm_le_pow_iff_mem_span_pow, ← dist_eq_norm]

theorem kummer_spec (ℓ : ℕ) (g : GQ) (n : ℕ) :
    g (root p ℓ n) = zeta (p ^ n) ^ (toZModPow n (kummer p ℓ g)).val * root p ℓ n := by
  let C : ℕ → Set ℤ_[p] := fun n => {a | g (root p ℓ n) = zeta (p ^ n) ^ (toZModPow n a).val * root p ℓ n}
  have hC : ∀ n, IsClosed (C n) := fun n =>
    ⟨isLocallyConstant_toZModPow n {b | g (root p ℓ n) = zeta (p ^ n) ^ b.val * root p ℓ n}ᶜ⟩
  have := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C ?_ ?_ (hC 0).isCompact hC
  · exact Classical.epsilon_spec (Set.nonempty_iInter.1 this) n
  · intro n a ha
    have := congrArg (· ^ p) ha
    have e : zeta (p ^ (n + 1)) ^ p = zeta (p ^ n) := zeta_mul_pow (p ^ n) p
    simp only [← map_pow, mul_pow, root_succ_pow] at this
    rw [pow_right_comm, e] at this
    refine this.trans (congrArg (· * _) ((zeta_pow_eq_iff _).2 ?_))
    simp
  · intro n
    obtain ⟨k, hk⟩ := exists_zeta_mul (n := p ^ n) (x := root p ℓ n) (y := g (root p ℓ n))
      (by rw [← map_pow, root_pow, map_natCast])
    exact ⟨k, hk.trans (congrArg (· * _) ((zeta_pow_eq_iff _).2 (by simp)))⟩

theorem toZModPow_kummer (h : ℓ ≠ 0) {g : GQ} {n k : ℕ} :
    toZModPow n (kummer p ℓ g) = k ↔ g (root p ℓ n) = zeta (p ^ n) ^ k * root p ℓ n := by
  rw [kummer_spec, mul_left_inj' (root_ne_zero h n), zeta_pow_eq_iff]; simp

theorem kummer_mul (h : ℓ ≠ 0) (a b : GQ) :
    kummer p ℓ (a * b) = kummer p ℓ a + cyclotomicCharacter Qb p a.toRingEquiv * kummer p ℓ b := by
  refine ext_of_toZModPow.1 fun n => ((toZModPow_kummer h (k := (toZModPow n (kummer p ℓ a)).val +
    (toZModPow n (cyclotomicCharacter Qb p a.toRingEquiv).val).val * (toZModPow n (kummer p ℓ b)).val)).2 ?_).trans
    (by simp)
  have e : a (zeta (p ^ n)) = _ := cyclotomicCharacter.spec p a.toRingEquiv _ (zeta_prim (p ^ n)).pow_eq_one
  rw [AlgEquiv.mul_apply, kummer_spec, map_mul, map_pow, kummer_spec, e]; ring

theorem index_stabilizer_le {n : ℕ} [NeZero n] {x : Qb} (h : x ^ n = ℓ) :
    (MulAction.stabilizer GQ x).index ≤ n := by
  classical
  rw [MulAction.index_stabilizer]
  refine (Set.ncard_le_ncard (t := ((Polynomial.nthRoots n (ℓ : Qb)).toFinset : Set Qb)) ?_).trans ?_
  · rintro _ ⟨g, rfl⟩
    simp [Polynomial.mem_nthRoots (NeZero.pos n), ← map_pow, h]
  · rw [Set.ncard_coe_finset]; exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)

theorem apply_eq_of_mem_I {v : QPlace} {g : GQ} (hg : g ∈ v.I) {n : ℕ} [NeZero n] {x : Qb} (h : x ^ n = ℓ)
    (hn : ¬ v.char ∣ n) (hl : ¬ v.char ∣ ℓ) : g x = x := by
  let y : AlgebraicIntegers₃ := ⟨x, IsIntegral.of_pow (NeZero.pos n) (by rw [h]; exact (ℓ : AlgebraicIntegers₃).2)⟩
  have hy : y ^ n = ℓ := Subtype.ext h
  rw [← v.natCast_mem_iff] at hn hl
  have := FrobeniusInertiaGalois₂.kummer_eq hn (y := y) (y' := g • y)
    (fun h => hl (hy ▸ Ideal.pow_mem_of_mem _ h _ (NeZero.pos n)))
    (by rw [← smul_pow', hy]; exact map_natCast (MulSemiringAction.toRingHom GQ AlgebraicIntegers₃ g) ℓ) (hg y)
  exact congrArg Subtype.val this

variable (p) in
def kummerSeq (ℓ : ℕ → ℕ) (hℓ : ∀ m, (ℓ m).Prime) (n : ℕ) : GaloisSeq p where
  U m := MulAction.stabilizer GQ (zeta (p ^ n)) ⊓ MulAction.stabilizer GQ (root p (ℓ m) n)
  normal m := ⟨fun x hx g => by
    have h1 : x (zeta (p ^ n)) = _ := hx.1
    have key : ∀ y : Qb, x y = y → g⁻¹ (y ^ p ^ n) = y ^ p ^ n → (g * x * g⁻¹) y = y := fun y hy h => by
      obtain ⟨k, hk⟩ := exists_zeta_mul ((map_pow _ _ _).symm.trans h)
      rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hk, map_mul, map_pow, h1, hy, ← hk]; simp
    exact ⟨key _ hx.1 (by rw [(zeta_prim _).pow_eq_one, map_one]), key _ hx.2 (by rw [root_pow, map_natCast])⟩⟩
  isOpen m := ((GQ.isLocallyConstant_apply _).isOpen_fiber _).inter ((GQ.isLocallyConstant_apply _).isOpen_fiber _)
  bdd_index := ⟨p ^ n * p ^ n, fun m => Subgroup.index_inf_le.trans (Nat.mul_le_mul
    (index_stabilizer_le (ℓ := 1) (by simpa using (zeta_prim (p ^ n)).pow_eq_one)) (index_stabilizer_le (root_pow _ _)))⟩
  bdd_ram := ⟨2, fun m => ⟨{p, ℓ m}, Finset.card_le_two, fun v hv g hg => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
    have h1 : ¬ v.char ∣ p ^ n := fun h => hv.1 (Nat.prime_eq_prime_of_dvd_pow v.char_prime hp.out h)
    exact ⟨apply_eq_of_mem_I (ℓ := 1) hg (by simpa using (zeta_prim (p ^ n)).pow_eq_one) h1 v.char_prime.not_dvd_one,
      apply_eq_of_mem_I hg (root_pow _ _) h1 fun h => hv.2 ((Nat.prime_dvd_prime_iff_eq v.char_prime (hℓ m)).1 h)⟩⟩⟩
  pro_p := ⟨MulAction.stabilizer GQ (zeta (p ^ n)), (GQ.isLocallyConstant_apply _).isOpen_fiber _,
    fun m g hg => ⟨n, Subgroup.mem_inf.2 ⟨pow_mem hg _, by
      have h1 : g (zeta (p ^ n)) = _ := hg
      have : ∀ j : ℕ, (g ^ j) (root p (ℓ m) n) =
          (zeta (p ^ n) ^ j) ^ (toZModPow n (kummer p (ℓ m) g)).val * root p (ℓ m) n := fun j => by
        induction j with
        | zero => simp
        | succ j ih => rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_pow, map_pow, h1, kummer_spec]; ring
      exact (this _).trans (by rw [(zeta_prim _).pow_eq_one, one_pow, one_mul])⟩⟩⟩

theorem limFun_kummer_spec (ℓ : ℕ → ℕ) (hℓ : ∀ m, (ℓ m).Prime) :
    Continuous (limFun p fun m => kummer p (ℓ m)) ∧
      ∀ s, limFun p (fun m => kummer p (ℓ m)) (ofSeq p s) = ulim fun m => kummer p (ℓ m) (s m) := by
  refine limFun_spec _ (fun n => toZModPow n) isLocallyConstant_toZModPow (fun _ _ => ext_of_toZModPow.1)
    fun n => ⟨kummerSeq p ℓ hℓ n, .of_forall fun m a b h => ?_⟩
  have h2 : (a⁻¹ * b) • root p (ℓ m) n = root p (ℓ m) n := h.2
  rw [mul_smul, inv_smul_eq_iff] at h2
  simpa using (toZModPow_kummer (hℓ m).ne_zero).2 (h2.symm.trans (kummer_spec (ℓ m) b n))

end Qb
end ArtinSoluble
