import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Metaplectic.TameSymbolDefs
noncomputable section
namespace ArtinAllFields.EF.Sh.Meta
open Ch _root_.ArtinAllFields.Cx NumberField IsLocalRing
variable {q : ℕ} {K : Type} [Field K] [NumberField K] {σ : K} {S : Set (Pl K)} {v : Pl K}

namespace Tm
abbrev kv (v : Pl K) : Type := ResidueField (v.adicCompletionIntegers K)

theorem val_alg (x : K) : Valued.v (algebraMap K (v.adicCompletion K) x) = v.valuation K x := v.valuedAdicCompletion_eq_valuation' x

theorem res_zero {x : v.adicCompletionIntegers K} : residue _ x = 0 ↔ Valued.v x.1 < 1 :=
  (residue_eq_zero_iff x).trans (Valuation.mem_maximalIdeal_iff ..)

theorem res_eq {x y : v.adicCompletionIntegers K} : residue _ x = residue _ y ↔ Valued.v (x.1 - y.1) < 1 := by
  rw [← sub_eq_zero, ← map_sub, res_zero]; rfl

theorem card_residueField_eq_absNorm (v : Pl K) : Nat.card (kv v) = Ideal.absNorm v.asIdeal := by
  let f : 𝓞 K →+* kv v := (residue _).comp (algebraMap _ _)
  have co (a : 𝓞 K) : (algebraMap _ (v.adicCompletionIntegers K) a).1 = algebraMap K _ (algebraMap _ K a) := rfl
  have on : Function.Surjective f := residue_surjective.forall.2 fun x => by
    obtain ⟨y, hy⟩ := (v.denseRange_algebraMap K).exists_dist_lt x.1 one_pos
    rw [dist_eq_norm', Valued.toNormedField.norm_lt_one_iff] at hy
    have := Valued.v.map_add_le hy.le x.2
    rw [sub_add_cancel, val_alg] at this
    obtain ⟨a, ha⟩ := v.exists_valuation_sub_lt_of_integer this 1
    rw [← val_alg, map_sub (algebraMap K _)] at ha
    exact ⟨a, res_eq.2 (by simpa only [sub_add_sub_cancel, co, Units.val_one] using Valued.v.map_add_lt ha hy)⟩
  have ker : RingHom.ker f = v.asIdeal := Ideal.ext fun a => res_zero.trans (by rw [co, val_alg, v.valuation_lt_one_iff_mem])
  rw [← Nat.card_congr (f.quotientKerEquivOfSurjective on).toEquiv, ker]; rfl

scoped instance : Finite (kv v) := Nat.finite_of_card_ne_zero (by rw [card_residueField_eq_absNorm, Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot)

theorem fermat {r : kv v} (h : r ≠ 0) : r ^ (Ideal.absNorm v.asIdeal - 1) = 1 := by
  have := Fintype.ofFinite (kv v)
  rw [← card_residueField_eq_absNorm, Nat.card_eq_fintype_card, FiniteField.pow_card_sub_one_eq_one r h]

def ord (x : (v.adicCompletion K)ˣ) : ℤ := -WithZero.log (Valued.v x.1)

theorem val_eq (x : (v.adicCompletion K)ˣ) : Valued.v x.1 = WithZero.exp (-ord x) := by
  rw [ord, neg_neg, WithZero.exp_log (by simp)]

theorem ord_mul (x y : (v.adicCompletion K)ˣ) : ord (x * y) = ord x + ord y := by
  rw [ord, Units.val_mul, map_mul, val_eq, val_eq, ← WithZero.exp_add, WithZero.log_exp]; ring

theorem ord_zero {x : (v.adicCompletion K)ˣ} : ord x = 0 ↔ Valued.v x.1 = 1 := by rw [val_eq]; simp

theorem ordAt_eq (a : (Af K)ˣ) : ordAt v a = ord (Lc.evU v a) := rfl

theorem val_princ (x : Kˣ) : Valued.v (Lc.evU v (princ x)).1 = v.valuation K x := val_alg x.1

theorem exists_unif (v : Pl K) : ∃ ϖ : (v.adicCompletion K)ˣ, ord ϖ = 1 :=
  ⟨Lc.evU v (unif v), by rw [← ordAt_eq, ordAt, Lc.valuation_unif]; simp⟩

section
variable {G A : Type} [Group G] [AddCommGroup A] {f : G → A} (h : ∀ x y, f (x * y) = f x + f y)
include h
theorem hom_one : f 1 = 0 := by simpa using h 1 1
theorem hom_zpow (x) (k : ℤ) : f (x ^ k) = k • f x := (MonoidHom.mk' (G := Multiplicative A) f h).map_zpow x k
theorem hom_div (x y) : f (x / y) = f x - f y := (MonoidHom.mk' (G := Multiplicative A) f h).map_div x y
end

theorem exists_root (h : Ok q σ S) (hv : v ∉ S) :
    ∃ z : v.adicCompletionIntegers K, z.1 = algebraMap K _ σ ∧ IsPrimitiveRoot z q ∧ IsPrimitiveRoot (residue _ z) q := by
  have q0 := h.odd.pos
  have : NeZero q := ⟨q0.ne'⟩
  have : NeZero (q : kv v) := ⟨fun k => by
    rw [← map_natCast (residue _), res_zero] at k
    refine k.ne (.trans ?_ (Lc.valuation_tame fun w => hv (h.lev.wild w)))
    rw [← val_alg, map_natCast]; rfl⟩
  have r := h.root.toInteger_isPrimitiveRoot.map_of_injective (FaithfulSMul.algebraMap_injective (𝓞 K) (v.adicCompletionIntegers K))
  exact ⟨_, by rfl, r, Polynomial.isRoot_cyclotomic_iff.1 (by simpa only [Polynomial.map_cyclotomic] using (r.isRoot_cyclotomic q0).map (f := residue _))⟩

end Tm
open Tm

variable (σ) in
structure IsLog (ℓ : (v.adicCompletion K)ˣ → ZMod q) : Prop where
  mul : ∀ x y, ℓ (x * y) = ℓ x + ℓ y
  iff : ∀ x t, Valued.v x.1 = 1 → (ℓ x = t ↔ Valued.v (x.1 ^ ((Ideal.absNorm v.asIdeal - 1) / q) - algebraMap K _ σ ^ t.val) < 1)

theorem IsLog.rat_iff {ℓ} (k : IsLog σ ℓ) {x : Kˣ} (hx : v.valuation K x = 1) (t : ZMod q) :
    ℓ (Lc.evU v (princ x)) = t ↔ v.valuation K (x.val ^ ((Ideal.absNorm v.asIdeal - 1) / q) - σ ^ t.val) < 1 := by
  rw [k.iff _ t ((val_princ x).trans hx), ← val_alg, map_sub (algebraMap K _), map_pow, map_pow]; rfl

theorem IsLog.lg_eq {ℓ} (k : IsLog σ ℓ) {x : Kˣ} (hx : v.valuation K x = 1) : lg q σ v x = ℓ (Lc.evU v (princ x)) := by
  simp only [lg, ← k.rat_iff hx]; exact (Classical.epsilon_spec (p := (_ = ·)) ⟨_, rfl⟩).symm

theorem IsLog.tame_eq {ℓ} (k : IsLog σ ℓ) (x y : Kˣ) :
    tame q σ v x y = ordAt v (princ y) • ℓ (Lc.evU v (princ x)) - ordAt v (princ x) • ℓ (Lc.evU v (princ y)) := by
  rw [tame, k.lg_eq]
  · simp only [map_div, map_zpow, hom_div k.mul, hom_zpow k.mul]
  · rw [← val_princ, ← ord_zero]
    simp only [map_div, map_zpow, hom_div ord_mul, hom_zpow ord_mul, ordAt_eq, smul_eq_mul]; ring

namespace Ok
variable (h : Ok q σ S) (hv : v ∉ S)
include h hv

theorem dvd : q ∣ Ideal.absNorm v.asIdeal - 1 :=
  let ⟨_, _, _, r⟩ := exists_root h hv
  r.dvd_of_pow_eq_one _ (fermat (r.ne_zero h.odd.pos.ne'))

theorem exists_log : ∃ ℓ : (v.adicCompletion K)ˣ → ZMod q, IsLog σ ℓ := by
  have : NeZero q := ⟨h.odd.pos.ne'⟩
  obtain ⟨z, hz, -, r⟩ := exists_root h hv
  obtain ⟨ϖ, hϖ⟩ := exists_unif v
  have un (x) : Valued.v (x / ϖ ^ ord x).1 = 1 := ord_zero.1 (by simp [hom_div ord_mul, hom_zpow ord_mul, hϖ])
  obtain ⟨u, hu⟩ : ∃ u : _ → v.adicCompletionIntegers K, ∀ x, (u x).1 = (x / ϖ ^ ord x).1 := ⟨fun x => ⟨_, (un x).le⟩, fun _ => rfl⟩
  have um (x y) : u (x * y) = u x * u y := Subtype.ext (by
    rw [MulMemClass.coe_mul, hu, hu, hu, ord_mul, zpow_add, ← Units.val_mul, mul_div_mul_comm])
  let ζ := AddChar.zmodChar q r.pow_eq_one
  have inj : Function.Injective ζ := fun a b e => ZMod.val_injective q (r.pow_inj a.val_lt b.val_lt e)
  have ex (x) : ∃ t, ζ t = residue _ (u x) ^ ((Ideal.absNorm v.asIdeal - 1) / q) := by
    obtain ⟨i, -, e⟩ := r.eq_pow_of_pow_eq_one (ξ := residue _ (u x) ^ ((Ideal.absNorm v.asIdeal - 1) / q)) (by
      rw [← pow_mul, Nat.div_mul_cancel (h.dvd hv), fermat]; rw [Ne, res_zero, hu, un]; exact lt_irrefl _)
    exact ⟨i, (AddChar.zmodChar_apply' ..).trans e⟩
  choose ℓ hℓ using ex
  refine ⟨ℓ, fun x y => inj (by rw [ζ.map_add_eq_mul, hℓ, hℓ, hℓ, um, map_mul, mul_pow]), fun x t hx => ?_⟩
  rw [← inj.eq_iff, hℓ, AddChar.zmodChar_apply, ← map_pow, ← map_pow, res_eq, SubmonoidClass.coe_pow, SubmonoidClass.coe_pow, hz, hu,
    ord_zero.2 hx, zpow_zero, div_one]

theorem powerResidue_discreteLog_eq_iff {x : Kˣ} (hx : v.valuation K x = 1) {t : ZMod q} :
    lg q σ v x = t ↔ v.valuation K (x.val ^ ((Ideal.absNorm v.asIdeal - 1) / q) - σ ^ t.val) < 1 := by
  obtain ⟨ℓ, k⟩ := h.exists_log hv
  rw [k.lg_eq hx, k.rat_iff hx]

theorem powerResidueSymbolLog_mul {x y : Kˣ} (hx : v.valuation K x = 1) (hy : v.valuation K y = 1) : lg q σ v (x * y) = lg q σ v x + lg q σ v y := by
  obtain ⟨ℓ, k⟩ := h.exists_log hv
  rw [k.lg_eq hx, k.lg_eq hy, k.lg_eq (by simp [hx, hy]), map_mul, map_mul, k.mul]

theorem powerResidueSymbolLog_zpow {x : Kˣ} (hx : v.valuation K x = 1) (n : ℤ) : lg q σ v (x ^ n) = n • lg q σ v x := by
  obtain ⟨ℓ, k⟩ := h.exists_log hv
  rw [k.lg_eq hx, k.lg_eq (by simp [hx]), map_zpow, map_zpow, hom_zpow k.mul]

theorem powerResidueSymbolLog_one : lg q σ v 1 = 0 := by simpa using h.powerResidueSymbolLog_zpow hv (x := 1) (by simp) 0

end Ok
end ArtinAllFields.EF.Sh.Meta
