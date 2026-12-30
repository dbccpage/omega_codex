import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ChainFixers.KummerCharacters
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InertiaSpecialisation.KummerRootOfUniformizer

noncomputable section

namespace PadicSections
namespace G
namespace KummerCharacterUnitVanishing

open MoebiusChainField ChainFixerTower ChainFixerKummerCharacters GenusZeroSpecialisation HR

variable {k : Type} [Field k]

theorem isPrimitiveRoot_cM {l n N : ℕ} {a : Fin n → Option k} {ze : k} (hze : IsPrimitiveRoot ze N) :
    IsPrimitiveRoot (cM l a ze) N :=
  hze.map_of_injective (f := (algebraMap (RatFunc k) (MarkedLineTower l a)).comp (algebraMap k (RatFunc k)))
    (RingHom.injective _)

theorem kcN {l n N : ℕ} {a : Fin n → Option k} [NeZero N] {ze : k} (hze : IsPrimitiveRoot ze N)
    (H : Subgroup (MarkedLineGaloisGroup l a)) (w : MarkedLineTower l a) (hw : w ≠ 0) (hH : ∀ x ∈ H, x (w ^ N) = w ^ N) :
    ∃ χ : H →* Multiplicative (ZMod N), ∀ x : H,
      (x : MarkedLineGaloisGroup l a) w = cM l a ze ^ (Multiplicative.toAdd (χ x)).val * w := by
  have hz' := isPrimitiveRoot_cM (l := l) (a := a) hze
  have hex : ∀ x : H, ∃ e : ZMod N, (x : MarkedLineGaloisGroup l a) w = cM l a ze ^ e.val * w := by
    intro x
    have h1 : ((x : MarkedLineGaloisGroup l a) w / w) ^ N = 1 := by
      rw [div_pow, ← map_pow, hH x x.2, div_self (pow_ne_zero _ hw)]
    obtain ⟨i, -, hi'⟩ := hz'.eq_pow_of_pow_eq_one h1
    refine ⟨i, ?_⟩
    rw [primitiveRoot_pow_val_natCast₂ hz' i, hi', div_mul_cancel₀ _ hw]
  choose e he using hex
  have hmul : ∀ x y : H, e (x * y) = e x + e y := by
    intro x y
    apply primitiveRoot_pow_val_inj₂ hz'
    have h2 : ((x * y : H) : MarkedLineGaloisGroup l a) w = cM l a ze ^ (e x + e y).val * w := by
      rw [Subgroup.coe_mul, AlgEquiv.mul_apply, he y, map_mul, map_pow, cM_fix, he x, primitiveRoot_pow_val_add₇ hz']
      ring
    rw [he (x * y)] at h2
    exact mul_right_cancel₀ hw h2
  have h1 : e 1 = 0 := by
    have := hmul 1 1
    rw [mul_one] at this
    linear_combination -this
  refine ⟨{ toFun := fun x => Multiplicative.ofAdd (e x), map_one' := ?_, map_mul' := ?_ }, ?_⟩
  · rw [h1]; rfl
  · intro x y; rw [hmul]; rfl
  · intro x; exact he x

theorem kummerExponent_unique {l n N : ℕ} {a : Fin n → Option k} [NeZero N] {ze : k} (hze : IsPrimitiveRoot ze N)
    (w : MarkedLineTower l a) (hw : w ≠ 0) (σ : MarkedLineGaloisGroup l a) {e e' : ZMod N}
    (h : σ w = cM l a ze ^ e.val * w) (h' : σ w = cM l a ze ^ e'.val * w) : e = e' :=
  primitiveRoot_pow_val_inj₂ (isPrimitiveRoot_cM hze) (mul_right_cancel₀ hw (h.symm.trans h'))

theorem stab_kill {l n N : ℕ} {a : Fin n → Option k} [IsAlgClosed k] [NeZero N] {ze : k}
    (hze : IsPrimitiveRoot ze N)
    (W : towerPlace k (RatFunc k) (AlgebraicClosure (RatFunc k)) l (ptS a)) (σ : MarkedLineGaloisGroup l a)
    (hσ : σ ∈ twStab W) (w : MarkedLineTower l a) (hv : W.1.valuation w = 1) {e : ZMod N}
    (h : σ w = cM l a ze ^ e.val * w) : e = 0 := by
  have hwW : w ∈ W.1 := (W.1.valuation_le_one_iff _).1 hv.le
  have h1 := CanonicalGeneratorKummerRoot.stab_res W σ hσ w hwW
  apply primitiveRoot_pow_val_inj₂ (isPrimitiveRoot_cM (l := l) (a := a) hze)
  rw [ZMod.val_zero, pow_zero]
  by_contra hne
  have hc : ze ^ e.val - 1 ≠ 0 := by
    intro h0
    apply hne
    rw [sub_eq_zero] at h0
    simp only [cM, ← map_pow, h0, map_one]
  have h2 : σ w - w = algebraMap (RatFunc k) (MarkedLineTower l a) (algebraMap k (RatFunc k) (ze ^ e.val - 1)) * w := by
    rw [h]
    simp only [cM, map_pow, map_sub, map_one]
    ring
  rw [h2, map_mul, hv, mul_one, CanonicalGeneratorKummerRoot.const_val W _ hc] at h1
  exact lt_irrefl _ h1

theorem asm {G ι κ : Type} [Group G] [DecidableEq κ] {N : ℕ} [NeZero N] (s : Finset ι) (idx : ι → κ)
    (cf : ι → ZMod N) (ψ : ι → (G →* Multiplicative (ZMod N))) (Q : κ → G → Prop)
    (hψ : ∀ i ∈ s, ∀ x, Q (idx i) x → ψ i x = 1) :
    ∃ chc : κ → (G →* Multiplicative (ZMod N)),
      (∀ c x, Q c x → chc c x = 1) ∧
      ∀ x, ∑ c ∈ s.image idx, Multiplicative.toAdd (chc c x) =
        ∑ i ∈ s, cf i * Multiplicative.toAdd (ψ i x) := by
  refine ⟨fun c => ∏ i ∈ s.filter (fun i => idx i = c), ψ i ^ (cf i).val, ?_, ?_⟩
  · intro c x hx
    rw [MonoidHom.finsetProd_apply]
    apply Finset.prod_eq_one
    intro i hi
    rw [Finset.mem_filter] at hi
    rw [MonoidHom.pow_apply, hψ i hi.1 x (by rw [hi.2]; exact hx), one_pow]
  · intro x
    simp only [MonoidHom.finsetProd_apply, MonoidHom.pow_apply, toAdd_prod, toAdd_pow,
      nsmul_eq_mul, ZMod.natCast_zmod_val]
    exact Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem idx hi) _

omit [Field k] in
theorem prod_pow_eq_prod_erase_mul_pow {R : Type} [CommMonoid R] [DecidableEq k] (s : Finset k) (c0 : k) (f g : k → R)
    (u : R) (e : ℕ) (m : k → ℕ) (hf : ∀ c ∈ s, c ≠ c0 → f c = g c * u ^ e)
    (h0 : c0 ∈ s → f c0 = u) :
    ∏ c ∈ s, f c ^ m c = (∏ c ∈ s.erase c0, g c ^ m c) *
      u ^ (e * ∑ c ∈ s.erase c0, m c + if c0 ∈ s then m c0 else 0) := by
  have key : ∏ c ∈ s.erase c0, f c ^ m c =
      (∏ c ∈ s.erase c0, g c ^ m c) * u ^ (e * ∑ c ∈ s.erase c0, m c) := by
    rw [Finset.prod_congr rfl (fun c hc => by
      rw [hf c (Finset.mem_of_mem_erase hc) (Finset.ne_of_mem_erase hc), mul_pow]),
      Finset.prod_mul_distrib, Finset.mul_sum, ← Finset.prod_pow_eq_pow_sum]
    congr 1
    apply Finset.prod_congr rfl
    intro c _
    rw [← pow_mul]
  by_cases hc : c0 ∈ s
  · rw [← Finset.mul_prod_erase s _ hc, key, h0 hc, if_pos hc, pow_add]
    ac_rfl
  · rw [Finset.erase_eq_of_notMem hc] at key ⊢
    rw [key, if_neg hc, add_zero]

end KummerCharacterUnitVanishing
end G
end PadicSections
