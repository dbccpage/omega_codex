import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.TestFunctions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Measures.PadicContinuity

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open Multiplicative NumberField

private theorem ci_ord (p : ℕ) [Fact p.Prime] (u : ℤ_[p]ˣ)
    (h : PadicInt.toZModPow 3 (u : ℤ_[p]) = ((1 + p ^ 2 : ℕ) : ZMod (p ^ 3))) : ¬ IsOfFinOrder u := by
  have hp : p.Prime := Fact.out
  intro hu
  obtain ⟨m, hm, hum⟩ := isOfFinOrder_iff_pow_eq_one.1 hu
  have h1 : (u : ℤ_[p]) - ((1 + p ^ 2 : ℕ) : ℤ_[p]) ∈ RingHom.ker (PadicInt.toZModPow (p := p) 3) := by
    rw [RingHom.mem_ker, map_sub, h, map_natCast, sub_self]
  rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at h1
  obtain ⟨c, hc⟩ := h1
  have h2 : (u : ℤ_[p]) = 1 + p ^ 2 * (1 + p * c) := by
    push_cast at hc; linear_combination hc
  obtain ⟨d, hd⟩ := ZMod.intCast_surjective (PadicInt.toZModPow (m + 2) c)
  have h3 := ZMod.orderOf_one_add_mul_prime_pow hp 2 two_ne_zero (by have := hp.two_le; omega) (1 + p * d)
    (by
      intro hh
      have := (dvd_add_left (dvd_mul_right (p : ℤ) d)).1 hh
      exact hp.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) this)) m
  have h4 : (1 + p ^ 2 * ((1 + p * d : ℤ) : ZMod (p ^ (m + 2))) : ZMod (p ^ (m + 2))) = PadicInt.toZModPow (m + 2) (u : ℤ_[p]) := by
    rw [h2]; simp [hd]
  have h5 : p ^ m ∣ m := by
    rw [← h3, h4]
    apply orderOf_dvd_of_pow_eq_one
    rw [← map_pow, ← Units.val_pow_eq_pow_val, hum]; simp
  exact absurd (Nat.le_of_dvd hm h5) (not_le.2 (Nat.lt_pow_self hp.one_lt))

private theorem ci_in (p k : ℕ) [Fact p.Prime] (L : Type) [Field L] [CharZero L] [IsCyclotomicExtension {p ^ k} ℚ L]
    (Q : Ideal (𝓞 L)) [Q.IsPrime] (hp : (p : 𝓞 L) ∈ Q) (σ : L ≃ₐ[ℚ] L) : σ ∈ Q.inertia (L ≃ₐ[ℚ] L) := by
  have hζ := IsCyclotomicExtension.zeta_spec (p ^ k) ℚ L
  have ht := IsCyclotomicExtension.Rat.adjoin_singleton_eq_top hζ
  have hz : hζ.toInteger ^ p ^ k = 1 := by
    exact Subtype.ext hζ.pow_eq_one
  have hch : CharP (𝓞 L ⧸ Q) p := by
    refine (CharP.charP_iff_prime_eq_zero Fact.out).2 ?_
    rw [← map_natCast (Ideal.Quotient.mk Q), Ideal.Quotient.eq_zero_iff_mem]; exact hp
  have key : ∀ y : 𝓞 L, y ^ p ^ k = 1 → Ideal.Quotient.mk Q y = 1 := by
    intro y hy
    have : (Ideal.Quotient.mk Q y - 1) ^ p ^ k = 0 := by
      rw [sub_pow_char_pow, ← map_pow, hy]; simp
    exact sub_eq_zero.1 (pow_eq_zero_iff (NeZero.ne _) |>.1 this)
  intro x
  change σ • x - x ∈ Q
  rw [← Ideal.Quotient.eq]
  have hx : x ∈ Algebra.adjoin ℤ {hζ.toInteger} := ht ▸ Algebra.mem_top
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    rw [Set.mem_singleton_iff.1 hy, key _ hz, key _ (by rw [← smul_pow', hz, smul_one])]
  | algebraMap r =>
    congr 1
    exact map_intCast (MulSemiringAction.toRingHom _ _ σ) r
  | add a b _ _ ha hb => rw [smul_add, map_add, map_add, ha, hb]
  | mul a b _ _ ha hb => rw [smul_mul', map_mul, map_mul, ha, hb]

theorem places_lemma_two_of_lemmas : FiniteSubextensionProperty → LocalGaloisLemmaAtPrime := by
  intro hIS p _ K Ω _ _ _ _ _ w hw hpw
  have hp : p.Prime := Fact.out
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  have : Algebra.IsAlgebraic K Ω := IsAlgClosure.isAlgebraic
  have : Algebra.IsAlgebraic ℚ Ω := Algebra.IsAlgebraic.trans ℚ K Ω
  have : IsAlgClosure ℚ Ω := ⟨inferInstance, inferInstance⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω (p ^ 3)
  set L := IntermediateField.adjoin ℚ {ζ} with hL
  have : IsCyclotomicExtension {p ^ 3} ℚ L := hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  have hF : FiniteDimensional ℚ L := IsCyclotomicExtension.finiteDimensional {p ^ 3} ℚ L
  have hG : IsGalois ℚ L := IsCyclotomicExtension.isGalois {p ^ 3} ℚ L
  have : NumberField L := {}
  have hco : Nat.Coprime (1 + p ^ 2) (p ^ 3) := by
    apply Nat.Coprime.pow_right
    rw [pow_two]; simp
  let σ := (IsCyclotomicExtension.Rat.galEquivZMod (p ^ 3) L).symm (ZMod.unitOfCoprime _ hco)
  have hσ := ci_in p 3 L (w.comap (algebraMap (𝓞 L) (𝓞 Ω))) (by rw [Ideal.mem_comap, map_natCast]; exact hpw) σ
  obtain ⟨g, hg, hgσ⟩ := (@hIS ℚ Ω _ _ _ _ _ L hF hG w hw).ge hσ
  have hgo : ¬ IsOfFinOrder (cy p ℚ Ω g) := by
    apply ci_ord
    let z : L := ⟨ζ, IntermediateField.mem_adjoin_simple_self ℚ ζ⟩
    have h1 := IsCyclotomicExtension.Rat.galEquivZMod_apply_of_pow_eq (p ^ 3) L σ (x := z) (Subtype.ext hζ.pow_eq_one)
    have h2 := cyclotomicCharacter.spec p (n := 3) (MulSemiringAction.toRingAut (Ω ≃ₐ[ℚ] Ω) Ω g) ζ hζ.pow_eq_one
    have h3 : g ζ = (σ z : Ω) := by
      rw [← hgσ]; exact (@AlgEquiv.restrictNormal_commutes ℚ _ Ω Ω _ _ _ _ g L _ _ _ _ _ _ hG.to_normal z).symm
    rw [h1] at h3
    simp only [σ, MulEquiv.apply_symm_apply, ZMod.coe_unitOfCoprime] at h3
    apply ZMod.val_injective
    exact hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) (h2.symm.trans h3)
  obtain ⟨a, b, hab, he⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem
    (f := fun n : ℕ => ((g ^ n : Ω ≃ₐ[ℚ] Ω) : Ω →+* Ω).comp (algebraMap K Ω)) (fun _ => Set.mem_univ _) Set.finite_univ
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt hab
  have hfix : ∀ x, (g ^ (c + 1)) (algebraMap K Ω x) = algebraMap K Ω x := by
    intro x
    have := DFunLike.congr_fun he x
    rw [add_assoc, pow_add] at this
    exact ((g ^ a).injective this).symm
  let g' : Ω ≃ₐ[K] Ω := AlgEquiv.ofRingEquiv (f := (g ^ (c + 1)).toRingEquiv) hfix
  refine ⟨g', fun x => pow_mem hg (c + 1) x, ?_⟩
  have : cy p K Ω g' = cy p ℚ Ω (g ^ (c + 1)) := rfl
  rw [this, map_pow]
  exact fun h => hgo (h.of_pow c.succ_ne_zero)
end ProPGrothendieck.MeasureValuedCocycles
