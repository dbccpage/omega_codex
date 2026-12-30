import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Reciprocity.CyclotomicFrobenius
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Assembly.Measures
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Cocycles.Part05

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open Multiplicative NumberField

private theorem exists_units_zmod_hom_ker_pow_sub_one_eq_one (p : ℕ) [Fact p.Prime] (h2 : p ≠ 2) (r : ℕ) : ∃ θ : (ZMod (p ^ (r + 1)))ˣ →* Multiplicative (ZMod (p ^ r)), ∀ u, θ u = 1 → u ^ (p - 1) = 1 := by
  have hp : p.Prime := Fact.out
  have hc := ZMod.isCyclic_units_of_prime_pow p hp h2 (r + 1)
  have hN : Nat.card (ZMod (p ^ (r + 1)))ˣ = p ^ r * (p - 1) := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime_pow_succ hp]
  refine ⟨(AddMonoidHom.toMultiplicative (ZMod.castHom (Dvd.intro _ hN.symm) (ZMod (p ^ r))).toAddMonoidHom).comp (zmodCyclicMulEquiv hc).symm.toMonoidHom, fun u hu => ?_⟩
  obtain ⟨x, rfl⟩ := (zmodCyclicMulEquiv hc).surjective u
  obtain ⟨n, hn⟩ := ZMod.intCast_surjective x.toAdd
  have h1 : ZMod.castHom (Dvd.intro _ hN.symm) (ZMod (p ^ r)) x.toAdd = 0 := by simpa using hu
  rw [← hn, map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd] at h1
  rw [← map_pow, map_eq_one_iff _ (MulEquiv.injective _), ← toAdd_eq_zero, toAdd_pow, ← hn, nsmul_eq_mul, ← Int.cast_natCast, ← Int.cast_mul,
    ZMod.intCast_zmod_eq_zero_iff_dvd, hN, mul_comm, Nat.cast_mul]
  exact mul_dvd_mul_left _ h1

theorem exists_ne_one_character_agreesOnFrobenius (p : ℕ) [Fact p.Prime] (h2 : p ≠ 2) (K Ω : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] [IsTotallyComplex K] :
    ∃ (r : ℕ) (ψ : (Ω ≃ₐ[K] Ω) →* Multiplicative (ZMod (p ^ r))) (d : Ideal (𝓞 K) → Multiplicative (ZMod (p ^ r))),
      ψ ≠ 1 ∧ IsOpen (ψ.ker : Set (Ω ≃ₐ[K] Ω)) ∧ Fd p ψ d := by
  have hp : p.Prime := Fact.out
  choose θ hθ using exists_units_zmod_hom_ker_pow_sub_one_eq_one p h2
  let χ : ∀ r, (Ω ≃ₐ[K] Ω) →* (ZMod (p ^ (r + 1)))ˣ := fun r => (Units.map (PadicInt.toZModPow (r + 1)).toMonoidHom).comp (cy p K Ω)
  obtain ⟨v, hv, hpv⟩ := gal_place K p
  obtain ⟨w, hw, rfl⟩ := gal_over K Ω v
  obtain ⟨g, -, hg⟩ := places_lemma_two_holds p K Ω w hw (by simpa [Ideal.mem_comap] using hpv)
  obtain ⟨r, hr⟩ : ∃ r, (θ r).comp (χ r) ≠ 1 := by
    by_contra! h
    refine hg (isOfFinOrder_iff_pow_eq_one.2 ⟨p - 1, by have := hp.two_le; omega, Units.ext (PadicInt.ext_of_toZModPow.1 fun k => ?_)⟩)
    cases k with
    | zero => exact @Subsingleton.elim _ (by rw [pow_zero]; infer_instance) _ _
    | succ k => simpa [χ] using congrArg Units.val (hθ k (χ k g) (DFunLike.congr_fun (h k) g))
  obtain ⟨d, hd, -⟩ := cyclotomic_frobenius_of_frobenius_elements frobeniusExistence_holds K Ω _ (p ^ (r + 1)) ((θ r).comp (χ r)) (pow_ne_zero _ hp.ne_zero) fun t ht => by
    have : NeZero (p ^ (r + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
    obtain ⟨z, hz⟩ := (hasEnoughRootsOfUnity_prime_pow p K Ω (r + 1)).prim
    have h1 := galois_rootOfUnity_eq_pow_cyclotomicChar p K Ω t (r + 1) z hz.pow_eq_one
    have h3 := galois_rootOfUnity_eq_pow_cyclotomicChar p K Ω 1 (r + 1) z hz.pow_eq_one
    have : χ r t = χ r 1 := Units.ext (ZMod.val_injective _ (hz.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) ((h1.symm.trans (ht z hz.pow_eq_one)).trans h3)))
    rw [MonoidHom.comp_apply, this, map_one, map_one]
  refine ⟨r, _, d, hr, Subgroup.isOpen_mono (H₁ := (χ r).ker) (fun t ht => by rw [MonoidHom.mem_ker] at ht ⊢; rw [MonoidHom.comp_apply, ht, map_one]) ?_,
    fun t q hq hm => hd t q hq fun e => hm (hq.isPrime.mem_of_pow_mem _ (by rwa [Nat.cast_pow] at e))⟩
  have hχ : Continuous (cy p K Ω) := cyclotomicCharacter.continuous p K Ω
  convert ((isLocallyConstant_toZModPow₉ (r + 1)).comp_continuous (Units.continuous_val.comp hχ)).isOpen_fiber 1 using 1
  ext t
  exact Units.ext_iff
end ProPGrothendieck.MeasureValuedCocycles
