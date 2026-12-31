import Gln.AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.TransferStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Reciprocity.CyclotomicFrobenius

noncomputable section
namespace ProPGrothendieck.RestrictedRamification
open NumberField MulAction ProPGrothendieck.MeasureValuedCocycles

theorem eq_zero_of_forall_linear_form_eq_zero (k : Type) {V : Type} [Field k] [AddCommGroup V] [Module k V] (v : V) (h : ∀ f : V →ₗ[k] k, f v = 0) : v = 0 :=
  (Module.forall_dual_apply_eq_zero_iff k v).1 h

theorem hom_eq_one_of_characters_trivial {p : ℕ} [Fact p.Prime] {G A : Type} [Group G] [CommGroup A] (φ : G →* A) (e : ∀ g, φ g ^ p = 1)
    (h : ∀ ψ : G →* Multiplicative (ZMod p), φ.ker ≤ ψ.ker → ψ = 1) : φ = 1 := by
  let _ : Module (ZMod p) (Additive φ.range) := AddCommGroup.zmodModule fun ⟨_, g, rfl⟩ => Subtype.ext (e g)
  ext g
  have : Additive.ofMul (φ.rangeRestrict g) = 0 := eq_zero_of_forall_linear_form_eq_zero (ZMod p) _ fun f =>
    DFunLike.congr_fun (h ((AddMonoidHom.toMultiplicativeRight f.toAddMonoidHom).comp φ.rangeRestrict) fun k a => by
      rw [← φ.ker_rangeRestrict, MonoidHom.mem_ker] at a
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, a, map_one]) g
  exact congrArg Subtype.val this

theorem hom_eq_one_of_pow_prime_pow_of_no_zmod_character {p : ℕ} [Fact p.Prime] {G A : Type} [Group G] [CommGroup A] (φ : G →* A)
    (h : ∀ ψ : G →* Multiplicative (ZMod p), φ.ker ≤ ψ.ker → ψ = 1) (j : ℕ) (e : ∀ g, φ g ^ p ^ j = 1) : φ = 1 := by
  induction j with
  | zero => ext g; simpa using e g
  | succ j t =>
    refine t (DFunLike.congr_fun (hom_eq_one_of_characters_trivial (p := p) ((powMonoidHom (p ^ j)).comp φ) (fun g => ?_) fun ψ a => h ψ fun g b => a ?_))
    · rw [← e g, pow_succ, pow_mul]; rfl
    · rw [MonoidHom.mem_ker] at b
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, b, map_one]

theorem pow_zmod_val_one_eq_self {R : Type} [Monoid R] {n : ℕ} {t : R} (h : t ^ n = 1) : t ^ (1 : ZMod n).val = t := by
  rw [ZMod.val_one_eq_one_mod, ← pow_eq_pow_mod 1 h, pow_one]

theorem ker_cyclotomicCharacter_comp_eq_kc (p : ℕ) [Fact p.Prime] (K M : Type) [Field K] [Field M] [Algebra K M] [∀ i, HasEnoughRootsOfUnity M (p ^ i)] :
    ((cyclotomicCharacter M p).comp (MulSemiringAction.toRingAut (M ≃ₐ[K] M) M)).ker = CyclotomicKernel p K M := by
  ext g
  simp only [CyclotomicKernel, Subgroup.mem_iInf, MonoidHom.mem_ker, MonoidHom.comp_apply]
  constructor
  · rintro a z ⟨k, b⟩
    have := cyclotomicCharacter.spec p (MulSemiringAction.toRingAut (M ≃ₐ[K] M) M g) z b
    rwa [a, Units.val_one, map_one, pow_zmod_val_one_eq_self b] at this
  · intro a
    refine Units.ext (PadicInt.ext_of_toZModPow.1 fun k => ?_)
    rw [Units.val_one, map_one, cyclotomicCharacter.toZModPow, eq_comm]
    refine modularCyclotomicCharacter.unique _ _ _ fun t b => ?_
    have b := (mem_rootsOfUnity' _ _).1 b
    rw [pow_zmod_val_one_eq_self b]
    exact a _ ⟨k, b⟩

theorem closedFieldProperties_holds : ClosedFieldProperties := by
  intro p m _ K M N _ _ _ _ _ _ _ _ _ _ _ pm _ ⟨⟨ζ, z⟩, h2, h3⟩
  have pp : p.Prime := Fact.out
  have := IsAlgClosure.isAlgClosed K (K := N)
  have : CharZero N := charZero_of_injective_algebraMap (algebraMap K N).injective
  have : IsGalois M N := IsGalois.tower_top_of_isGalois K M N
  have key : ∀ H : Subgroup (N ≃ₐ[M] N), IsOpen (H : Set (N ≃ₐ[M] N)) → (∀ q : Ideal (𝓞 N), q.IsMaximal → (m : 𝓞 N) ∉ q → q.inertia (N ≃ₐ[M] N) ≤ H) →
      ∀ ψ : (N ≃ₐ[M] N) →* Multiplicative (ZMod p), H ≤ ψ.ker → ψ = 1 := fun H o i ψ a =>
    h3 ψ (Subgroup.isOpen_mono a o) fun q b c => (i q b c).trans a
  have mu : ∀ k (y : N), y ^ p ^ k = 1 → y ∈ Set.range (algebraMap M N) := fun k => by
    induction k with
    | zero => exact fun y a => ⟨1, by simpa using a.symm⟩
    | succ k t =>
      intro y a
      have y0 : y ≠ 0 := fun b => by simp [b, pp.ne_zero] at a
      have b := (InfiniteGalois.mem_range_algebraMap_iff_fixed _).1 (t (y ^ p) (by rwa [← pow_mul, ← pow_succ']))
      have c : ∀ g : N ≃ₐ[M] N, (g y / y) ^ p = 1 := fun g => by rw [div_pow, ← map_pow, b, div_self (pow_ne_zero _ y0)]
      have d : ∀ g k : N ≃ₐ[M] N, g (k y / y) = k y / y := fun g k => by
        obtain ⟨i, -, e⟩ := (z.map_of_injective (algebraMap M N).injective).eq_pow_of_pow_eq_one (c k)
        rw [← e, map_pow, g.commutes]
      let φ : (N ≃ₐ[M] N) →* N := ⟨⟨fun g => g y / y, div_self y0⟩, fun g k => by
        change g (k y) / y = g y / y * (k y / y)
        rw [← d g k, map_div₀, mul_comm, div_mul_div_cancel₀ ((map_ne_zero g).2 y0)]⟩
      have s : stabilizer (N ≃ₐ[M] N) y ≤ φ.toHomUnits.ker := fun g e => Units.ext ((div_eq_one_iff_eq y0).2 e)
      have := hom_eq_one_of_characters_trivial (p := p) φ.toHomUnits (fun g => Units.ext (c g)) (key _ (Subgroup.isOpen_mono s (stabilizer_isOpen_of_isIntegral y)) fun q u v g w => s (by
        obtain ⟨y, rfl, e⟩ := exists_ringOfIntegers_coe_eq_rootOfUnity (pow_ne_zero _ pp.ne_zero) a
        exact congrArg Subtype.val (rootOfUnity_eq_of_sub_mem_prime u.isPrime (pow_ne_zero _ pp.ne_zero) (fun r => v (q.mem_of_dvd (Nat.cast_dvd_cast pm) (u.isPrime.mem_of_pow_mem (k + 1) (by simpa using r))))
          (by rw [← smul_pow', e, smul_one]) e (w y))))
      exact (InfiniteGalois.mem_range_algebraMap_iff_fixed _).2 fun g => (div_eq_one_iff_eq y0).1 (congrArg Units.val (DFunLike.congr_fun this g))
  refine ⟨?_, mu, fun F => ⟨⟨ζ, z⟩, fun q a b => eq_bot_iff.2 fun g c => ?_, h3⟩, fun j φ o i => hom_eq_one_of_pow_prime_pow_of_no_zmod_character φ (key _ o i) j fun g => ?_⟩
  · have : ∀ i, HasEnoughRootsOfUnity M (p ^ i) := fun i => by
      obtain ⟨y, a⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot N (p ^ i)
      obtain ⟨y, rfl⟩ := mu i y a.pow_eq_one
      exact ⟨⟨y, a.of_map_of_injective (algebraMap M N).injective⟩, rootsOfUnity.isCyclic _ _⟩
    exact ⟨_, cyclotomicCharacter.continuous p K M, ker_cyclotomicCharacter_comp_eq_kc p K M⟩
  · have : g.restrictScalars K = 1 := (h2 q a b).le (show g.restrictScalars K ∈ q.inertia (M ≃ₐ[K] M) from c)
    exact AlgEquiv.ext fun x => (DFunLike.congr_fun this x :)
  · refine toAdd_eq_zero.1 ?_
    rw [toAdd_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
end ProPGrothendieck.RestrictedRamification
