import Gln.AnabelianGeometry.ReciprocityLaw.Prym.Steps
import Gln.AnabelianGeometry.ReciprocityLaw.Prym.JoinLayers

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym
open Filter Topology Extension

namespace Join
variable {K : Type} [Field K] {X : Extension K} {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]
  {S₀ S O : Subgroup X.E}

theorem exists_radius (hS₀ : S₀ ≤ X.Δ) (hS : X.IsCover S) {μ₀ : X.E → ℤ_[ℓ]}
    (hμ₀ : IsAdditiveOn S₀ μ₀) : ∃ k : ℕ, ∀ O, X.IsCover O → ∀ ν : X.E → ℤ_[ℓ], IsAdditiveOn S ν →
      (∀ x ∈ S, (ℓ : ℤ_[ℓ]) ^ k ∣ ν x - μ₀ x) → ∀ᶠ a : ℕ in atTop, ∀ z ∈ S₀, IsUnit (μ₀ z) →
      ∃ n : ℕ, z ^ n ∈ O ∧ ¬ (ℓ : ℤ_[ℓ]) ^ a ∣ ν (z ^ n) := by
  obtain ⟨m, hm, hmS⟩ := hS.exists_pow_mem
  obtain ⟨k, hk⟩ := FiniteMultiplicity.of_prime_left (PadicInt.prime_p (p := ℓ))
    (Nat.cast_ne_zero.2 hm)
  refine ⟨k + 1, fun O hO ν hν close => ?_⟩
  obtain ⟨n, hn, hnO⟩ := hO.exists_pow_mem
  replace hn : (n : ℤ_[ℓ]) ≠ 0 := Nat.cast_ne_zero.2 hn
  obtain ⟨j, hj⟩ := IsDiscreteValuationRing.associated_pow_irreducible hn PadicInt.irreducible_p
  filter_upwards [eventually_ge_atTop (j + (k + 1))] with a ha z hz unit
  have hzS := hmS z (hS₀ hz)
  refine ⟨m * n, pow_mul z m n ▸ hnO _ (hS.le_Δ hzS), fun h => hk ?_⟩
  replace h := (pow_dvd_pow _ ha).trans h
  rw [pow_add, pow_mul, hν.map_pow hzS, nsmul_eq_mul, ← (hj.mul_right _).dvd_iff_dvd_left,
    mul_dvd_mul_iff_left hn] at h
  replace h := (dvd_sub_right h).1 (close _ hzS)
  rwa [hμ₀.map_pow hz, nsmul_eq_mul, unit.dvd_mul_right] at h

theorem dvd_of_hasTails {Y : LocalCurve X p} {T : Finset Y.Ω} {θ : X.E → ℂ_[p]} {N n : ℕ}
    (h : Y.HasTails T O θ N) (hn : ∀ x ∈ O, θ x ^ n = 1) : N ∣ n := by
  obtain ⟨_, _, _, _, d, -, -, -, -, -, -, hd, -, hθ, -⟩ := h
  exact hθ.dvd_of_pow_eq_one n (hn _ hd)

theorem trace_conj_power [NumberField K] (transfer : TraceTransfer) (hX : X.IsHyperbolic)
    (h₀ : X.cuspGroups = ∅) (good : X.HasGoodPlaces) (hS : X.IsCover S) {ν : X.E → ℤ_[ℓ]}
    (hν : IsAdditiveOn S ν) {τ : X.E} (hτ : ∀ x, τ * x * τ⁻¹ ∈ S ↔ x ∈ S) {a : ℕ}
    (h : ∀ ζ : ℂ_[p], IsPrimitiveRoot ζ (ℓ ^ a) →
      ∀ᶠ e in 𝓝 1, trace (conj τ (power S ν a ζ)) e = trace (power S ν a ζ) e)
    (ζ : ℂ_[ℓ]) (hζ : IsPrimitiveRoot ζ (ℓ ^ a)) :
    ∀ᶠ e in 𝓝 1, trace (conj τ (power S ν a ζ)) e = trace (power S ν a ζ) e := by
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := AlgebraicClosure.isAlgebraic ℚ
  have embed (q : ℕ) [Fact q.Prime] : AlgebraicClosure ℚ →+* ℂ_[q] :=
    (IsAlgClosed.lift : AlgebraicClosure ℚ →ₐ[ℚ] ℂ_[q]).toRingHom
  obtain ⟨ξ, rfl⟩ : ∃ ξ, embed ℓ ξ = ζ := by
    obtain ⟨ξ, hξ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure ℚ) (ℓ ^ a)
    obtain ⟨k, -, hk⟩ := (hξ.map_of_injective (embed ℓ).injective).eq_pow_of_pow_eq_one hζ.pow_eq_one
    exact ⟨ξ ^ k, (map_pow ..).trans hk⟩
  have hξ := hζ.of_map_of_injective (embed ℓ).injective
  have hη := hν.isCharacter_power hξ.pow_eq_one
  replace h := h _ (hξ.map_of_injective (embed p).injective)
  rw [← comp_power, conj_comp] at h ⊢
  exact transfer K X p ℓ _ _ S _ _ hX h₀ good hS (hη.conj hτ) hη h

end Join

open Join in
theorem finiteRamification_of_steps (primes : PrimesExist) (oneOrbit : OneOrbit)
    (motivic : MotivicOfRamification) (rigid : RigidOfTails) (specialisation : Specialisation)
    (untwisting : Untwisting) (transfer : TraceTransfer) (separation : Separation) :
    FiniteRamification := by
  intro K _ _ X hX h₀ good units
  obtain ⟨ℓ, _, ⟨Cℓ⟩, primes⟩ := primes K X hX h₀ good
  obtain ⟨S₀, μ₀, hS₀, hμ₀, ⟨z₀, hz₀, unit⟩, ramified⟩ := units ℓ Cℓ.ne_two
  refine ⟨ℓ, inferInstance, fun Y V => ?_⟩
  obtain ⟨S, hle, hS, separates⟩ := separation K X ℓ Cℓ _ (hS₀.inf (isCover_inf_Δ Y.R))
  obtain ⟨hSS₀, hSY⟩ := le_inf_iff.1 hle
  obtain ⟨p, _, C, hp, reduction, irreducible⟩ := primes (ℓ + S.relIndex X.Δ)
  have coprime : ℓ.Coprime p := (Nat.coprime_primes Fact.out Fact.out).2 (by omega)
  obtain ⟨T, hT, rigid⟩ := rigid K X p C
  obtain ⟨O, μ, hO, hOS, hμ, tails⟩ := oneOrbit K X p C T S reduction hT hS (by omega)
  obtain ⟨N, _, hN, inertia, fixes⟩ := specialisation K X p C O (ℓ * p) hO (NeZero.ne _)
  refine eventually_unramifiedAt hX h₀ V coprime hS hSY hO hμ hN inertia ?_
  obtain ⟨k, radius⟩ := exists_radius hS₀.le_Δ hS hμ₀
  filter_upwards [separates μ₀ k (hμ₀.mono hSS₀), hS.eventually_conj_mem_iff] with τ hτ keeps hτN
  refine hτ fun ν hν close => (radius O hO ν hν close).mono fun a ha => ?_
  refine trace_conj_power (p := p) transfer hX h₀ good hS hν keeps fun ζ hζ => ?_
  have hη := hν.isCharacter_power hζ.pow_eq_one
  have order (x) (hx : x ∈ S) := power_pow_eq_one (μ := ν) hζ.pow_eq_one hx
  have nontrivial (z) (hz : z ∈ S₀) (h : IsUnit (μ₀ z)) :
      ∃ n : ℕ, z ^ n ∈ O ∧ power S ν a ζ (z ^ n) ≠ 1 :=
    (ha z hz h).imp fun n hn => ⟨hn.1, fun h => hn.2 ((power_eq_one_iff hζ).1 h).2⟩
  generalize power S ν a ζ = η at hη order nontrivial ⊢
  have hf : ¬ p ∣ ℓ ^ a := (Nat.Prime.coprime_iff_not_dvd Fact.out).1 (coprime.symm.pow_right a)
  refine untwisting K X C.g p (ℓ ^ a) S O _ μ η C.ne_two C.two_le C.type hS hO hOS hμ hη hf order
    ((nontrivial z₀ hz₀ unit).elim fun _ h => ⟨_, h⟩) inferInstance (fun e he x hx => ?_) ?_ τ hτN
  · have := Subgroup.normalCore_le _ (Subgroup.mem_inf.1 he).2
    exact ⟨(this.1 x).2 hx, this.2 x hx⟩
  filter_upwards [tails η _ hη hf order] with m ⟨ξ, n, hξ, tails⟩
  have hθ := hη.mul_of_le (hμ.isCharacter_power hξ.pow_eq_one) hOS
  have untwist (x) (hx : x ∈ O) : (η * power O μ m ξ) x ^ p ^ m = η x ^ p ^ m := by
    rw [Pi.mul_apply, mul_pow, power_pow_eq_one hξ.pow_eq_one hx, mul_one]
  refine ⟨ξ, hξ, ?_⟩
  generalize η * power O μ m ξ = θ at hθ untwist tails ⊢
  have exponent (x) (hx : x ∈ O) : θ x ^ (ℓ ^ a * p ^ m) = 1 := by
    rw [pow_mul', untwist x hx, pow_right_comm, order x (hOS hx), one_pow]
  have isMotivic : IsMotivic X θ := by
    refine motivic K X p O θ hX h₀ good C.ne_two hO hθ fun θ' hθ' ker =>
      ramified p O θ' hO (hOS.trans hSS₀) hθ' fun z hz h => ?_
    obtain ⟨j, hj, ne⟩ := nontrivial z hz h
    refine ⟨j, hj, fun h => ne ((pow_eq_one_iff_of_coprime (coprime.pow a m)).1 ⟨order _ (hOS hj), ?_⟩)⟩
    rw [← untwist _ hj, (ker _).1 h, one_pow]
  obtain ⟨_, _, h₁, h₂, rfl⟩ := Nat.dvd_mul.1 (dvd_of_hasTails tails exponent)
  obtain ⟨a', -, rfl⟩ := (Nat.dvd_prime_pow Fact.out).1 h₁
  obtain ⟨m', -, rfl⟩ := (Nat.dvd_prime_pow Fact.out).1 h₂
  refine (fixes θ (a + m) hθ (fun x hx => ?_)
    (rigid O θ _ hO hθ (irreducible a' m') tails isMotivic)).mono fun e h he => h he.1
  rw [show (ℓ * p) ^ (a + m) = ℓ ^ a * p ^ m * (ℓ ^ m * p ^ a) by ring, pow_mul, exponent x hx, one_pow]

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym
