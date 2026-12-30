import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaProjectivity.Hilbert90.FixedSubfield

namespace AbsoluteGrothendieck.InertiaProjectiveLifting.Hilbert90₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.InertiaProjectiveLifting Polynomial

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem inertia_cosets_eq_pow_of_prime_index {H' H'' : Subgroup (padicInertiaSubgroup p)} (hN : ∀ g ∈ H', ∀ h ∈ H'', g * h * g⁻¹ ∈ H'')
    (hidx : H''.relIndex H' = p) {σ : padicInertiaSubgroup p} (hσ : σ ∈ H') (hσn : σ ∉ H'') :
    (∀ g ∈ H', ∃ k : ℕ, (σ ^ k)⁻¹ * g ∈ H'') ∧
    (∀ a b : ℕ, (σ ^ a)⁻¹ * σ ^ b ∈ H'' ↔ a ≡ b [MOD p]) := by
  classical
  let K : Subgroup H' := H''.subgroupOf H'
  have hKn : K.Normal := ⟨fun n hn g => by
    rw [Subgroup.mem_subgroupOf] at hn ⊢
    simpa using hN g g.2 n hn⟩
  have hcard : Nat.card (H' ⧸ K) = p := hidx
  have : Finite (H' ⧸ K) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact (Fact.out : p.Prime).ne_zero)
  let s : H' ⧸ K := QuotientGroup.mk (⟨σ, hσ⟩ : H')
  have hs1 : s ≠ 1 := by
    intro h
    apply hσn
    have := (QuotientGroup.eq_one_iff _).1 h
    rwa [Subgroup.mem_subgroupOf] at this
  have hsp : s ^ p = 1 := by
    have h0 : s ^ Nat.card (H' ⧸ K) = 1 := pow_card_eq_one'
    rwa [hcard] at h0
  have hord : orderOf s = p := orderOf_eq_prime hsp hs1
  have hmk : ∀ k : ℕ, s ^ k = QuotientGroup.mk ((⟨σ, hσ⟩ : H') ^ k) := fun k => by rw [QuotientGroup.mk_pow]
  have hiff : ∀ a b : H', (QuotientGroup.mk a : H' ⧸ K) = QuotientGroup.mk b ↔
      ((a : padicInertiaSubgroup p))⁻¹ * b ∈ H'' := by
    intro a b
    rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]; simp
  constructor
  · intro g hg
    have htop : Subgroup.zpowers s = ⊤ :=
      Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hord, hcard])
    have hm : (QuotientGroup.mk ⟨g, hg⟩ : H' ⧸ K) ∈ Submonoid.powers s := by
      rw [mem_powers_iff_mem_zpowers, htop]; trivial
    obtain ⟨k, hk0⟩ := hm
    have hk : s ^ k = QuotientGroup.mk (⟨g, hg⟩ : H') := hk0
    refine ⟨k, ?_⟩
    rw [hmk, hiff] at hk
    simpa using hk
  · intro a b
    rw [show (a ≡ b [MOD p]) ↔ s ^ a = s ^ b by rw [pow_eq_pow_iff_modEq, hord], hmk, hmk, hiff]
    simp

theorem exists_kummer_generator_fixed_field (hH : InertiaHilbert90 p) {H' H'' : Subgroup (padicInertiaSubgroup p)}
    (hO : IsOpen (H'' : Set (padicInertiaSubgroup p))) (hle : H'' ≤ H')
    (hN : ∀ g ∈ H', ∀ h ∈ H'', g * h * g⁻¹ ∈ H'') (hidx : H''.relIndex H' = p)
    {ζ : PadicAlgebraicClosure p} (hζ : IsPrimitiveRoot ζ p) (hζF : ζ ∈ InertiaFixedElements₂ p H')
    {σ : padicInertiaSubgroup p} (hσ : σ ∈ H') (hσn : σ ∉ H'') :
    ∃ α ∈ InertiaFixedElements₂ p H'', α ≠ 0 ∧ (σ : padicAbsGaloisGroup p) α = ζ * α ∧ α ^ p ∈ InertiaFixedElements₂ p H' ∧ α ∉ InertiaFixedElements₂ p H' := by
  classical
  obtain ⟨hdec, hmod⟩ := inertia_cosets_eq_pow_of_prime_index hN hidx hσ hσn
  have hζmod : ∀ n : ℕ, ζ ^ n = ζ ^ (n % p) := fun n => by
    conv_lhs => rw [← Nat.mod_add_div n p]
    rw [pow_add, pow_mul, hζ.pow_eq_one, one_pow, mul_one]
  have hζpow : ∀ a b : ℕ, a ≡ b [MOD p] → ζ ^ a = ζ ^ b := fun a b h => by
    rw [hζmod a, hζmod b]; exact congrArg _ h
  let k : padicInertiaSubgroup p → ℕ := fun g => if h : g ∈ H' then Classical.choose (hdec g h) else 0
  have hk : ∀ g ∈ H', (σ ^ k g)⁻¹ * g ∈ H'' := fun g hg => by
    simp only [k, dif_pos hg]; exact Classical.choose_spec (hdec g hg)
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (Fact.out : p.Prime).ne_zero
  have hζfix : ∀ g ∈ H', (g : padicAbsGaloisGroup p) ζ = ζ := fun g hg => mem_inertiaFixed_iff.1 hζF g hg
  obtain ⟨γ, hγF, hγ0, hγ⟩ := hH H' H'' hO hle hN (fun g => ζ ^ k g)
    (fun g _ => ⟨Subfield.pow_mem (fixedSubfieldOfSubgroup H'') (inertiaFixed_antitone hle hζF) _, pow_ne_zero _ hζ0⟩)
    (fun h hh => by
      have h1 := hk h (hle hh)
      have h2 : σ ^ k h ∈ H'' := by
        have := H''.mul_mem hh (H''.inv_mem h1)
        simpa [mul_inv_rev] using this
      have h3 : (σ ^ 0)⁻¹ * σ ^ k h ∈ H'' := by simpa using h2
      show ζ ^ k h = 1
      rw [hζpow (k h) 0 ((hmod 0 (k h)).1 h3).symm, pow_zero])
    (fun g hg h hh => by
      show ζ ^ k (g * h) = ζ ^ k g * (g : padicAbsGaloisGroup p) (ζ ^ k h)
      rw [map_pow, hζfix g hg, ← pow_add]
      apply hζpow
      apply Nat.ModEq.symm
      apply (hmod _ _).1
      have hA : (σ ^ (k g + k h))⁻¹ * (g * h) ∈ H'' := by
        have e : (σ ^ (k g + k h))⁻¹ * (g * h) =
            ((σ ^ k h)⁻¹ * ((σ ^ k g)⁻¹ * g) * ((σ ^ k h)⁻¹)⁻¹) * ((σ ^ k h)⁻¹ * h) := by
          rw [pow_add]; group
        rw [e]
        exact H''.mul_mem (hN _ (H'.inv_mem (H'.pow_mem hσ _)) _ (hk g hg)) (hk h hh)
      have hB : (σ ^ k (g * h))⁻¹ * (g * h) ∈ H'' := hk _ (H'.mul_mem hg hh)
      have e2 : (σ ^ (k g + k h))⁻¹ * σ ^ k (g * h) =
          ((σ ^ (k g + k h))⁻¹ * (g * h)) * ((σ ^ k (g * h))⁻¹ * (g * h))⁻¹ := by group
      rw [e2]
      exact H''.mul_mem hA (H''.inv_mem hB))
  have hσγ : (σ : padicAbsGaloisGroup p) γ = ζ * γ := by
    rw [← hγ σ hσ]
    congr 1
    rw [hζpow (k σ) 1 ((hmod (k σ) 1).1 (by simpa using hk σ hσ)), pow_one]
  refine ⟨γ, hγF, hγ0, hσγ, ?_, ?_⟩
  · intro g hg
    rw [map_pow, ← hγ g hg, mul_pow, ← pow_mul, mul_comm (k g) p, pow_mul, hζ.pow_eq_one, one_pow,
      one_mul]
  · intro hγ'
    have h1 : ζ * γ = 1 * γ := by rw [← hσγ, one_mul]; exact mem_inertiaFixed_iff.1 hγ' σ hσ
    exact hζ.ne_one (Fact.out : p.Prime).one_lt (mul_right_cancel₀ hγ0 h1)

end

end AbsoluteGrothendieck.InertiaProjectiveLifting.Hilbert90₂
