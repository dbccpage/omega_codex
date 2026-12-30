import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part10
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.DivisibleElements.GaloisIsometry

noncomputable section
namespace ProPGrothendieck.CurveTowers.R
open IntermediateField Polynomial ProPGrothendieck.AbsoluteGenusZero
open AbsoluteGrothendieck.L0 (Qb)

theorem r2_prod {κ : Type} [Field κ] (T : Finset κ) (ω : κ) (h0 : 0 ∉ T) (hω : ω ≠ 0) (h : ∀ x ∈ T, ω * x ∈ T) : ω ^ T.card = 1 := by
  classical
  have e : T.image (ω * ·) = T := Finset.eq_of_subset_of_card_le (fun y hy => by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy; exact h x hx) (by rw [Finset.card_image_of_injective _ (mul_right_injective₀ hω)])
  have := Finset.prod_image (s := T) (g := (ω * ·)) (f := fun x => x) (mul_right_injective₀ hω).injOn
  rw [e, Finset.prod_mul_distrib, Finset.prod_const] at this
  have n : ∏ x ∈ T, x ≠ 0 := Finset.prod_ne_zero_iff.2 fun x hx e => h0 (e ▸ hx)
  exact mul_right_cancel₀ n (by rw [one_mul]; exact this.symm)

theorem r2_num {p a b d : ℕ} (hp : 1 < p) (ha : a ≠ 0) (hb : b ≠ 0) (h1 : d ∣ p ^ a - 1) (h2 : d ∣ p ^ b - 1) (hq : p ^ b < d ^ 2) : b ≤ a := by
  have h := Nat.dvd_gcd h1 h2
  rw [Nat.pow_sub_one_gcd_pow_sub_one] at h
  have g0 : a.gcd b ≠ 0 := Nat.gcd_ne_zero_left ha
  have l := Nat.le_of_dvd (Nat.sub_pos_of_lt (Nat.one_lt_pow g0 hp)) h
  have l2 : p ^ b < p ^ (a.gcd b * 2) := by
    rw [pow_mul]; exact hq.trans_le (Nat.pow_le_pow_left (l.trans (Nat.sub_le _ _)) 2)
  have l3 := (Nat.pow_lt_pow_iff_right hp).1 l2
  obtain ⟨c, hc⟩ := Nat.gcd_dvd_right a b
  have l4 := Nat.gcd_le_left b (Nat.pos_of_ne_zero ha)
  have : c < 2 := lt_of_mul_lt_mul_left (hc.symm.trans_lt l3) (Nat.zero_le _)
  have : c = 0 ∨ c = 1 := by omega
  rcases this with rfl | rfl <;> omega

theorem r2_aff {G X κ : Type} [Group G] [MulAction G X] [Field κ] {p b d : ℕ} [Fact p.Prime] (hκ : (p : κ) = 0) (R : Set X) (hR : R.ncard = p ^ b)
    (φ : X → κ) (hφ : R.InjOn φ) (l : G →* κ) (inv : ∀ g : G, ∀ z ∈ R, g • z ∈ R)
    (aff : ∀ g : G, ∀ z ∈ R, ∀ z' ∈ R, φ (g • z) - φ (g • z') = l g * (φ z - φ z')) (Z : Subgroup G) (hZ : Z.Normal) (τ : G) (τZ : τ ∈ Z)
    (hτ : IsPrimitiveRoot (l τ) d) (hd : d ∣ p ^ b - 1) (hb : b ≠ 0) (hq : p ^ b < d ^ 2) (nf : ∀ z ∈ R, ∃ g : G, g • z ≠ z) :
    ∀ w ∈ R, ∀ w' ∈ R, ∃ σ ∈ Z, l σ = 1 ∧ σ • w = w' := by
  classical
  intro w hw w' hw'
  have p1 := (Fact.out : p.Prime).one_lt
  have q1 : 1 < p ^ b := Nat.one_lt_pow hb p1
  have fin : R.Finite := Set.finite_of_ncard_ne_zero (by omega)
  have l0 : ∀ g, l g ≠ 0 := fun g => ((Group.isUnit g).map l).ne_zero
  have li : ∀ g, l g * l g⁻¹ = 1 := fun g => by rw [← map_mul]; simp
  have tr : ∀ σ, l σ = 1 → ∀ z ∈ R, φ (σ • z) - φ z = φ (σ • w) - φ w := fun σ h z hz => by
    have := aff σ z hz w hw; rw [h] at this; linear_combination this
  let V : AddSubgroup κ :=
    { carrier := {v | ∃ σ ∈ Z, l σ = 1 ∧ φ (σ • w) - φ w = v}
      zero_mem' := ⟨1, Z.one_mem, map_one l, by simp⟩
      add_mem' := by
        rintro _ _ ⟨σ, a, b, rfl⟩ ⟨σ', a', b', rfl⟩
        refine ⟨σ * σ', Z.mul_mem a a', by rw [map_mul, b, b', one_mul], ?_⟩
        rw [mul_smul]; linear_combination tr σ b _ (inv σ' w hw)
      neg_mem' := by
        rintro _ ⟨σ, a, b, rfl⟩
        refine ⟨σ⁻¹, Z.inv_mem a, by simp [b], ?_⟩
        have := tr σ b _ (inv σ⁻¹ w hw)
        rw [smul_inv_smul] at this; linear_combination -this }
  have Vm : ∀ g, ∀ v ∈ V, l g * v ∈ V := by
    rintro g _ ⟨σ, a, b, rfl⟩
    refine ⟨g * σ * g⁻¹, hZ.conj_mem σ a g, by rw [map_mul, map_mul, b, mul_one, li], ?_⟩
    have := aff g _ (inv σ _ (inv g⁻¹ w hw)) _ (inv g⁻¹ w hw)
    rw [smul_inv_smul, tr σ b _ (inv g⁻¹ w hw)] at this
    rw [mul_smul, mul_smul, this]
  have d1 : 1 < d := by
    by_contra h
    have : d ^ 2 ≤ 1 ^ 2 := Nat.pow_le_pow_left (not_lt.1 h) 2
    omega
  have ω1 : l τ - 1 ≠ 0 := sub_ne_zero.2 (hτ.ne_one d1)
  obtain ⟨e, he⟩ : ∃ e, ∀ z ∈ R, φ (τ • z) - e = l τ * (φ z - e) :=
    ⟨(l τ * φ w - φ (τ • w)) / (l τ - 1), fun z hz => by
      have := aff τ z hz w hw
      field_simp
      linear_combination (l τ - 1) * this⟩
  obtain ⟨z, hz, ze⟩ : ∃ z ∈ R, φ z - e = 0 := by
    by_contra h
    have := r2_prod (fin.toFinset.image fun z => φ z - e) (l τ) (by simpa using h) (l0 τ) (by
      simp only [Finset.mem_image, Set.Finite.mem_toFinset]
      rintro _ ⟨z, hz, rfl⟩; exact ⟨_, inv τ z hz, he z hz⟩)
    rw [Finset.card_image_of_injOn (fun x hx y hy h => hφ (by simpa using hx) (by simpa using hy) (by simpa using h)),
      ← Set.ncard_eq_toFinset_card R fin, hR] at this
    have := (Nat.dvd_sub (hτ.dvd_of_pow_eq_one _ this) hd)
    rw [Nat.sub_sub_self q1.le] at this
    exact d1.ne' (Nat.dvd_one.1 this)
  have fz : τ⁻¹ • z = z := by
    rw [inv_smul_eq_iff]
    exact hφ hz (inv τ z hz) (by linear_combination -he z hz - (l τ - 1) * ze)
  obtain ⟨g, hg⟩ := nf z hz
  obtain ⟨v, vV, v0⟩ : ∃ v ∈ V, v ≠ 0 := by
    have b : l (τ * (g * τ⁻¹ * g⁻¹)) = 1 := by
      simp only [map_mul]; linear_combination l g * l g⁻¹ * li τ + li g
    refine ⟨_, ⟨_, Z.mul_mem τZ (hZ.conj_mem _ (Z.inv_mem τZ) g), b, rfl⟩, ?_⟩
    rw [← tr _ b _ (inv g z hz)]
    simp only [mul_smul, inv_smul_smul, fz]
    intro h
    refine hg (hφ (inv g z hz) hz (mul_left_cancel₀ ω1 ?_))
    linear_combination h - he _ (inv g z hz) - (l τ - 1) * ze
  have sub : (V : Set κ) ⊆ (fun z => φ z - φ w) '' R := by
    rintro _ ⟨σ, a, b, rfl⟩; exact ⟨_, inv σ w hw, rfl⟩
  have fV : (V : Set κ).Finite := (fin.image _).subset sub
  have : Finite V := fV
  have pg : IsPGroup p (Multiplicative V) := fun x => ⟨1, by
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    simp [hκ]⟩
  obtain ⟨a, ha⟩ := IsPGroup.iff_card.1 pg
  have ha : (V : Set κ).ncard = p ^ a := by rw [← ha]; rfl
  have h1 := r2_prod (fV.toFinset.erase 0) (l τ) (by simp) (l0 τ) (fun x hx => by
    simp only [Finset.mem_erase, Set.Finite.mem_toFinset, SetLike.mem_coe] at hx ⊢
    exact ⟨mul_ne_zero (l0 τ) hx.1, Vm τ x hx.2⟩)
  rw [Finset.card_erase_of_mem (by simp), ← Set.ncard_eq_toFinset_card _ fV, ha] at h1
  have a0 : a ≠ 0 := by
    rintro rfl
    obtain ⟨c, hc⟩ := Set.ncard_eq_one.1 ha
    have h2 : v ∈ ({c} : Set κ) := hc ▸ vV
    have h3 : 0 ∈ ({c} : Set κ) := hc ▸ V.zero_mem
    exact v0 (h2.trans h3.symm)
  have le := r2_num p1 a0 hb (hτ.dvd_of_pow_eq_one _ h1) hd hq
  have eq := Set.eq_of_subset_of_ncard_le sub ((Set.ncard_image_le fin).trans (by rw [hR, ha]; exact Nat.pow_le_pow_right (by omega) le)) (fin.image _)
  obtain ⟨σ, a, b, c⟩ : φ w' - φ w ∈ (V : Set κ) := eq ▸ ⟨w', hw', rfl⟩
  exact ⟨σ, a, b, hφ (inv σ w hw) hw' (by linear_combination c)⟩

variable {p : ℕ} [Fact p.Prime]
def algebraicIntegerValuationSubring (p : ℕ) [Fact p.Prime] : ValuationSubring (Qb p) := (Valued.v : Valuation (Qb p) NNReal).valuationSubring
theorem r2_O {x : Qb p} : x ∈ algebraicIntegerValuationSubring p ↔ ‖x‖ ≤ 1 := by
  rw [algebraicIntegerValuationSubring, Valuation.mem_valuationSubring_iff, PadicAlgCl.valuation_def]; rfl

theorem r2_red : ∃ (κ : Type) (_ : Field κ) (ρ : Qb p → κ), (p : κ) = 0 ∧ ρ 1 = 1 ∧ (∀ x y, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ρ (x - y) = ρ x - ρ y ∧ ρ (x * y) = ρ x * ρ y) ∧
    ∀ x, ‖x‖ ≤ 1 → (ρ x = 0 ↔ ‖x‖ < 1) := by
  classical
  let r := IsLocalRing.residue (algebraicIntegerValuationSubring p)
  have k : ∀ x : algebraicIntegerValuationSubring p, r x = 0 ↔ ‖x.1‖ < 1 := fun x => by
    rw [IsLocalRing.residue_eq_zero_iff]
    exact (Valuation.mem_maximalIdeal_iff (v := (Valued.v : Valuation (Qb p) NNReal)) (a := x)).trans (by rw [PadicAlgCl.valuation_def]; rfl)
  refine ⟨_, inferInstance, fun x => if h : x ∈ algebraicIntegerValuationSubring p then r ⟨x, h⟩ else 0, ?_, ?_, fun x y hx hy => ?_, fun x hx => ?_⟩
  · rw [← map_natCast r, k]; simpa using padicAlgCl_norm_prime_lt_one₂ (p := p)
  · simp only [one_mem, dif_pos]; exact map_one r
  · rw [← r2_O] at hx hy
    simp only [hx, hy, sub_mem hx hy, mul_mem hx hy, dif_pos]
    exact ⟨map_sub r ⟨x, hx⟩ ⟨y, hy⟩, map_mul r ⟨x, hx⟩ ⟨y, hy⟩⟩
  · rw [← r2_O] at hx
    simp only [hx, dif_pos]; exact k _
end ProPGrothendieck.CurveTowers.R
