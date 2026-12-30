import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InductiveStep
set_option autoImplicit false
open scoped NumberField Pointwise
open CharactersWithLocalConditions IsDedekindDomain NumberField

noncomputable section
namespace ArtinGaloisProofs.DihedralFieldConstruction

attribute [local instance] Ideal.Quotient.field

abbrev qq (k : Fld) (P : Ideal Zb) : ℕ := Nat.card (𝓞 k ⧸ P.under (𝓞 k))

section
variable {k N : Fld} [NumberField k] {P : Ideal Zb} [hP : P.IsMaximal]

lemma fin_res : Finite (𝓞 k ⧸ P.under (𝓞 k)) :=
  Ideal.finiteQuotientOfFreeOfNeBot _ (under_ne_bot k P)

lemma placeParameter_pos : 0 < qq k P := by
  have := fin_res (k := k) (P := P); exact Nat.card_pos

lemma frob_mk {φ : G} (h : IsFrob k P φ) {x : Zb} (hx : φ • x = x) (hx0 : x ∉ P) :
    Ideal.Quotient.mk P x ^ (qq k P - 1) = 1 := by
  have e := Ideal.Quotient.eq.2 (h.2 x)
  rw [hx, map_pow] at e
  have h0 : Ideal.Quotient.mk P x ≠ 0 := by rwa [Ne, Ideal.Quotient.eq_zero_iff_mem]
  have hq := placeParameter_pos (k := k) (P := P)
  have : Ideal.Quotient.mk P x * Ideal.Quotient.mk P x ^ (qq k P - 1) = Ideal.Quotient.mk P x * 1 := by
    rw [mul_one, ← pow_succ', Nat.sub_add_cancel hq]; exact e.symm
  exact mul_left_cancel₀ h0 this

omit [NumberField k] hP in
lemma mem_under {x : 𝓞 k} : algebraMap (𝓞 k) Zb x ∈ P ↔ x ∈ P.under (𝓞 k) := Iff.rfl

lemma dvd_q {r : ℕ} (hr : r.Prime) (hrP : (r : Zb) ∉ P) (hN : Dec P ⊓ Gal k ≤ Gal N)
    (hμ : ∀ z : Qb, z ^ r = 1 → z ∈ N) : r ∣ qq k P - 1 := by
  obtain ⟨φ, hφ⟩ := exists_frob k P
  have hφN : φ ∈ Gal N := hN ⟨frob_Dec hφ, hφ.1⟩
  have : NeZero r := ⟨hr.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb r
  have hζ' := hζ.toInteger_isPrimitiveRoot
  set Z : Zb := hζ.toInteger
  have hfix : φ • Z = Z := by
    apply NumberField.RingOfIntegers.ext
    exact mem_Gal.1 hφN ζ (hμ ζ hζ.pow_eq_one)
  have hZ : Z ∉ P := fun h => hP.ne_top ((Ideal.eq_top_iff_one _).2 (by
    rw [← hζ'.pow_eq_one]; exact P.pow_mem_of_mem h r hr.pos))
  have h1P : (1 : Zb) ∉ P := fun h => hP.ne_top ((Ideal.eq_top_iff_one _).2 h)
  have h1 : Z ^ (qq k P - 1) = 1 := by
    refine kummer_eq hrP h1P ?_ ?_
    · rw [← pow_mul, mul_comm, pow_mul, hζ'.pow_eq_one, one_pow, one_pow]
    · rw [← Ideal.Quotient.eq, map_pow, frob_mk hφ hfix hZ, map_one]
  exact hζ'.dvd_of_pow_eq_one _ h1

lemma exists_g0 {r : ℕ} (hr : r.Prime) (hrq : r ∣ qq k P - 1) :
    ∃ g₀ : 𝓞 k, g₀ ∉ P.under (𝓞 k) ∧ g₀ ^ ((qq k P - 1) / r) - 1 ∉ P.under (𝓞 k) := by
  classical
  have := fin_res (k := k) (P := P)
  set F := 𝓞 k ⧸ P.under (𝓞 k)
  have : Fintype F := Fintype.ofFinite F
  obtain ⟨γ, hγ⟩ := IsCyclic.exists_generator (α := Fˣ)
  have ho : orderOf γ = qq k P - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hγ, Nat.card_eq_fintype_card, Fintype.card_units,
      ← Nat.card_eq_fintype_card]
  have h2 : 1 < qq k P := Finite.one_lt_card
  have hlt : (qq k P - 1) / r < qq k P - 1 := Nat.div_lt_self (by omega) hr.one_lt
  have hpos : 0 < (qq k P - 1) / r := Nat.div_pos (Nat.le_of_dvd (by omega) hrq) hr.pos
  obtain ⟨g₀, hg⟩ := Ideal.Quotient.mk_surjective (γ : F)
  refine ⟨g₀, fun h => ?_, fun h => ?_⟩
  · rw [← Ideal.Quotient.eq_zero_iff_mem, hg] at h; exact γ.ne_zero h
  · rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, map_one, hg, sub_eq_zero] at h
    have : γ ^ ((qq k P - 1) / r) = 1 := Units.ext (by simpa using h)
    have := Nat.le_of_dvd hpos (ho ▸ orderOf_dvd_of_pow_eq_one this)
    omega
end
end ArtinGaloisProofs.DihedralFieldConstruction
