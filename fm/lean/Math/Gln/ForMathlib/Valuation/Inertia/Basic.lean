import Gln.ForMathlib.Valuation.AbsoluteValue.Basic

namespace ValuationSubring

variable {K Ω G : Type*} [Field K] [Field Ω] [Group G] [MulSemiringAction G Ω]
  (O : ValuationSubring Ω)

theorem residue_eq_iff_valuation_sub_lt_one {a b : O} :
    IsLocalRing.residue O a = IsLocalRing.residue O b ↔ O.valuation (a - b : Ω) < 1 :=
  Ideal.Quotient.eq.trans (O.valuation_lt_one_iff (a - b))

theorem charP_residueField {p : ℕ} (hp : p.Prime) (lt : O.valuation p < 1) :
    CharP (IsLocalRing.ResidueField O) p :=
  (CharP.charP_iff_prime_eq_zero hp).2 <| by
    simpa using (O.residue_eq_iff_valuation_sub_lt_one (a := p) (b := 0)).2 (by simpa using lt)

variable {O}

theorem map_mem_iff_of_dominates {Ω' : Type*} [Field Ω'] {O' : ValuationSubring Ω'}
    {φ : K →+* Ω} {ψ : K →+* Ω'} (mem : ∀ x, ψ x ∈ O' → φ x ∈ O)
    (lt_one : ∀ x, O'.valuation (ψ x) < 1 → O.valuation (φ x) < 1) (x : K) :
    φ x ∈ O ↔ ψ x ∈ O' := by
  have le : O.comap φ ≤ O'.comap ψ := nonunits_le_nonunits.1 fun y ↦ by
    simpa [← mem_nonunits_iff, mem_nonunits_iff_or] using lt_one y
  exact ⟨@le x, mem x⟩

theorem map_mem_iff_of_valuation_sub_pow_lt_one {φ ψ : K →+* Ω} {q : ℕ} (hq : q ≠ 0)
    (congruent : ∀ x, ψ x ∈ O → O.valuation (φ x - ψ x ^ q) < 1) (x : K) :
    φ x ∈ O ↔ ψ x ∈ O := by
  refine map_mem_iff_of_dominates (fun x hx ↦ ?_) (fun x hx ↦ ?_) x
  · simpa using O.add_mem _ _ (O.mem_of_valuation_le_one _ (congruent x hx).le) (pow_mem hx q)
  · have pow_lt : O.valuation (ψ x ^ q) < 1 := by simpa using pow_lt_one₀ zero_le hx hq
    simpa using O.valuation.map_add_lt (congruent x (O.mem_of_valuation_le_one _ hx.le)) pow_lt

theorem smul_mem_iff_of_valuation_smul_sub_lt_one {σ : G}
    (hσ : ∀ x ∈ O, O.valuation (σ • x - x) < 1) {x : Ω} : σ • x ∈ O ↔ x ∈ O :=
  map_mem_iff_of_valuation_sub_pow_lt_one (φ := MulSemiringAction.toRingHom G Ω σ) (ψ := .id Ω)
    one_ne_zero (by simpa using hσ) x

def inertia (O : ValuationSubring Ω) (G : Type*) [Group G] [MulSemiringAction G Ω] :
    Subgroup G where
  carrier := {σ | ∀ x ∈ O, O.valuation (σ • x - x) < 1}
  mul_mem' {σ τ} hσ hτ x hx := by
    have hτx : τ • x ∈ O := (O.smul_mem_iff_of_valuation_smul_sub_lt_one hτ).2 hx
    simpa only [mul_smul, sub_add_sub_cancel] using O.valuation.map_add_lt (hσ _ hτx) (hτ x hx)
  one_mem' := by simp
  inv_mem' {σ} hσ x hx := by
    have hσx : σ⁻¹ • x ∈ O := (O.smul_mem_iff_of_valuation_smul_sub_lt_one hσ).1 (by simpa using hx)
    simpa only [smul_inv_smul, O.valuation.map_sub_swap x] using hσ _ hσx

variable {σ : G}

theorem smul_mem_iff_of_mem_inertia (hσ : σ ∈ O.inertia G) {x : Ω} : σ • x ∈ O ↔ x ∈ O :=
  smul_mem_iff_of_valuation_smul_sub_lt_one hσ

variable (O) in
def IsFrobenius (p : ℕ) (σ : Ω ≃+* Ω) : Prop := ∀ a ∈ O, O.valuation (σ a - a ^ p) < 1

theorem IsFrobenius.map_mem_iff {p : ℕ} [NeZero p] {σ : Ω ≃+* Ω} (hσ : O.IsFrobenius p σ) (a : Ω) :
    σ a ∈ O ↔ a ∈ O :=
  map_mem_iff_of_valuation_sub_pow_lt_one (φ := σ.toRingHom) (ψ := .id Ω) (NeZero.ne p) hσ a

theorem IsFrobenius.mul {p : ℕ} {σ ρ : Ω ≃+* Ω} (hσ : O.IsFrobenius p σ)
    (hρ : ρ ∈ O.inertia (Ω ≃+* Ω)) : O.IsFrobenius p (σ * ρ) := fun a ha ↦ by
  have power : O.valuation (ρ a ^ p - a ^ p) < 1 ^ p :=
    O.valuation.map_pow_sub_pow_lt (hρ a ha) ((O.valuation_le_one_iff a).2 ha) p
  simpa using O.valuation.map_add_lt
    (hσ _ ((O.smul_mem_iff_of_valuation_smul_sub_lt_one hρ).2 ha)) (power.trans_eq (one_pow p))

theorem valuation_map_eq_of_forall_map_mem [MulArchimedean O.ValueGroup] {p : ℕ} [NeZero (p : Ω)]
    (lt : O.valuation (p : Ω) < 1) {σ : Ω →+* Ω} (maps : ∀ a ∈ O, σ a ∈ O) (a : Ω) :
    O.valuation (σ a) = O.valuation a := by
  obtain ⟨w, equiv⟩ := O.valuation.exists_isEquiv_real
  have mem_iff {a} : a ∈ O ↔ w a ≤ 1 :=
    (equiv.le_one_iff_le_one.trans (O.valuation_le_one_iff a)).symm
  have pos : 0 < w p := w.pos_iff.2 (NeZero.ne _)
  have le (a) : w (σ a) ≤ w a := by
    by_contra! larger
    obtain ⟨n, small : (w a / w (σ a)) ^ n < w p⟩ :=
      exists_pow_lt_of_lt_one pos ((div_lt_one larger.pos).2 larger)
    rw [div_pow, div_lt_iff₀' (pow_pos larger.pos n)] at small
    obtain ⟨m, above, below⟩ : ∃ m : ℤ, w a ^ n < w p ^ m ∧ w p ^ m < w (σ a) ^ n :=
      exists_zpow_btwn_of_lt_mul small (pow_pos larger.pos n) pos (equiv.lt_one_iff_lt_one.2 lt)
    have integral : a ^ n / p ^ m ∈ O := by
      simpa [mem_iff, div_le_one, zpow_pos pos] using above.le
    exact below.not_ge (by simpa [mem_iff, div_le_one, zpow_pos pos] using maps _ integral)
  obtain rfl | ne := eq_or_ne a 0
  · simp
  · exact equiv.eq_iff.1 ((le a).antisymm (by simpa [inv_le_inv₀, zero_lt_iff, ne] using le a⁻¹))

end ValuationSubring
