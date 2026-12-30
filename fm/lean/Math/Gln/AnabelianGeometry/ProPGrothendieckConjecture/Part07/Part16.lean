import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Part07

noncomputable section
namespace ProPGrothendieck
namespace FinitelyGeneratedFields

def ZQ' : Prop := ∀ (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [inst : Algebra ℚ Ω] [@IsAlgClosure ℚ Ω _ _ inst _]
    (ψ : (@AlgEquiv ℚ Ω Ω _ _ _ inst inst) →* ℤ_[p]ˣ), p ≠ 2 → Continuous ψ →
    (∀ (ι : algebraicClosure ℚ Ω →+* PadicAlgCl p) (s : Ω ≃ₐ[ℚ] Ω), IsInducedByPadicInertia ℚ ι s → (ψ ^ (p - 1)) s = 1) → ψ ^ (p - 1) = 1

example : ZQ' ↔ CharacterFinitenessAuxiliary := by
  unfold ZQ' CharacterFinitenessAuxiliary CharacterFiniteOfFiniteOnInertia
  simp only [MonoidHom.ext_iff, MonoidHom.pow_apply, MonoidHom.one_apply]

theorem rootOfUnity_eq_of_valuation_sub_lt_one₂ {Ω : Type} [Field Ω] (V : ValuationSubring Ω) {N : ℕ} (hN : V.valuation N = 1) {a b : Ω}
    (ha : a ^ N = 1) (hb : b ^ N = 1) (h : V.valuation (a - b) < 1) : a = b := by
  have hN0 : N ≠ 0 := by rintro rfl; simp at hN
  have hb0 : b ≠ 0 := by rintro rfl; simp [hN0] at hb
  have hv : ∀ c : Ω, c ^ N = 1 → V.valuation c = 1 := fun c hc => by
    have : V.valuation c ^ N = 1 := by rw [← map_pow, hc, map_one]
    exact (pow_eq_one_iff_left hN0).1 this
  set c := a / b with hc
  have hcN : c ^ N = 1 := by rw [hc, div_pow, ha, hb, div_one]
  have h1 : V.valuation (1 - c) < 1 := by
    have : 1 - c = -(a - b) / b := by rw [hc]; field_simp; ring
    rw [this, map_div₀, Valuation.map_neg, hv b hb, div_one]; exact h
  have h2 : ∀ i : ℕ, V.valuation (1 - c ^ i) < 1 := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      have : 1 - c ^ (i + 1) = (1 - c ^ i) + c ^ i * (1 - c) := by ring
      rw [this]
      refine Valuation.map_add_lt _ ih ?_
      rw [map_mul, map_pow, hv c hcN, one_pow, one_mul]; exact h1
  by_contra hne
  have hc1 : c - 1 ≠ 0 := by
    rw [sub_ne_zero, hc, Ne, div_eq_one_iff_eq hb0]; exact hne
  have hs : ∑ i ∈ Finset.range N, c ^ i = 0 := by
    have := geom_sum_mul c N
    rw [hcN, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_right hc1
  have : (N : Ω) = ∑ i ∈ Finset.range N, (1 - c ^ i) := by
    rw [Finset.sum_sub_distrib, hs]; simp
  have h3 := Valuation.map_sum_lt V.valuation (s := Finset.range N) (f := fun i => 1 - c ^ i) one_ne_zero fun i _ => h2 i
  rw [← this, hN] at h3
  exact lt_irrefl _ h3

theorem map_character_inertia_eq_of_valuation_preserving (hKM : KummerResolvents) (hTM : TM) {F Ω : Type} [Field F] [CharZero F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (V : ValuationSubring Ω) {N : ℕ} (hN : V.valuation N = 1) (χ : (Ω ≃ₐ[F] Ω) →* Ωˣ) (hχ : IsLocallyConstant χ)
    (hχN : ∀ g, χ g ^ N = 1) (g s : Ω ≃ₐ[F] Ω) (hg : In V g) (hs : ∀ x, V.valuation (s x) = V.valuation x) :
    s (χ g) = χ g := by
  let H : Subgroup (Ω ≃ₐ[F] Ω) := fixingSubgroup _ {z : Ω | z ^ N = 1}
  have hH : ∀ t : Ω ≃ₐ[F] Ω, t ∈ H ↔ ∀ z : Ω, z ^ N = 1 → t z = z := fun t => mem_fixingSubgroup_iff _
  have hχ' : ∀ t, (χ t : Ω) ^ N = 1 := fun t => by rw [← Units.val_pow_eq_pow_val, hχN, Units.val_one]
  have hgH : g ∈ H := (hH g).2 fun z hz => (hTM Ω V g.toRingEquiv s.toRingEquiv N 0 z 0 hN hg hs).1 hz
  have hsH : s * g * s⁻¹ ∈ H := (hH _).2 fun z hz => by
    have : g (s⁻¹ z) = s⁻¹ z := (hH g).1 hgH _ (by rw [← map_pow, hz, map_one])
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, this, ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
  obtain ⟨r, hr0, hr⟩ := hKM F Ω H (χ.comp H.subtype) (hχ.comp_continuous continuous_subtype_val)
    fun t u => (hH t.1).1 t.2 _ (hχ' _)
  have e : χ (s * g * s⁻¹) = χ g := by rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm]
  have h1 := hr ⟨g, hgH⟩
  have h2 := hr ⟨_, hsH⟩
  simp only [MonoidHom.comp_apply, Subgroup.subtype_apply, e] at h1 h2
  exact ((hTM Ω V g.toRingEquiv s.toRingEquiv N r (χ g) (χ g) hN hg hs).2 hr0 (hχ' g) (hχ' g) h1 h2).symm

theorem valuation_lt_one_iff_norm_embedding_lt_one {Ω : Type} [Field Ω] [CharZero Ω] (V : ValuationSubring Ω) {q : ℕ} [Fact q.Prime]
    (j : algebraicClosure ℚ Ω →+* PadicAlgCl q) (hj : ∀ x, ‖j x‖ ≤ 1 ↔ x.1 ∈ V) (x : algebraicClosure ℚ Ω) :
    V.valuation x.1 < 1 ↔ ‖j x‖ < 1 := by
  by_cases h0 : x = 0
  · simp [h0]
  have h1 : x.1 ≠ 0 := fun h => h0 (Subtype.ext h)
  have h2 : 0 < ‖j x‖ := norm_pos_iff.2 ((map_ne_zero j).2 h0)
  have h3 : 0 < V.valuation x.1 := zero_lt_iff.2 ((map_ne_zero _).2 h1)
  have := hj x⁻¹
  rw [map_inv₀, norm_inv, inv_le_one₀ h2, ← V.valuation_le_one_iff, IntermediateField.coe_inv, map_inv₀, inv_le_one₀ h3] at this
  rw [← not_le, ← not_le, this]

theorem isFinitelyGeneratedField_rat : IsFinitelyGeneratedField ℚ := ⟨∅, Subsingleton.elim _ _⟩

theorem exists_frobenius_valuation_sub_pow_lt_one (hCJ : PlaceExtensionsConjugate) (hFB : FrobeniusElementsExist₂) {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] (V : ValuationSubring Ω) {q : ℕ} [Fact q.Prime]
    (j : algebraicClosure ℚ Ω →+* PadicAlgCl q) (hj : ∀ x, ‖j x‖ ≤ 1 ↔ x.1 ∈ V) :
    ∃ (s : Ω ≃ₐ[ℚ] Ω) (n : ℕ), 1 ≤ n ∧ (∀ x, V.valuation (s x) = V.valuation x) ∧
      ∀ x ∈ V, V.valuation (s x - x ^ q ^ n) < 1 := by
  obtain ⟨s, n, hn, hs⟩ := ((hFB ℚ Ω isFinitelyGeneratedField_rat).1 q j).exists
  have ha : ∀ x : Ω, x ∈ algebraicClosure ℚ Ω := fun x =>
    mem_algebraicClosure_iff.2 (IsAlgClosure.isAlgebraic.isAlgebraic x)
  refine ⟨s, n, hn, (hCJ ℚ Ω V V).2 s fun x => ?_, fun x hx => ?_⟩
  · rw [← hj ⟨s x, ha _⟩, ← hj ⟨x, ha _⟩, (hs ⟨x, ha _⟩ ⟨s x, ha _⟩ rfl).1]
  · have := (hs ⟨x, ha _⟩ ⟨s x, ha _⟩ rfl).2 ((hj ⟨x, ha _⟩).2 hx)
    rw [← map_pow, ← map_sub, ← valuation_lt_one_iff_norm_embedding_lt_one V j hj] at this
    exact this

theorem valuation_prime_pow_eq_one_of_ne {Ω : Type} [Field Ω] [CharZero Ω] (V : ValuationSubring Ω) {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hq : q ≠ p)
    (j : algebraicClosure ℚ Ω →+* PadicAlgCl q) (hj : ∀ x, ‖j x‖ ≤ 1 ↔ x.1 ∈ V) (m : ℕ) :
    V.valuation ((p ^ m : ℕ) : Ω) = 1 := by
  rw [Nat.cast_pow, map_pow]
  suffices V.valuation (p : Ω) = 1 by rw [this, one_pow]
  refine le_antisymm ((V.valuation_le_one_iff _).2 (natCast_mem V p)) (not_lt.1 fun h => ?_)
  have := (valuation_lt_one_iff_norm_embedding_lt_one V j hj (p : algebraicClosure ℚ Ω)).1 (by simpa using h)
  rw [map_natCast, ← map_natCast (algebraMap ℚ_[q] (PadicAlgCl q)), PadicAlgCl.norm_extends, Padic.norm_natCast_lt_one_iff,
    Nat.prime_dvd_prime_iff_eq Fact.out Fact.out] at this
  exact hq this

theorem zq : PlaceExtensionsConjugate → KummerResolvents → TM → FiniteCharactersSeePrincipalUnits → FrobeniusElementsExist₂ → RatNoUnramifiedExtension₂ → DL → CharacterFinitenessAuxiliary := by
  intro hCJ hKM hTM hAB hFB hMK hDL p _ Ω _ inst hcl ψ hp hψ hLi
  have : CharZero Ω := algebraRat.charZero Ω
  obtain rfl : inst = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed ℚ
  have hp1 : p - 1 ≠ 0 := by have := (Fact.out : p.Prime).two_le; omega
  have hIn : ∀ (V : ValuationSubring Ω) (g : Ω ≃ₐ[ℚ] Ω), In V g → ψ g ^ (p - 1) = 1 := by
    intro V g hg
    by_cases hV : V = ⊤
    · have : g = 1 := by
        ext x
        by_contra hne
        have hx : g x - x ≠ 0 := sub_ne_zero.2 hne
        have h1 := hg x (hV ▸ ValuationSubring.mem_top x)
        have h2 := (V.valuation_le_one_iff (g x - x)⁻¹).2 (hV ▸ ValuationSubring.mem_top _)
        rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 hx))] at h2
        exact absurd h1 (not_lt.2 h2)
      rw [this, map_one, one_pow]
    obtain ⟨q, hq, j, hj, hl⟩ := hDL Ω V hV
    by_cases hqp : q = p
    · subst hqp
      exact hLi j g (hl g hg)
    obtain ⟨s, n, hn, hs, hfr⟩ := exists_frobenius_valuation_sub_pow_lt_one hCJ hFB V j hj
    by_contra hu
    have hQ : 1 < q ^ n := Nat.one_lt_pow (by omega) hq.out.one_lt
    have hu' : (ψ g ^ (q ^ n - 1)) ^ (p - 1) ≠ 1 := by
      rw [← pow_mul]
      exact (hAB p Ω _ hp hu).1 _ (mul_ne_zero (by omega) hp1)
    obtain ⟨m, κ, hκ, hκm, hκu⟩ := (hAB p Ω _ hp hu').2
    have hN := valuation_prime_pow_eq_one_of_ne V hqp j hj m
    have hχN : ∀ t, (κ.comp ψ) t ^ p ^ m = 1 := fun t => by
      rw [MonoidHom.comp_apply, ← MonoidHom.pow_apply, hκm, MonoidHom.one_apply]
    have h1 := map_character_inertia_eq_of_valuation_preserving hKM hTM V hN (κ.comp ψ) (hκ.comp_continuous hψ) hχN g s hg hs
    set a := (κ.comp ψ) g with ha
    have haN : (a : Ω) ^ p ^ m = 1 := by rw [← Units.val_pow_eq_pow_val, hχN, Units.val_one]
    have haV : (a : Ω) ∈ V := by
      rw [← V.valuation_le_one_iff, ← pow_le_one_iff (pow_ne_zero m (Fact.out : p.Prime).ne_zero), ← map_pow, haN, map_one]
    have h2 := hfr _ haV
    rw [h1] at h2
    have h3 := rootOfUnity_eq_of_valuation_sub_lt_one₂ V hN haN (by rw [← pow_mul, mul_comm, pow_mul, haN, one_pow]) h2
    apply hκu
    rw [map_pow]
    have h4 : a = a ^ q ^ n := Units.ext (by rw [Units.val_pow_eq_pow_val]; exact h3)
    have h5 : a ^ (q ^ n - 1) * a = 1 * a := by rw [pow_sub_one_mul (by omega), one_mul, ← h4]
    exact mul_right_cancel h5
  intro s
  by_contra hu
  obtain ⟨m, κ, hκ, hκm, hκu⟩ := (hAB p Ω _ hp hu).2
  let U : OpenNormalSubgroup (Ω ≃ₐ[ℚ] Ω) :=
    { toSubgroup := (κ.comp ψ).ker
      isOpen' := (hκ.comp_continuous hψ).isOpen_fiber 1
      isNormal' := inferInstance }
  refine hκu (hMK Ω U (fun V g hg => ?_) s)
  change κ (ψ g) = 1
  have h1 : κ (ψ g) ^ (p - 1) = 1 := by rw [← map_pow, hIn V g hg, map_one]
  have h2 : κ (ψ g) ^ p ^ m = 1 := by rw [← MonoidHom.pow_apply, hκm, MonoidHom.one_apply]
  have hc : (p - 1).Coprime (p ^ m) := by
    refine Nat.Coprime.pow_right m ?_
    exact (Nat.coprime_self_sub_left (Fact.out : p.Prime).one_le).2 (Nat.coprime_one_left p)
  exact (pow_eq_one_iff_of_coprime hc).1 ⟨h1, h2⟩

end FinitelyGeneratedFields
end ProPGrothendieck
