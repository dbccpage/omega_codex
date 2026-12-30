import Gln.AnabelianGeometry.PadicSection.Excision.Inertia

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Excision
open SectionsAndComplements.FunctionField₂ Curve Filter Topology
open scoped Pointwise IntermediateField ENNReal NNReal

variable {p : ℕ} [Fact p.Prime] {X : Curve p} {W Z : X.Cover} {v w : ValuationSubring X.Ω} {l n : ℕ}
  [Fact l.Prime] {γ δ σ : X.Galois} {c : X.Galois → ℚ_[l]} {s ζ : X.Ω}

def IsUnramifiedCharacter (W : X.Cover) (v : ValuationSubring X.Ω) (c : X.Galois → ℚ_[l]) : Prop :=
  ∀ w < v, ∀ σ ∈ decomposition W v, σ • w = w → c σ = 0

namespace Ramification

theorem not_dvd_pow (hl : l ≠ p) (n : ℕ) : ¬ p ∣ l ^ n := fun h =>
  hl ((Nat.prime_dvd_prime_iff_eq Fact.out Fact.out).1 ((Fact.out : p.Prime).dvd_of_dvd_pow h)).symm

theorem isCharacterOn_conj (hγ : γ ∈ decomposition Z v)
    (hc : IsCharacterOn (decomposition (Z ⊔ X.geometric) v) c) :
    IsCharacterOn (decomposition (Z ⊔ X.geometric) v) fun σ => c (γ⁻¹ * σ * γ) :=
  ⟨hc.continuousOn.comp (by fun_prop) fun _ => conj_mem_decomposition hγ, fun σ hσ τ hτ => by
    rw [← hc.map_mul _ (conj_mem_decomposition hγ hσ) _ (conj_mem_decomposition hγ hτ)]; congr 1; group⟩

theorem isCharacterOn_div {D : Subgroup X.Galois} (hc : IsCharacterOn D c) (a : ℚ_[l]) :
    IsCharacterOn D fun σ => c σ / a :=
  ⟨hc.continuousOn.div_const a, fun σ hσ τ hτ => by rw [hc.map_mul σ hσ τ hτ, add_div]⟩

theorem toZModPow_eq_zero_iff (a : ℤ_[l]) : a.toZModPow n = 0 ↔ ‖a‖ ≤ (l : ℝ) ^ (-n : ℤ) := by
  rw [PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow, RingHom.mem_ker]

variable (l) in
def cyclotomic : X.Galois →* ℤ_[l]ˣ :=
  (cyclotomicCharacter X.Ω l).comp (MulSemiringAction.toRingEquiv X.Galois X.Ω)

theorem apply_eq_pow_cyclotomic (γ : X.Galois) (hζ : ζ ^ l ^ n = 1) :
    γ ζ = ζ ^ ((cyclotomic l γ).1.toZModPow n).val :=
  cyclotomicCharacter.spec l (MulSemiringAction.toRingEquiv X.Galois X.Ω γ) ζ hζ

end Ramification
open Ramification

theorem IsCharacterOn.exists_norm_le (hc : IsCharacterOn (decomposition W v) c) :
    ∃ τ ∈ decomposition W v, ∀ σ ∈ decomposition W v, ‖c σ‖ ≤ ‖c τ‖ :=
  ((InfiniteGalois.fixingSubgroup_isClosed W).inter (isClosed_stabilizer v)).isCompact.exists_isMaxOn
    ⟨1, (decomposition W v).one_mem⟩ hc.continuousOn.norm

theorem IsCharacterOn.exists_kummer (hc : IsCharacterOn (decomposition W v) c) (hv : X.IsTypeTwo v)
    (hW : X.geometric ≤ W) (hl : l ≠ p) (h1 : ∀ σ ∈ decomposition W v, ‖c σ‖ ≤ 1) (hζ : ζ ^ l ^ n = 1) :
    ∃ s : X.Ω, v.valuation s = 1 ∧ s ^ l ^ n ∈ W ∧ ∀ σ (hσ : σ ∈ decomposition W v),
      σ s = ζ ^ (PadicInt.toZModPow n ⟨c σ, h1 σ hσ⟩).val * s := by
  let a (σ : decomposition W v) : ℤ_[l] := ⟨c σ, h1 σ σ.2⟩
  have add (σ τ) : a (σ * τ) = a σ + a τ := Subtype.ext (hc.map_mul σ σ.2 τ τ.2)
  have one : a 1 = 0 := by simpa using add 1 1
  have cont : Continuous a :=
    (hc.continuousOn.comp_continuous continuous_subtype_val Subtype.prop).subtype_mk _
  have loc : IsLocallyConstant (PadicInt.toZModPow (p := l) n) :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun x => by
      filter_upwards [Metric.closedBall_mem_nhds x
        (zpow_pos (Nat.cast_pos.2 (Fact.out : l.Prime).pos) (-n : ℤ))] with y hy
      rwa [← sub_eq_zero, ← map_sub, toZModPow_eq_zero_iff, ← dist_eq_norm]
  obtain ⟨s, h₁, h₂, h₃⟩ := exists_kummer_unit hv hW (not_dvd_pow hl n)
    { toFun σ := ζ ^ ((a σ).toZModPow n).val
      map_one' := by simp [one]
      map_mul' σ τ := by rw [add, map_add, ZMod.val_add, ← pow_eq_pow_mod _ hζ, pow_add] }
    ((loc.comp_continuous cont).comp fun m => ζ ^ m.val)
    fun σ => (pow_right_comm ζ _ _).trans (by rw [hζ, one_pow])
  exact ⟨s, h₁, h₂, fun σ hσ => h₃ ⟨σ, hσ⟩⟩

theorem IsUnramifiedCharacter.isUnramifiedAt (h : IsUnramifiedCharacter W v c) (hv : X.IsTypeTwo v)
    (hW : X.geometric ≤ W) (hn : ¬ p ∣ n) (h0 : s ≠ 0) (hs : s ^ n ∈ W)
    (hker : ∀ σ ∈ decomposition W v, c σ = 0 → σ s = s) : IsUnramifiedAt W v n s := by
  refine ⟨h0, hs, fun w hw => ?_⟩
  rcases hw.eq_or_lt with rfl | hw
  · obtain ⟨a, ha, e⟩ := exists_constant_valuation_eq hv s
    exact ⟨a, hW (mem_geometric_of_isAlgebraic ha), e⟩
  refine Inertia.exists_valuation_eq hv hW hw hn h0 hs fun σ hσ => ?_
  obtain ⟨hσW, hσw⟩ := mem_decomposition.1 hσ
  have hD : σ ∈ decomposition W v := ⟨hσW, Inertia.smul_eq_of_le hv hw.le (hσw.trans_le hw.le)⟩
  exact hker σ hD (h w hw σ hD hσw)

theorem exists_finset_norm_le (hv : X.IsTypeTwo v) (hW : X.geometric ≤ W) (hl : l ≠ p)
    (hfin : (unramifiedCharacters W v l).Finite) :
    ∃ T : Finset (decomposition W v), ∀ c : X.Galois → ℚ_[l], IsCharacterOn (decomposition W v) c →
      IsUnramifiedCharacter W v c → ∃ τ ∈ T, ∀ σ ∈ decomposition W v, ‖c σ‖ ≤ ‖c τ‖ := by
  classical
  choose! pick hpick using fun (χ : decomposition W v → X.Ω) (h : ∃ σ, χ σ ≠ 1) => h
  refine ⟨insert 1 (hfin.toFinset.image pick), fun c hc hu => ?_⟩
  obtain ⟨τ, hτ, hmax⟩ := hc.exists_norm_le
  by_cases h0 : c τ = 0
  · exact ⟨1, by simp, fun σ hσ => (hmax σ hσ).trans (by simp [h0])⟩
  have h1 (σ) (hσ : σ ∈ decomposition W v) : ‖c σ / c τ‖ ≤ 1 := by
    rw [norm_div]; exact div_le_one_of_le₀ (hmax σ hσ) (norm_nonneg _)
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot X.Ω (l ^ 1)
  obtain ⟨s, hs1, hs, e⟩ := (isCharacterOn_div hc (c τ)).exists_kummer hv hW hl h1 hζ.pow_eq_one
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs1
  have key (a : ℤ_[l]) : ζ ^ (a.toZModPow 1).val = 1 ↔ ‖a‖ < 1 := by
    rw [hζ.pow_eq_one_iff_dvd, ← ZMod.natCast_eq_zero_iff, ZMod.natCast_zmod_val,
      toZModPow_eq_zero_iff, PadicInt.norm_le_pow_iff_norm_lt_pow_add_one]
    simp
  have fixed (σ) (hσ : σ ∈ decomposition W v) : σ s / s = 1 ↔ ‖c σ‖ < ‖c τ‖ := by
    rw [e σ hσ, mul_div_cancel_right₀ _ hs0, ← div_lt_one (norm_pos_iff.2 h0), ← norm_div]
    exact key _
  have unr := hu.isUnramifiedAt hv hW (not_dvd_pow hl 1) hs0 hs fun σ hσ h =>
    eq_of_div_eq_one ((fixed σ hσ).2 (by simpa [h] using h0))
  rw [pow_one] at unr
  refine ⟨pick fun σ => σ.1 s / s, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
    (hfin.mem_toFinset.2 ⟨s, unr, fun _ => rfl⟩)), fun σ hσ => (hmax σ hσ).trans (not_lt.1 fun h => ?_)⟩
  exact hpick (fun σ => σ.1 s / s) ⟨⟨τ, hτ⟩, fun h => ((fixed τ hτ).1 h).false⟩
    ((fixed _ (Subtype.prop _)).2 h)

namespace Ramification

theorem mul_apply_conj (hv : X.IsTypeTwo v) (hW : X.geometric ≤ W) (hl : l ≠ p) (hw : w < v)
    (hc : IsCharacterOn (decomposition W v) c) (hσ : σ ∈ decomposition W v) (hσw : σ • w = w)
    (hδ : δ • w = w) (hσδ : δ⁻¹ * σ * δ ∈ decomposition W v) (a : ℤ_[l])
    (ha : ∀ (n : ℕ) (ζ : X.Ω), ζ ^ l ^ n = 1 → δ ζ = ζ ^ (a.toZModPow n).val) :
    a * c (δ⁻¹ * σ * δ) = c σ := by
  obtain ⟨τ, -, hmax⟩ := hc.exists_norm_le
  obtain ⟨b, hb⟩ := NormedField.exists_lt_norm ℚ_[l] ‖c τ‖
  have h1 (σ) (hσ : σ ∈ decomposition W v) : ‖c σ / b‖ ≤ 1 := by
    rw [norm_div]; exact div_le_one_of_le₀ ((hmax σ hσ).trans hb.le) (norm_nonneg _)
  rw [← div_left_inj' (norm_pos_iff.1 ((norm_nonneg _).trans_lt hb)), mul_div_assoc]
  let x : ℤ_[l] := ⟨_, h1 _ hσδ⟩
  let y : ℤ_[l] := ⟨_, h1 _ hσ⟩
  refine congrArg Subtype.val (show a * x = y from PadicInt.ext_of_toZModPow.1 fun n => ?_)
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot X.Ω (l ^ n)
  obtain ⟨s, hs1, -, e⟩ := (isCharacterOn_div hc b).exists_kummer hv hW hl h1 hζ.pow_eq_one
  have root (m : ℕ) : (ζ ^ m) ^ l ^ n = 1 := by rw [pow_right_comm, hζ.pow_eq_one, one_pow]
  refine ZMod.val_injective _ (hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) ?_)
  refine Inertia.tame_eq hv hw (le_iff_fixingSubgroup_le.1 hW hσ.1) hσw (not_dvd_pow hl n)
    (by rintro rfl; simp at hs1) (valuation_apply_of_smul_eq hδ s) (e σ hσ) ?_ (root _) (root _)
  rw [map_mul, ZMod.val_mul, ← pow_eq_pow_mod _ hζ.pow_eq_one, pow_mul, ← ha n ζ hζ.pow_eq_one,
    ← map_pow, ← map_mul, ← e _ hσδ]
  simp

theorem exists_pow_mul_apply_conj [FiniteDimensional X.F Z] (hv : X.IsTypeTwo v) (hl : l ≠ p)
    (hγ : γ ∈ decomposition Z v) (hpro : IsProElement l γ) (hw : w < v)
    (hσ : σ ∈ decomposition (Z ⊔ X.geometric) v) (hσw : σ • w = w) :
    ∃ n : ℕ, ∀ c : X.Galois → ℚ_[l], IsCharacterOn (decomposition (Z ⊔ X.geometric) v) c →
      ((cyclotomic l γ).1 : ℚ_[l]) ^ l ^ n * c ((γ ^ l ^ n)⁻¹ * σ * γ ^ l ^ n) = c σ := by
  obtain ⟨n, hn⟩ := (Tendsto.eventually hpro (Inertia.eventually_mem_fibre Z hv hw)).exists
  refine ⟨n, fun c hc => ?_⟩
  have hg := pow_mem hγ (l ^ n)
  rw [← PadicInt.coe_pow, ← Units.val_pow_eq_pow_val, ← map_pow]
  generalize γ ^ l ^ n = g at hn hg
  obtain ⟨τ, hτW, e⟩ := mem_fibre_iff_smul.1 (mem_fibre_comm.1 (hn hg.2))
  have hτ : τ ∈ decomposition (Z ⊔ X.geometric) v :=
    ⟨hτW, Inertia.smul_eq_of_le hv (Inertia.smul_lt hg.2 hw).le (e.trans_le hw.le)⟩
  have hστ := mul_mem (mul_mem (inv_mem hτ) hσ) hτ
  have conj : (τ * g)⁻¹ * σ * (τ * g) = g⁻¹ * (τ⁻¹ * σ * τ) * g := by group
  rw [← mul_apply_conj hv le_sup_right hl hw hc hσ hσw ((mul_smul τ g w).trans e)
    (by rw [conj]; exact conj_mem_decomposition hg hστ) (cyclotomic l g) fun n ζ hζ => ?_, conj]
  · have h₁ := (isCharacterOn_conj hg hc).map_mul τ hτ _ hστ
    have h₂ := (isCharacterOn_conj hg hc).map_mul σ hσ τ hτ
    rw [show τ * (τ⁻¹ * σ * τ) = σ * τ by group] at h₁
    congr 1
    linear_combination h₁ - h₂
  · rw [AlgEquiv.mul_apply, apply_eq_pow_cyclotomic g hζ, map_pow, mem_fixingSubgroup_geometric.1
      (mem_fixingSubgroup_sup.1 hτW).2 ζ (isAlgebraic_of_pow_eq_one (NeZero.ne _) hζ)]

open IsLocalRing in
theorem exists_apply_eq_pow (hv : X.IsPadic v) (hγ : γ • v = v) (hn : ¬ p ∣ n) :
    ∃ j : ℕ, ∀ ζ : X.Ω, ζ ^ n = 1 → γ ζ = ζ ^ p ^ j := by
  have : NeZero n := ⟨by rintro rfl; simp at hn⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot X.Ω n
  have unit : v.valuation ζ = 1 :=
    (pow_eq_one_iff_left this.1).1 (by rw [← map_pow, hζ.pow_eq_one, map_one])
  let z : v := ⟨ζ, (v.valuation_le_one_iff _).1 unit.le⟩
  let g : v.decompositionSubgroup X.F := ⟨γ, hγ⟩
  have := hv.charP
  let := ZMod.algebra (ResidueField v) p
  let ψ := MulSemiringAction.toRingHom _ (ResidueField v) g
  let φ : ResidueField v →ₐ[ZMod p] ResidueField v :=
    ⟨ψ, RingHom.congr_fun (RingHom.ext_zmod (ψ.comp (algebraMap _ _)) (algebraMap _ _))⟩
  let K := (ZMod p)⟮residue v z⟯
  have : FiniteDimensional (ZMod p) K := IntermediateField.adjoin.finiteDimensional <|
    .of_pow (NeZero.pos n) (by
      rw [← map_pow, show z ^ n = 1 from Subtype.ext hζ.pow_eq_one, map_one]; exact isIntegral_one)
  have : Finite K := Module.finite_of_finite (ZMod p)
  obtain ⟨j, hj⟩ := (FiniteField.bijective_frobeniusAlgHom_pow (ZMod p) K).2 (φ.restrictNormal K)
  have e := φ.restrictNormal_commutes K (IntermediateField.AdjoinSimple.gen _ _)
  rw [← hj, AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate, ZMod.card, map_pow] at e
  have e : residue v (g • z - z ^ p ^ j.1) = 0 := by rw [map_sub, map_pow, sub_eq_zero]; exact e.symm
  rw [residue_eq_zero_iff, v.valuation_lt_one_iff] at e
  have e : γ ζ = ζ ^ p ^ j.1 := eq_of_pow_eq_of_valuation_lt hv hn
    (by rw [← map_pow, pow_right_comm, hζ.pow_eq_one]; simp) (by rwa [map_pow, unit, one_pow])
  refine ⟨j, fun ξ hξ => ?_⟩
  obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hξ
  rw [map_pow, e, pow_right_comm]

theorem cyclotomic_pow_ne_one (hv : X.IsPadic v) (hl : l ≠ p) (hγ : γ • v = v) (hpro : IsProElement l γ)
    (hnon : X.IsNoninertial γ) (n : ℕ) : cyclotomic l γ ^ l ^ n ≠ 1 := by
  intro h
  have pp : p.Prime := Fact.out
  have pl : l.Prime := Fact.out
  let degree := Function.minimalPeriod fun x : X.Ω => x ^ p
  have dvd_iff (x j) : degree x ∣ j ↔ x ^ p ^ j = x := by
    rw [← Function.isPeriodicPt_iff_minimalPeriod_dvd, Function.IsPeriodicPt, pow_iterate]; rfl
  have euler {x m} (hm : ¬ p ∣ m) (hx : x ^ m = 1) : degree x ∣ m.totient := (dvd_iff _ _).2 <|
    (pow_eq_pow_of_modEq (Nat.ModEq.pow_totient (pp.coprime_iff_not_dvd.2 hm)) hx).trans (pow_one x)
  have mix {t a b i k : ℕ} (h₁ : t ∣ l ^ k * a) (h₂ : t ∣ l ^ i * b) (hb : ¬ l ∣ b) : t ∣ l ^ i * a := by
    have := Nat.dvd_gcd (m := l ^ i * a * l ^ k) (n := l ^ i * a * b)
      (h₁.trans ⟨l ^ i, by ring⟩) (h₂.trans ⟨a, by ring⟩)
    rwa [Nat.gcd_mul_left, (pl.coprime_iff_not_dvd.2 hb).pow_left k, mul_one] at this
  obtain ⟨m, ζ, hm, hζ, moved⟩ := hnon
  obtain ⟨e, he⟩ := (Tendsto.eventually hpro
    ((stabilizer_isOpen_of_isIntegral (K := X.F) ζ).mem_nhds (one_mem _))).exists
  obtain ⟨b, o, ho, hbo⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := m.totient)
    (by rw [Ne, Nat.totient_eq_zero]; rintro rfl; simp at hm) l pl.ne_one
  obtain ⟨k, hk⟩ : ∃ k, p ^ (l ^ (n + b) * (l - 1)) < l ^ (k + 1) :=
    ⟨_, (Nat.lt_succ_self _).trans (Nat.lt_pow_self pl.one_lt)⟩
  obtain ⟨ξ, hξ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot X.Ω (l ^ (k + 1))
  obtain ⟨j, hj⟩ := exists_apply_eq_pow hv hγ (pp.not_dvd_mul hm (not_dvd_pow hl (k + 1)))
  have fixed {x} (hx : x ^ (m * l ^ (k + 1)) = 1) (N : ℕ) : (γ ^ N) x = x ↔ degree x ∣ N * j := by
    rw [dvd_iff]
    refine Eq.congr_left ?_
    induction N with
    | zero => simp
    | succ N ih => rw [pow_succ, AlgEquiv.mul_apply, hj x hx, map_pow, ih]; ring
  have hζ' : ζ ^ (m * l ^ (k + 1)) = 1 := by rw [pow_mul, hζ, one_pow]
  have h₁ := (fixed hζ' _).1 he
  have h₂ := (fixed (x := ξ) (by rw [pow_mul', hξ.pow_eq_one, one_pow]) (l ^ n)).1 (by
    rw [apply_eq_pow_cyclotomic _ hξ.pow_eq_one, map_pow, h, Units.val_one, map_one,
      ZMod.val_one_eq_one_mod, ← pow_eq_pow_mod _ hξ.pow_eq_one, pow_one])
  rw [Ne, hj ζ hζ', ← dvd_iff] at moved
  obtain ⟨i, j, hlj, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := j)
    (by rintro rfl; simp at moved) l pl.ne_one
  rw [← mul_assoc, ← pow_add] at h₁ h₂
  rcases le_total b i with hi | hi
  · exact moved ((mix h₁ (hbo ▸ euler hm hζ) ho).trans (mul_dvd_mul_right (pow_dvd_pow l hi) _))
  have h₃ := (mix (Nat.totient_prime_pow_succ pl k ▸ euler (not_dvd_pow hl _) hξ.pow_eq_one) h₂ hlj).trans
    (mul_dvd_mul_right (pow_dvd_pow l (Nat.add_le_add_left hi n)) _)
  have big := Nat.one_lt_pow (mul_ne_zero (NeZero.ne (l ^ (n + b))) (Nat.sub_ne_zero_of_lt pl.one_lt))
    pp.one_lt
  exact big.ne' (hξ.pow_inj hk (big.trans hk) (((dvd_iff _ _).1 h₃).trans (pow_one ξ).symm))

end Ramification

theorem isUnramifiedCharacter_of_invariant [FiniteDimensional X.F Z] (hv : X.IsTypeTwo v) (hl : p < l)
    (hγ : γ ∈ decomposition Z v) (hpro : IsProElement l γ) (hnon : X.IsNoninertial γ)
    (hc : IsCharacterOn (decomposition (Z ⊔ X.geometric) v) c)
    (h : ∀ σ ∈ decomposition (Z ⊔ X.geometric) v, c (γ⁻¹ * σ * γ) = c σ) :
    IsUnramifiedCharacter (Z ⊔ X.geometric) v c := by
  intro w hw σ hσ hσw
  have pow (N : ℕ) : c ((γ ^ N)⁻¹ * σ * γ ^ N) = c σ := by
    induction N with
    | zero => simp
    | succ N ih => rw [← ih, ← h _ (conj_mem_decomposition (pow_mem hγ N) hσ)]; rfl
  obtain ⟨n, hn⟩ := exists_pow_mul_apply_conj hv hl.ne' hγ hpro hw hσ hσw
  have e := hn c hc
  rw [pow] at e
  exact eq_zero_of_mul_eq_self_left (fun h => cyclotomic_pow_ne_one hv.isPadic hl.ne' hγ.2 hpro hnon n
    (Units.ext (Subtype.ext h))) e

end MainClauses.AnabelianReciprocity.PadicSection.Excision
