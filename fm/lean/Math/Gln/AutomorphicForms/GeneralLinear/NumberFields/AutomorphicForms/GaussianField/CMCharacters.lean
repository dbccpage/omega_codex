import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GaussianField.HeckeLFunctionSize

open NumberField Filter Complex RamanujanSelberg
open scoped Classical ComplexConjugate Pointwise

noncomputable section
namespace GeneralLinearForms.NoTransfers.Family
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Main.Top GeneralLinearForms.Proofs₂.ExactTransfers_hkA NumberField.Units NumberField.IsCMField
open GeneralLinearForms.ExactTransfers (HasIsobaricInfinitesimalCharacter₂ IsUnramifiedCharacterData)
variable {K : Type} [Field K] [NumberField K]

theorem ex_gen (𝔞 : Ideal (𝓞 K)) : ∃ π : 𝓞 K, Ideal.span {π} = 𝔞 ^ classNumber K := by
  obtain rfl | n := eq_or_ne 𝔞 0
  · exact ⟨0, by rw [zero_pow (classNumber_pos K).ne']; simp⟩
  have hv := mem_nonZeroDivisors_of_ne_zero n
  have : ClassGroup.mk0 ((⟨_, hv⟩ : nonZeroDivisors (Ideal (𝓞 K))) ^ classNumber K) = 1 := by
    rw [map_pow]; exact pow_card_eq_one
  exact ((ClassGroup.mk0_eq_one_iff (pow_mem hv _)).1 this).1.imp fun _ h => h.symm

variable (φ : K →+* ℂ)
def F : 𝓞 K →* ℂ where
  toFun x := (φ x / conj (φ x)) ^ torsionOrder K
  map_one' := by simp
  map_mul' x y := by simp [mul_div_mul_comm, mul_pow]
def X (𝔞 : Ideal (𝓞 K)) : ℂ := F φ (ex_gen 𝔞).choose
def kap (a : ℤ) (v : Pl K) : ℂ := X φ v.asIdeal ^ a
def ex (a : ℤ) (τ : K →+* ℂ) : ℂ := classNumber K * sM (Pi.single φ (-(torsionOrder K * a))) 0 τ

theorem F_norm {x : 𝓞 K} (h : x ≠ 0) : ‖F φ x‖ = 1 := by
  have : φ x ≠ 0 := by simpa using h
  simp [F, this]

theorem X_norm {𝔞 : Ideal (𝓞 K)} (h : 𝔞 ≠ ⊥) : ‖X φ 𝔞‖ = 1 := F_norm φ fun e =>
  pow_ne_zero _ h ((ex_gen 𝔞).choose_spec.symm.trans (by rw [e]; simp))

theorem kap_norm (a v) : ‖kap φ a v‖ = 1 := by rw [kap, norm_zpow, X_norm φ v.ne_bot, one_zpow]

theorem archWeight_mixedEmbedding_eq_zpow (a : ℤ) {x : 𝓞 K} (h : x ≠ 0) :
    ProductsFromTransfers.archimedeanTypeCharacter (nM (Pi.single φ (torsionOrder K * a))) 0 (mixedEmbedding K (x : K)) = F φ x ^ a := by
  rw [← acW _ _ _ (by simpa using h), Hk.ac, Finset.prod_eq_single φ (fun ι _ n => by simp [n]) (by simp)]
  simp [F, zpow_mul]

theorem one_add_abs_nM_pow_le (c : ℤ) (v : InfinitePlace K) : (1 + |(nM (Pi.single φ c) v : ℝ)|) ^ v.mult ≤ if v = .mk φ then (1 + 2 * |(c : ℝ)|) ^ 2 else 1 := by
  split_ifs with h
  · have : v.mult ≤ 2 := by unfold InfinitePlace.mult; split_ifs <;> omega
    refine (pow_le_pow_right₀ (by simp) this).trans ?_
    gcongr
    simp only [nM, Pi.single_apply]
    split_ifs <;> simp [abs_mul]
  · rw [nM, Pi.single_eq_of_ne fun e => h (by rw [← e, InfinitePlace.mk_embedding]),
      Pi.single_eq_of_ne fun e => h (by rw [← e, InfinitePlace.mk_conjugate_eq, InfinitePlace.mk_embedding])]
    simp

theorem ex_count (a : ℤ) : Module.finrank ℚ K ≤ (∑ τ, ({ex φ a τ} : Multiset ℂ)).count 0 + 2 := by
  rw [← Embeddings.card K ℂ, Multiset.count_sum', ← Finset.card_add_card_compl {φ, ComplexEmbedding.conjugate φ}, add_comm]
  refine add_le_add ?_ Finset.card_le_two
  rw [Finset.card_eq_sum_ones]
  refine (Finset.sum_le_sum fun τ h => ?_).trans (Finset.sum_le_sum_of_subset (Finset.subset_univ _))
  simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at h
  have : ComplexEmbedding.conjugate τ ≠ φ := fun e => h.2 (by rw [← e]; exact (star_star τ).symm)
  simp [ex, sM, h.1, this]

variable [IsCMField K]

theorem ex_inj {φ φ' : K →+* ℂ} {a : ℤ} (ha : a ≠ 0) (h : ex φ a = ex φ' a) : φ = φ' := by
  by_contra n
  have c : ComplexEmbedding.conjugate φ ≠ φ := fun e => IsTotallyComplex.complexEmbedding_not_isReal φ (ComplexEmbedding.isReal_iff.2 e)
  have := mul_left_cancel₀ (Nat.cast_ne_zero.2 (classNumber_pos K).ne') (congrFun h φ)
  have z := mul_ne_zero (Nat.cast_ne_zero.2 (torsionOrder_ne_zero K)) ha
  simp only [sM, add_right_inj, Int.cast_inj, Pi.single_apply, c, n, ite_true, ite_false] at this
  split_ifs at this <;> omega

theorem F_unit (u : (𝓞 K)ˣ) : F φ u = 1 := by
  have := congrArg (fun x : (𝓞 K)ˣ => φ ((x : 𝓞 K) : K)) (pow_torsionOrder_eq_one K (unitsMulComplexConjInv K u).2)
  simp only [unitsMulComplexConjInv_apply, Units.val_pow_eq_pow_val, Units.val_mul, map_pow, map_mul, map_units_inv, map_inv₀, Units.val_one, map_one] at this
  rw [← this, ← div_eq_mul_inv]
  exact congrArg (fun z => (_ / z) ^ _) (complexEmbedding_complexConj K φ _).symm

theorem X_eq {𝔞 : Ideal (𝓞 K)} {x} (h : Ideal.span {x} = 𝔞 ^ classNumber K) : X φ 𝔞 = F φ x := by
  obtain ⟨u, e⟩ := Ideal.span_singleton_eq_span_singleton.1 (h.trans (ex_gen 𝔞).choose_spec.symm)
  rw [X, ← e, map_mul, F_unit, mul_one]

theorem kap_gal (a) (σ : Gal(K/ℚ)) (v) : kap φ a (Hk.gal σ v) = kap (φ.comp σ) a v := by
  rw [kap, X_eq φ (x := σ • (ex_gen v.asIdeal).choose)]
  · rfl
  · rw [← Set.smul_set_singleton, ← Ideal.smul_closure, (ex_gen _).choose_spec, smul_pow']; rfl

theorem isCharacter_kap_exponent (a : ℤ) : IsUnramifiedCharacterData (kap φ a) (ex φ a) := by
  obtain ⟨χ, κ, c1, c2, c3, c4⟩ := s_ProductsFromTransfers_St_hkW K (nM (Pi.single φ (torsionOrder K * -a))) 0 fun u => by
    rw [archWeight_mixedEmbedding_eq_zpow φ _ u.ne_zero, F_unit, one_zpow]
  have := pw ideleClassCharacterIsCuspForm_holds s_ArchimedeanModels_detCharacterShiftsDiagonalOperators archimedean_place_coordinates c1 c2 c3 (classNumber K)
  rw [mul_neg] at this
  convert this using 2 with v
  · have e := c4 v _ _ (ex_gen v.asIdeal).choose_spec
    rw [archWeight_mixedEmbedding_eq_zpow φ _ fun e => pow_ne_zero _ v.ne_bot ((ex_gen _).choose_spec.symm.trans (by rw [e]; simp)), zpow_neg] at e
    exact (eq_of_div_eq_one e).symm
  · rfl

theorem kap_inj {φ φ' : K →+* ℂ} {a : ℤ} (ha : a ≠ 0) (h : ch (kap φ a) =ᶠ[cofinite] ch (kap φ' a)) : φ = φ' := by
  have hl (φ : K →+* ℂ) : HasIsobaricInfinitesimalCharacter₂ (ch (kap φ a)) fun τ => {ex φ a τ} := by
    obtain ⟨θ, -, h1, h2⟩ := isCharacter_kap_exponent φ a
    obtain ⟨L, h3, h4⟩ := (exact_transfers_aux_one K).2.2.2.1 θ (ch (kap φ a)) (.of_forall h1)
    rwa [funext fun τ => h4 τ _ (h2 τ)]
  exact ex_inj ha (funext fun τ => Multiset.singleton_inj.1 (congrFun ((exact_transfers_aux_one K).1 _ _ _ _ (hl φ) (hl φ') h) τ))

theorem gal_ne {a : ℤ} (ha : a ≠ 0) {σ : Gal(K/ℚ)} (h : ch (kap φ a) =ᶠ[cofinite] ch (kap (φ.comp σ) a)) : σ = 1 :=
  AlgEquiv.ext fun x => (φ.injective (RingHom.congr_fun (kap_inj ha h) x)).symm

def hk {a : ℤ} (ha : a ≠ 0) : GaussianFoundations.Statement.Hecke K := .mk
  ⟨⟨fun 𝔞 => X φ 𝔞 ^ a, by
      rw [X_eq φ (x := 0) (by rw [zero_pow (classNumber_pos K).ne']; simp)]
      simp [F, torsionOrder_ne_zero, zero_zpow _ ha]⟩,
    by simp only; rw [X_eq φ (x := 1) (by rw [one_pow]; simp), map_one, one_zpow],
    fun 𝔞 𝔟 => by
      simp only
      rw [X_eq φ (x := (ex_gen 𝔞).choose * (ex_gen 𝔟).choose), map_mul, mul_zpow]; rfl
      rw [← Ideal.span_singleton_mul_span_singleton, (ex_gen _).choose_spec, (ex_gen _).choose_spec, mul_pow]⟩
  ⊤ top_ne_bot (fun 𝔞 h _ => (norm_zpow _ _).trans (by rw [X_norm φ h, one_zpow])) (fun 𝔞 h => (h (Ideal.one_eq_top (R := 𝓞 K) ▸ isCoprime_one_right)).elim)
  0 (nM (Pi.single φ (torsionOrder K * (classNumber K * a)))) fun x h _ => by
    change X φ _ ^ a = _
    rw [X_eq φ (Ideal.span_singleton_pow _ _).symm, map_pow, ← zpow_natCast, ← zpow_mul, ← archWeight_mixedEmbedding_eq_zpow φ _ h]
    simp [ProductsFromTransfers.archimedeanTypeCharacter, coord_mixedEmbedding_eq_embedding, InfinitePlace.norm_embedding_eq]

theorem kap_size [IsGalois ℚ K] (S : Finset (Pl K)) (j : ℕ) (hj : 1 ≤ j) : ∃ C : ℝ, ∀ a ≠ 0, ∃ Λ, IsEntirePartialLFunction₃ S (ch (kap φ a)) Λ ∧
    ∀ y : ℝ, ‖Λ (1 / 2 - j + y * I)‖ ≤ C * ((a : ℝ) ^ 2 * (1 + |y|) ^ Module.finrank ℚ K) ^ j := by
  obtain ⟨C, C0, h⟩ := part S j hj
  refine ⟨C * ((1 + 2 * (torsionOrder K * classNumber K)) ^ 2) ^ j, fun a ha => (h (hk φ ha) rfl rfl fun s hs => ?_).imp fun Λ g => ⟨g.1, fun y => (g.2 y).trans ?_⟩⟩
  · have e (v : Pl K) : kap φ a v = (q v : ℂ) ^ s := (hs _ v.ne_bot (Ideal.one_eq_top (R := 𝓞 K) ▸ isCoprime_one_right :)).trans (by simp [q])
    suffices (complexConj K).restrictScalars ℚ = 1 from complexConj_ne_one K (AlgEquiv.ext fun x => (AlgEquiv.congr_fun this x :))
    refine gal_ne φ ha (.of_forall fun v => ?_)
    obtain ⟨u1, u2, -⟩ := (separating_hecke_characters_galois_statement ℚ K).under ((complexConj K).restrictScalars ℚ) v
    simp only [ch]
    rw [← kap_gal, e, e, ((numberFieldPlaces_aux_holds ℚ K).2.2 v).2, ((numberFieldPlaces_aux_holds ℚ K).2.2 (Hk.gal _ v)).2, u1]
    exact congrArg (fun n => ({((q _ ^ n : ℝ) : ℂ) ^ s} : Multiset ℂ)) u2.symm
  · have a1 : (1 : ℝ) ≤ |(a : ℝ)| := mod_cast Int.one_le_abs ha
    rw [mul_assoc, ← mul_pow, ← mul_assoc _ (_ ^ 2), mul_comm (_ ^ _)]
    gcongr
    refine (Finset.prod_le_prod₀ (fun _ _ => by positivity) fun v _ => one_add_abs_nM_pow_le φ _ v).trans ?_
    rw [Finset.prod_ite_eq', if_pos (Finset.mem_univ _), ← sq_abs (a : ℝ), ← mul_pow]
    gcongr
    simp only [Int.cast_mul, Int.cast_natCast, abs_mul, Nat.abs_cast]
    linarith

end GeneralLinearForms.NoTransfers.Family
