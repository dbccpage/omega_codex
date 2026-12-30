import Gln.AnabelianGeometry.ProPGrothendieckConjecture.NumberFieldCase.CharactersAndWeights.LogarithmSums
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Places.Part02

noncomputable section
namespace ProPGrothendieck.NumberFieldCase₂
open NumberField ProPGrothendieck.MeasureValuedCocycles Filter
variable {p : ℕ} [Fact p.Prime]
theorem toZModPow_eq_one_iff_dvd_sub_one (k : ℕ) (x : ℤ_[p]) : PadicInt.toZModPow k x = 1 ↔ (p : ℤ_[p]) ^ k ∣ x - 1 := by
  rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, map_one, sub_eq_zero]
theorem ru_eq_one_iff_and_mem_Ls_iff (r : ℕ) (u : ℤ_[p]ˣ) : (ru p r u = 1 ↔ (p : ℤ_[p]) ^ (r + 1) ∣ u - 1) ∧ (ru p r u ∈ UnitsReductionKernel p r ↔ (p : ℤ_[p]) ^ r ∣ u - 1) :=
  ⟨Units.ext_iff.trans (toZModPow_eq_one_iff_dvd_sub_one _ _), Units.ext_iff.trans (by rw [← toZModPow_eq_one_iff_dvd_sub_one, ← PadicInt.cast_toZModPow r (r + 1) r.le_succ]; rfl)⟩
theorem exists_exact_dvd_pow_prime_pow_sub_one (p2 : p ≠ 2) {u : ℤ_[p]ˣ} (h : ru p 0 u = 1) (n : u ≠ 1) : ∃ m ≠ 0, ∀ n, (p : ℤ_[p]) ^ (n + m) ∣ u ^ p ^ n - 1 ∧ ¬ (p : ℤ_[p]) ^ (n + m + 1) ∣ u ^ p ^ n - 1 := by
  have hp : p.Prime := Fact.out
  have q : (p : ℤ_[p]) ≠ 0 := by simp [hp.ne_zero]
  obtain ⟨m, a, e⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (x := (u : ℤ_[p]) - 1) (by simpa [sub_eq_zero] using n) PadicInt.irreducible_p
  have i : ¬ (p : ℤ_[p]) ∣ a := fun h => PadicInt.irreducible_p.not_isUnit (isUnit_of_dvd_unit h a.isUnit)
  have m0 : m ≠ 0 := by rintro rfl; exact i (by simpa [e] using (ru_eq_one_iff_and_mem_Ls_iff 0 u).1.1 h)
  refine ⟨m, m0, fun n => ?_⟩
  obtain ⟨y, k⟩ := ZMod.exists_one_add_mul_pow_prime_pow_eq (u := (p : ℤ_[p]) ^ m) (v := p) hp (dvd_pow_self _ m0) (by
    rw [← pow_succ', ← pow_succ, ← pow_mul]
    have : 3 ≤ p := by have := hp.two_le; omega
    exact pow_dvd_pow _ (by nlinarith [Nat.pos_of_ne_zero m0])) a n
  rw [show (u : ℤ_[p]) = 1 + p ^ m * a by rw [mul_comm, ← e]; ring, k, add_sub_cancel_left, ← pow_add, pow_succ, mul_dvd_mul_iff_left (pow_ne_zero _ q)]
  exact ⟨dvd_mul_right _ _, fun h => i ((dvd_add_left (dvd_mul_right _ _)).1 h)⟩
theorem principal_unit_eq_one_of_isOfFinOrder (p2 : p ≠ 2) {u : ℤ_[p]ˣ} (h : ru p 0 u = 1) (o : IsOfFinOrder u) : u = 1 := by
  by_contra n
  obtain ⟨m, -, k⟩ := exists_exact_dvd_pow_prime_pow_sub_one p2 h n
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => u ^ p ^ n) (Function.Injective.of_lt_imp_ne fun a b l e => (k a).2 ?_) (fun n => show _ ∈ Submonoid.powers u from ⟨_, rfl⟩) o.finite_powers
  rw [← Units.val_pow_eq_pow_val, show u ^ p ^ a = u ^ p ^ b from e]
  exact (pow_dvd_pow _ (by omega)).trans (k b).1
theorem card_Ls {r : ℕ} (h : r ≠ 0) : Nat.card (UnitsReductionKernel p r) = p := by
  have hp : p.Prime := Fact.out
  have := (UnitsReductionKernel p r).card_mul_index
  rw [UnitsReductionKernel, Subgroup.index_ker, MonoidHom.range_eq_top.2 (ZMod.unitsMap_surjective _), Subgroup.card_top, Nat.card_eq_fintype_card (α := UnitsModPrimePow p r), Nat.card_eq_fintype_card (α := (ZMod (p ^ r))ˣ),
    ZMod.card_units_eq_totient, ZMod.card_units_eq_totient, (congrArg Nat.totient (pow_succ' p r)).trans (Nat.totient_mul_of_prime_of_dvd hp (dvd_pow_self p h))] at this
  exact mul_right_cancel₀ (Nat.totient_pos.2 (pow_pos hp.pos r)).ne' this
theorem closedFieldProperties_holds : CharacterClosedLeCyclotomicKer := by
  intro p _ Ω _ _ _ p2
  refine ⟨fun H h x m => ?_, fun c h => ⟨?_, Units.ext (PadicInt.ext_of_toZModPow.1 fun r => ?_)⟩, fun U J w o a b c => ?_⟩
  · obtain ⟨⟨lg, l⟩, k⟩ := padic_log_existence p
    obtain ⟨l1, l2, -, l3⟩ := k lg l
    let j : ℤ_[p]ˣ →* ℂ_[p] := ((algebraMap ℚ_[p] ℂ_[p]).comp PadicInt.Coe.ringHom).toMonoidHom.comp (Units.coeHom _)
    have n (u : ℤ_[p]ˣ) : ‖j u‖ = 1 := (norm_algebraMap' ℂ_[p] ((u : ℤ_[p]) : ℚ_[p])).trans (PadicInt.norm_units u)
    refine principal_unit_eq_one_of_isOfFinOrder p2 (h.2.1 m) ((Function.Injective.isOfFinOrder_iff (f := j) (((algebraMap ℚ_[p] ℂ_[p]).injective.comp Subtype.val_injective).comp (Units.val_injective (α := ℤ_[p])))).1 ((l2 _ (n _)).1
      (h.2.2 ⊤ (fun g => lg (j (cy p ℚ Ω g))) ⟨isOpen_univ, l1.comp (Continuous.continuousOn ?_) fun _ _ => n _, fun g _ g' _ => by simp only [map_mul, l.1 _ _ (n _) (n _)],
        (⊥ : Subalgebra ℚ_[p] ℂ_[p]).toSubmodule, inferInstanceAs (FiniteDimensional ℚ_[p] (⊥ : Subalgebra ℚ_[p] ℂ_[p])), fun g _ => l3 ⊥ _ inferInstance ⟨_, rfl⟩ (n _)⟩ le_top x m)))
    exact (continuous_algebraMap _ _).comp (continuous_subtype_val.comp ((Units.continuous_val (M := ℤ_[p])).comp (cyclotomicCharacter.continuous p ℚ Ω)))
  · obtain ⟨e, he⟩ := h
    exact AlgEquiv.ext fun z => e.injective (by rw [AlgEquiv.mul_apply, he, he]; simp)
  · rw [← PadicInt.cast_toZModPow r (r + 1) r.le_succ, ← PadicInt.cast_toZModPow r (r + 1) r.le_succ]
    exact congrArg _ ((congrArg Units.val (cr_eq_neg_one_of_Cj h r)).trans (by simp))
  · obtain ⟨u, i, k⟩ := places_lemma_three_of_lemmas (places_lemma_two_of_lemmas thIS) p ℚ Ω ⟨U ⊓ (cr p 0).ker, o.inter (isOpen_ker_cyclotomic_reduction 0)⟩
    obtain ⟨g, g1, g2, rfl⟩ := k w a b
    obtain ⟨n, n0, -, g3⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero c g2
    obtain ⟨m, m0, k⟩ := exists_exact_dvd_pow_prime_pow_sub_one p2 (u := cy p ℚ Ω (g ^ n)) (pow_mem g1 n).2 fun e => i (isOfFinOrder_iff_pow_eq_one.2 ⟨n, n0, by rwa [map_pow] at e⟩)
    filter_upwards [eventually_ge_atTop m] with r l
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' l
    obtain ⟨a, b⟩ := ru_eq_one_iff_and_mem_Ls_iff (s + m) (cy p ℚ Ω (g ^ n) ^ p ^ s)
    replace a := a.not.2 (k s).2
    replace b := b.2 (k s).1
    rw [← map_pow] at a b
    have c := card_Ls (p := p) (show s + m ≠ 0 by omega)
    have e := orderOf_eq_prime (orderOf_dvd_iff_pow_eq_one.1 (c ▸ Subgroup.orderOf_dvd_natCard _ b)) a
    exact ⟨_, ⟨⟨U.pow_mem (pow_mem g1 n).1 _, J.pow_mem g3.1 _⟩, Subgroup.pow_mem _ g3.2 _⟩, Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.2 b) (by rw [c, Nat.card_zpowers]; exact e.ge), e⟩
end ProPGrothendieck.NumberFieldCase₂
