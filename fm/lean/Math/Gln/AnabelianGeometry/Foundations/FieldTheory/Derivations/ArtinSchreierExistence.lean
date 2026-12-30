import Gln.AnabelianGeometry.Foundations.LFunctions.RankOneTwists.Main
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.FunctionFieldReciprocity.DerivationPoleOrder
import Gln.AnabelianGeometry.Foundations.Curves.Divisors.FunctionExistence
noncomputable section
open Classical Polynomial
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.ArtinSchreierExistence₃
open HE HR FunctionFieldLFunctionRoots FunctionFieldLFunctionRoots₂ BoundedPoleProjection BrauerInductionTensorProduct TwistingFormula
variable {l p : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K] {S : ValuationSubringSet K}
theorem strong [Finite ka] (hK : B.IsFunField ka K) (v : B.HPlace ka K) (T : Finset (B.HPlace ka K)) : ∃ N : ℕ, ∀ (U : Finset (B.HPlace ka K)) (a : B.HPlace ka K → K),
    ∃ f, ∀ w, Og w ((if w ∈ U then a w else 0) - f) ((if w ∈ T then 2 else 0) - if v = w then N else 0) := by
  have hB := base_holds ka K hK
  obtain ⟨g, K0, om, hW⟩ := weilDifferentialExists_holds base_holds ka K hK
  obtain ⟨N, hN⟩ : ∃ N : ℕ, K0.deg + B.HDiv.deg (2 • fD T) < N := ⟨(K0.deg + B.HDiv.deg (2 • fD T)).toNat + 1, by omega⟩
  have hL : B.LSp (K0 - (Finsupp.single v (N : ℤ) - 2 • fD T)) = ⊥ := by
    apply hB.2.2.1
    have h1 : (1 : ℤ) ≤ v.deg := by exact_mod_cast (hB.2.2.2.2.2.2.1 v).1
    rw [DivisorFunctionExistence.deg_sub, DivisorFunctionExistence.deg_sub, deg_single_eq_mul_deg₃]
    nlinarith
  refine ⟨N, fun U a => ?_⟩
  obtain ⟨f, hf⟩ := (hW.2.2.2.2.2.2.1 _ _ (sum_mem fun w (_ : w ∈ U) => single hB w (a w))).2 (by
      rw [hL]; intro a ha; rw [(Submodule.mem_bot ka).1 ha, zero_smul, map_zero])
  refine ⟨f, fun w => ?_⟩
  have : Og w _ _ := hf w
  rw [Finsupp.sub_apply, DivisorFunctionExistence.e_apply, Finsupp.single_apply, neg_sub] at this
  simpa [PadicSections.K.PrincipalRepartition, Finset.sum_apply, Pi.single_apply] using this
theorem fn (hD : DD) (hB : IsFunctionFieldCharPrimeToEll l p ka K) (hS : S.Finite) (v : B.HPlace ka K) (hv : v.1 ∈ S) (T : Finset (P ka K)) (m₀ : ℕ) (hT : ∀ x ∈ T, x.1 ∉ S) :
    ∃ m, m₀ ≤ m ∧ ¬ p ∣ 2 * m - 1 ∧ ∃ (f : K) (D : B.HDiv ka K), (∀ x ∈ T, D x = 0) ∧ ∀ (V : P ka K) t, B.IsUnif V t →
      (V.1 ∈ S → D V = 0 ∧ V.1.valuation f * V.1.valuation t ^ (2 * m - 1) = 1) ∧
      (V.1 ∉ S → f ∈ V.1 ∧ ∀ δ : Derivation ka K K, δ t = 1 → V.1.valuation (δ f) = V.1.valuation t ^ D V) := by
  obtain ⟨hp, -, _, _, hK⟩ := id hB
  have := Fact.mk hp
  have hb := base_holds ka K hK
  choose τ hτ using hb.1
  obtain ⟨N, hN⟩ := strong hK v T
  obtain ⟨m, m1, m2, m3⟩ : ∃ m, m₀ ≤ m ∧ N + 1 ≤ m ∧ ¬ p ∣ 2 * m - 1 := by
    have := Nat.le_mul_of_pos_left (m₀ + N + 1) hp.pos
    refine ⟨p * (m₀ + N + 1), by omega, by omega, fun h => hp.one_lt.ne' (Nat.dvd_one.1 ((Nat.dvd_add_right h).1 ?_))⟩
    rw [Nat.sub_add_cancel (by omega)]; exact Dvd.dvd.mul_left (dvd_mul_right _ _) _
  have hM := hS.preimage (f := fun x : B.HPlace ka K => x.1) Subtype.val_injective.injOn
  obtain ⟨f, hf⟩ := hN (hM.toFinset ∪ T) fun w => if w.1 ∈ S then τ w ^ (-(2 * m - 1 : ℕ) : ℤ) else τ w
  have an := fun w => zpow_right_strictAnti₀ (zero_lt_iff.2 (B.Voc_unif_ne_zero w (hτ w))) (hτ w).1
  have h1 : ∀ w : B.HPlace ka K, w.1 ∈ S → w.1.valuation f = w.1.valuation (τ w) ^ (-(2 * m - 1 : ℕ) : ℤ) := fun w hw => by
    have := hf w _ (hτ w)
    rw [if_pos (by simp [hw]), if_pos hw] at this
    rw [← map_zpow₀]
    refine Valuation.map_eq_of_sub_lt _ ?_
    rw [Valuation.map_sub_swap, map_zpow₀]
    exact this.trans_lt (an w (by split_ifs <;> omega))
  have h2 : ∀ w : B.HPlace ka K, w.1 ∉ S → Og w ((if w ∈ T then τ w else 0) - f) (if w ∈ T then 2 else 0) := fun w hw => by
    have := hf w
    rw [if_neg (c := v = w) (fun e => hw (e ▸ hv))] at this
    simpa [hw] using this
  have hm := fun w : B.HPlace ka K => (w.1.valuation_le_one_iff _).1 (hτ w).1.le
  obtain ⟨ρ, hρ⟩ := FunctionFieldResidues₂.exists_res hK
  obtain ⟨-, K0, -, -, -, hK0⟩ := ExactWeilDifferential.diff p hK hρ f (by
    obtain ⟨δ, a, b, -⟩ := hD l p ka K hB v _ (hτ v)
    refine ⟨δ, fun e => PoleOrderOfDerivation.der p (hτ v) m3 ((og_iff_valuation_le_unif_zpow v (hτ v) _ _).2 (h1 v hv).le) (fun o => ?_) δ a b (e ▸ zero)⟩
    have := o _ (hτ v)
    rw [h1 v hv, (an v).le_iff_ge] at this
    omega)
  refine ⟨m, m1, m3, f, K0.filter fun w => w.1 ∉ S, fun x hx => ?_, fun V t ht => ⟨fun h => ⟨by simp [h], ?_⟩, fun h => ⟨?_, fun δ e => ?_⟩⟩⟩
  · obtain ⟨δ, a, b, -⟩ := hD l p ka K hB x _ (hτ x)
    rw [Finsupp.filter_apply, if_pos (hT x hx)]
    refine (an x).injective ?_
    show _ ^ _ = _ ^ _
    have o := h2 x (hT x hx)
    simp only [if_pos hx] at o
    have u := mem ⟨_, hτ x⟩ (mono (mul o (pw (hτ x) (-2))) (by omega))
    have t0 := ne0 (hτ x)
    generalize hu : (τ x - f) * τ x ^ (-2 : ℤ) = u' at u
    have e : f = τ x - τ x * (τ x * u') := by rw [← hu]; field_simp; ring
    rw [← hK0 x _ δ (hτ x) a, zpow_zero, e, map_sub, δ.leibniz, a, Valuation.map_one_sub_of_lt]
    rw [smul_eq_mul, smul_eq_mul, mul_one, ← mul_add, map_mul]
    exact (mul_le_of_le_one_right' ((x.1.valuation_le_one_iff _).2 (add_mem (b _ (mul_mem (hm x) u)) u))).trans_lt (hτ x).1
  · rw [h1 V h, valuation_eq_of_isUnif₁₆ V (hτ V) ht, zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ (B.Voc_unif_ne_zero V ht))]
  · have := mem ⟨_, ht⟩ (mono (h2 V h) (by split_ifs <;> omega))
    split_ifs at this
    · simpa using sub_mem (hm V) this
    · simpa using this
  · rw [Finsupp.filter_apply, if_pos h]; exact hK0 V t δ ht e
theorem has (hD : DD) : ArtinSchreierExistence := by
  intro l _ ka K _ _ _ C _ S _ _ ok hl _ T m₀ hT
  obtain ⟨hp, hc, _, hk, fS, -⟩ := id ok
  have := Fintype.ofFinite ka
  have : CharP ka C.p := charP_of_card_eq_prime_pow (Nat.card_eq_fintype_card.symm.trans hc)
  have hB : IsFunctionFieldCharPrimeToEll l C.p ka K := ⟨hp, hl, ‹_›, ‹_›, hk⟩
  have : CharP K C.p := charP_of_injective_algebraMap (algebraMap ka K).injective _
  obtain ⟨m, m1, m2, f, D, h1, h2⟩ : ∃ m, m₀ ≤ m ∧ ¬ C.p ∣ 2 * m - 1 ∧ ∃ (f : K) (D : B.HDiv ka K), (∀ x ∈ T, D x = 0) ∧ ∀ (V : P ka K) t, B.IsUnif V t →
      (V.1 ∈ S → D V = 0 ∧ V.1.valuation f * V.1.valuation t ^ (2 * m - 1) = 1) ∧
      (V.1 ∉ S → f ∈ V.1 ∧ ∀ δ : Derivation ka K K, δ t = 1 → V.1.valuation (δ f) = V.1.valuation t ^ D V) := by
    by_cases h : Nonempty (P ka K)
    · obtain ⟨v, hv⟩ := RankOneTwistsMain.sne ok h.some.1 h.some.2.2
      exact fn hD hB fS v hv T m₀ hT
    · have := Nat.le_mul_of_pos_left (m₀ + 1) hp.pos
      refine ⟨C.p * (m₀ + 1), by omega, fun h => hp.one_lt.ne' (Nat.dvd_one.1 ((Nat.dvd_add_right h).1 ?_)), 0, 0, fun _ _ => rfl, fun V => absurd ⟨V⟩ h⟩
      rw [Nat.sub_add_cancel (by omega)]; exact Dvd.dvd.mul_left (dvd_mul_right _ _) _
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root (X ^ C.p - X - Polynomial.C (algebraMap K (Cl K) f) : (Cl K)[X]) fun h => by
    have h2 := natDegree_eq_of_degree_eq_some h
    rw [natDegree_sub_C, FiniteField.X_pow_card_sub_X_natDegree_eq _ hp.one_lt] at h2
    exact hp.ne_zero h2
  replace hy : y ^ C.p - y = algebraMap K _ f := by simpa [sub_eq_zero] using hy
  have hne : NeZero (C.p : ProductFormulaTraceTheory.PadicAlgClosure₃ l) := ⟨Nat.cast_ne_zero.2 hp.ne_zero⟩
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (cyclotomic C.p (ProductFormulaTraceTheory.PadicAlgClosure₃ l)) (degree_cyclotomic_pos _ _ hp.pos).ne.symm
  have hzp : IsPrimitiveRoot z C.p := isRoot_cyclotomic_iff.1 hz
  obtain ⟨ψ, hψ⟩ := PoleOrderOfDerivation.psi C.p (Cl K) _ z hzp.pow_eq_one
  obtain ⟨c, c1, c2, c3⟩ := RankOneTwistsMain.c0 (S := S) hB ψ hy fun s hs => by
    obtain ⟨v, hv⟩ := FinitelyManyRamifiedPlaces.exists_place_eq_below (ka := ka) hs.1
    obtain ⟨t, ht⟩ := (base_holds ka K hk).1 v
    have := ((h2 v t ht).2 (hv ▸ hs.2)).1
    rwa [hv] at this
  let r : ConstantExtensionFixingSubgroup C 1 →* Matrix (Fin 1) (Fin 1) (ProductFormulaTraceTheory.PadicAlgClosure₃ l) := (algebraMap (PadicAlgClosureIntegers₅ l) (ProductFormulaTraceTheory.PadicAlgClosure₃ l)).mapMatrix.toMonoidHom.comp
    ⟨⟨fun g => o1 c g, c1.1.1⟩, fun a b => c1.1.2 _ trivial _ trivial⟩
  have hr : ∀ g i j, (r.toHomUnits g).val i j = up _ c g.1 := fun g i j => by simp [r, o1, up]
  have hk : ∀ g : ConstantExtensionFixingSubgroup C 1, o1 c g.1 = 1 → r.toHomUnits g = 1 := fun g h => Units.ext ((congrArg (algebraMap (PadicAlgClosureIntegers₅ l) (ProductFormulaTraceTheory.PadicAlgClosure₃ l)).mapMatrix h).trans (map_one _))
  refine ⟨m, m1, ⟨1, 1, le_rfl, r.toHomUnits, fun i j => ?_, ⟨IntermediateField.adjoin _ {z}, IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral z), fun g i j => ?_⟩,
    fun s a b g h => hk g (c1.2.2 _ trivial ⟨s, ⟨a, b⟩, h⟩)⟩, D, ⟨rfl, rfl, m2, f, y, ψ, ?_, hy, fun g => ?_, h2⟩, h1⟩
  · refine IsLocallyConstant.continuous ((IsLocallyConstant.iff_exists_open _).2 fun g => ⟨_, c1.2.1.preimage (continuous_subtype_val.comp (continuous_const_mul g⁻¹)), by simpa using c1.1.1, fun h hh => ?_⟩)
    have := hk (g⁻¹ * h) hh.2
    rw [map_mul, map_inv, inv_mul_eq_one] at this
    rw [this]
  · obtain ⟨n, -, e⟩ := hzp.eq_pow_of_pow_eq_one (ξ := up _ c g.1) (by rw [up, ← map_pow, c2, map_one])
    rw [hr, ← e]; exact pow_mem (IntermediateField.mem_adjoin_simple_self _ _) _
  · have := hψ 1
    rw [Nat.cast_one, pow_one] at this
    exact this ▸ hzp.ne_one hp.one_lt
  · exact (Matrix.det_fin_one _).trans ((hr g 0 0).trans (c3 _))
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.ArtinSchreierExistence₃
