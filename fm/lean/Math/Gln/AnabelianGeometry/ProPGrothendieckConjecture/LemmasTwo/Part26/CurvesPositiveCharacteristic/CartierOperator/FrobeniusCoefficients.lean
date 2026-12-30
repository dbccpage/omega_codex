import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.CartierOperator.MaximalIdealGenerators
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.Differentials.EulerOperator

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
open MvPowerSeries TensorProduct Matrix
section
variable {k : Type} [Field k] {g : ℕ}
theorem noExactForm_key {B : Type} [Fintype B] [DecidableEq B] (M : Submodule (MvPowerSeries (Fin g) k) (B → MvPowerSeries (Fin g) k)) (β : B)
    (hM : M ⊔ Submodule.span (MvPowerSeries (Fin g) k) {(Pi.single β 1 : B → MvPowerSeries (Fin g) k)} = ⊤)
    (hI : ∀ r : MvPowerSeries (Fin g) k, r • (Pi.single β 1 : B → MvPowerSeries (Fin g) k) ∈ M → constantCoeff r = 0) (t : MvPowerSeries (Fin g) k)
    (H : ∀ (S : Type) [CommRing S] [Algebra k S] [IsLocalRing S] [Module.Finite k S] (π : MvPowerSeries (Fin g) k →ₐ[k] S) (l : B → S), l β = 1 →
      (∀ w ∈ M, ∑ b, l b * π (w b) = 0) → π t = 0) : t • (Pi.single β 1 : B → MvPowerSeries (Fin g) k) ∈ M := by
  obtain ⟨e, he⟩ : ∃ e : B → MvPowerSeries (Fin g) k, e = Pi.single β 1 := ⟨_, rfl⟩
  rw [← he] at hM hI ⊢
  obtain ⟨I, mI⟩ : ∃ I : Ideal (MvPowerSeries (Fin g) k), ∀ r, r ∈ I ↔ r • e ∈ M := ⟨M.comap (LinearMap.toSpanSingleton _ _ e), fun r => by simp⟩
  obtain ⟨ρ, hρ⟩ := exists_sub_smul_mem_of_sup_span_eq_top M e hM
  have sβ : ∑ b, ρ b * e b = ρ β := by
    rw [he]
    simp [Pi.single_apply]
  have st : ∀ n : ℕ, t ∈ I ⊔ IsLocalRing.maximalIdeal (MvPowerSeries (Fin g) k) ^ (n + 1) := fun n => by
    obtain ⟨A, hA⟩ : ∃ A, A = I ⊔ IsLocalRing.maximalIdeal (MvPowerSeries (Fin g) k) ^ (n + 1) := ⟨_, rfl⟩
    rw [← hA]
    have le : A ≤ IsLocalRing.maximalIdeal (MvPowerSeries (Fin g) k) := hA ▸ sup_le (fun r hr => mem_maximalIdeal_iff_constantCoeff.2 (hI r ((mI r).1 hr))) (Ideal.pow_le_self (Nat.succ_ne_zero n))
    have ne : A ≠ ⊤ := fun h => (IsLocalRing.maximalIdeal.isMaximal (MvPowerSeries (Fin g) k)).ne_top (top_le_iff.1 (h ▸ le))
    have iA : I ≤ A := hA ▸ le_sup_left
    have : Nontrivial (MvPowerSeries (Fin g) k ⧸ A) := Ideal.Quotient.nontrivial_iff.2 ne
    have : IsLocalRing (MvPowerSeries (Fin g) k ⧸ A) := IsLocalRing.of_surjective' (Ideal.Quotient.mk A) Ideal.Quotient.mk_surjective
    have := finite_quotient_of_maximalIdeal_pow_le (n + 1) (hA ▸ le_sup_right : IsLocalRing.maximalIdeal (MvPowerSeries (Fin g) k) ^ (n + 1) ≤ A)
    refine Ideal.Quotient.eq_zero_iff_mem.1 (H _ (Ideal.Quotient.mkₐ k A) (fun b => Ideal.Quotient.mk A (ρ b)) ?_ fun w hw => ?_)
    · rw [← map_one (Ideal.Quotient.mk A)]
      refine Ideal.Quotient.eq.2 (iA ((mI _).2 ?_))
      have := hρ e
      rw [sβ] at this
      have e2 : (ρ β - 1) • e = -(e - ρ β • e) := by
        rw [sub_smul, one_smul]
        abel
      rw [e2]
      exact M.neg_mem this
    · have e2 : ∑ b, Ideal.Quotient.mk A (ρ b) * Ideal.Quotient.mkₐ k A (w b) = Ideal.Quotient.mk A (∑ b, ρ b * w b) := by simp [map_sum]
      rw [e2]
      refine Ideal.Quotient.eq_zero_iff_mem.2 (iA ((mI _).2 ?_))
      have := M.sub_mem hw (hρ w)
      rwa [sub_sub_cancel] at this
  have kr := Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (M := MvPowerSeries (Fin g) k ⧸ I) (IsLocalRing.maximalIdeal (MvPowerSeries (Fin g) k)) (IsLocalRing.maximalIdeal.isMaximal _).ne_top
  have mem : Ideal.Quotient.mk I t ∈ (⨅ i : ℕ, IsLocalRing.maximalIdeal (MvPowerSeries (Fin g) k) ^ i • (⊤ : Submodule (MvPowerSeries (Fin g) k) (MvPowerSeries (Fin g) k ⧸ I))) := by
    refine (Submodule.mem_iInf _).2 fun i => ?_
    obtain ⟨a, ha, b, hb, e1⟩ := Submodule.mem_sup.1 (st i)
    have e2 : Ideal.Quotient.mk I t = b • (1 : MvPowerSeries (Fin g) k ⧸ I) := by
      rw [← e1, map_add, Ideal.Quotient.eq_zero_iff_mem.2 ha, zero_add, Algebra.smul_def, mul_one]
      rfl
    rw [e2]
    exact Submodule.smul_mem_smul (Ideal.pow_le_pow_right (Nat.le_succ i) hb) trivial
  rw [kr] at mem
  exact (mI t).1 (Ideal.Quotient.eq_zero_iff_mem.1 ((Submodule.mem_bot _).1 mem))
theorem eq_zero_of_mulVec_eq_zero_pair (la : LA) (a a' : ℕ) (B B' : Type) [Fintype B] [DecidableEq B] [Fintype B'] [DecidableEq B']
    (α : Matrix B (Fin a) (MvPowerSeries (Fin g) k)) (α' : Matrix B' (Fin a') (MvPowerSeries (Fin g) k)) (c : Matrix (Fin a') (Fin a) (MvPowerSeries (Fin g) k)) (c' : Matrix B' B (MvPowerSeries (Fin g) k)) (e : B → MvPowerSeries (Fin g) k)
    (h1 : a + 1 = Fintype.card B + g) (h2 : a' + 1 = Fintype.card B' + g) (h3 : c' * α = α' * c) (h4 : ∀ w, ∃ v r, w = α *ᵥ v + (r : MvPowerSeries (Fin g) k) • e)
    (h5 : ∀ w, ∃ v r, w = α' *ᵥ v + (r : MvPowerSeries (Fin g) k) • c' *ᵥ e) (h6 : ∀ r : MvPowerSeries (Fin g) k, (∃ v, r • c' *ᵥ e = α' *ᵥ v) ↔ ¬ IsUnit r)
    (h7 : ∀ i, ∃ (N : ℕ) (v : _), (X i : MvPowerSeries (Fin g) k) ^ N • e = α *ᵥ v) : ∀ v, α *ᵥ v = 0 → c *ᵥ v = 0 → v = 0 := by
  obtain ⟨ε⟩ : Nonempty (B ≃ Fin (Fintype.card B)) := ⟨Fintype.equivFin B⟩
  obtain ⟨ε'⟩ : Nonempty (B' ≃ Fin (Fintype.card B')) := ⟨Fintype.equivFin B'⟩
  have k1 : ∀ v, (α.submatrix ε.symm id) *ᵥ v = (α *ᵥ v) ∘ ε.symm := fun v => rfl
  have k2 : ∀ v, (α'.submatrix ε'.symm id) *ᵥ v = (α' *ᵥ v) ∘ ε'.symm := fun v => rfl
  have k3 : (c'.submatrix ε'.symm ε.symm) *ᵥ (e ∘ ε.symm) = (c' *ᵥ e) ∘ ε'.symm := by
    rw [Matrix.submatrix_mulVec_equiv]
    congr 2
    ext x
    simp
  intro v hv hc
  refine la k g a (Fintype.card B) a' (Fintype.card B') (α.submatrix ε.symm id) (α'.submatrix ε'.symm id) c (c'.submatrix ε'.symm ε.symm) (e ∘ ε.symm)
    h1 h2 ?_ (fun w => ?_) (fun w => ?_) (fun r => ?_) (fun i => ?_) v (by rw [k1, hv]; rfl) hc
  · rw [Matrix.submatrix_mul_equiv, h3]
    rfl
  · obtain ⟨v, r, h⟩ := h4 (w ∘ ε)
    refine ⟨v, r, ?_⟩
    rw [k1]
    ext1 x
    simpa using congrFun h (ε.symm x)
  · obtain ⟨v, r, h⟩ := h5 (w ∘ ε')
    refine ⟨v, r, ?_⟩
    rw [k2, k3]
    ext1 x
    simpa using congrFun h (ε'.symm x)
  · rw [← h6 r, k3]
    refine exists_congr fun v => ?_
    rw [k2]
    exact ⟨fun h => by
      ext1 b
      simpa using congrFun h (ε' b), fun h => by
      ext1 x
      exact congrFun h (ε'.symm x)⟩
  · obtain ⟨N, v, h⟩ := h7 i
    refine ⟨N, v, ?_⟩
    rw [k1]
    ext1 x
    exact congrFun h (ε.symm x)
end
theorem cf_eq_zero_of_mem_baseChange {k F S : Type} [Field k] [Field F] [Algebra k F] [CommRing S] [Algebra k S] (φ : F →ₗ[k] k) (U : Submodule k F) (hU : ∀ a ∈ U, φ a = 0)
    {f : S ⊗[k] F} (hf : f ∈ U.baseChange S) : cf S φ f = 0 := by
  have le : U.baseChange S ≤ LinearMap.ker (φ.baseChange S) := by
    rw [Submodule.baseChange_eq_span]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨a, ha, rfl⟩
    simp [hU a ha]
  have h0 : φ.lTensor S f = 0 := by
    have := le hf
    rwa [LinearMap.mem_ker, LinearMap.baseChange_eq_ltensor] at this
  rw [cf, h0, map_zero]
section
variable {k F : Type} [Field k] [Field F] [Algebra k F] {g : ℕ} (θ : Fin g → F →ₐ[k] LaurentSeries k)
omit θ in
theorem laurent_coeff_algHom_smul (ϑ : F →ₐ[k] LaurentSeries k) (c : k) (a : F) (n : ℤ) : (ϑ (c • a)).coeff n = c * (ϑ a).coeff n := by
  rw [Algebra.smul_def, map_mul, AlgHom.commutes, algebraMap_laurentSeries_eq_single₂]
  have := HahnSeries.coeff_single_mul_add (r := c) (x := ϑ a) (a := n) (b := 0)
  rwa [add_zero] at this
omit θ in
theorem coeff_laurentExpansion_algebraMap (ϑ : F →ₐ[k] LaurentSeries k) (c : k) (n : ℤ) : (ϑ (algebraMap k F c)).coeff n = if n = 0 then c else 0 := by
  rw [AlgHom.commutes, algebraMap_laurentSeries_eq_single₂]
  by_cases h : n = 0 <;> simp [h]
theorem coeff_component_series (q : ℕ) (i : Fin g) (r : ℕ) (h : F) (e : Fin g →₀ ℕ) :
    coeff e (al θ q i r h) = if e = Finsupp.single i (e i) then (θ i h).coeff (r + q * (e i : ℕ) - q) else 0 := by
  rw [al, PowerSeries.coeff_subst_single, PowerSeries.coeff_mk]
theorem constantCoeff_component_series (q : ℕ) (i : Fin g) (r : ℕ) (h : F) : constantCoeff (al θ q i r h) = (θ i h).coeff (r - q) := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_component_series]
  simp
def componentVector (q : ℕ) : F →ₗ[k] (Fin g × Fin q → MvPowerSeries (Fin g) k) where
  toFun h x := al θ q x.1 x.2 h
  map_add' a b := by
    ext x e
    simp only [Pi.add_apply, map_add, coeff_component_series, HahnSeries.coeff_add]
    split_ifs <;> simp
  map_smul' c a := by
    ext x e
    simp only [Pi.smul_apply, map_smul, coeff_component_series, RingHom.id_apply, laurent_coeff_algHom_smul]
    split_ifs <;> simp
theorem componentVector_apply (q : ℕ) (h : F) (x : Fin g × Fin q) : componentVector θ q h x = al θ q x.1 x.2 h := rfl
theorem map_frobenius_component_series (p : ℕ) [hp : Fact p.Prime] [CharP k p] (i : Fin g) (w h : F) (H : ∀ j : ℤ, (θ i w).coeff j ^ p = (θ i h).coeff (p * j + p - 1)) :
    MvPowerSeries.map (frobenius k p) (al θ 1 i 0 w) = al θ p i (p - 1) h := by
  ext e
  rw [coeff_map, coeff_component_series, coeff_component_series]
  split_ifs
  · rw [frobenius_def, H]
    congr 1
    rw [Nat.cast_pred hp.out.pos]
    push_cast
    ring
  · exact map_zero _
end
theorem laurent_coeff_pow_char {k : Type} [Field k] (p : ℕ) [hp : Fact p.Prime] [CharP k p] (f : LaurentSeries k) (j : ℤ) : (f ^ p).coeff (p * j) = f.coeff j ^ p := by
  have ps : ∀ (G : PowerSeries k) (m : ℕ), PowerSeries.coeff (p * m) (G ^ p) = PowerSeries.coeff m G ^ p := fun G m => by
    have := MvPowerSeries.map_frobenius_expand p hp.out.ne_zero (f := G)
    rw [← this]
    refine (PowerSeries.coeff_map _ _ _).trans ?_
    rw [show MvPowerSeries.expand p hp.out.ne_zero G = PowerSeries.expand p hp.out.ne_zero G from rfl, PowerSeries.coeff_expand_mul]
    rfl
  obtain ⟨o, G, rfl⟩ : ∃ (o : ℤ) (G : PowerSeries k), f = HahnSeries.single o 1 * (G : LaurentSeries k) :=
    ⟨_, _, (LaurentSeries.single_order_mul_powerSeriesPart f).symm⟩
  obtain ⟨m, rfl⟩ : ∃ m, j = m + o := ⟨j - o, by ring⟩
  have e1 : (HahnSeries.single o (1 : k) * (G : LaurentSeries k)) ^ p = HahnSeries.single ((p : ℤ) * o) 1 * ((G ^ p : PowerSeries k) : LaurentSeries k) := by
    rw [mul_pow, HahnSeries.single_pow, one_pow, PowerSeries.coe_pow, nsmul_eq_mul]
  rw [e1, mul_add, HahnSeries.coeff_single_mul_add, one_mul, HahnSeries.coeff_single_mul_add, one_mul, PowerSeries.coeff_coe, PowerSeries.coeff_coe]
  by_cases h : m < 0
  · rw [if_pos h, if_pos (mul_neg_of_pos_of_neg (by exact_mod_cast hp.out.pos) h), zero_pow hp.out.ne_zero]
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.1 h)
    rw [if_neg h, if_neg (not_lt.2 (by positivity)), ← Nat.cast_mul, Int.natAbs_natCast, Int.natAbs_natCast, ps]
end ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
