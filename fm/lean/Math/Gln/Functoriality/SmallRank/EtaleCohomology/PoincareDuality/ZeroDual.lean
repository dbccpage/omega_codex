import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.Frobenius
import Gln.Functoriality.SmallRank.EtaleCohomology.Kummer.ExtendedKummerOperator
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.ClopenPoints
section
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {l k : ℕ} [hΛ : Coef Λ l k]
include hΛ

theorem surjective_intCastRingHom_coefficients : Function.Surjective (Int.castRingHom Λ) := by
  obtain ⟨e⟩ := hΛ.iso
  intro a
  obtain ⟨A, hA⟩ := ZMod.intCast_surjective (e a)
  exact ⟨A, e.injective (by simp [hA])⟩

theorem intCast_eq_zero_iff_pow_dvd (A : ℤ) : (A : Λ) = 0 ↔ ((l ^ k : ℕ) : ℤ) ∣ A := by
  obtain ⟨e⟩ := hΛ.iso
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd A (l ^ k)]
  constructor
  · intro h; rw [← map_intCast e, h, map_zero]
  · intro h; apply e.injective; rw [map_intCast, h, map_zero]

theorem exists_mul_eq_of_annihilator_le (a b : Λ) (h : ∀ r : Λ, r * a = 0 → r * b = 0) : ∃ c, c * a = b := by
  obtain ⟨A, rfl⟩ := surjective_intCastRingHom_coefficients (Λ := Λ) a
  obtain ⟨B, rfl⟩ := surjective_intCastRingHom_coefficients (Λ := Λ) b
  simp only [eq_intCast] at h ⊢
  have hn0 : ((l ^ k : ℕ) : ℤ) ≠ 0 := by
    have := hΛ.pr.ne_zero; positivity
  have hDA : ((Int.gcd A (l ^ k : ℕ) : ℕ) : ℤ) ∣ A := Int.gcd_dvd_left ..
  obtain ⟨q, hq⟩ : ((Int.gcd A (l ^ k : ℕ) : ℕ) : ℤ) ∣ ((l ^ k : ℕ) : ℤ) := Int.gcd_dvd_right ..
  have hq0 : q ≠ 0 := by rintro rfl; rw [mul_zero] at hq; exact hn0 hq
  have h1 : ((q : ℤ) : Λ) * (A : Λ) = 0 := by
    rw [← Int.cast_mul, intCast_eq_zero_iff_pow_dvd]
    obtain ⟨a', ha'⟩ := hDA
    exact ⟨a', by rw [hq]; nth_rw 1 [ha']; ring⟩
  have h2 := h _ h1
  rw [← Int.cast_mul, intCast_eq_zero_iff_pow_dvd, hq] at h2
  obtain ⟨c, hc⟩ := h2
  have hB : B = ((Int.gcd A (l ^ k : ℕ) : ℕ) : ℤ) * c := mul_left_cancel₀ hq0 (by rw [hc]; ring)
  refine ⟨((Int.gcdA A (l ^ k : ℕ) * c : ℤ) : Λ), ?_⟩
  rw [← Int.cast_mul, ← sub_eq_zero, ← Int.cast_sub, intCast_eq_zero_iff_pow_dvd]
  refine ⟨-(Int.gcdB A (l ^ k : ℕ) * c), ?_⟩
  rw [hB, Int.gcd_eq_gcd_ab A (l ^ k : ℕ)]; ring

theorem isPrincipalIdealRing_coeff : IsPrincipalIdealRing Λ := IsPrincipalIdealRing.of_surjective (Int.castRingHom Λ) surjective_intCastRingHom_coefficients

theorem baer_coefficients_self : Module.Baer Λ Λ := by
  have := isPrincipalIdealRing_coeff (Λ := Λ)
  intro I g
  obtain ⟨a, ha⟩ := (IsPrincipalIdealRing.principal I).principal
  have haI : a ∈ I := by rw [ha]; exact Submodule.mem_span_singleton_self a
  obtain ⟨c, hc⟩ := exists_mul_eq_of_annihilator_le a (g ⟨a, haI⟩) (fun r hr => by
    have : r • (⟨a, haI⟩ : I) = 0 := Subtype.ext (by simpa [smul_eq_mul] using hr)
    rw [← smul_eq_mul, ← g.map_smul, this, map_zero])
  refine ⟨LinearMap.toSpanSingleton Λ Λ c, fun x hx => ?_⟩
  have hx' := hx
  rw [ha] at hx'
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hx'
  have : (⟨r • a, hx⟩ : I) = r • ⟨a, haI⟩ := rfl
  rw [this, g.map_smul, ← hc]
  simp [smul_eq_mul, mul_assoc, mul_comm a c]

theorem subsingleton_of_forall_dual_eq_zero {M : Type*} [AddCommGroup M] [Module Λ M] (h : ∀ φ : Module.Dual Λ M, φ = 0) :
    Subsingleton M := by
  have := isPrincipalIdealRing_coeff (Λ := Λ)
  refine ⟨fun x y => ?_⟩
  by_contra hxy
  have hm : x - y ≠ 0 := sub_ne_zero.2 hxy
  obtain ⟨a, ha⟩ := (IsPrincipalIdealRing.principal (LinearMap.ker (LinearMap.toSpanSingleton Λ M (x - y)))).principal
  have haT : a • (x - y) = 0 := by
    have : a ∈ LinearMap.ker (LinearMap.toSpanSingleton Λ M (x - y)) := by
      rw [ha]; exact Submodule.mem_span_singleton_self a
    simpa using this
  obtain ⟨s, hsa, hs0⟩ : ∃ s : Λ, s * a = 0 ∧ s ≠ 0 := by
    by_contra hs
    push Not at hs
    obtain ⟨c, hc⟩ := exists_mul_eq_of_annihilator_le a 1 (fun r hr => by rw [mul_one]; exact hs r hr)
    apply hm
    calc x - y = (c * a) • (x - y) := by rw [hc, one_smul]
      _ = 0 := by rw [mul_smul, haT, smul_zero]
  have hle : LinearMap.ker (LinearMap.toSpanSingleton Λ M (x - y)) ≤
      LinearMap.ker (LinearMap.toSpanSingleton Λ Λ s) := by
    intro z hz
    rw [ha] at hz
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hz
    simp only [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, smul_eq_mul]
    linear_combination r * hsa
  have hT : Function.Injective ((LinearMap.ker (LinearMap.toSpanSingleton Λ M (x - y))).liftQ _ le_rfl) := by
    rw [← LinearMap.ker_eq_bot, Submodule.ker_liftQ_eq_bot _ _ _ le_rfl]
  obtain ⟨φ, hφ⟩ := baer_coefficients_self.extension_property _ hT
    ((LinearMap.ker (LinearMap.toSpanSingleton Λ M (x - y))).liftQ _ hle)
  have := LinearMap.congr_fun hφ (Submodule.Quotient.mk 1)
  simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.liftQ_apply, LinearMap.toSpanSingleton_apply,
    one_smul] at this
  rw [h φ] at this
  exact hs0 (by simpa using this.symm)

end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {l k : ℕ} [hΛ : Coef Λ l k]
include hΛ
theorem subsingleton_cohomology_of_perfOn_of_vanOn {Y : SmallScheme₂} {T : Set Y} {J : D Λ Y} {e : ℤ} {t : EtaleHypercohomology J e →ₗ[Λ] Λ} (hP : PerfOn T t) [J.IsGE 0]
    (L : D Λ Y) (a b : ℤ) [L.IsGE a] [L.IsLE b] (hv : VanOn L Tᶜ) (n : ℤ) (hn : e + b < n) :
    Subsingleton (EtaleHypercohomology L n) := by
  have hb := hP L a b hv n (e - n) (by omega)
  apply subsingleton_of_forall_dual_eq_zero (Λ := Λ)
  intro φ
  obtain ⟨v, hv⟩ := hb.2 φ
  obtain ⟨v₀, hv₀⟩ := hb.2 0
  have e₁ := DerivedArrowOver.eq_zero_of_le v 0 b (by omega)
  have e₂ := DerivedArrowOver.eq_zero_of_le v₀ 0 b (by omega)
  rw [← hv, ← hv₀, e₁, e₂]
omit hΛ in
theorem exists_vanOn_subsingleton_cohomology_of_isExt0 {Z Zb W A Y : SmallScheme₂} [IsQuasiCompactSeparated Z] [IsQuasiCompactSeparated Y] {w : W ⟶ Z} [IsOpenImmersion w] {j : A ⟶ Y} [IsOpenImmersion j]
    {j' : W ⟶ Zb} [IsOpenImmersion j'] {p : Zb ⟶ Z} {q : Zb ⟶ Y} {c : W ⟶ A} [IsIntegralHom c]
    (sq₁ : IsPullback j' (𝟙 W) p w) (sq₂ : IsPullback j' c q j) (hp : UniversalPushforwardBaseChange Λ p) (hq : UniversalPushforwardBaseChange Λ q) {B' : D Λ W} {B : D Λ Z}
    (a b : ℤ) [B'.IsGE a] [B'.IsLE b] {ε : DerivedArrowOver w 0 B' B} (hε : ε.IsExt0) :
    ∃ L : D Λ Y, L.IsGE a ∧ L.IsLE b ∧ VanOn L (Set.range j)ᶜ ∧ ∀ n, Subsingleton (EtaleHypercohomology L n) → Subsingleton (EtaleHypercohomology B n) := by
  obtain ⟨Bt, e, he, hga, -⟩ := exists_isExt0 j' B'
  have : Bt.IsGE a := hga a inferInstance
  obtain ⟨π, hπ, -⟩ := exists_isPush_comp_eq_of_isExt0 hp sq₁ a hε he
  obtain ⟨L, φ, hL, hφ⟩ := DerivedArrowOver.exists_push q Bt a
  have hBt : Bdd Bt := ⟨a, inferInstance⟩
  have hvan : VanOn L (Set.range j)ᶜ := by
    refine vanOn_of_isPush_of_vanOn_preimage hq hφ hBt fun x hx => he.2 x ?_
    rintro ⟨u, hu⟩
    apply hx
    refine ⟨c u, ?_⟩
    rw [← hu, ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, sq₂.w]
  refine ⟨L, hL, ?_, hvan, ?_⟩
  · apply isLE_of_small
    intro x _
    by_cases hx : x.pt ∈ Set.range j
    · have hr : Set.range x.x ⊆ Set.range j := by rw [range_geomPoint_eq_singleton]; simpa using hx
      set y := IsOpenImmersion.lift j x.x hr
      have hy : y ≫ j = x.x := IsOpenImmersion.lift_fac _ _ _
      obtain ⟨φ', hbc⟩ := exists_isBC sq₂ φ e (DerivedArrowOver.cartesianArrow j L) he.1 (DerivedArrowOver.cart_isCartesianOfDegree _ _)
      have hφ' : φ'.IsPush := baseChangeAlong_etale q j φ' φ e _ hbc hBt hφ
      obtain ⟨L₂, φ₂, hp₂, -, hle₂⟩ := exists_push_integral c B'
      have : L₂.IsLE b := hle₂ b inferInstance
      obtain ⟨ψ, hψ⟩ := (hφ'.bij (𝟙 A) c (by simp) 0 0 (by simp) L₂).2 φ₂
      have hψ' : φ'.comp ψ c 0 = φ₂ := hψ
      have hc : ψ.IsCartesianOfDegree := (DerivedArrowOver.isPush_iff_isCartesianOfDegree ψ).1 (DerivedArrowOver.IsPush.of_comp _ _ (by rw [hψ']; exact hp₂) hφ')
      have : ((derivedEtalePullback Λ j).obj L).IsLE b := IsCartesianOfDegree.isLE hc b b (by simp)
      exact IsCartesianOfDegree.isLE (DerivedArrowOver.tr_isCartesianOfDegree L y j x.x hy) b b (by simp)
    · exact res_isLE_zero (hvan x hx) b
  · intro n hs
    have : Subsingleton (EtaleHypercohomology Bt n) := (hφ.acyc n n (by simp)).2.subsingleton
    exact ⟨fun u v => (hπ.acyc n n (by simp)).1 (Subsingleton.elim _ _)⟩
end EtaleCohomologyTheory
end
end
