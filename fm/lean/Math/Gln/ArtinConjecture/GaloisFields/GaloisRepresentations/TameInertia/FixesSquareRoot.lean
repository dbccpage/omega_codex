import Gln.ArtinConjecture.GaloisFields.Statements.Rigidity.LimitStep
set_option autoImplicit false
open scoped Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.Data ArtinGalois.B8 ArtinGalois.BImp ArtinGalois.BNodes ArtinGalois.BNodes3 ArtinGalois.BNodes33 ArtinGaloisProofs.RigidityModEta
open IsLocalRing Filter
noncomputable section
namespace ArtinGaloisProofs.TameGeneratorCongruence₂

theorem gal_fix {k : Fld} {g : G} (hg : g ∈ Gal k) {x : Qb} (hx : x ∈ k) : g x = x :=
  (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg x hx

theorem ev_hyper {P : ℕ → Prop} (h : ∀ᶠ m in atTop, P m) : ∀ᶠ m in (hyperfilter ℕ : Filter ℕ), P m := by
  rw [← Nat.cofinite_eq_atTop] at h
  exact h.filter_mono hyperfilter_le_cofinite

theorem fd_le {K L : Fld} [FiniteDimensional ℚ L] (h : K ≤ L) : FiniteDimensional ℚ K :=
  Module.Finite.of_injective (IntermediateField.inclusion h).toLinearMap (IntermediateField.inclusion h).injective

section full
variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2} {d4 : I4 d3} {d5 : I5 d4} {d6 : I6 d5}
  {d7 : I7 d6} {d8 : I8 d7} {d9 : I9 d8} {d10 : AuxiliaryFieldDatum d9}

theorem delta_W {S : NewtonLiftingData p} {x₀ x₁ r₀ r₁} (hAt : ArtinGalois.BMid.AtData d10 S x₀ x₁ r₀ r₁) : S.δ ∈ S.W ⊔ cyc p := by
  rw [hAt.W, hAt.δ]
  have hE : d2.E ≤ d2.k := by unfold I2.k; exact le_sup_left.trans le_sup_left
  have h1 : d2.E ≤ d1.L ⊔ d2.k ⊔ d10.Ω ⊔ cyc p := hE.trans (le_sup_right.trans (le_sup_left.trans le_sup_left))
  exact h1 (IntermediateField.mem_adjoin_simple_self ℚ _)

theorem full_fix {S : NewtonLiftingData p} {x₀ x₁ r₀ r₁} (hAt : ArtinGalois.BMid.AtData d10 S x₀ x₁ r₀ r₁) {ι : Type} {φ : ι → G}
    (hF : S.Full φ) (i : ι) : φ i S.δ = S.δ ∧ φ i S.s ≠ S.s := by
  obtain ⟨g, hg, hin⟩ := hF.1 i
  have h1 := hin.1.1
  have hδ : S.δ ∈ compositumField S.δ S.s S.F :=
    (le_sup_right : IntermediateField.adjoin ℚ {S.δ, S.s} ≤ compositumField S.δ S.s S.F)
      (IntermediateField.subset_adjoin ℚ _ (by simp))
  have hs : S.s ∈ compositumField S.δ S.s S.F :=
    (le_sup_right : IntermediateField.adjoin ℚ {S.δ, S.s} ≤ compositumField S.δ S.s S.F)
      (IntermediateField.subset_adjoin ℚ _ (by simp))
  have hφ : ∀ x, φ i x = g ((g⁻¹ * φ i) x) := fun x => by
    rw [← AlgEquiv.mul_apply, mul_inv_cancel_left]
  refine ⟨?_, ?_⟩
  · rw [hφ, gal_fix h1 hδ, gal_fix hg.2.1 (delta_W hAt)]
  · rw [hφ, gal_fix h1 hs]
    exact hg.2.2

end full

theorem jac_loc (R : Type) [CommRing R] [IsLocalRing R] : Ring.jacobson R = maximalIdeal R := by
  rw [← Ideal.jacobson_bot (R := R), IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]

theorem jac_quot {R : Type} [CommRing R] [IsLocalRing R] {a : R}
    (h : Ideal.Quotient.mk (Ring.jacobson R ^ 1) a ∈ Ring.jacobson (R ⧸ Ring.jacobson R ^ 1)) :
    a ∈ maximalIdeal R := by
  by_contra ha
  obtain ⟨u, rfl⟩ := (IsLocalRing.notMem_maximalIdeal).1 ha
  have h' : Ideal.Quotient.mk (Ring.jacobson R ^ 1) (u : R) ∈ (⊥ : Ideal (R ⧸ Ring.jacobson R ^ 1)).jacobson := by
    rw [Ideal.jacobson_bot]; exact h
  have h2 := (Ideal.mem_jacobson_bot.1 h') (-(Ideal.Quotient.mk _ ((u⁻¹ : Rˣ) : R)))
  rw [mul_neg, ← map_mul, Units.mul_inv, map_one, neg_add_cancel, isUnit_zero_iff] at h2
  have h3 : (1 : R) ∈ Ring.jacobson R ^ 1 := Ideal.Quotient.eq_zero_iff_mem.1 (by rw [map_one]; exact h2.symm)
  rw [pow_one, jac_loc] at h3
  exact (maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).2 h3)

theorem tau_fix {F : Fld} [NumberField F] {q : ℕ → Ideal Zb} (hmax : ∀ n, (q n).IsMaximal)
    (hinj : ∀ n n', LieOverSamePlace F (q n) (q n') → n = n') {τ : ℕ → G} (hτ : ∀ n, τ n ∈ Ine (q n)) {δ : Qb} {c : ℕ}
    (hc : c ≠ 0) (hδ : δ ^ 2 = -(c : Qb)) : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), τ n δ = δ := by
  have hint : IsIntegral ℤ δ := by
    refine ⟨Polynomial.X ^ 2 + Polynomial.C (c : ℤ), Polynomial.monic_X_pow_add_C _ two_ne_zero, ?_⟩
    simp [hδ]
  let δZ : Zb := ⟨δ, hint⟩
  have key : ∀ n, τ n δ ≠ δ → ((4 * c : ℕ) : Zb) ∈ q n := by
    intro n hn
    have h1 : τ n δ = -δ := by
      have e : τ n δ ^ 2 = δ ^ 2 := by rw [← map_pow, hδ, map_neg, map_natCast]
      have : (τ n δ - δ) * (τ n δ + δ) = 0 := by linear_combination e
      rcases mul_eq_zero.1 this with h | h
      · exact absurd (sub_eq_zero.1 h) hn
      · exact eq_neg_of_add_eq_zero_left h
    have hm : τ n • δZ - δZ ∈ q n := (hτ n) δZ
    have hsq : (τ n • δZ - δZ) * (τ n • δZ - δZ) = -((4 * c : ℕ) : Zb) := by
      apply NumberField.RingOfIntegers.coe_injective
      rw [map_mul, map_sub, map_neg, map_natCast]
      show (τ n δ - δ) * (τ n δ - δ) = -((4 * c : ℕ) : Qb)
      rw [h1]
      push_cast
      linear_combination 4 * hδ
    have h3 := Ideal.mul_mem_left (q n) (τ n • δZ - δZ) hm
    rw [hsq] at h3
    exact (neg_mem_iff).1 h3
  let P : ℕ → Ideal (𝓞 F) := fun n => (q n).under (𝓞 F)
  have hPinj : Function.Injective P := fun n n' h => hinj n n' h
  have hne0 : ((4 * c : ℕ) : 𝓞 F) ≠ 0 := Nat.cast_ne_zero.2 (by positivity)
  let I : Ideal (𝓞 F) := Ideal.span {((4 * c : ℕ) : 𝓞 F)}
  have hI : I ≠ 0 := by
    show Ideal.span _ ≠ ⊥
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact hne0
  have hT := (Ideal.finite_factors hI).image IsDedekindDomain.HeightOneSpectrum.asIdeal
  have hbad : {n | τ n δ ≠ δ} ⊆ P ⁻¹' (IsDedekindDomain.HeightOneSpectrum.asIdeal '' {v | v.asIdeal ∣ I}) := by
    intro n hn
    have hmem : ((4 * c : ℕ) : 𝓞 F) ∈ P n := by
      show ((4 * c : ℕ) : 𝓞 F) ∈ Ideal.comap (algebraMap (𝓞 F) Zb) (q n)
      rw [Ideal.mem_comap, map_natCast]
      exact key n hn
    have : (q n).IsPrime := (hmax n).isPrime
    have hprime : (P n).IsPrime := Ideal.comap_isPrime _ _
    have hne : P n ≠ ⊥ := fun h => by
      rw [h] at hmem
      exact hne0 (Ideal.mem_bot.1 hmem)
    refine ⟨⟨P n, hprime, hne⟩, ?_, rfl⟩
    show P n ∣ I
    rw [Ideal.dvd_iff_le]
    exact (Ideal.span_singleton_le_iff_mem _).2 hmem
  have hB : {n | τ n δ ≠ δ}.Finite := (hT.preimage hPinj.injOn).subset hbad
  filter_upwards [hB.compl_mem_hyperfilter] with n hn
  simpa using hn

end ArtinGaloisProofs.TameGeneratorCongruence₂
