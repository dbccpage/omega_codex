import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.Cocycles
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Measures.PadicContinuity
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Places.GaloisInertia

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open Multiplicative NumberField
variable {p : ℕ} [Fact p.Prime]

theorem w1_red {j k : ℕ} (a : LC p j k → ZMod (p ^ k)) (h1 : ∀ φ ψ, a (φ + ψ) = a φ + a ψ) (h2 : ∀ r, a (LocallyConstant.const _ r) = 0)
    (h3 : ∀ φ, φ 0 = 0 → a φ = 0) (φ : LC p j k) : a φ = 0 := by
  have := h1 (φ - LocallyConstant.const _ (φ 0)) (LocallyConstant.const _ (φ 0))
  rw [sub_add_cancel, h2, h3 (φ - LocallyConstant.const _ (φ 0)) (sub_self (φ 0)), add_zero] at this
  exact this

theorem w1_tw {j k : ℕ} (b : ℤ_[p]) (φ : LC p j k) : ∃ ψ, IsTwistedPullback₂ b (fun t => b * t) φ ψ :=
  ⟨LocallyConstant.const _ (PadicInt.toZModPow k b ^ j) * φ.comap ⟨fun t i => b * t i, by fun_prop⟩, fun _ => rfl⟩

theorem w1_ext {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (U : Subgroup G) (hU : IsOpen (U : Set G))
    (κ : U → ℤ_[p]) (hκ : Continuous κ) : ∃ κ' : G → ℤ_[p], Continuous κ' ∧ ∀ g : U, κ' g = κ g := by
  classical
  refine ⟨fun g => if h : g ∈ U then κ ⟨g, h⟩ else 0, ?_, fun g => by simp⟩
  rw [continuous_iff_continuousAt]
  intro g
  by_cases hg : g ∈ U
  · refine ContinuousOn.continuousAt (s := U) ?_ (hU.mem_nhds hg)
    rw [continuousOn_iff_continuous_domRestrict]
    exact hκ.congr fun a => (dif_pos (show a.1 ∈ U from a.2) (t := fun h => κ ⟨a.1, h⟩) (e := fun _ => 0)).symm
  · refine (continuousAt_const (y := 0)).congr ?_
    filter_upwards [(U.isClosed_of_isOpen hU).isOpen_compl.mem_nhds hg] with a ha
    rw [dif_neg (show ¬ a ∈ U from ha)]

section
variable (p) (K Ω : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]

theorem w1_root (n : ℕ) : ∃ ζ : Ω, IsPrimitiveRoot ζ (p ^ n) ∧ (∀ g : Ω ≃ₐ[K] Ω, ∃ a : ℕ, g ζ = ζ ^ a) ∧
    ∀ g : Ω ≃ₐ[K] Ω, g ζ = ζ ↔ PadicInt.toZModPow n (cy p K Ω g : ℤ_[p]) = 1 := by
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  have : ∀ i, NeZero (p ^ i) := fun i => ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have : ∀ i, HasEnoughRootsOfUnity Ω (p ^ i) := fun i => inferInstance
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω (p ^ n)
  have h : ∀ g : Ω ≃ₐ[K] Ω, g ζ = ζ ^ (PadicInt.toZModPow n (cy p K Ω g : ℤ_[p])).val := fun g =>
    cyclotomicCharacter.spec p (MulSemiringAction.toRingAut (Ω ≃ₐ[K] Ω) Ω g) ζ hζ.pow_eq_one
  refine ⟨ζ, hζ, fun g => ⟨_, h g⟩, fun g => ?_⟩
  have h1 := h 1
  rw [map_one, Units.val_one, map_one, AlgEquiv.one_apply] at h1
  refine ⟨fun H => ?_, fun H => by rw [h, H, ← h1]⟩
  rw [h, h1, ← pow_mul] at H
  apply ZMod.val_injective
  refine hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) ?_
  rw [← H, pow_mul, ← h1]

theorem w1_one (g : Ω ≃ₐ[K] Ω) (h : ∀ (n : ℕ) (ζ : Ω), IsPrimitiveRoot ζ (p ^ n) → g ζ = ζ) : cy p K Ω g = 1 := by
  apply Units.ext
  refine PadicInt.ext_of_toZModPow.1 fun n => ?_
  obtain ⟨ζ, h1, -, h2⟩ := w1_root p K Ω n
  rw [(h2 g).1 (h n ζ h1), Units.val_one, map_one]

theorem fixes_primitiveRoot_of_cyclotomicCharacter_eq_one (g : Ω ≃ₐ[K] Ω) (h : cy p K Ω g = 1) (n : ℕ) (ζ : Ω) (hζ : IsPrimitiveRoot ζ (p ^ n)) : g ζ = ζ := by
  obtain ⟨ξ, h1, -, h2⟩ := w1_root p K Ω n
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  obtain ⟨i, -, rfl⟩ := h1.eq_pow_of_pow_eq_one hζ.pow_eq_one
  rw [map_pow, (h2 g).2 (by rw [h, Units.val_one, map_one])]

theorem w1_tame (q : Ideal (𝓞 Ω)) (hq : q.IsMaximal) (hp : (p : 𝓞 Ω) ∉ q) (g : Ω ≃ₐ[K] Ω) (hg : g ∈ q.inertia (Ω ≃ₐ[K] Ω)) :
    cy p K Ω g = 1 := by
  refine w1_one p K Ω g fun n ζ hζ => ?_
  have hN : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos _
  let z : 𝓞 Ω := ⟨ζ, hζ.isIntegral hN⟩
  have hz : z ^ p ^ n = 1 := RingOfIntegers.ext hζ.pow_eq_one
  have hz' : (g • z) ^ p ^ n = 1 := by rw [← smul_pow', hz, smul_one]
  by_contra H
  have H' : g • z - z ≠ 0 := fun h => H (congrArg (fun x : 𝓞 Ω => (x : Ω)) (sub_eq_zero.1 h))
  have h1 := geom_sum₂_mul (g • z) z (p ^ n)
  rw [hz, hz', sub_self, mul_eq_zero_iff_right H'] at h1
  have h2 := congrArg (Ideal.Quotient.mk q) h1
  have h3 : Ideal.Quotient.mk q (g • z) = Ideal.Quotient.mk q z := Ideal.Quotient.eq.2 (hg z)
  simp only [map_sum, map_mul, map_pow, h3, map_zero] at h2
  rw [geom_sum₂_self] at h2
  have h4 := congrArg (· * Ideal.Quotient.mk q z) h2
  rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hN, ← map_pow, hz, map_one, mul_one, zero_mul] at h4
  apply hp
  apply hq.isPrime.mem_of_pow_mem n
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← h4]
  simp

theorem w1_field (F : IntermediateField K Ω) [NumberField F] (n : ℕ) : ∃ ζ : Ω, IsOfFinOrder ζ ∧
    FiniteDimensional K (F ⊔ IntermediateField.adjoin K {ζ} : IntermediateField K Ω) ∧
    (∀ g, g ∈ (F ⊔ IntermediateField.adjoin K {ζ}).fixingSubgroup ↔ g ∈ F.fixingSubgroup ∧ PadicInt.toZModPow n (cy p K Ω g : ℤ_[p]) = 1) ∧
    ∀ g ∈ F.fixingSubgroup, ∀ z ∈ F ⊔ IntermediateField.adjoin K {ζ}, g z ∈ F ⊔ IntermediateField.adjoin K {ζ} := by
  obtain ⟨ζ, h1, h2, h3⟩ := w1_root p K Ω n
  have hm : ζ ∈ F ⊔ IntermediateField.adjoin K {ζ} := (le_sup_right : _ ≤ F ⊔ _) (IntermediateField.mem_adjoin_simple_self K ζ)
  have : FiniteDimensional K (IntermediateField.adjoin K {ζ}) := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral ζ)
  have : FiniteDimensional K F := inferInstance
  refine ⟨ζ, h1.isOfFinOrder (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), inferInstance, fun g => ⟨fun h => ⟨?_, (h3 g).1 (h ⟨ζ, hm⟩)⟩, fun h => ?_⟩, fun g hg => ?_⟩
  · exact fun z => h ⟨z, (le_sup_left : F ≤ F ⊔ _) z.2⟩
  · have : F ⊔ IntermediateField.adjoin K {ζ} ≤ IntermediateField.fixedField (F.fixingSubgroup ⊓ MulAction.stabilizer _ ζ) :=
      sup_le (fun z hz a => a.2.1 ⟨z, hz⟩) (IntermediateField.adjoin_simple_le_iff.2 fun a => a.2.2)
    exact (IntermediateField.le_iff_le _ _).1 this ⟨h.1, (h3 g).2 h.2⟩
  · have : F ⊔ IntermediateField.adjoin K {ζ} ≤ (F ⊔ IntermediateField.adjoin K {ζ}).comap g.toAlgHom := by
      refine sup_le (fun z hz => ?_) (IntermediateField.adjoin_simple_le_iff.2 ?_)
      · change g z ∈ F ⊔ IntermediateField.adjoin K {ζ}
        rw [show g z = z from hg ⟨z, hz⟩]
        exact (le_sup_left : F ≤ F ⊔ _) hz
      · obtain ⟨a, ha⟩ := h2 g
        change g ζ ∈ F ⊔ IntermediateField.adjoin K {ζ}
        rw [ha]
        exact pow_mem hm a
    exact this
end

theorem thW1 : LocallyConstantContinuousLift → CocycleIntegration → OpenSubgroupGaloisLemma → OpenSubgroupCocycleLemma → IntermediateFieldCocycleProperty → KummerIntermediateFieldAtPrime → ScalingInvariantMeasures → W1 := by
  intro hHE hIT hTQ hGA hCC hKC hMI p _ K Ω _ _ _ _ _ F _ c j m hc hm x x' hx hx'
  have : FiniteDimensional K F := inferInstance
  have hU := IntermediateField.fixingSubgroup_isOpen F
  have hxx : cy p K Ω x' = 1 := w1_one p K Ω _ fun n ζ hζ => by
    have hf := hζ.isOfFinOrder (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
    rw [hx', hc.2.2.2 ζ hf, map_inv₀, fixes_primitiveRoot_of_cyclotomicCharacter_eq_one p K Ω x hx n ζ hζ, ← hc.2.2.2 ζ hf, hc.1]
  have hq : ∀ q : Ideal (𝓞 Ω), q.IsMaximal → (p : 𝓞 Ω) ∉ q → ∀ g : F.fixingSubgroup, g.1 ∈ q.inertia (Ω ≃ₐ[K] Ω) → ∀ k φ, m g k φ = 0 := by
    intro q hq hp g hg k
    refine w1_red _ ((hm.1 g).1 k) (hm.2.1 g k) fun φ hφ => ?_
    obtain ⟨n, Φ, hΦ, h1, h2⟩ := hHE p j k j φ hφ
    obtain ⟨κ, k1, k2, k3⟩ := (hIT p _ _ j Φ hΦ).2 m hm
    obtain ⟨ζ, -, hfd, hV, -⟩ := w1_field p K Ω F n
    let V : OpenSubgroup (Ω ≃ₐ[K] Ω) := ⟨_, IntermediateField.fixingSubgroup_isOpen (F ⊔ IntermediateField.adjoin K {ζ})⟩
    let ψ : V →* Multiplicative ℤ_[p] := MonoidHom.mk' (fun a => ofAdd (κ ⟨a.1, ((hV a.1).1 a.2).1⟩)) fun a b => by
      have := k3 ⟨a.1, ((hV a.1).1 a.2).1⟩ ⟨b.1, ((hV b.1).1 b.2).1⟩ 1 fun t => by
        rw [one_mul]; exact h2 _ ((hV a.1).1 a.2).2 t
      rw [one_mul] at this
      exact congrArg ofAdd this
    have h0 : κ g = 0 := hTQ p K Ω V ψ q (continuous_ofAdd.comp (k1.comp (continuous_subtype_val.subtype_mk _))) hq hp
      ⟨g.1, (hV g.1).2 ⟨g.2, by rw [w1_tame p K Ω q hq hp g hg, Units.val_one, map_one]⟩⟩ hg
    rw [k2 g k φ fun t => (h1 t).symm, h0, map_zero]
  cases j with
  | zero =>
    intro k φ
    have : φ = LocallyConstant.const _ (φ 0) := by ext t; exact congrArg φ (Subsingleton.elim _ _)
    rw [this, hm.2.1, hm.2.1, add_zero]
  | succ i =>
  obtain ⟨u, hu, hw⟩ := hGA p K Ω ⟨_, hU⟩
  obtain ⟨v, hv, hpv⟩ := gal_place K p
  obtain ⟨w₀, hw₀, rfl⟩ := gal_over K Ω v
  obtain ⟨γ, hγ, -, hγu⟩ := hw w₀ hw₀ (by simpa using hpv)
  let Γ : F.fixingSubgroup := ⟨γ, hγ⟩
  have hcj : ∀ y : F.fixingSubgroup, cy p K Ω y = 1 → ∀ k φ ψ, IsTwistedPullback₂ (u : ℤ_[p]) (fun t => (u : ℤ_[p]) * t) φ ψ →
      m y k φ = m (Γ⁻¹ * y * Γ) k ψ := by
    intro y hy k φ ψ hT
    have h1 := hm.2.2.2 y Γ k φ φ (fun t => by
      change φ t = PadicInt.toZModPow k (cy p K Ω y : ℤ_[p]) ^ _ * φ (fun i => (cy p K Ω y : ℤ_[p]) * t i)
      simp [hy])
    have h2 := hm.2.2.2 Γ (Γ⁻¹ * y * Γ) k φ ψ (by rw [← hγu] at hT; exact hT)
    rw [← mul_assoc, mul_inv_cancel_left, h1] at h2
    linear_combination h2
  let μ : ∀ k, LC p (i + 1) k → ZMod (p ^ k) := fun k φ => m (Γ⁻¹ * x * Γ) k φ + m (Γ⁻¹ * x' * Γ) k φ
  have hμ : IsPadicMeasure μ := ⟨fun k φ ψ => by simp only [μ, (hm.1 _).1]; ring,
    fun k k' θ φ ψ h => by simp only [μ, map_add, (hm.1 _).2 k k' θ φ ψ h]⟩
  have hz := hMI p (i + 1) i μ u hμ hu fun k φ ψ hφ hψ => by
    obtain ⟨n, Φ, hΦ, h1, h2⟩ := hHE p (i + 1) k i φ hφ
    obtain ⟨hI, hI'⟩ := hIT p _ ((cy p K Ω).comp F.fixingSubgroup.subtype) _ Φ hΦ
    obtain ⟨κ, k1, k2, k3⟩ := hI' m hm
    obtain ⟨κ', c1, c2⟩ := w1_ext _ hU κ k1
    obtain ⟨ζ, hζ, hfd, hV, hst⟩ := w1_field p K Ω F n
    have : NumberField (F ⊔ IntermediateField.adjoin K {ζ} : IntermediateField K Ω) := NumberField.of_module_finite K _
    have H := hKC p K Ω (F ⊔ IntermediateField.adjoin K {ζ}) c κ' γ ((hCC K Ω F).2.1 c ζ hc hζ) c1
      (fun a ha b hb => by
        have := k3 ⟨a, ((hV a).1 ha).1⟩ ⟨b, ((hV b).1 hb).1⟩ (cy p K Ω a) fun t => by
          rw [← h2 _ ((hV a).1 ha).2 t, pow_succ', mul_assoc]; rfl
        rw [← c2, ← c2, ← c2] at this
        exact this)
      (fun q hq' hp g hg hgi => by
        refine (c2 ⟨g, ((hV g).1 hg).1⟩).trans ((hI _ (hm.1 _)).unique (k2 _) fun k φ _ => ?_)
        rw [map_zero]
        exact hq q hq' hp _ hgi k φ)
      (hst γ hγ)
      (fun w hw' hp => by
        obtain ⟨g, g1, g2, g3⟩ := hw w hw' hp
        refine ⟨g, g2, fun z hz => ?_⟩
        have : (γ⁻¹ * g) z = z := (hV (γ⁻¹ * g)).2 ⟨mul_mem (inv_mem hγ) g1, by
          rw [map_mul, map_inv, g3, hγu, inv_mul_cancel, Units.val_one, map_one]⟩ ⟨z, hz⟩
        rw [← congrArg γ this, ← AlgEquiv.mul_apply, mul_inv_cancel_left])
      x ((hV x).2 ⟨x.2, by rw [hx, Units.val_one, map_one]⟩) x' hx hx'
    rw [hγu, c2, c2, show κ' (γ⁻¹ * x * γ) = _ from c2 (Γ⁻¹ * x * Γ), show κ' (γ⁻¹ * x' * γ) = _ from c2 (Γ⁻¹ * x' * Γ)] at H
    have H2 := congrArg (PadicInt.toZModPow k) H
    simp only [map_mul, map_add, ← fun g => k2 g k φ fun t => (h1 t).symm] at H2
    obtain ⟨ψ', hT⟩ := w1_tw (u : ℤ_[p]) φ
    rw [hcj x hx k φ ψ' hT, hcj x' hxx k φ ψ' hT] at H2
    have H3 := hμ.2 k k (AddMonoidHom.mulLeft (PadicInt.toZModPow k (u : ℤ_[p]))) ψ ψ' fun t => by
      rw [hT t, hψ t, AddMonoidHom.coe_mulLeft, pow_succ', mul_assoc]; rfl
    exact (u.isUnit.map (PadicInt.toZModPow k)).mul_left_cancel (H2.trans H3)
  intro k φ
  obtain ⟨ψ, hT⟩ := w1_tw (u : ℤ_[p]) φ
  rw [hcj x hx k φ ψ hT, hcj x' hxx k φ ψ hT]
  exact w1_red (μ k) (hμ.1 k) (fun r => by simp only [μ, hm.2.1, add_zero]) (hz k) ψ
end ProPGrothendieck.MeasureValuedCocycles
