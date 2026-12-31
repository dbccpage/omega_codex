import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.Cocycles
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Places.GaloisInertia

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open Multiplicative NumberField

theorem eq_zero_of_nsmul_eq_zero_of_Ms {p : ℕ} [Fact p.Prime] {j : ℕ} {m : ∀ k, LC p j k → ZMod (p ^ k)} (hm : IsPadicMeasure m) {d : ℕ} (hd : d ≠ 0)
    (h : ∀ k φ, d • m k φ = 0) (k : ℕ) (φ : LC p j k) : m k φ = 0 := by
  have hp : p.Prime := Fact.out
  obtain ⟨a, d', hd', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hd p hp.ne_one
  have := hm.2 (a + k) k (ZMod.castHom (pow_dvd_pow p (Nat.le_add_left k a)) (ZMod (p ^ k))).toAddMonoidHom
    (φ.map fun x => (x.val : ZMod (p ^ (a + k)))) φ (fun t => by
      change _ = ZMod.castHom (pow_dvd_pow p (Nat.le_add_left k a)) (ZMod (p ^ k)) ((φ t).val : ZMod (p ^ (a + k)))
      rw [map_natCast, ZMod.natCast_zmod_val])
  rw [this]
  have h1 := h (a + k) (φ.map fun x => (x.val : ZMod (p ^ (a + k))))
  generalize m (a + k) _ = y at h1 ⊢
  obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective y
  change ZMod.castHom (pow_dvd_pow p (Nat.le_add_left k a)) (ZMod (p ^ k)) (n : ZMod (p ^ (a + k))) = 0
  rw [nsmul_eq_mul, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff, pow_add, mul_assoc] at h1
  rw [map_natCast, ZMod.natCast_eq_zero_iff]
  exact (Nat.Coprime.pow_left k (hp.coprime_iff_not_dvd.2 hd')).dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos a) h1)

theorem measure_cocycle_theorem_of_lemmas : LocalGaloisLemmaAtPrime → W1 → W2 → PadicCocycleFieldProperty := by
  intro hCI hW1 hW2 p _ K Ω _ _ _ _ _ F _ c W r J hc hr hall
  have := isProfiniteGroup_galoisGroup K Ω
  have : FiniteDimensional K F := Module.Finite.of_restrictScalars_finite ℚ K F
  have hU : IsOpen (F.fixingSubgroup : Set (Ω ≃ₐ[K] Ω)) := F.fixingSubgroup_isOpen
  refine ⟨fun w => ?_, fun j m hm hb => hW2 p K Ω _ j m hU hm ?_⟩
  · obtain ⟨g, hg, hi⟩ := hCI p K Ω _ (hr w).1 (hr w).2.1
    have : Finite (_ ⧸ F.fixingSubgroup) := F.fixingSubgroup.quotient_finite_of_isOpen hU
    obtain ⟨a, ha, -, h1⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero (hr w).2.2 hg
    obtain ⟨b, hb, -, h2⟩ := Subgroup.exists_pow_mem_of_index_ne_zero F.fixingSubgroup.index_ne_zero_of_finite (g ^ a)
    refine ⟨⟨_, h2⟩, (J w).pow_mem h1.1 b, fun h => hi ?_⟩
    have h' : IsOfFinOrder (cy p K Ω ((g ^ a) ^ b)) := h
    rw [map_pow, map_pow] at h'
    exact (h'.of_pow hb.ne').of_pow ha.ne'
  have tw : ∀ x : F.fixingSubgroup, cy p K Ω x = 1 → ∀ k (φ : LC p j k),
      IsTwistedPullback₂ (((cy p K Ω).comp F.fixingSubgroup.subtype) x : ℤ_[p]) (fun t => (((cy p K Ω).comp F.fixingSubgroup.subtype) x : ℤ_[p]) * t) φ φ := by
    intro x hx k φ t
    rw [show ((cy p K Ω).comp F.fixingSubgroup.subtype) x = 1 from hx]
    simp [Function.comp_def]
  have key : ∀ i (x : F.fixingSubgroup), x.1 ∈ (r i).inertia (Ω ≃ₐ[K] Ω) → cy p K Ω x = 1 → ∀ k φ, m x k φ = 0 := by
    intro i x hx h1
    obtain ⟨a, ha, -, h2⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero (hr i).2.2 hx
    obtain ⟨b, -, hb⟩ := hb i
    refine eq_zero_of_nsmul_eq_zero_of_Ms (hm.1 x) ha.ne' fun k φ => ?_
    have h3 : ∀ n : ℕ, m (x ^ n) k φ = n • m x k φ := by
      intro n
      induction n with
      | zero => simpa using hm.2.2.2 1 1 k φ φ (tw 1 (map_one _) k φ)
      | succ n ih => rw [pow_succ', hm.2.2.2 x _ k φ φ (tw x h1 k φ), ih, succ_nsmul']
    rw [← h3, hb (x ^ a) h2.1 k φ φ (tw _ (by rw [Subgroup.coe_pow, map_pow, h1, one_pow]) k φ), sub_self]
  intro w hw hp x hx h1 k φ
  obtain ⟨i, hi | hi⟩ := hall w hw hp
  · exact key i x (hi ▸ hx) h1 k φ
  have hf : ∀ z ∈ F, c (x.1 (c z)) = z := fun z hz => by
    rw [show x.1 (c z) = c z from x.2 ⟨_, hc.2.1 z hz⟩, hc.1]
  let y : Ω ≃ₐ[K] Ω := AlgEquiv.ofRingEquiv (f := (c.trans x.1.toRingEquiv).trans c) fun z => hf _ (F.algebraMap_mem z)
  let x' : F.fixingSubgroup := ⟨y, fun z => hf z.1 z.2⟩
  have h2 := hW1 p K Ω F c j m hc hm x x' h1 (fun _ => rfl) k φ
  rw [key i x' ?_ ?_, add_zero] at h2
  · exact h2
  · intro z
    have := hx (RingOfIntegers.mapRingEquiv c z)
    rw [hi]
    change RingOfIntegers.mapRingEquiv c _ ∈ w
    rw [map_sub, show RingOfIntegers.mapRingEquiv c (x'.1 • z) = x.1 • RingOfIntegers.mapRingEquiv c z from
      RingOfIntegers.ext (hc.1 (x.1 (c z)))]
    exact this
  · have e : (c : RingAut Ω) * c = 1 := RingEquiv.ext hc.1
    change cyclotomicCharacter Ω p ((c : RingAut Ω) * MulSemiringAction.toRingAut _ Ω x.1 * c) = 1
    have h1' : cyclotomicCharacter Ω p (MulSemiringAction.toRingAut _ Ω x.1) = 1 := h1
    rw [map_mul, map_mul, h1', mul_one, ← map_mul, e, map_one]
end ProPGrothendieck.MeasureValuedCocycles
