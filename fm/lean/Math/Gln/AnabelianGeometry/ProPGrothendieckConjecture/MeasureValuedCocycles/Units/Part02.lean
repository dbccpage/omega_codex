import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.TestFunctions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Measures.PadicContinuity

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open NumberField
open scoped nonZeroDivisors

theorem thH2 : H1 → H2 := by
  classical
  intro h1 F L _ _ _ _ _ _ σ hσ hI
  have : IsCyclic (L ≃ₐ[F] L) := ⟨⟨σ, hσ⟩⟩
  let N : (𝓞 L)ˣ →* (𝓞 F)ˣ := Units.map (RingOfIntegers.norm F)
  have hN : ∀ u : (𝓞 L)ˣ, ((N u : 𝓞 F) : F) = Algebra.norm F ((u : 𝓞 L) : L) := fun u => rfl
  let b : Units.torsion F → (𝓞 L)ˣ := fun z => Classical.epsilon fun t => N t = z
  let Q : (𝓞 L)ˣ → Units.torsion F × ClassGroup (𝓞 F) → Prop := fun u z => ∃ (a : 𝓞 L) (I : (Ideal (𝓞 F))⁰), a ≠ 0 ∧
    Ideal.span {a} = (I : Ideal (𝓞 F)).map (algebraMap _ _) ∧ ClassGroup.mk0 I = z.2 ∧ u * a = b z.1 * σ • a
  have hfix : ∀ (g : L ≃ₐ[F] L) (x : 𝓞 F), g • algebraMap (𝓞 F) (𝓞 L) x = algebraMap _ _ x := fun g x => by
    apply Subtype.ext
    exact g.commutes (x : F)
  have : Fintype (Units.torsion F) := Fintype.ofFinite _
  refine ⟨Finset.univ.image fun z => Classical.epsilon fun t => Q t z, ?_, fun u hu => ?_⟩
  · refine Finset.card_image_le.trans ?_
    simp [Units.torsionOrder, classNumber]
  have hz : N u ∈ Units.torsion F := by
    change IsOfFinOrder (N u)
    rw [← hN] at hu
    have inj : Function.Injective ((algebraMap (𝓞 F) F).toMonoidHom.comp (Units.coeHom _)) :=
      RingOfIntegers.coe_injective.comp Units.val_injective
    exact inj.isOfFinOrder_iff.1 hu
  have hb : N (b ⟨_, hz⟩) = N u := Classical.epsilon_spec (p := fun t => N t = N u) ⟨u, rfl⟩
  have hn : Algebra.norm F (algebraMap (𝓞 L) L ((b ⟨_, hz⟩ * u⁻¹ : (𝓞 L)ˣ) : 𝓞 L)) = 1 := by
    have := hN (b ⟨_, hz⟩ * u⁻¹)
    rw [map_mul, map_inv, hb, mul_inv_cancel] at this
    exact this.symm
  obtain ⟨a, ha0, ha⟩ := groupCohomology.exists_mul_galRestrict_of_norm_eq_one (A := 𝓞 F) hσ hn
  have hg : galRestrict (𝓞 F) F L (𝓞 L) σ a = σ • a := by
    apply RingOfIntegers.coe_injective
    rw [algebraMap_galRestrict_apply]
    rfl
  rw [hg] at ha
  have ha' : u * a = b ⟨_, hz⟩ * σ • a := by
    conv_lhs => rw [← ha]
    rw [Units.val_mul, mul_comm (b _ : 𝓞 L), ← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul]
  have hs : ∀ x ∈ Ideal.span {a}, σ • x ∈ Ideal.span {a} := by
    intro x hx
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hx
    rw [smul_mul']
    refine Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton'.2 ⟨(b ⟨_, hz⟩)⁻¹ * u, ?_⟩)
    rw [mul_assoc, ha', Units.inv_mul_cancel_left]
  obtain ⟨I, hIa⟩ := h1 F L hI (Ideal.span {a}) (by
    intro g
    obtain ⟨n, rfl⟩ := (mem_powers_iff_mem_zpowers.2 (hσ g))
    induction n with
    | zero => simp
    | succ n ih =>
      intro x hx
      simp only [pow_succ', mul_smul]
      exact hs _ (ih x hx))
  have hI0 : I ∈ (Ideal (𝓞 F))⁰ := by
    refine mem_nonZeroDivisors_of_ne_zero ?_
    rintro rfl
    simp [ha0] at hIa
  let z : Units.torsion F × ClassGroup (𝓞 F) := (⟨_, hz⟩, ClassGroup.mk0 ⟨I, hI0⟩)
  have hq : Q (Classical.epsilon fun t => Q t z) z := Classical.epsilon_spec (p := fun t => Q t z) ⟨u, a, ⟨I, hI0⟩, ha0, hIa, rfl, ha'⟩
  refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ z), ?_⟩
  generalize (Classical.epsilon fun t => Q t z) = t at hq
  obtain ⟨a', I', ha0', hIa', hc, ht⟩ := hq
  obtain ⟨x, y, hx, hy, hxy⟩ := ClassGroup.mk0_eq_mk0_iff.1 hc
  have := congrArg (Ideal.map (algebraMap (𝓞 F) (𝓞 L))) hxy
  rw [Ideal.map_mul, Ideal.map_mul, ← hIa', ← hIa, Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton,
    Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_eq_span_singleton] at this
  obtain ⟨ε, hε⟩ := this
  refine ⟨ε, ?_⟩
  have h2 := congrArg (σ • ·) hε
  simp only [smul_mul', hfix] at h2
  have hx' : algebraMap (𝓞 F) (𝓞 L) x ≠ 0 := (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective _ _)).2 hx
  apply mul_left_cancel₀ (mul_ne_zero hx' ha0')
  change t * a' = b ⟨_, hz⟩ * σ • a' at ht
  linear_combination (u : 𝓞 L) * hε + algebraMap (𝓞 F) (𝓞 L) y * ha' - (b ⟨_, hz⟩ : 𝓞 L) * h2 - algebraMap (𝓞 F) (𝓞 L) x * (σ • (ε : 𝓞 L)) * ht
end ProPGrothendieck.MeasureValuedCocycles
