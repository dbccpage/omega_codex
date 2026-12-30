import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.LineQuotient.KummerCharacter
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.KummerTheory.OpenSubgroupCharacters
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.KummerTheory.MaximalProPExtension

namespace AbsoluteGrothendieck.LocalLinesDensityOne.In
open AbsoluteGrothendieck.LocalLinesDensityOne AbsoluteGrothendieck.LocalLinesDensityOne.LineInertia
noncomputable section
set_option synthInstance.maxHeartbeats 200000
variable {K : Type} [Field K] {Ω : Type} [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω]
  [IsScalarTower K (RatFunc K) Ω] [IsAlgClosure (RatFunc K) Ω] {n : ℕ} (y : Fin n → K)

abbrev PuncturedLineQuotientGroup : Type := (Ω ≃ₐ[RatFunc K] Ω) ⧸ N0 (Ω := Ω) y

def gp : PuncturedLineQuotientGroup (Ω := Ω) y →* AbsGaloisGroup₂ K :=
  QuotientGroup.lift (N0 y) rs fun γ h => MonoidHom.mem_ker.2 ((constantsRestriction_eq_one_iff γ).2 (cl_geo y h))

theorem lineQuotientProjection_mk (γ : Ω ≃ₐ[RatFunc K] Ω) : gp y (γ : PuncturedLineQuotientGroup (Ω := Ω) y) = rs γ := rfl

theorem continuous_puncturedLineQuotient_map : Continuous (gp (Ω := Ω) y) := by
  rw [(QuotientGroup.isQuotientMap_mk (N0 (Ω := Ω) y)).continuous_iff]
  exact continuous_constantsRestriction

theorem mem_ker_lineQuotientProjection (γ : Ω ≃ₐ[RatFunc K] Ω) : (γ : PuncturedLineQuotientGroup (Ω := Ω) y) ∈ (gp y).ker ↔ γ ∈ Geo K Ω := by
  rw [MonoidHom.mem_ker, lineQuotientProjection_mk, constantsRestriction_eq_one_iff]

theorem mk_eq_one_of_mem_outsideInertia {γ : Ω ≃ₐ[RatFunc K] Ω} (h : γ ∈ InertiaElementsOutside y) : (γ : PuncturedLineQuotientGroup (Ω := Ω) y) = 1 :=
  (QuotientGroup.eq_one_iff γ).2 (outsideInertia_subset_closure h)

variable {y} {M : ℕ+} {ζ R : Ω}

theorem kummerCharacter_descends_to_quotient (hζ : IsPrimitiveRoot ζ (M : ℕ)) (hζa : IsAlgebraic K ζ) (hR : R ≠ 0)
    (hf : ∀ γ : Ω ≃ₐ[RatFunc K] Ω, γ (R ^ (M : ℕ)) = R ^ (M : ℕ)) (hS : ∀ g ∈ InertiaElementsOutside (Ω := Ω) y, g R = R) :
    ∃ l : PuncturedLineQuotientGroup (Ω := Ω) y → ZMod M, IsCharacterModOn (gp y).ker M l ∧
      ∀ γ ∈ Geo K Ω, l (γ : PuncturedLineQuotientGroup (Ω := Ω) y) = kummerCharacterOfRoot₂ M ζ R γ := by
  let H := MulAction.stabilizer (Ω ≃ₐ[RatFunc K] Ω) ζ
  have h0 : kummerCharacterOfRoot₂ M ζ R (1 : Ω ≃ₐ[RatFunc K] Ω) = 0 := by
    have := kummerCharacterOfRoot_eq_of_apply_eq hζ hR hf (γ := 1) (j := 0) (by simp)
    simpa using this
  let χ : H →* Multiplicative (ZMod M) :=
    { toFun := fun δ => Multiplicative.ofAdd (kummerCharacterOfRoot₂ M ζ R (δ : Ω ≃ₐ[RatFunc K] Ω))
      map_one' := by
        show Multiplicative.ofAdd (kummerCharacterOfRoot₂ M ζ R ((1 : H) : Ω ≃ₐ[RatFunc K] Ω)) = 1
        rw [OneMemClass.coe_one, h0]; rfl
      map_mul' := fun a b => by
        show Multiplicative.ofAdd (kummerCharacterOfRoot₂ M ζ R ((a * b : H) : Ω ≃ₐ[RatFunc K] Ω)) =
          Multiplicative.ofAdd (kummerCharacterOfRoot₂ M ζ R (a : Ω ≃ₐ[RatFunc K] Ω)) * Multiplicative.ofAdd (kummerCharacterOfRoot₂ M ζ R (b : Ω ≃ₐ[RatFunc K] Ω))
        rw [Subgroup.coe_mul, kummerCharacterOfRoot_mul hζ hR hf (MulAction.mem_stabilizer_iff.1 a.2) b, ofAdd_add] }
  let H1 := H ⊓ MulAction.stabilizer (Ω ≃ₐ[RatFunc K] Ω) R
  have hH1 : H1 ≤ χ.ker.map H.subtype := fun γ hγ => by
    obtain ⟨h1, h2⟩ := Subgroup.mem_inf.1 hγ
    refine ⟨⟨γ, h1⟩, ?_, rfl⟩
    show Multiplicative.ofAdd (kummerCharacterOfRoot₂ M ζ R γ) = 1
    have e := kummerCharacterOfRoot_eq_of_apply_eq hζ hR hf (γ := γ) (j := 0) (by rw [pow_zero, one_mul]; exact h2)
    rw [e, Nat.cast_zero]; rfl
  have hK : IsOpen (χ.ker.map H.subtype : Set (Ω ≃ₐ[RatFunc K] Ω)) :=
    Subgroup.isOpen_mono hH1 (by
      rw [Subgroup.coe_inf]
      exact (stabilizer_isOpen_of_isIntegral ζ).inter (stabilizer_isOpen_of_isIntegral R))
  have hk : (QuotientGroup.mk' (N0 (Ω := Ω) y)).ker ≤ χ.ker.map H.subtype := by
    rw [QuotientGroup.ker_mk']
    refine cl_le _ (Subgroup.isClosed_of_isOpen _ hK) fun g hg => hH1 (Subgroup.mem_inf.2 ⟨?_, hS g hg⟩)
    obtain ⟨O, a, -, -, hI⟩ := hg
    exact hI.1 ζ hζa
  obtain ⟨l, hl, hl2⟩ := AbsoluteGrothendieck.CurveSurfaceGroup.exists_character_descend_image H.subtype Subtype.val_injective (QuotientGroup.mk' (N0 (Ω := Ω) y))
    (QuotientGroup.isQuotientMap_mk _) χ hK hk (gp y).ker fun u hu => by
      obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective u
      exact ⟨⟨γ, ((mem_ker_lineQuotientProjection y γ).1 hu) ζ hζa⟩, rfl⟩
  exact ⟨l, hl, fun γ hγ => hl2 ⟨γ, hγ ζ hζa⟩⟩

end
end AbsoluteGrothendieck.LocalLinesDensityOne.In
