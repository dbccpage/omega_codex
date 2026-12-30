import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.GaussRing.Separation
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.GaussRing.ExtensionClosedConstants

noncomputable section

namespace PadicSections
namespace V

def GeometricKummerRootScaling : Prop :=
  ∀ (L FL F E : Type) [Field L] [NumberField L] [Field FL] [Field F] [Field E] [Algebra L FL]
    [Algebra (AlgebraicClosure L) F] [Algebra FL F] [Algebra F E], TowHyp L FL F E →
    ∀ p : ℕ, p.Prime → p ≠ 2 →
    ∀ (q : ℕ) (_ : Fact q.Prime) (j : AlgebraicClosure L →+* PadicAlgCl q), q ≠ p →
    ∀ (O : ValuationSubring (AlgebraicClosure L)) (Fb : Type) (_ : Field Fb)
      (_ : Algebra (IsLocalRing.ResidueField O) Fb) (G : GoodRed (AlgebraicClosure L) O F Fb),
      TowRes_GoodAt2 (FL := FL) j G →
    ∀ (h : F) (D : B.HDiv (AlgebraicClosure L) F) (w : TowerField₂ L F E p), h ≠ 0 →
      B.IsDivOf (AlgebraicClosure L) F h (p • D) → w ^ p = algebraMap F (TowerField₂ L F E p) h →
      (∃ σ : TowGrp L F E p, σ w ≠ w) →
      ∃ c : AlgebraicClosure L, ∀ u ∈ G.A,
        G.A.valuation (algebraMap (AlgebraicClosure L) F (c ^ p) * h - u ^ p) = 1


section
variable {L F E : Type} [Field L] [Field F] [Field E] [Algebra (AlgebraicClosure L) F] [Algebra F E]

def HasTowerSeparation (p : ℕ) (Vet : ValuationSubring F) : Prop :=
  ∀ U : ValuationSubring (TowerField₂ L F E p), U.comap (algebraMap F (TowerField₂ L F E p)) = Vet →
    (∃ σ : TowGrp L F E p, K.S3Push σ U ≠ U) →
    ∃ (w : TowerField₂ L F E p) (h : F), w ^ p = algebraMap F (TowerField₂ L F E p) h ∧
      (∀ u ∈ Vet, Vet.valuation (h - u ^ p) = 1) ∧
      (∀ τ : TowGrp L F E p, K.S3Push τ U = U → τ w = w) ∧ ∃ σ : TowGrp L F E p, σ w ≠ w

theorem valuation_extension_unique_of_towerSeparation [IsGalois F E] (p : ℕ) (hp : p.Prime) (Vet : ValuationSubring F)
    (hS : HasTowerSeparation (L := L) (E := E) p Vet) (U₁ U₂ : ValuationSubring (TowerField₂ L F E p))
    (h₁ : U₁.comap (algebraMap F (TowerField₂ L F E p)) = Vet)
    (h₂ : U₂.comap (algebraMap F (TowerField₂ L F E p)) = Vet) : U₁ = U₂ := by
  haveI hGal : IsGalois F (TowerField₂ L F E p) := K.S3Base.galois p
  have hstab : ∀ σ : TowGrp L F E p, K.S3Push σ U₁ = U₁ := by
    by_contra hc
    push Not at hc
    obtain ⟨w, h, hw, hres, hfix, σ, hσ⟩ := hS U₁ h₁ hc
    apply hσ
    refine K.GaussRingExtensionUnique.stab_all K.valuationSubringsConjugate_holds₂ p hp Vet U₁ h₁ w h hw hres
      (fun ρ hρ => hfix ρ ?_) σ
    ext x
    change ρ.symm x ∈ U₁ ↔ x ∈ U₁
    rw [← hρ, AlgEquiv.apply_symm_apply]
  obtain ⟨σ, hσ⟩ := K.valuationSubringsConjugate_holds₂ F (TowerField₂ L F E p) hGal U₁ U₂ (fun a => by
    have e1 : algebraMap F (TowerField₂ L F E p) a ∈ U₁ ↔ a ∈ Vet := by rw [← h₁]; rfl
    have e2 : algebraMap F (TowerField₂ L F E p) a ∈ U₂ ↔ a ∈ Vet := by rw [← h₂]; rfl
    rw [e1, e2])
  have hpush : K.S3Push σ U₁ = U₂ := by
    ext x
    change σ.symm x ∈ U₁ ↔ x ∈ U₂
    rw [← hσ, AlgEquiv.apply_symm_apply]
  rw [← hpush, hstab σ]

theorem hasTowerSeparation_of_kummer_scaling [NumberField L] [IsGalois F E] [CharZero (AlgebraicClosure L)] (p : ℕ) (hp : p.Prime)
    (Vet : ValuationSubring F)
    (hK : ∀ ζ : AlgebraicClosure L, IsPrimitiveRoot ζ p →
      ∀ φ : TowGrp L F E p →* Multiplicative (ZMod p), IsOpen (φ.ker : Set (TowGrp L F E p)) →
      ∃ (h : F) (D : B.HDiv (AlgebraicClosure L) F) (w : TowerField₂ L F E p), h ≠ 0 ∧
        B.IsDivOf (AlgebraicClosure L) F h (p • D) ∧ w ^ p = algebraMap F (TowerField₂ L F E p) h ∧
        ∀ σ : TowGrp L F E p, σ w = algebraMap F (TowerField₂ L F E p)
          (algebraMap (AlgebraicClosure L) F (ζ ^ (Multiplicative.toAdd (φ σ)).val)) * w)
    (hP : ∀ (h : F) (D : B.HDiv (AlgebraicClosure L) F) (w : TowerField₂ L F E p), h ≠ 0 →
      B.IsDivOf (AlgebraicClosure L) F h (p • D) → w ^ p = algebraMap F (TowerField₂ L F E p) h →
      (∃ σ : TowGrp L F E p, σ w ≠ w) →
      ∃ c : AlgebraicClosure L, ∀ u ∈ Vet,
        Vet.valuation (algebraMap (AlgebraicClosure L) F (c ^ p) * h - u ^ p) = 1) :
    HasTowerSeparation (L := L) (E := E) p Vet := by
  intro U hU hmove
  obtain ⟨σ₀, hσ₀⟩ := hmove
  haveI hGal : IsGalois F (TowerField₂ L F E p) := K.S3Base.galois p
  let H : Subgroup (TowGrp L F E p) := K.S3Stab F (TowerField₂ L F E p) U
  have hcl : IsClosed (H : Set (TowGrp L F E p)) := K.ClosedStabilizerSeparation.stab_closed U
  have hmemH : ∀ τ : TowGrp L F E p, K.S3Push τ U = U → τ ∈ H := by
    intro τ hτ b
    have h1 : τ.symm (τ b) ∈ U ↔ τ b ∈ U := by
      change τ b ∈ K.S3Push τ U ↔ _
      rw [hτ]
    rw [AlgEquiv.symm_apply_apply] at h1
    exact h1.symm
  have hne : H ≠ ⊤ := by
    intro htop
    apply hσ₀
    have hinv : σ₀⁻¹ ∈ H := by rw [htop]; exact Subgroup.mem_top _
    ext x
    change σ₀.symm x ∈ U ↔ x ∈ U
    exact hinv x
  obtain ⟨φ, hopen, hHker, hφ1⟩ := K.ProPSubgroupCharacter.proPChar p (TowGrp L F E p) hp
    (tower_isProPQuotient_bot p hp) H hcl hne
  obtain ⟨ζ, hζ⟩ := K.ConstantRootsOfUnity.prim (AlgebraicClosure L) p hp.pos
  obtain ⟨h, D, w, hh0, hD, hw, hσw⟩ := hK ζ hζ φ hopen
  have hw0 : w ≠ 0 := by
    intro e
    rw [e, zero_pow hp.ne_zero, eq_comm, map_eq_zero_iff _ (algebraMap F _).injective] at hw
    exact hh0 hw
  have hfixw : ∀ τ : TowGrp L F E p, τ ∈ H → τ w = w := by
    intro τ hτ
    have h1 : φ τ = 1 := hHker hτ
    rw [hσw τ, h1]
    simp
  obtain ⟨σ, hσ⟩ : ∃ σ : TowGrp L F E p, φ σ ≠ 1 := by
    by_contra hc
    push Not at hc
    exact hφ1 (MonoidHom.ext hc)
  have hmovew : σ w ≠ w := by
    intro e
    rw [hσw σ] at e
    have hk : (Multiplicative.toAdd (φ σ)).val ≠ 0 := by
      intro hk0
      apply hσ
      have : Multiplicative.toAdd (φ σ) = 0 := (ZMod.val_eq_zero _).1 hk0
      exact this
    have hlt : (Multiplicative.toAdd (φ σ)).val < p := by
      have : NeZero p := ⟨hp.ne_zero⟩
      exact ZMod.val_lt _
    have hz1 := hζ.pow_ne_one_of_pos_of_lt hk hlt
    apply hz1
    have e2 : (algebraMap F (TowerField₂ L F E p) (algebraMap (AlgebraicClosure L) F
        (ζ ^ (Multiplicative.toAdd (φ σ)).val)) - 1) * w = 0 := by
      rw [sub_mul, one_mul, e, sub_self]
    rcases mul_eq_zero.1 e2 with e3 | e3
    · rw [sub_eq_zero] at e3
      have e4 : algebraMap F (TowerField₂ L F E p) (algebraMap (AlgebraicClosure L) F
          (ζ ^ (Multiplicative.toAdd (φ σ)).val)) =
          algebraMap F (TowerField₂ L F E p) (algebraMap (AlgebraicClosure L) F 1) := by
        rw [e3, map_one, map_one]
      exact (algebraMap (AlgebraicClosure L) F).injective ((algebraMap F _).injective e4)
    · exact absurd e3 hw0
  obtain ⟨c, hc⟩ := hP h D w hh0 hD hw ⟨σ, hmovew⟩
  have hc0 : c ≠ 0 := by
    intro e
    have := hc 0 Vet.zero_mem
    rw [e, zero_pow hp.ne_zero, map_zero, zero_mul, zero_pow hp.ne_zero, sub_zero, map_zero] at this
    exact zero_ne_one this
  let cM : TowerField₂ L F E p := algebraMap F (TowerField₂ L F E p) (algebraMap (AlgebraicClosure L) F c)
  have hcM0 : cM ≠ 0 := by
    intro e
    apply hc0
    have e1 : algebraMap (AlgebraicClosure L) F c = 0 :=
      (map_eq_zero_iff _ (algebraMap F (TowerField₂ L F E p)).injective).1 e
    exact (map_eq_zero_iff _ (algebraMap (AlgebraicClosure L) F).injective).1 e1
  refine ⟨cM * w, algebraMap (AlgebraicClosure L) F (c ^ p) * h, ?_, hc, ?_, σ, ?_⟩
  · rw [mul_pow, hw, map_mul, map_pow, map_pow]
  · intro τ hτ
    rw [map_mul, AlgEquiv.commutes, hfixw τ (hmemH τ hτ)]
  · rw [map_mul, AlgEquiv.commutes]
    intro e
    exact hmovew (mul_left_cancel₀ hcM0 e)

end

theorem geometricGaussExtensionUnique_of_kummer_scaling (hKS : TowerCharacterKummerRoot) (hPow : GeometricKummerRootScaling) :
    GeometricGaussExtensionUnique := by
  intro L FL F E _ _ _ _ _ _ _ _ _ hT p hp hp2 q hq j hqp O Fb _ _ G hG U₁ U₂ h₁ h₂
  haveI : CharZero (AlgebraicClosure L) :=
    charZero_of_injective_algebraMap (algebraMap L (AlgebraicClosure L)).injective
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap (AlgebraicClosure L) F).injective
  haveI : IsAlgClosure F E := ⟨hT.closedE, hT.alg⟩
  haveI : IsGalois F E := IsAlgClosure.isGalois F E
  exact valuation_extension_unique_of_towerSeparation p hp G.A (hasTowerSeparation_of_kummer_scaling p hp G.A (hKS L FL F E hT p hp)
    (hPow L FL F E hT p hp hp2 q hq j hqp O Fb _ _ G hG)) U₁ U₂ h₁ h₂

end V
end PadicSections
