import Mathlib
import Gln.AnabelianGeometry.Foundations.NumberFields.PadicEmbeddings.UnitBall
import Gln.AnabelianGeometry.Foundations.NumberFields.PadicEmbeddings.RationalIntegers
import Gln.AnabelianGeometry.Foundations.Statements.CanonicalModel.Basic
noncomputable section
open Classical
namespace PadicSections.G.ValuationFromEmbedding
open PadicSections.G PadicSections.G.PadicUnitBallPreimage PadicSections.G.RationalIntegers

theorem ne_top {F : Type} [Field F] [CharZero F] (A : ValuationSubring F) (p : ℕ) (hp : p.Prime)
    (h : A.valuation (p : F) < 1) : A ≠ ⊤ := by
  intro hA
  have hp0 : (p : F) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [lt_one_iff _ _ hp0, hA] at h
  exact h (ValuationSubring.mem_top _)

theorem pa (p : ℕ) [Fact p.Prime] (u : ValuationSubring ShimuraCanonicalModel.Qb) (hu : u.valuation (p : ShimuraCanonicalModel.Qb) < 1) :
    ∃ j : ShimuraCanonicalModel.Qb →+* PadicAlgCl p, ∀ c, c ∈ u ↔ ‖j c‖ ≤ 1 := by
  have hpr : p.Prime := Fact.out
  have := PadicSections.G.RationalClosureTransport.tf ShimuraCanonicalModel.Qb
  have := PadicSections.G.RationalClosureTransport.tf (HE.Cl ℚ)
  have : IsAlgClosure ℚ (HE.Cl ℚ) := ⟨inferInstance, PadicSections.G.RationalClosureTransport.hA⟩
  have := PadicSections.G.RationalClosureTransport.hQ
  let φ : ShimuraCanonicalModel.Qb ≃ₐ[ℚ] HE.Cl ℚ := IsAlgClosure.equiv ℚ ShimuraCanonicalModel.Qb (HE.Cl ℚ)
  let u' : ValuationSubring (HE.Cl ℚ) := u.comap (φ.symm : HE.Cl ℚ →+* ShimuraCanonicalModel.Qb)
  have hu'm : ∀ c, c ∈ u' ↔ φ.symm c ∈ u := fun c => Iff.rfl
  have := PadicSections.G.RationalClosureTransport.hA
  let j0 : HE.Cl ℚ →+* PadicAlgCl p := (IsAlgClosed.lift (M := PadicAlgCl p) (R := ℚ) (S := HE.Cl ℚ)).toRingHom
  let u0 := ball p j0
  have hp0' : (p : HE.Cl ℚ) ≠ 0 := by exact_mod_cast hpr.ne_zero
  have hp0 : (p : ShimuraCanonicalModel.Qb) ≠ 0 := by exact_mod_cast hpr.ne_zero
  have hu' : u'.valuation (p : HE.Cl ℚ) < 1 := by
    rw [lt_one_iff _ _ hp0', hu'm, map_inv₀, map_natCast, ← lt_one_iff _ _ hp0]; exact hu
  have h0 : u0.valuation (p : HE.Cl ℚ) < 1 := ball_p p j0
  have hpu : RealQuadraticModularity.pu ⊤ u0 = RealQuadraticModularity.pu ⊤ u' := by
    unfold RealQuadraticModularity.pu
    congr 1
    ext x
    obtain ⟨n, hn⟩ := int_of x
    show u0.valuation _ < 1 ↔ u'.valuation _ < 1
    rw [hn, int_iff u0 p hpr h0, int_iff u' p hpr hu']
  have hopen : IsOpen ((⊤ : Subgroup (HE.GK ℚ)) : Set (HE.GK ℚ)) := by
    rw [Subgroup.coe_top]; exact isOpen_univ
  obtain ⟨g, -, hg⟩ := ((CharactersAndValuations.frobenius_exists_holds ⊤ hopen).2.2 u0 u' (ne_top u0 p hpr h0) (ne_top u' p hpr hu')).1 hpu
  refine ⟨j0.comp (((g.symm : HE.GK ℚ) : HE.Cl ℚ →+* HE.Cl ℚ).comp (φ : ShimuraCanonicalModel.Qb →+* HE.Cl ℚ)), fun c => ?_⟩
  have e1 : c ∈ u ↔ φ c ∈ u' := by rw [hu'm]; simp
  rw [e1, ← hg]
  rfl
end PadicSections.G.ValuationFromEmbedding
