import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.WeilGroupCommutator.FrobeniusStatement
import Gln.AnabelianGeometry.Foundations.LocalFields.FrobeniusLift.RootOfUnityConjugate
noncomputable section
open Classical Filter Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

section A
variable {l : ℕ} [Fact l.Prime]

theorem rootOfUnity_eq_of_norm_sub_lt_one₂ {N : ℕ} (hlN : ¬ l ∣ N) {x y : ℂ_[l]} (hx : x ^ N = 1) (hy : y ^ N = 1) (h : ‖x - y‖ < 1) : x = y := by
  have hN0 : N ≠ 0 := by rintro rfl; exact hlN (dvd_zero l)
  have hy0 : y ≠ 0 := by rintro rfl; rw [zero_pow hN0] at hy; exact zero_ne_one hy
  have hyn : ‖y‖ = 1 := PadicSections.G.ArtinSchreierPicard.FrobeniusLiftReduction.norm_root (Nat.pos_of_ne_zero hN0) hy
  have hw1 : ‖x * y⁻¹ - 1‖ < 1 := by
    have e : x * y⁻¹ - 1 = (x - y) * y⁻¹ := by rw [sub_mul, mul_inv_cancel₀ hy0]
    rw [e, norm_mul, norm_inv, hyn, inv_one, mul_one]; exact h
  have hwN : (x * y⁻¹) ^ N = 1 := by rw [mul_pow, inv_pow, hx, hy, inv_one, mul_one]
  by_contra hne
  have hw : x * y⁻¹ ≠ 1 := fun hw => hne ((mul_inv_eq_one₀ hy0).1 hw)
  have hsum : ∑ i ∈ Finset.range N, (x * y⁻¹) ^ i = 0 := by
    have := geom_sum_mul (x * y⁻¹) N
    rw [hwN, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hw)
  have hwn : ‖x * y⁻¹‖ ≤ 1 := by
    have e : x * y⁻¹ = (x * y⁻¹ - 1) + 1 := by ring
    rw [e]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hw1.le (by simp))
  have hclose : ∀ s : Finset ℕ, ‖∑ i ∈ s, ((x * y⁻¹) ^ i - 1)‖ < 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      rw [Finset.sum_insert hj]
      refine PadicSections.G.ArtinSchreierPicard.FrobeniusLiftReduction.lt_add ?_ ih
      have := PadicSections.G.ArtinSchreierPicard.FrobeniusLiftReduction.pw (b := 1) hwn (by simp) hw1 j
      simpa using this
  have hNn : ¬ ‖(N : ℂ_[l])‖ < 1 := by
    intro hlt
    have h1 : ((N : PadicSections.G.ArtinSchreierPicard.PadicComplexUnitBall₃.ClosedUnitBallSubring₁₄ l) : ℂ_[l]) = (N : ℂ_[l]) := by simp
    have h2 : Ideal.Quotient.mk (PadicSections.G.ArtinSchreierPicard.PadicComplexUnitBall₃.OpenUnitBallIdeal₅ l) (N : PadicSections.G.ArtinSchreierPicard.PadicComplexUnitBall₃.ClosedUnitBallSubring₁₄ l) = 0 := by rw [PadicSections.G.ArtinSchreierPicard.PadicComplexUnitBall₃.res_eq_zero, h1]; exact hlt
    rw [map_natCast] at h2
    exact hlN ((CharP.cast_eq_zero_iff (PadicSections.G.ArtinSchreierPicard.PadicComplexUnitBall₃.UnitBallResidueField l) l N).1 h2)
  have e : ∑ i ∈ Finset.range N, ((x * y⁻¹) ^ i - 1) = - (N : ℂ_[l]) := by
    rw [Finset.sum_sub_distrib, hsum]; simp
  have hc := hclose (Finset.range N)
  rw [e, norm_neg] at hc
  exact hNn hc
end A

theorem isometryFrobeniusPowerOnRootsOfUnity_holds : IsometryFrobeniusPowerOnRootsOfUnity := by
  intro l _ σ hσ N ζ hN hlN hζ
  letI : Algebra (ZMod l) (PadicSections.G.ArtinSchreierPicard.PadicComplexUnitBall₃.UnitBallResidueField l) := (ZMod.castHom (dvd_refl l) (PadicSections.G.ArtinSchreierPicard.PadicComplexUnitBall₃.UnitBallResidueField l)).toAlgebra
  have hζn : ‖ζ‖ ≤ 1 := (PadicSections.G.ArtinSchreierPicard.FrobeniusLiftReduction.norm_root hN hζ).le
  let σO : PadicSections.G.ArtinSchreierPicard.PadicComplexUnitBall₃.ClosedUnitBallSubring₁₄ l →+* PadicSections.G.ArtinSchreierPicard.PadicComplexUnitBall₃.ClosedUnitBallSubring₁₄ l :=
    { toFun := fun x => ⟨σ x, by show ‖σ x‖ ≤ 1; rw [hσ]; exact x.2⟩
      map_one' := Subtype.ext (map_one σ)
      map_mul' := fun x y => Subtype.ext (show σ (x.1 * y.1) = σ x.1 * σ y.1 from map_mul σ _ _)
      map_zero' := Subtype.ext (map_zero σ)
      map_add' := fun x y => Subtype.ext (show σ (x.1 + y.1) = σ x.1 + σ y.1 from map_add σ _ _) }
  let σb : PadicSections.G.ArtinSchreierPicard.PadicComplexUnitBall₃.UnitBallResidueField l →+* PadicSections.G.ArtinSchreierPicard.PadicComplexUnitBall₃.UnitBallResidueField l := Ideal.Quotient.lift (PadicSections.G.ArtinSchreierPicard.PadicComplexUnitBall₃.OpenUnitBallIdeal₅ l) ((Ideal.Quotient.mk (PadicSections.G.ArtinSchreierPicard.PadicComplexUnitBall₃.OpenUnitBallIdeal₅ l)).comp σO)
    (fun a ha => by
      rw [RingHom.comp_apply, PadicSections.G.ArtinSchreierPicard.PadicComplexUnitBall₃.res_eq_zero]
      show ‖σ a‖ < 1
      rw [hσ]; exact ha)
  let σa : PadicSections.G.ArtinSchreierPicard.PadicComplexUnitBall₃.UnitBallResidueField l →ₐ[ZMod l] PadicSections.G.ArtinSchreierPicard.PadicComplexUnitBall₃.UnitBallResidueField l :=
    { σb with
      commutes' := fun r => by
        have := RingHom.ext_zmod (σb.comp (algebraMap (ZMod l) (PadicSections.G.ArtinSchreierPicard.PadicComplexUnitBall₃.UnitBallResidueField l))) (algebraMap (ZMod l) (PadicSections.G.ArtinSchreierPicard.PadicComplexUnitBall₃.UnitBallResidueField l))
        exact RingHom.congr_fun this r }
  set zb := Ideal.Quotient.mk (PadicSections.G.ArtinSchreierPicard.PadicComplexUnitBall₃.OpenUnitBallIdeal₅ l) (⟨ζ, hζn⟩ : PadicSections.G.ArtinSchreierPicard.PadicComplexUnitBall₃.ClosedUnitBallSubring₁₄ l) with hzb
  obtain ⟨a, ha⟩ := PadicSections.G.ArtinSchreierPicard.FrobeniusLiftReduction.pow_map σ hN
  have hσz : σa zb = zb ^ a := by
    show Ideal.Quotient.mk (PadicSections.G.ArtinSchreierPicard.PadicComplexUnitBall₃.OpenUnitBallIdeal₅ l) (σO ⟨ζ, hζn⟩) = _
    rw [hzb, ← map_pow]
    congr 1
    apply Subtype.ext
    show σ ζ = ζ ^ a
    exact ha ζ hζ
  have hzN : zb ^ N = 1 := by
    rw [hzb, ← map_pow, ← map_one (Ideal.Quotient.mk (PadicSections.G.ArtinSchreierPicard.PadicComplexUnitBall₃.OpenUnitBallIdeal₅ l))]
    congr 1
    apply Subtype.ext
    show ζ ^ N = 1
    exact hζ
  have hint : IsIntegral (ZMod l) zb := ⟨X ^ N - 1, monic_X_pow_sub_C 1 hN.ne', by simp [hzN]⟩
  let F := IntermediateField.adjoin (ZMod l) ({zb} : Set (PadicSections.G.ArtinSchreierPicard.PadicComplexUnitBall₃.UnitBallResidueField l))
  haveI : FiniteDimensional (ZMod l) F := IntermediateField.adjoin.finiteDimensional hint
  haveI : Finite F := Module.finite_of_finite (ZMod l)
  have hzF : zb ∈ F := IntermediateField.mem_adjoin_simple_self _ _
  have hmap : ∀ x ∈ F, σa x ∈ F := by
    have hle : F ≤ F.comap σa := by
      rw [IntermediateField.adjoin_le_iff]
      intro x hx
      rw [Set.mem_singleton_iff] at hx
      subst hx
      show σa zb ∈ F
      rw [hσz]; exact pow_mem hzF _
    exact fun x hx => hle hx
  let g0 : F →ₐ[ZMod l] F := (σa.comp F.val).codRestrict F.toSubalgebra (fun x => hmap x.1 x.2)
  have hinj : Function.Injective g0 := g0.toRingHom.injective
  let g : F ≃ₐ[ZMod l] F := AlgEquiv.ofBijective g0 ⟨hinj, Finite.injective_iff_surjective.1 hinj⟩
  obtain ⟨i, hi⟩ := FiniteField.exists_forall_apply_eq_pow (ZMod l) l F g
  have h1 := hi ⟨zb, hzF⟩
  rw [Nat.card_zmod] at h1
  have h2 : σa zb = zb ^ l ^ i := congrArg Subtype.val h1
  refine ⟨i, rootOfUnity_eq_of_norm_sub_lt_one₂ hlN (by rw [← map_pow, hζ, map_one]) (by rw [← pow_mul, mul_comm, pow_mul, hζ, one_pow]) ?_⟩
  have h3 : Ideal.Quotient.mk (PadicSections.G.ArtinSchreierPicard.PadicComplexUnitBall₃.OpenUnitBallIdeal₅ l) (σO ⟨ζ, hζn⟩ - (⟨ζ, hζn⟩ : PadicSections.G.ArtinSchreierPicard.PadicComplexUnitBall₃.ClosedUnitBallSubring₁₄ l) ^ l ^ i) = 0 := by
    rw [map_sub, map_pow]
    show σa zb - zb ^ l ^ i = 0
    rw [h2, sub_self]
  rw [PadicSections.G.ArtinSchreierPicard.PadicComplexUnitBall₃.res_eq_zero] at h3
  exact h3

end PadicSections.G.LocalCurveModels
