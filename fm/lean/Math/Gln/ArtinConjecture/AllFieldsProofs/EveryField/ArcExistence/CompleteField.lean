import Gln.ArtinConjecture.AllFields.EveryField.Companions.ParallelLocusDefs
import Gln.ArtinConjecture.AllFields.EveryField.ParallelLoci.CompleteExtension
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.ArcExistence.BoundaryScalarsValuation
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFieldsProofs.ArcExistence
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Companions₂
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing MC
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open An (HolOn IsPt)
open LocalAtP (OfType IsOrd V2)
open scoped An
open ArtinAllFields.Pat (OO)
open ArtinAllFields.EF.LocalAtP (PlainUniversalRingEmpty plainDataHom uP)

variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {D : Setting p} {A : D.Cls} {W : Type} [CommRing W] [IsScal p W]
  [Algebra ℤ_[p] W] [Algebra (L.Op.Witt p) W] [Ints p W] [Fits p W] {𝔫 : Sh.Num D.K}

theorem exists_field : ∃ (C : CompleteFieldOverPadicComplex p) (e : 𝕆 (OO W) →+* C), Function.Injective e ∧ IsPoint e ∧
    ∀ c : W, e (algebraMap (OO W) (𝕆 (OO W)) (MC.const W (OO W) c)) = algebraMap ℂ_[p] C (Ints.e c) := by
  obtain ⟨dvr, ch⟩ := boundaryScalars_isDiscreteValuationRing_charZero (OO W)
  let c : W →+* 𝕆 (OO W) := (algebraMap (OO W) (𝕆 (OO W))).comp (MC.const W (OO W))
  have pm : (p : 𝕆 (OO W)) ∈ maximalIdeal (𝕆 (OO W)) := by
    rw [𝕆.maximalIdeal_eq, ← map_natCast (algebraMap (OO W) (𝕆 (OO W))) p]
    exact Ideal.mem_map_of_mem _ (IsScal.p_mem (p := p))
  have le : ∀ a : W, ‖(Ints.e a : ℂ_[p])‖ ≤ 1 := by
    obtain ⟨M, ρ, -, -, h⟩ := Ints.point (p := p) (O := W)
    intro a
    refine le_of_not_gt fun l => (pow_unbounded_of_one_lt M l).elim fun n hn => hn.not_ge ?_
    simpa using h 0 (a ^ n) (by simp)
  have zp : ∀ a : ℤ_[p], ∃ w : W, Ints.e w = algebraMap ℚ_[p] ℂ_[p] a := by
    intro a
    have cl : IsClosed (L.Op.Witt p : Set ℂ_[p]) := Subring.isClosed_topologicalClosure _
    have cont : Continuous fun a : ℤ_[p] => algebraMap ℚ_[p] ℂ_[p] (a : ℚ_[p]) :=
      (continuous_algebraMap ℚ_[p] ℂ_[p]).comp continuous_subtype_val
    have mem : algebraMap ℚ_[p] ℂ_[p] (a : ℚ_[p]) ∈ L.Op.Witt p :=
      PadicInt.denseRange_natCast.induction_on (p := fun b : ℤ_[p] => algebraMap ℚ_[p] ℂ_[p] (b : ℚ_[p]) ∈ L.Op.Witt p) a
        (cl.preimage cont) fun n => by simp
    exact ⟨algebraMap (L.Op.Witt p) W ⟨_, mem⟩, Fits.e_witt _⟩
  obtain ⟨C, n₁, n₂, n₃, ι, t, co, ul, ac, bd, ext⟩ :=
    EF.ParallelLoci.exists_field (Ints.e (p := p) (O := W)) Ints.inj le zp c pm
  have np : ‖ι (p : 𝕆 (OO W))‖ = ‖(p : ℂ_[p])‖ := by
    rw [map_natCast, ← map_natCast (algebraMap ℂ_[p] C) p, norm_algebraMap']
  refine ⟨{ C := C }, ι, ?_, ?_, ext⟩
  ·
    refine (injective_iff_map_eq_zero ι).2 fun x hx => by_contra fun x0 => ?_
    obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (𝕆 (OO W))
    obtain ⟨k, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible x0 hπ
    obtain ⟨l, v, e⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (NeZero.ne (p : 𝕆 (OO W))) hπ
    rw [map_mul, map_pow, mul_eq_zero, pow_eq_zero_iff'] at hx
    rcases hx with hu | ⟨hz, -⟩
    · exact (u.isUnit.map ι).ne_zero hu
    · have l0 : l ≠ 0 := by
        rintro rfl
        exact (IsLocalRing.mem_maximalIdeal _).1 pm (by simp [e])
      rw [e, map_mul, map_pow, hz, zero_pow l0, mul_zero, norm_zero] at np
      exact norm_ne_zero_iff.2 (NeZero.ne (p : ℂ_[p])) np.symm
  ·
    obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (𝕆 (OO W))
    obtain ⟨l, v, e⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (NeZero.ne (p : 𝕆 (OO W))) hπ
    refine EF.ParallelLoci.isPoint_of bd (q := (p : 𝕆 (OO W))) (N := l) ?_ (np.trans_lt EF.ParallelLoci.norm_p_lt)
    rw [hπ.maximalIdeal_eq, Ideal.span_singleton_pow, e, Ideal.span_singleton_le_span_singleton]
    exact ⟨↑v⁻¹, by rw [mul_right_comm, v.mul_inv, one_mul]⟩

end ArtinAllFieldsProofs.ArcExistence
