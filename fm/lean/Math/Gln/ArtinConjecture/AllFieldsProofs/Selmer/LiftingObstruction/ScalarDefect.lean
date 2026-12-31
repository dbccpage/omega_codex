import Gln.ArtinConjecture.AllFieldsProofs.Selmer.LiftingObstruction.Defs
import Gln.ArtinConjecture.AllFieldsProofs.Selmer.LiftingObstruction.FiniteLayers
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.VersalDeformation.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.SquareZeroLiftDefects
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal IsLocalRing ArtinAllFieldsProofs.EventuallyVersal
open ArtinAllFields.EF.RankInduction₂ (WildPrime TamePrime far)
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {E : PField p}

variable {E₁ : ImagQuad p} {F : Fld E₁}

theorem x_one {R : Type} [CommRing R] [IsLocalRing R] {S : F.Lev} {P : Sol F n R} (hP : IsSol S P) : P.x 1 = 1 := by
  have h1 := hP.rep.mul 1 1
  rw [one_mul] at h1
  have hu : IsUnit (P.x 1) := (Matrix.isUnit_iff_isUnit_det _).2 (res1_det (hP.rep.res 1))
  obtain ⟨v, hv⟩ := hu
  have : (↑v⁻¹ : Mat n R) * P.x 1 = ↑v⁻¹ * (P.x 1 * P.x 1) := congrArg _ h1
  rw [← mul_assoc, ← hv, Units.inv_mul, one_mul] at this
  rw [← hv]
  exact this.symm

theorem x_mul_inv {R : Type} [CommRing R] [IsLocalRing R] {S : F.Lev} {P : Sol F n R} (hP : IsSol S P) (g : F.G) :
    P.x g * P.x g⁻¹ = 1 := by
  rw [← hP.rep.mul, mul_inv_cancel, x_one hP]

theorem scalar_killed {R : Type} [CommRing R] [IsLocalRing R] (S : F.Lev) (P : Sol F n R) (hP : IsSol S P)
    (hN : IsUnit ((n + 1 : ℕ) : R))
    (f : F.G → F.G → Mat n R) (w : WildPrime F → F.G → Mat n R) (e : TamePrime F → Mat n R) (hs : IsScal (Base.of P) f w e)
    (hf0 : ∀ g h, (f g h * P.x (g * h)⁻¹).trace = 0)
    (hw0 : ∀ (v : WildPrime F) (g : Dec v.1), (w v ↑g * (P.x ↑g * P.j v)⁻¹).trace = 0) :
    Killed S (Base.of P) 1 f w e := by
  classical
  obtain ⟨s, σ, ε, hfs, hws, hes⟩ := hs
  have tr1 : (1 : Mat n R).trace = ((n + 1 : ℕ) : R) := by simp [Matrix.trace_one]
  have hf : ∀ g h, f g h = 0 := fun g h => by
    have := hf0 g h
    rw [hfs, smul_mul_assoc, Matrix.trace_smul] at this
    change s g h • (P.x (g * h) * P.x (g * h)⁻¹).trace = 0 at this
    rw [x_mul_inv hP, tr1, smul_eq_mul] at this
    have hs0 : s g h = 0 := hN.mul_left_eq_zero.1 this
    rw [hfs, hs0, zero_smul]
  have hw : ∀ (v : WildPrime F) (g : Dec v.1), w v ↑g = 0 := fun v g => by
    have := hw0 v g
    have hu : IsUnit (P.x ↑g * P.j v) :=
      (Matrix.isUnit_iff_isUnit_det _).2 (by rw [Matrix.det_mul]; exact (res1_det (hP.rep.res _)).mul (res1_det (hP.j_res v)))
    rw [hws, smul_mul_assoc, Matrix.trace_smul] at this
    change σ v ↑g • ((P.x ↑g * P.j v) * (P.x ↑g * P.j v)⁻¹).trace = 0 at this
    rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hu), tr1, smul_eq_mul] at this
    have hs0 : σ v ↑g = 0 := hN.mul_left_eq_zero.1 this
    rw [hws, hs0, zero_smul]
  refine ⟨0, ?_, fun _ _ _ => rfl, fun g h => ?_, fun v => ⟨0, fun g => ?_⟩, fun v hv => ?_⟩
  · exact ⟨⊥, Submodule.fg_bot, fun _ => Submodule.zero_mem _, fun _ _ => Filter.Eventually.of_forall fun _ => by simp⟩
  · simp [hf g h]
  · simp [hw v g]
  · refine ⟨fun a => ε v * ((if a = 0 then 1 else 0) + P.η v a), ?_⟩
    have hc := hP.chart v
    simp only [chartLin, Pi.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero, smul_zero, add_zero, one_smul]
    rw [hes, sub_eq_zero]
    change ε v • P.x (tau v.1) = _
    rw [hc, smul_add, Finset.smul_sum]
    simp only [mul_add, add_smul, Finset.sum_add_distrib, mul_smul, ite_smul, one_smul, zero_smul]
    simp [Finset.sum_ite_eq']
    rfl

end ArtinAllFieldsProofs.SquareZeroLiftDefects
