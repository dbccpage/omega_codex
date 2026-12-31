import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SpectralSupport.HeckeL2
import Gln.Functoriality.SmallRank.PadicGroups.GelfandKazhdan.BesselSupport
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SpectralSesquilinearForm
open ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis.S3

section theta
variable {R : Type} [CommRing R] {n : ℕ}
def th : GL (Fin n) R →* GL (Fin n) R where
  toFun g := ⟨Matrix.transpose ((g⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R), Matrix.transpose (g : Matrix (Fin n) (Fin n) R),
    by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one],
    by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]⟩
  map_one' := by
    apply Units.ext
    show Matrix.transpose (((1 : GL (Fin n) R)⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) = 1
    simp
  map_mul' g h := by
    apply Units.ext
    show Matrix.transpose (((g * h)⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) =
      Matrix.transpose ((g⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) * Matrix.transpose ((h⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R)
    rw [mul_inv_rev, Units.val_mul, Matrix.transpose_mul]

theorem th_th (g : GL (Fin n) R) : th (th g) = g := by
  apply Units.ext
  show Matrix.transpose (Matrix.transpose (g : Matrix (Fin n) (Fin n) R)) = g
  exact Matrix.transpose_transpose _

theorem inverseTranspose_diagonal (t : Fin n → Rˣ) : th (SymplecticTransfer.dg t) = (SymplecticTransfer.dg t)⁻¹ := by
  apply Units.ext
  show Matrix.transpose (Matrix.diagonal fun i => ((t i)⁻¹ : Rˣ).val) = Matrix.diagonal fun i => ((t i)⁻¹ : Rˣ).val
  exact Matrix.diagonal_transpose _
end theta

variable {k : Type} [Field k] [NumberField k] {r : ℕ}

theorem th_K {p : RamanujanSelberg.Pl k} {x : GL (Fin r) (p.adicCompletion k)} (hx : x ∈ RamanujanSelberg.KO p r) : th x ∈ RamanujanSelberg.KO p r := by
  rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL] at hx ⊢
  obtain ⟨a, b⟩ := SymplecticTransfer.mem_integralGLSubgroup.1 hx
  exact SymplecticTransfer.mem_integralGLSubgroup.2 ⟨fun i j => b j i, fun i j => a j i⟩

theorem orbit_ncard {p : RamanujanSelberg.Pl k} (y : GL (Fin r) (p.adicCompletion k)) :
    (MulAction.orbit (RamanujanSelberg.KO p r) ((y : GL (Fin r) (p.adicCompletion k)) : _ ⧸ RamanujanSelberg.KO p r)).ncard =
    (MulAction.orbit (RamanujanSelberg.KO p r) ((y⁻¹ : GL (Fin r) (p.adicCompletion k)) : _ ⧸ RamanujanSelberg.KO p r)).ncard := by
  let q : GL (Fin r) (p.adicCompletion k) ⧸ RamanujanSelberg.KO p r → GL (Fin r) (p.adicCompletion k) ⧸ RamanujanSelberg.KO p r :=
    Quotient.map' th fun a b h => by
      rw [QuotientGroup.leftRel_apply] at h ⊢
      rw [← map_inv, ← map_mul]; exact th_K h
  have hq : ∀ g : GL (Fin r) (p.adicCompletion k), q (g : _ ⧸ RamanujanSelberg.KO p r) = ((th g : GL (Fin r) (p.adicCompletion k)) : _ ⧸ RamanujanSelberg.KO p r) :=
    fun g => rfl
  have hinj : Function.Injective q := by
    intro a b h
    induction a using QuotientGroup.induction_on with | H a => ?_
    induction b using QuotientGroup.induction_on with | H b => ?_
    have := congrArg q h
    rw [hq, hq, hq, hq, th_th, th_th] at this
    exact this
  have h1 : q '' MulAction.orbit (RamanujanSelberg.KO p r) (y : _ ⧸ RamanujanSelberg.KO p r) =
      MulAction.orbit (RamanujanSelberg.KO p r) ((th y : GL (Fin r) (p.adicCompletion k)) : _ ⧸ RamanujanSelberg.KO p r) := by
    ext c; constructor
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
      refine ⟨⟨th a.1, th_K a.2⟩, ?_⟩
      show ((th a.1 * th y : GL (Fin r) (p.adicCompletion k)) : _ ⧸ RamanujanSelberg.KO p r) = q ((a.1 * y : GL (Fin r) (p.adicCompletion k)) : _ ⧸ RamanujanSelberg.KO p r)
      rw [hq, map_mul]
    · rintro ⟨a, rfl⟩
      refine ⟨((th a.1 * y : GL (Fin r) (p.adicCompletion k)) : _ ⧸ RamanujanSelberg.KO p r), ⟨⟨th a.1, th_K a.2⟩, rfl⟩, ?_⟩
      show q ((th a.1 * y : GL (Fin r) (p.adicCompletion k)) : _ ⧸ RamanujanSelberg.KO p r) = ((a.1 * th y : GL (Fin r) (p.adicCompletion k)) : _ ⧸ RamanujanSelberg.KO p r)
      rw [hq, map_mul, th_th]
  have h2 : MulAction.orbit (RamanujanSelberg.KO p r) ((th y : GL (Fin r) (p.adicCompletion k)) : _ ⧸ RamanujanSelberg.KO p r) =
      MulAction.orbit (RamanujanSelberg.KO p r) ((y⁻¹ : GL (Fin r) (p.adicCompletion k)) : _ ⧸ RamanujanSelberg.KO p r) := by
    apply MulAction.orbit_eq_iff.2
    obtain ⟨a, ha, t, b, hb, e⟩ := LocalHarmonicAnalysis.GelfandKazhdan.cartan_GL y
    have ha' : a ∈ RamanujanSelberg.KO p r := by rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]; exact ha
    have hb' : b ∈ RamanujanSelberg.KO p r := by rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]; exact hb
    refine ⟨⟨th a * b, (RamanujanSelberg.KO p r).mul_mem (th_K ha') hb'⟩, ?_⟩
    show ((th a * b * y⁻¹ : GL (Fin r) (p.adicCompletion k)) : _ ⧸ RamanujanSelberg.KO p r) = ((th y : GL (Fin r) (p.adicCompletion k)) : _ ⧸ RamanujanSelberg.KO p r)
    rw [QuotientGroup.eq]
    have : (th a * b * y⁻¹)⁻¹ * th y = a * th b := by
      rw [e, map_mul, map_mul, inverseTranspose_diagonal]; group
    rw [this]; exact (RamanujanSelberg.KO p r).mul_mem ha' (th_K hb')
  rw [← h2, ← h1, Set.ncard_image_of_injective _ hinj]

theorem integral_fundamentalDomain_mul_right₃ (Z : Fix k r) [Z.μ.IsMulRightInvariant] {f : RamanujanSelberg.G k r → ℂ} (hi : ∀ (a : RationalGeneralLinear k r) g, f (a.1 * g) = f g)
    (y : RamanujanSelberg.G k r) : ∫ g in Z.D, f (g * y) ∂Z.μ = ∫ g in Z.D, f g ∂Z.μ := by
  have := Z.h
  have := countable_rationalPoints₄ (k := k) (r := r)
  have : SMulInvariantMeasure (RamanujanSelberg.G k r) (RamanujanSelberg.G k r) Z.μ :=
    MeasureTheory.Measure.IsMulLeftInvariant.smulInvariantMeasure
  have : SMulInvariantMeasure (RationalGeneralLinear k r) (RamanujanSelberg.G k r) Z.μ := Subgroup.smulInvariantMeasure _
  have hD' : IsFundamentalDomain (RationalGeneralLinear k r) ((· * y) ⁻¹' Z.D) Z.μ :=
    Z.fd.preimage_of_equiv (measurePreserving_mul_right Z.μ y).quasiMeasurePreserving Function.bijective_id
      fun g x => mul_assoc g.1 x y
  rw [Z.fd.setIntegral_eq hD' (f := fun x => f (x * y)) fun g x => by
    show f (g.1 * x * y) = _; rw [mul_assoc, hi]]
  exact (measurePreserving_mul_right Z.μ y).setIntegral_preimage_emb (measurableEmbedding_mulRight y) f Z.D

theorem hecke_adjoint_eq_hecke_inv : HeckeAdjointSphericalL2 := by
  intro k _ _ _ r Z hr Sg u u' p y hu hu' hp
  have := (ArtinGalois.AdelicMeasuresSpectralDensities.zUni_holds k r Z).1
  have hKu := hu.2.2.1 p hp
  have hKu' := hu'.2.2.1 p hp
  have hint : ∀ c c' : RamanujanSelberg.G k r, Integrable (fun g => u (g * c) * star (u' (g * c'))) (Z.μ.restrict Z.D) :=
    fun c c' => (memLp_two_comp_mul_right_of_invariant Z hu.2.1 hu.2.2.2 c).integrable_mul (memLp_two_comp_mul_right_of_invariant Z hu'.2.1 hu'.2.2.2 c').star
  set Hl : GL (Fin r) (p.adicCompletion k) → ℂ := fun x => ∫ g in Z.D, u g * star (u' (g * RamanujanSelberg.finitePlaceEmbedding p x)) ∂Z.μ
    with hHl
  have hGH : ∀ x, ∫ g in Z.D, u (g * RamanujanSelberg.finitePlaceEmbedding p x) * star (u' g) ∂Z.μ = Hl x⁻¹ := by
    intro x
    have := integral_fundamentalDomain_mul_right₃ Z (f := fun g => u g * star (u' (g * RamanujanSelberg.finitePlaceEmbedding p x⁻¹)))
      (fun a g => by simp only [mul_assoc, hu.2.1, hu'.2.1]) (RamanujanSelberg.finitePlaceEmbedding p x)
    show _ = ∫ g in Z.D, u g * star (u' (g * RamanujanSelberg.finitePlaceEmbedding p x⁻¹)) ∂Z.μ
    rw [← this]
    congr 1; funext g
    rw [mul_assoc g, ← map_mul, mul_inv_cancel, map_one, mul_one]
  have hR : ∀ x, ∀ b ∈ RamanujanSelberg.KO p r, Hl (x * b) = Hl x := fun x b hb => by
    simp only [hHl, map_mul, ← mul_assoc, hKu' b hb]
  have hL : ∀ a ∈ RamanujanSelberg.KO p r, ∀ x, Hl (a * x) = Hl x := by
    intro a ha x
    have := integral_fundamentalDomain_mul_right₃ Z (f := fun g => u (g * RamanujanSelberg.finitePlaceEmbedding p a⁻¹) * star (u' (g * RamanujanSelberg.finitePlaceEmbedding p x)))
      (fun b g => by simp only [mul_assoc, hu.2.1, hu'.2.1]) (RamanujanSelberg.finitePlaceEmbedding p a)
    calc Hl (a * x) = ∫ g in Z.D, u (g * RamanujanSelberg.finitePlaceEmbedding p a * RamanujanSelberg.finitePlaceEmbedding p a⁻¹) * star (u' (g * RamanujanSelberg.finitePlaceEmbedding p a * RamanujanSelberg.finitePlaceEmbedding p x)) ∂Z.μ := by
          show ∫ g in Z.D, u g * star (u' (g * RamanujanSelberg.finitePlaceEmbedding p (a * x))) ∂Z.μ = _
          congr 1; funext g
          rw [show g * RamanujanSelberg.finitePlaceEmbedding p a * RamanujanSelberg.finitePlaceEmbedding p a⁻¹ = g by rw [mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one],
            show g * RamanujanSelberg.finitePlaceEmbedding p a * RamanujanSelberg.finitePlaceEmbedding p x = g * RamanujanSelberg.finitePlaceEmbedding p (a * x) by rw [map_mul, mul_assoc]]
      _ = ∫ g in Z.D, u (g * RamanujanSelberg.finitePlaceEmbedding p a⁻¹) * star (u' (g * RamanujanSelberg.finitePlaceEmbedding p x)) ∂Z.μ := this
      _ = Hl x := by
          show _ = ∫ g in Z.D, u g * star (u' (g * RamanujanSelberg.finitePlaceEmbedding p x)) ∂Z.μ
          congr 1; funext g
          rw [hKu _ ((RamanujanSelberg.KO p r).inv_mem ha)]
  have eL : ∫ g in Z.D, RamanujanSelberg.hecke p y u g * star (u' g) ∂Z.μ = ∑ h ∈ (orbit_fin p y).toFinset, Hl (h.out)⁻¹ := by
    simp_rw [hecke_sum, Finset.sum_mul]
    rw [integral_finsetSum _ fun h _ => by
      have := hint (RamanujanSelberg.finitePlaceEmbedding p h.out) 1; simp only [mul_one] at this; exact this]
    exact Finset.sum_congr rfl fun h _ => hGH h.out
  have eR : ∫ g in Z.D, u g * star (RamanujanSelberg.hecke p y⁻¹ u' g) ∂Z.μ = ∑ h ∈ (orbit_fin p y⁻¹).toFinset, Hl h.out := by
    simp_rw [hecke_sum, star_sum, Finset.mul_sum]
    rw [integral_finsetSum _ fun h _ => by
      have := hint 1 (RamanujanSelberg.finitePlaceEmbedding p h.out); simp only [mul_one] at this; exact this]
  have s1 : ∑ h ∈ (orbit_fin p y).toFinset, Hl (h.out)⁻¹ = _ :=
    CyclicBaseChange.A.DistinguishedPeriods.sum_orbit (orbit_fin p y) (fun x => Hl x⁻¹)
      (fun a ha g => by show Hl (a * g)⁻¹ = Hl g⁻¹; rw [mul_inv_rev]; exact hR _ _ ((RamanujanSelberg.KO p r).inv_mem ha))
      (fun b hb g => by show Hl (g * b)⁻¹ = Hl g⁻¹; rw [mul_inv_rev]; exact hL _ ((RamanujanSelberg.KO p r).inv_mem hb) _)
  have s2 : ∑ h ∈ (orbit_fin p y⁻¹).toFinset, Hl h.out = _ :=
    CyclicBaseChange.A.DistinguishedPeriods.sum_orbit (orbit_fin p y⁻¹) Hl (fun a ha g => hL a ha g) (fun b hb g => hR g b hb)
  rw [eL, eR, s1, s2, orbit_ncard y]

end ArtinGaloisProofs.SpectralSesquilinearForm
