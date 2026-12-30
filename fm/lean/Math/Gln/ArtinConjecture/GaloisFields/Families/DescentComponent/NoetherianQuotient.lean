import Gln.ArtinConjecture.GaloisFields.Families.DescentComponent.LimitStatement
import Gln.ArtinConjecture.GaloisFields.Families.SolubleDescent.DomainQuotient
import Gln.ArtinConjecture.GaloisFields.Families.SimplePoints.FiniteOverBase
import Gln.ArtinConjecture.GaloisFields.Families.EtaleNeighbourhood.NormalBases
import Gln.ArtinConjecture.GaloisFields.Families.FamilyThroughPoint.PointOverBase
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option maxHeartbeats 800000
open NumberField Filter Polynomial
noncomputable section
namespace ArtinGaloisProofs.DescentMinimalPrime
open ArtinGalois.Fam ArtinGalois.Fam.SubfieldDescentStep ArtinGalois.Fam.DescentMinimalPrime
open DworkFamily.St (Fld Ql AbsGaloisRat Gal)

section
variable {B : Base} {D : Datum B} {c : Coef B}

theorem overS_of_limOf (hS : WeightRingProperties) {χ : Arith D} {y : bT D c →+* Ql B.p} {Fs : ℕ → RamanujanSelberg.G D.K D.N → ℂ}
    (hy : LimOf χ y Fs) (hμ : IsOfFinOrder χ.μ) : LiesOverCharacter χ y := by
  obtain ⟨-, -, hch, -⟩ := hS B D c
  obtain ⟨⟨fS, hfS, -⟩, hlev⟩ := hch χ
  refine ⟨fS, hfS, fun s x hsx => ?_⟩
  obtain ⟨f, hf, hlim⟩ := hy
  refine tendsto_nhds_unique (hlim (levelwiseAlgebraMap D c s)) ((ArtinGaloisProofs.f2_21xa.tend hμ hfS hsx).congr' ?_)
  filter_upwards [hf] with n hn
  exact ((hlev n hn.1.2.1).2 fS ((f n).comp (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n))) hfS hn.2.1 (s n)).symm
end

section X
variable {B : Base} {D1 D2 : Datum B} {c : Coef B} {H : Type} (C : Cx D1 c H)
  (lm : bS D1 c →+* WeightDiamondIwasawaAlgebra D1 c) (hlm : ∀ s x, IsLimS D1 c s x ↔ lm s = x)
  (T2 : Cmp D2 c) (τT : bT D2 c →+* bT D1 c)

def pi0 : bT D1 c →+* (ArtinGaloisProofs.F8F_rec.base lm hlm).X C :=
  (Ideal.Quotient.mk _).comp (ArtinGaloisProofs.F8F_rec.base lm hlm).incl

theorem pi0_surj (lsurj : Function.Surjective lm) : Function.Surjective (pi0 C lm hlm) :=
  Ideal.Quotient.mk_surjective.comp (ArtinGaloisProofs.F8F_rec.incl_surj _ lsurj)

theorem pi0_levelwiseAlgebraMap (s : bS D1 c) : pi0 C lm hlm (levelwiseAlgebraMap D1 c s) =
    algebraMap (ArtinGaloisProofs.F8F_rec.base lm hlm).A ((ArtinGaloisProofs.F8F_rec.base lm hlm).X C) (lm s) := by
  show Ideal.Quotient.mk _ ((ArtinGaloisProofs.F8F_rec.base lm hlm).incl (levelwiseAlgebraMap D1 c s)) = _
  rw [ArtinGaloisProofs.F8F_rec.incl_levelwiseAlgebraMap₂]
  rfl

def DescentLimitClosureIdeal : Ideal ((ArtinGaloisProofs.F8F_rec.base lm hlm).X C) :=
  sInf ((fun ψ : (ArtinGaloisProofs.F8F_rec.base lm hlm).X C →+* Ql B.p => RingHom.ker ψ) ''
    {ψ | ψ.comp (pi0 C lm hlm) ∈ LimitsOfDescents T2 τT})

theorem mem_descentLimitClosureIdeal (u : (ArtinGaloisProofs.F8F_rec.base lm hlm).X C) :
    u ∈ DescentLimitClosureIdeal C lm hlm T2 τT ↔ ∀ ψ : (ArtinGaloisProofs.F8F_rec.base lm hlm).X C →+* Ql B.p, ψ.comp (pi0 C lm hlm) ∈ LimitsOfDescents T2 τT → ψ u = 0 := by
  unfold DescentLimitClosureIdeal
  rw [Ideal.mem_sInf]
  constructor
  · intro h ψ hψ
    exact h ⟨ψ, hψ, rfl⟩
  · rintro h P ⟨ψ, hψ, rfl⟩
    exact h ψ hψ

theorem radical_JX_eq : (DescentLimitClosureIdeal C lm hlm T2 τT).radical = DescentLimitClosureIdeal C lm hlm T2 τT := by
  refine le_antisymm (fun u hu => ?_) Ideal.le_radical
  obtain ⟨n, hn⟩ := hu
  rw [mem_descentLimitClosureIdeal] at hn ⊢
  intro ψ hψ
  have := hn ψ hψ
  rw [map_pow] at this
  exact pow_eq_zero_iff'.1 this |>.1

theorem exists_lift_of_descentLimit (hS : WeightRingProperties) (h61 : OccurringPointsClosed) (hC : C.FamilyComplexHypotheses) {y : bT D1 c →+* Ql B.p} (hy : y ∈ LimitsOfDescents T2 τT) :
    ∃ ψ : (ArtinGaloisProofs.F8F_rec.base lm hlm).X C →+* Ql B.p, ψ.comp (pi0 C lm hlm) = y := by
  obtain ⟨⟨χ, hμ, Fs, hlim, -⟩, -⟩ := hy
  obtain ⟨fS, -, hfS⟩ := overS_of_limOf hS hlim hμ
  have hocc := ArtinGaloisProofs.F8F_rec.occ_beta_of_limOf C h61 hC χ y Fs hμ hlim
  obtain ⟨Φ, -, hΦi⟩ := ArtinGaloisProofs.F8F_rec.lift_base (ArtinGaloisProofs.F8F_rec.base lm hlm) fS y
    fun s => hfS s (lm s) ((hlm s _).2 rfl)
  have hXI : (ArtinGaloisProofs.F8F_rec.base lm hlm).OccurringPointsIdeal C ≤ RingHom.ker Φ := by
    refine sInf_le ⟨Ql B.p, inferInstance, Φ, rfl, ?_⟩
    have : Φ.comp (ArtinGaloisProofs.F8F_rec.base lm hlm).incl = y := RingHom.ext hΦi
    rw [this]; exact hocc
  have hXI' : ∀ a ∈ (ArtinGaloisProofs.F8F_rec.base lm hlm).OccurringPointsIdeal C, Φ a = 0 := fun a ha => hXI ha
  refine ⟨Ideal.Quotient.lift _ Φ hXI', RingHom.ext fun t => ?_⟩
  rw [RingHom.comp_apply, pi0, RingHom.comp_apply, Ideal.Quotient.lift_mk]
  exact hΦi t

theorem pi0_mem_descentLimitClosureIdeal (hS : WeightRingProperties) (h61 : OccurringPointsClosed) (hC : C.FamilyComplexHypotheses) (t : bT D1 c) :
    pi0 C lm hlm t ∈ DescentLimitClosureIdeal C lm hlm T2 τT ↔ ∀ y ∈ LimitsOfDescents T2 τT, y t = 0 := by
  rw [mem_descentLimitClosureIdeal]
  constructor
  · intro h y hy
    obtain ⟨ψ, rfl⟩ := exists_lift_of_descentLimit C lm hlm T2 τT hS h61 hC hy
    exact h ψ (by simpa using hy)
  · intro h ψ hψ
    exact h _ hψ

theorem X_noeth (hC : C.FamilyComplexHypotheses) : IsNoetherianRing ((ArtinGaloisProofs.F8F_rec.base lm hlm).X C) := by
  obtain ⟨hN, -, -⟩ := ArtinGaloisProofs.f6_63u.base_normal (ArtinGaloisProofs.F8F_rec.base lm hlm)
  haveI := hN
  haveI : Module.Finite (ArtinGaloisProofs.F8F_rec.base lm hlm).A ((ArtinGaloisProofs.F8F_rec.base lm hlm).X C) :=
    ArtinGalois.Fam.heckeSupportFiniteOverBase_holds B D1 c H C hC _
  haveI : IsNoetherian (ArtinGaloisProofs.F8F_rec.base lm hlm).A ((ArtinGaloisProofs.F8F_rec.base lm hlm).X C) := inferInstance
  exact isNoetherian_of_tower (ArtinGaloisProofs.F8F_rec.base lm hlm).A inferInstance

end X
end ArtinGaloisProofs.DescentMinimalPrime
