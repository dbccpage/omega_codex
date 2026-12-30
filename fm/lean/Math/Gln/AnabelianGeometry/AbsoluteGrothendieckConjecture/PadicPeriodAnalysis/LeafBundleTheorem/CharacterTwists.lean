import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.FixedLevel.SpectralNormProperties
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.TateAlgebra.GaussNorm

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.FixedLevel AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable (S : W4Base p Cp G)

def characterTwistMonoidHom (ψ : Multiplicative (padicRationalSpace p S.h) →* Cpˣ) :
    Multiplicative (padicRationalSpace p S.h) →* AddMonoidAlgebra S.PS (padicRationalSpace p S.h) where
  toFun a := AddMonoidAlgebra.single a.toAdd (C ((ψ a : Cpˣ) : Cp))
  map_one' := by
    simp [AddMonoidAlgebra.one_def]
  map_mul' a b := by
    simp [AddMonoidAlgebra.single_mul_single]

def groupRingCharacterTwist (ψ : Multiplicative (padicRationalSpace p S.h) →* Cpˣ) :
    AddMonoidAlgebra S.PS (padicRationalSpace p S.h) →ₐ[S.PS] AddMonoidAlgebra S.PS (padicRationalSpace p S.h) :=
  AddMonoidAlgebra.lift S.PS (AddMonoidAlgebra S.PS (padicRationalSpace p S.h)) (padicRationalSpace p S.h)
    (characterTwistMonoidHom S ψ)

theorem groupRingCharacterTwist_single (ψ : Multiplicative (padicRationalSpace p S.h) →* Cpˣ) (a : padicRationalSpace p S.h)
    (f : S.PS) : groupRingCharacterTwist S ψ (AddMonoidAlgebra.single a f) =
      AddMonoidAlgebra.single a (f * C ((ψ (Multiplicative.ofAdd a) : Cpˣ) : Cp)) := by
  rw [groupRingCharacterTwist, AddMonoidAlgebra.lift_single]
  change f • AddMonoidAlgebra.single a (C ((ψ (Multiplicative.ofAdd a) : Cpˣ) : Cp)) = _
  rw [AddMonoidAlgebra.smul_single, smul_eq_mul]

theorem groupRingCharacterTwist_coeff (ψ : Multiplicative (padicRationalSpace p S.h) →* Cpˣ)
    (y : AddMonoidAlgebra S.PS (padicRationalSpace p S.h)) (a : padicRationalSpace p S.h) :
    (groupRingCharacterTwist S ψ y).coeff a = y.coeff a * C ((ψ (Multiplicative.ofAdd a) : Cpˣ) : Cp) := by
  classical
  induction y using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hx, hy, add_mul]
  | single b f =>
    rw [groupRingCharacterTwist_single, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply, Finsupp.single_apply]
    split_ifs with h
    · subst h; rfl
    · simp

theorem groupRingCharacterTwist_rel (ψ : Multiplicative (padicRationalSpace p S.h) →* Cpˣ)
    (hψ : ∀ t ∈ S.T, ψ (Multiplicative.ofAdd t) = 1) :
    Ideal.span S.rel ≤ (Ideal.span S.rel).comap (groupRingCharacterTwist S ψ).toRingHom := by
  rw [Ideal.span_le]
  rintro r ⟨t, ht, rfl⟩
  show groupRingCharacterTwist S ψ _ ∈ Ideal.span S.rel
  rw [map_sub, groupRingCharacterTwist_single, groupRingCharacterTwist_single, hψ t ht]
  have h0 : ψ (Multiplicative.ofAdd (0 : padicRationalSpace p S.h)) = 1 := by
    rw [ofAdd_zero, map_one]
  rw [h0]
  simp only [Units.val_one, map_one, mul_one]
  exact Ideal.subset_span ⟨t, ht, rfl⟩

def limitAlgebraCharacterTwist (ψ : Multiplicative (padicRationalSpace p S.h) →* Cpˣ)
    (hψ : ∀ t ∈ S.T, ψ (Multiplicative.ofAdd t) = 1) : S.Ainf →+* S.Ainf :=
  Ideal.quotientMap (Ideal.span S.rel) (groupRingCharacterTwist S ψ).toRingHom (groupRingCharacterTwist_rel S ψ hψ)

theorem limitAlgebraCharacterTwist_mk (ψ : Multiplicative (padicRationalSpace p S.h) →* Cpˣ)
    (hψ : ∀ t ∈ S.T, ψ (Multiplicative.ofAdd t) = 1) (y : AddMonoidAlgebra S.PS (padicRationalSpace p S.h)) :
    limitAlgebraCharacterTwist S ψ hψ (Ideal.Quotient.mk _ y) = Ideal.Quotient.mk _ (groupRingCharacterTwist S ψ y) :=
  Ideal.quotientMap_mk

theorem limitAlgebraCharacterTwist_mono (ψ : Multiplicative (padicRationalSpace p S.h) →* Cpˣ)
    (hψ : ∀ t ∈ S.T, ψ (Multiplicative.ofAdd t) = 1) (a : padicRationalSpace p S.h) (f : S.PS) :
    limitAlgebraCharacterTwist S ψ hψ (S.mono a f) =
      S.mono 0 (C ((ψ (Multiplicative.ofAdd a) : Cpˣ) : Cp)) * S.mono a f := by
  unfold W4Base.mono
  rw [limitAlgebraCharacterTwist_mk, groupRingCharacterTwist_single, ← map_mul, AddMonoidAlgebra.single_mul_single, zero_add,
    mul_comm]

theorem groupRingCharacterTwist_isRep (ψ : Multiplicative (padicRationalSpace p S.h) →* Cpˣ)
    {y : AddMonoidAlgebra S.PS (padicRationalSpace p S.h)} (hy : isRestrictedRepresentative S y) :
    isRestrictedRepresentative S (groupRingCharacterTwist S ψ y) := fun a => by
  rw [groupRingCharacterTwist_coeff]
  exact mul_mem (hy a) (C_mem_restricted_top S _)

theorem groupRingCharacterTwist_repNorm (ψ : Multiplicative (padicRationalSpace p S.h) →* Cpˣ)
    (hψ1 : ∀ a, ‖((ψ a : Cpˣ) : Cp)‖ = 1)
    {y : AddMonoidAlgebra S.PS (padicRationalSpace p S.h)} (hy : isRestrictedRepresentative S y) :
    S.repNorm (groupRingCharacterTwist S ψ y) = S.repNorm y := by
  unfold W4Base.repNorm
  congr 1
  funext a
  rw [groupRingCharacterTwist_coeff, gauss_eq_polyradiusGaussNorm, gauss_eq_polyradiusGaussNorm,
    AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_mul (aedeca_rad_pos S) (Subring.mem_inf.1 (hy a)).1
      (MvPowerSeries.isRestricted_C _ _), AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_C, hψ1, mul_one]

theorem limitAlgebraCharacterTwist_hasRep (ψ : Multiplicative (padicRationalSpace p S.h) →* Cpˣ)
    (hψ : ∀ t ∈ S.T, ψ (Multiplicative.ofAdd t) = 1) {x : S.Ainf} (hx : hasRestrictedRepresentative S x) :
    hasRestrictedRepresentative S (limitAlgebraCharacterTwist S ψ hψ x) := by
  obtain ⟨y, hy, rfl⟩ := hx
  exact ⟨_, groupRingCharacterTwist_isRep S ψ hy, (limitAlgebraCharacterTwist_mk S ψ hψ y).symm⟩

theorem limitAlgebraCharacterTwist_qnorm (ψ : Multiplicative (padicRationalSpace p S.h) →* Cpˣ)
    (hψ : ∀ t ∈ S.T, ψ (Multiplicative.ofAdd t) = 1) (hψ1 : ∀ a, ‖((ψ a : Cpˣ) : Cp)‖ = 1)
    {x : S.Ainf} (hx : hasRestrictedRepresentative S x) : S.qnorm (limitAlgebraCharacterTwist S ψ hψ x) ≤ S.qnorm x := by
  obtain ⟨y₀, hy₀, hy₀x⟩ := hx
  have : Nonempty {y : AddMonoidAlgebra S.PS (padicRationalSpace p S.h) //
      (∀ a, y.coeff a ∈ S.PolydiscTateAlgebra ⊤) ∧ Ideal.Quotient.mk (Ideal.span S.rel) y = x} :=
    ⟨⟨y₀, hy₀, hy₀x⟩⟩
  conv_rhs => unfold W4Base.qnorm
  refine le_ciInf fun y => ?_
  obtain ⟨y, hy, hyx⟩ := y
  calc S.qnorm (limitAlgebraCharacterTwist S ψ hψ x) ≤ S.repNorm (groupRingCharacterTwist S ψ y) :=
        qnorm_le_repNorm S (groupRingCharacterTwist_isRep S ψ hy) (by rw [← limitAlgebraCharacterTwist_mk, hyx])
    _ = S.repNorm y := groupRingCharacterTwist_repNorm S ψ hψ1 hy

theorem limitAlgebraCharacterTwist_snorm (ψ : Multiplicative (padicRationalSpace p S.h) →* Cpˣ)
    (hψ : ∀ t ∈ S.T, ψ (Multiplicative.ofAdd t) = 1) (hψ1 : ∀ a, ‖((ψ a : Cpˣ) : Cp)‖ = 1)
    {x : S.Ainf} (hx : hasRestrictedRepresentative S x) : S.snorm (limitAlgebraCharacterTwist S ψ hψ x) ≤ S.snorm x := by
  unfold W4Base.snorm
  refine le_ciInf fun k => ?_
  refine (ciInf_le ⟨0, ?_⟩ k).trans ?_
  · rintro _ ⟨j, rfl⟩
    exact Real.rpow_nonneg (qnorm_nonneg S _) _
  · rw [← map_pow]
    exact Real.rpow_le_rpow (qnorm_nonneg S _)
      (limitAlgebraCharacterTwist_qnorm S ψ hψ hψ1 (hasRep_pow S hx _)) (by positivity)

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem
