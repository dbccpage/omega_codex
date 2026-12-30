import Gln.ArtinConjecture.GaloisFields.TraceFormula.IrrelevantOrbits.Integrability
set_option autoImplicit false
open NumberField MeasureTheory Matrix
open scoped Classical ENNReal Pointwise
noncomputable section
namespace ArtinGaloisProofs.NoncontributingOrbits
open ArtinGalois.AutomorphicHeckeAnalysis.OrbitSumPieces ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.OBad
variable {k : Fld} [NumberField k] [IsCMField k]

abbrev uA (k : Fld) [NumberField k] (z : kˣ) : (RamanujanSelberg.Ad k)ˣ := Units.map (algebraMap k (RamanujanSelberg.Ad k)).toMonoidHom z

theorem adelicScalar_one_eq_one {N : ℕ} : (RamanujanSelberg.blockScalarDiagonal N (1 : (RamanujanSelberg.Ad k)ˣ) : RamanujanSelberg.G k N) = 1 := by
  ext i j; simp [RamanujanSelberg.blockScalarDiagonal, Matrix.one_apply]

theorem eqv_rel (g : GlobalChoices k) {N : ℕ} (a b : {s : RationalGeneralLinear k N // g.InAdelicSymmetricSpace s.1})
    (h : Relation.EqvGen (fun s s' : {s : RationalGeneralLinear k N // g.InAdelicSymmetricSpace s.1} =>
      ∃ z : kˣ, s'.1.1 = RamanujanSelberg.blockScalarDiagonal N (Units.map (algebraMap k (RamanujanSelberg.Ad k)).toMonoidHom z) * s.1.1) a b) :
    ∃ z : kˣ, a.1.1 = RamanujanSelberg.blockScalarDiagonal N (Units.map (algebraMap k (RamanujanSelberg.Ad k)).toMonoidHom z) * b.1.1 := by
  induction h with
  | rel a b hab => obtain ⟨z, hz⟩ := hab; exact ⟨z⁻¹, by
      rw [hz, ← mul_assoc, ← adelicScalarMatrix_mul, ← map_mul, inv_mul_cancel, map_one, adelicScalar_one_eq_one, one_mul]⟩
  | refl a => exact ⟨1, by rw [map_one, adelicScalar_one_eq_one, one_mul]⟩
  | symm a b _ ih => obtain ⟨z, hz⟩ := ih; exact ⟨z⁻¹, by
      rw [hz, ← mul_assoc, ← adelicScalarMatrix_mul, ← map_mul, inv_mul_cancel, map_one, adelicScalar_one_eq_one, one_mul]⟩
  | trans a b c _ _ ih1 ih2 => obtain ⟨z, hz⟩ := ih1; obtain ⟨z', hz'⟩ := ih2; exact ⟨z * z', by
      rw [hz, hz', ← mul_assoc, ← adelicScalarMatrix_mul, ← map_mul]⟩

theorem out_rel (g : GlobalChoices k) {N : ℕ} (X : {s : RationalGeneralLinear k N // g.InAdelicSymmetricSpace s.1}) :
    ∃ z : kˣ, (Quot.out (Quot.mk _ X : g.RationalSymmetricSpaceModCenter N)).1.1 = RamanujanSelberg.blockScalarDiagonal N (Units.map (algebraMap k (RamanujanSelberg.Ad k)).toMonoidHom z) * X.1.1 :=
  eqv_rel g _ _ (Quot.eqvGen_exact (Quot.out_eq (Quot.mk _ X : g.RationalSymmetricSpaceModCenter N)))

theorem conj_adelicScalar_eq_scalar_conj (g : GlobalChoices k) {N : ℕ} (t : (RamanujanSelberg.Ad k)ˣ) :
    g.bar (RamanujanSelberg.blockScalarDiagonal N t : RamanujanSelberg.G k N) = RamanujanSelberg.blockScalarDiagonal N (Units.map g.c.toRingHom.toMonoidHom t) := by
  ext i j
  simp only [GlobalChoices.bar, RamanujanSelberg.blockScalarDiagonal, Matrix.GeneralLinearGroup.map_apply,
    Matrix.diagonal_apply, i.isLt, if_true, Units.coe_map]
  split_ifs <;> simp

theorem rel_norm (g : GlobalChoices k) {N : ℕ} {X Y : RamanujanSelberg.G k N} (hX : g.InAdelicSymmetricSpace X) (hY : g.InAdelicSymmetricSpace Y) (z : kˣ)
    (h : Y = RamanujanSelberg.blockScalarDiagonal N (Units.map (algebraMap k (RamanujanSelberg.Ad k)).toMonoidHom z) * X) :
    ∃ z' : kˣ, z'.val * IsCMField.complexConj k z'.val = 1 ∧
      Y = RamanujanSelberg.blockScalarDiagonal N (Units.map (algebraMap k (RamanujanSelberg.Ad k)).toMonoidHom z') * X := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    refine ⟨1, by simp, ?_⟩
    ext i; exact i.elim0
  refine ⟨z, ?_, h⟩
  have hinj : Function.Injective (algebraMap k (RamanujanSelberg.Ad k)) :=
    NumberField.AdeleRing.algebraMap_injective (NumberField.RingOfIntegers k) k
  apply hinj
  unfold GlobalChoices.InAdelicSymmetricSpace at hX hY
  have hb : ∀ a b : RamanujanSelberg.G k N, g.bar (a * b) = g.bar a * g.bar b := fun a b => map_mul _ a b
  rw [h, hb, conj_adelicScalar_eq_scalar_conj] at hY
  set D := RamanujanSelberg.blockScalarDiagonal N (Units.map (algebraMap k (RamanujanSelberg.Ad k)).toMonoidHom z)
  set D' := RamanujanSelberg.blockScalarDiagonal N (Units.map g.c.toRingHom.toMonoidHom (Units.map (algebraMap k (RamanujanSelberg.Ad k)).toMonoidHom z))
  have key : D * X * (D' * g.bar X) = D * D' * (X * g.bar X) := by
    rw [mul_assoc D X, ← mul_assoc X D', ← adelicScalarMatrix_comm _ X]; simp only [mul_assoc]; rfl
  rw [key, hX, mul_one, ← adelicScalarMatrix_mul] at hY
  have h0 := congrArg (fun M : RamanujanSelberg.G k N => M.val ⟨0, hN⟩ ⟨0, hN⟩) hY
  simp only [RamanujanSelberg.blockScalarDiagonal, Matrix.diagonal_apply, if_true, Units.val_one, Matrix.one_apply, Units.val_mul,
    Units.coe_map, MonoidHom.coe_coe, RingHom.toMonoidHom_eq_coe, Fin.is_lt] at h0
  rw [map_mul, map_one, ← g.hc.2]
  simpa using h0

theorem ι_injective {N : ℕ} : Function.Injective (ι k N) := by
  intro a b h
  have hinj : Function.Injective (algebraMap k (RamanujanSelberg.Ad k)) :=
    NumberField.AdeleRing.algebraMap_injective (NumberField.RingOfIntegers k) k
  exact Units.ext (Matrix.ext fun i j => hinj (congrArg (fun M : RamanujanSelberg.G k N => M.val i j) h))

theorem gam_rat {N : ℕ} (γ : Gam k N) : ∃ γ₀ : GL (Fin N) k, ι k N γ₀ = γ.1.1 ∧ ArtinGalois.KA.IsUpperUnitriangular₆ (γ₀⁻¹).val := by
  have hinj : Function.Injective (algebraMap k (RamanujanSelberg.Ad k)) :=
    NumberField.AdeleRing.algebraMap_injective (NumberField.RingOfIntegers k) k
  obtain ⟨γ₀, h⟩ := MonoidHom.mem_range.mp (Subgroup.mem_subgroupOf.mp γ.2)
  refine ⟨γ₀, h, ?_⟩
  have hU := unitriangular_of_mem_UA γ.1.2
  rw [← h] at hU
  have h0 : IsUnitriangularMatrix γ₀.val := ⟨fun i j hij => hinj (by simpa using hU.1 hij), fun i => hinj (by simpa using hU.2 i)⟩
  have h1 := isUnitriangularMatrix_of_left_inverse h0 (show (γ₀⁻¹).val * γ₀.val = 1 by rw [← Units.val_mul, inv_mul_cancel, Units.val_one])
  exact ⟨h1.2, fun i j hij => h1.1 hij⟩

theorem bar_ι (g : GlobalChoices k) {N : ℕ} (y : GL (Fin N) k) :
    (g.bar (ι k N y)).val = (conjMatrix₂ y.val).map (algebraMap k (RamanujanSelberg.Ad k)) := by
  ext i j; simp [GlobalChoices.bar, conjMatrix₂, g.hc.2]

theorem bar_ιG (g : GlobalChoices k) {N : ℕ} (y : GL (Fin N) k) :
    g.bar (ι k N y) = ι k N (Matrix.GeneralLinearGroup.map (IsCMField.complexConj k : k →+* k) y) :=
  Units.ext (Matrix.ext fun i j => by simp [GlobalChoices.bar, g.hc.2])

def tpt (g : GlobalChoices k) {N : ℕ} (hinv : ∀ x, g.c (g.c x) = x) (s₀ : g.RationalSymmetricSpaceModCenter N) (γ : Gam k N) : g.RationalSymmetricSpaceModCenter N :=
  Quot.mk _ ⟨⟨g.act s₀.out.1.1 (γ.1.1)⁻¹, by
    obtain ⟨γ₀, h, -⟩ := gam_rat γ
    have h1 : g.bar (γ.1.1)⁻¹ ∈ RationalGeneralLinear k N := by
      rw [← h, ← map_inv, bar_ιG]
      exact MonoidHom.mem_range.mpr ⟨_, rfl⟩
    unfold GlobalChoices.act
    exact (RationalGeneralLinear k N).mul_mem ((RationalGeneralLinear k N).mul_mem ((RationalGeneralLinear k N).inv_mem ((RationalGeneralLinear k N).inv_mem
      (Subgroup.mem_subgroupOf.mp γ.2))) s₀.out.1.2) h1⟩,
    act_mem_symmetricSpace₂ g hinv s₀.out.2 _⟩

theorem translatedPoint_eq_scalar_mul_act (g : GlobalChoices k) {N : ℕ} (hinv : ∀ x, g.c (g.c x) = x) (s₀ : g.RationalSymmetricSpaceModCenter N) (γ : Gam k N) :
    tpt g hinv s₀ γ ∈ Orb g s₀ ∧ ∃ z : kˣ, z.val * IsCMField.complexConj k z.val = 1 ∧
      (tpt g hinv s₀ γ).out.1.1 = RamanujanSelberg.blockScalarDiagonal N (Units.map (algebraMap k (RamanujanSelberg.Ad k)).toMonoidHom z) *
        g.act s₀.out.1.1 (γ.1.1)⁻¹ := by
  obtain ⟨γ₀, hγ, hu⟩ := gam_rat γ
  obtain ⟨z₁, hz₁⟩ := out_rel g (⟨⟨g.act s₀.out.1.1 (γ.1.1)⁻¹, _⟩, act_mem_symmetricSpace₂ g hinv s₀.out.2 _⟩ :
    {s : RationalGeneralLinear k N // g.InAdelicSymmetricSpace s.1})
  obtain ⟨z, hz, he⟩ := rel_norm g (act_mem_symmetricSpace₂ g hinv s₀.out.2 _) (tpt g hinv s₀ γ).out.2 z₁ hz₁
  refine ⟨⟨(γ₀⁻¹).val, γ₀.val, z⁻¹, hu, by rw [← Units.val_mul, mul_inv_cancel, Units.val_one], ?_, ?_⟩, z, hz, he⟩
  · simp only [Units.val_inv_eq_inv_val, map_inv₀]
    rw [← mul_inv, hz, inv_one]
  · have hinj : Function.Injective (algebraMap k (RamanujanSelberg.Ad k)) :=
      NumberField.AdeleRing.algebraMap_injective (NumberField.RingOfIntegers k) k
    have hX : (g.act s₀.out.1.1 (γ.1.1)⁻¹).val =
        (γ₀.val * representativeRationalMatrix g s₀ * conjMatrix₂ (γ₀⁻¹).val).map (algebraMap k (RamanujanSelberg.Ad k)) := by
      unfold GlobalChoices.act
      rw [inv_inv, ← hγ, ← map_inv, Units.val_mul, Units.val_mul, bar_ι, ← rationalMatrix_map_eq_out, Matrix.map_mul, Matrix.map_mul]
      rfl
    have ht : representativeRationalMatrix g (tpt g hinv s₀ γ) = (z : k) • (γ₀.val * representativeRationalMatrix g s₀ * conjMatrix₂ (γ₀⁻¹).val) := by
      apply Matrix.map_injective hinj
      show (representativeRationalMatrix g _).map _ = (_ : Matrix (Fin N) (Fin N) k).map _
      rw [rationalMatrix_map_eq_out, he, Units.val_mul, adelicScalar_val_eq_smul_one, Matrix.map_smul, hX]
      · simp
      · intro a; simp [Algebra.smul_def]
    rw [ht, smul_smul, inv_mul_cancel₀ (Units.ne_zero z), one_smul]
end ArtinGaloisProofs.NoncontributingOrbits
