import Gln.ArtinConjecture.GaloisFields.Statements.Orbits.StabilizerUnimodular
import Gln.ArtinConjecture.GaloisFields.Adeles.Unimodularity.Unitriangular
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.NoncontributingOrbitVanishing
open ArtinGalois.AutomorphicHeckeAnalysis.OrbitSumPieces ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.SliceCentralCharacter DworkFamily.St

variable {k : Fld} [NumberField k] [IsCMField k] {N : ℕ}

def superdiagonalSum₂ {R : Type} [AddCommMonoid R] (M : Matrix (Fin N) (Fin N) R) : R :=
  ∑ i : Fin N, ∑ j : Fin N, if i.val + 1 = j.val then M i j else 0

theorem unitriangular_entries_of_adelicUnipotent (u : AdelicUpperUnipotent k N) : (∀ i j, j < i → u.1.val i j = 0) ∧ ∀ i, u.1.val i i = 1 := by
  have h : (u.1 : RamanujanSelberg.G k N) ∈ ArtinGaloisProofs.a12_unimod.Uset k N := by
    exact (ArtinGaloisProofs.a12_unimod.adelicUnitriangular_eq (k := k) (r := N)).le u.2
  exact ⟨fun i j hij => h.1 hij, h.2⟩

theorem sd_mul {R : Type} [CommRing R] (P Q : Matrix (Fin N) (Fin N) R) (hP : ∀ i j, j < i → P i j = 0)
    (hP1 : ∀ i, P i i = 1) (hQ : ∀ i j, j < i → Q i j = 0) (hQ1 : ∀ i, Q i i = 1) :
    superdiagonalSum₂ (P * Q) = superdiagonalSum₂ P + superdiagonalSum₂ Q := by
  unfold superdiagonalSum₂
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with h
  · have hne : i ≠ j := fun e => by rw [e] at h; omega
    rw [Matrix.mul_apply, Fintype.sum_eq_add i j hne]
    · rw [hP1, hQ1]; ring
    · rintro l ⟨hli, hlj⟩
      rcases lt_or_gt_of_ne hli with hl | hl
      · rw [hP i l hl, zero_mul]
      · have : j < l := by
          rw [Fin.lt_def] at hl ⊢
          have : l.val ≠ j.val := fun e => hlj (Fin.ext e)
          omega
        rw [hQ l j this, mul_zero]
  · rw [add_zero]

theorem chi_eq (Z : Fix k N) (x : RamanujanSelberg.G k N) : Z.χ x = (Z.ψ (superdiagonalSum₂ x.val) : ℂ) := rfl

theorem chi_mul (Z : Fix k N) (u v : AdelicUpperUnipotent k N) : Z.χ (u * v).1 = Z.χ u.1 * Z.χ v.1 := by
  rw [chi_eq, chi_eq, chi_eq]
  have e : ((u * v).1 : RamanujanSelberg.G k N).val = u.1.val * v.1.val := rfl
  rw [e, sd_mul _ _ (unitriangular_entries_of_adelicUnipotent u).1 (unitriangular_entries_of_adelicUnipotent u).2 (unitriangular_entries_of_adelicUnipotent v).1 (unitriangular_entries_of_adelicUnipotent v).2,
    AddChar.map_add_eq_mul, Circle.coe_mul]

theorem chi_rat (Z : Fix k N) (x : RamanujanSelberg.G k N) (hx : x ∈ RationalGeneralLinear k N) : Z.χ x = 1 := by
  obtain ⟨x₀, rfl⟩ := hx
  rw [chi_eq]
  have e : superdiagonalSum₂ (GeneralLinearGroup.map (algebraMap k (RamanujanSelberg.Ad k)) x₀).val =
      algebraMap k (RamanujanSelberg.Ad k) (superdiagonalSum₂ x₀.val) := by
    unfold superdiagonalSum₂
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  rw [e, Z.triv, Circle.coe_one]

def Stab (g : GlobalChoices k) (S : RamanujanSelberg.G k N) : Subgroup (AdelicUpperUnipotent k N) where
  carrier := {h | g.act S h.1 = S}
  mul_mem' := by
    intro a b ha hb
    show g.act S (a.1 * b.1) = S
    rw [← ArtinGalois.AutomorphicHeckeAnalysis.OBad.act_mul', show g.act S a.1 = S from ha, show g.act S b.1 = S from hb]
  one_mem' := by
    show g.act S 1 = S
    simp [GlobalChoices.act, GlobalChoices.bar]
  inv_mem' := by
    intro a ha
    show g.act S (a.1)⁻¹ = S
    have h1 := ArtinGalois.AutomorphicHeckeAnalysis.OBad.act_mul' g S a.1 (a.1)⁻¹
    rw [show g.act S a.1 = S from ha, mul_inv_cancel] at h1
    rw [h1]; simp [GlobalChoices.act, GlobalChoices.bar]

theorem mem_stab (g : GlobalChoices k) (S : RamanujanSelberg.G k N) (h : AdelicUpperUnipotent k N) : h ∈ Stab g S ↔ g.act S h.1 = S := Iff.rfl

theorem bar_cont (g : GlobalChoices k) (hc : Continuous g.c) : Continuous (g.bar : RamanujanSelberg.G k N → RamanujanSelberg.G k N) := by
  rw [Units.continuous_iff]
  constructor
  · exact (Units.continuous_val.matrix_map hc)
  · have : (fun x : RamanujanSelberg.G k N => ((g.bar x)⁻¹ : RamanujanSelberg.G k N).val) = fun x => (x⁻¹ : RamanujanSelberg.G k N).val.map g.c := by
      funext x; rw [GlobalChoices.bar, ← map_inv]; rfl
    rw [this]
    exact (Units.continuous_val.comp continuous_inv).matrix_map hc

theorem stab_closed (g : GlobalChoices k) (hc : Continuous g.c) (S : RamanujanSelberg.G k N) :
    IsClosed ((Stab g S : Subgroup (AdelicUpperUnipotent k N)) : Set (AdelicUpperUnipotent k N)) := by
  have hcont : Continuous fun h : AdelicUpperUnipotent k N => g.act S h.1 := by
    unfold GlobalChoices.act
    exact ((continuous_subtype_val.inv).mul continuous_const).mul ((bar_cont g hc).comp continuous_subtype_val)
  exact isClosed_eq hcont continuous_const

theorem mem_stabiliser_of_mem_rationalStabiliser (g : GlobalChoices k) (s₀ : g.RationalSymmetricSpaceModCenter N) (γ : AdelicUpperUnipotent k N) (hγ : γ ∈ ArtinGalois.AutomorphicHeckeAnalysis.OBad.UnipotentStabiliserModCentre g s₀) :
    γ ∈ Stab g s₀.out.1.1 := by
  obtain ⟨-, w, -, hw⟩ := hγ
  show g.act s₀.out.1.1 γ.1 = s₀.out.1.1
  set S := s₀.out.1.1
  set D : RamanujanSelberg.G k N := RamanujanSelberg.blockScalarDiagonal N (Units.map (algebraMap k (RamanujanSelberg.Ad k)).toMonoidHom w) with hD
  suffices hD1 : D = 1 by rw [hw, hD1, one_mul]
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN; exact Units.ext (Subsingleton.elim _ _)
  set wA : RamanujanSelberg.Ad k := algebraMap k (RamanujanSelberg.Ad k) w.val with hwA
  have e1 : S * g.bar γ.1 * S⁻¹ = γ.1 * D := by
    have : S * g.bar γ.1 = γ.1 * (D * S) := by
      rw [← hw]; simp only [GlobalChoices.act, mul_assoc, mul_inv_cancel_left]
    rw [this, mul_assoc, mul_assoc, mul_inv_cancel, mul_one]
  have htr := congrArg Matrix.trace (congrArg Units.val e1)
  simp only [Units.val_mul] at htr
  rw [Matrix.trace_mul_cycle, Units.inv_mul, Matrix.one_mul] at htr
  have hl : Matrix.trace (g.bar γ.1).val = (N : RamanujanSelberg.Ad k) := by
    have : ∀ i, (g.bar γ.1).val i i = 1 := fun i => by
      show g.c (γ.1.val i i) = 1
      rw [(unitriangular_entries_of_adelicUnipotent γ).2 i, map_one]
    simp [Matrix.trace, this]
  have hr : Matrix.trace (γ.1.val * D.val) = (N : RamanujanSelberg.Ad k) * wA := by
    have hDv : D.val = Matrix.diagonal fun a : Fin N => if (a : ℕ) < N then wA else 1 := rfl
    rw [hDv]
    simp [Matrix.trace, Matrix.mul_diagonal, (unitriangular_entries_of_adelicUnipotent γ).2, nsmul_eq_mul]
  rw [hl, hr] at htr
  have hu : IsUnit ((N : ℕ) : RamanujanSelberg.Ad k) := by
    have : ((N : ℕ) : RamanujanSelberg.Ad k) = algebraMap k (RamanujanSelberg.Ad k) (N : k) := by simp
    rw [this]
    exact (Ne.isUnit (Nat.cast_ne_zero.2 (Nat.pos_iff_ne_zero.1 hN))).map _
  have hw1 : wA = 1 := by
    exact hu.mul_left_cancel (by rw [mul_one]; exact htr.symm)
  apply Units.ext
  ext i j
  simp [hD, RamanujanSelberg.blockScalarDiagonal, Matrix.one_apply, ← hwA, hw1]

end ArtinGaloisProofs.NoncontributingOrbitVanishing
