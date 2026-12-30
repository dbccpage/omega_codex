import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.UnitaryGroupDimension.IrreducibleDimensionBound
set_option autoImplicit false
set_option linter.unusedSectionVars false
open scoped Classical Matrix
open NumberField
open AutomorphicComparison (Rp)
noncomputable section
namespace ArtinGaloisProofs.UnitaryFormDimension
open DefiniteUnitaryGroup UnitaryBaseChange.UnitaryDescentAscent

section dv
variable {k : CharactersWithLocalConditions.Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} {C : AutomorphyLiftingStatement.AdConj k} {S : Finset (AutomorphyLiftingStatement.Pl k)} {F : Frame N B C S}

theorem units_dec (Nf : ReducedNormProperties N k B) (hN : 0 < N) {w : AutomorphyLiftingStatement.Pl k} (hw : w ∈ S) :
    ∃ (P : Fin N → (LocalAlgebraAt B w)ˣ) (z : (LocalAlgebraAt B w)ˣ), (∀ x, z * x = x * z) ∧
      ∀ g, ∃ i, ∃ q : ℤ, ∃ x ∈ MaximalOrderUnits₂ F w, g = P i * z ^ q * x := by
  obtain ⟨a, ha⟩ : ∃ a : Ew k w, Valued.v a = WithZero.exp (-1 : ℤ) := by
    obtain ⟨π, hπ⟩ := IsDedekindDomain.HeightOneSpectrum.valuation_exists_uniformizer k w
    exact ⟨(π : w.adicCompletion k), (IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w π).trans hπ⟩
  have a0 : a ≠ 0 := fun h => WithZero.exp_ne_zero (by rw [← ha, h, map_zero])
  let z : (LocalAlgebraAt B w)ˣ := Units.map (algebraMap (Ew k w) (LocalAlgebraAt B w)).toMonoidHom (Units.mk0 a a0)
  have hz : ∀ x, z * x = x * z := fun x => Units.ext (Algebra.commutes a x.val)
  let ν : (LocalAlgebraAt B w)ˣ → WithZero (Multiplicative ℤ) := fun x => Valued.v (reducedNorm₂ N (Ew k w) (x : LocalAlgebraAt B w))
  have νm : ∀ x y, ν (x * y) = ν x * ν y := fun x y => by
    simp only [ν, Units.val_mul, Nf.mul, map_mul]
  have ν1 : ν 1 = 1 := by simp only [ν, Units.val_one, Nf.one, map_one]
  have ν0 : ∀ x, ν x ≠ 0 := fun x h => by
    have := νm x x⁻¹
    rw [mul_inv_cancel, ν1, h, zero_mul] at this
    exact one_ne_zero this
  let val : (LocalAlgebraAt B w)ˣ →* Multiplicative ℤ :=
    { toFun := fun x => Multiplicative.ofAdd (WithZero.log (ν x))
      map_one' := by simp [ν1]
      map_mul' := fun x y => by rw [νm, WithZero.log_mul (ν0 x) (ν0 y)]; rfl }
  have hval : ∀ x, ν x = WithZero.exp (Multiplicative.toAdd (val x)) := fun x => (WithZero.exp_log (ν0 x)).symm
  have vz : Multiplicative.toAdd (val z) = -(N : ℤ) := by
    show WithZero.log (Valued.v (reducedNorm₂ N (Ew k w) (algebraMap (Ew k w) (LocalAlgebraAt B w) a))) = _
    rw [Nf.scal, map_pow, ha, ← WithZero.exp_nsmul, WithZero.log_exp]
    simp
  have kl : ∀ x, Multiplicative.toAdd (val x) = 0 → x ∈ MaximalOrderUnits₂ F w := fun x h => by
    have e : ν x = 1 := by rw [hval, h, WithZero.exp_zero]
    have e' : ν x⁻¹ = 1 := by
      have := νm x x⁻¹
      rw [mul_inv_cancel, ν1, e, one_mul] at this
      exact this.symm
    exact ⟨(F.O_div w hw _).2 e.le, (F.O_div w hw _).2 e'.le⟩
  let P : Fin N → (LocalAlgebraAt B w)ˣ := fun i =>
    if h : ∃ x : (LocalAlgebraAt B w)ˣ, Multiplicative.toAdd (val x) = ((i : ℕ) : ℤ) then h.choose else 1
  refine ⟨P, z, hz, fun g => ?_⟩
  set b := Multiplicative.toAdd (val g)
  have Npos : (0 : ℤ) < N := by exact_mod_cast hN
  have r0 := Int.emod_nonneg b Npos.ne'
  have r1 := Int.emod_lt_of_pos b Npos
  have d := Int.emod_add_mul_ediv b N
  let i : Fin N := ⟨(b % N).toNat, by omega⟩
  have hi : ((i : ℕ) : ℤ) = b % N := Int.toNat_of_nonneg r0
  have ex : ∃ x : (LocalAlgebraAt B w)ˣ, Multiplicative.toAdd (val x) = ((i : ℕ) : ℤ) := ⟨g * z ^ (b / N), by
    rw [map_mul val, map_zpow val, toAdd_mul, toAdd_zpow, vz, hi, smul_eq_mul]
    linarith⟩
  have vP : Multiplicative.toAdd (val (P i)) = ((i : ℕ) : ℤ) := by
    simp only [P, dif_pos ex]; exact ex.choose_spec
  refine ⟨i, -(b / N), (P i * z ^ (-(b / N)))⁻¹ * g, kl _ ?_, (mul_inv_cancel_left _ _).symm⟩
  rw [map_mul val, map_inv val, map_mul val, map_zpow val, toAdd_mul, toAdd_inv, toAdd_mul, toAdd_zpow, vP, vz, hi,
    smul_eq_mul]
  linarith

theorem dim_le_mul_of_finrank_span_orbit_le (Nf : ReducedNormProperties N k B) (hN : 0 < N) {w : AutomorphyLiftingStatement.Pl k} (hw : w ∈ S) {d₀ d : ℕ}
    (r : (LocalAlgebraAt B w)ˣ →* WeilDeligneTheory.Mat d₀ ℂ) (ri : WeilDeligneTheory.Irred r) (u : Fin d₀ → ℂ) (u0 : u ≠ 0)
    (hu : Module.finrank ℂ (Submodule.span ℂ (Set.range fun k : MaximalOrderUnits₂ F w => r k *ᵥ u)) ≤ d) : d₀ ≤ N * d := by
  obtain ⟨P, z, hz, hdec⟩ := units_dec (F := F) Nf hN hw
  have := dim_bound r ri (MaximalOrderUnits₂ F w) P (Set.range fun q : ℤ => z ^ q)
    (by rintro _ ⟨q, rfl⟩ x; exact ((Commute.zpow_left (hz x) q)).eq)
    (fun g => by
      obtain ⟨i, q, x, hx, e⟩ := hdec g
      exact ⟨i, _, ⟨q, rfl⟩, x, hx, e⟩) u u0
  exact this.trans (Nat.mul_le_mul_left _ hu)

end dv
end ArtinGaloisProofs.UnitaryFormDimension
