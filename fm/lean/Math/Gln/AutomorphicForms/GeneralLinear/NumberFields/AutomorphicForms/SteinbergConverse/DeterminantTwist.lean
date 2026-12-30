import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverse.StatementPart03
import Gln.GaussianModel.LanglandsGroup.PrimeLabels.FrobeniusCycles
import Gln.GaussianModel.FiniteCovers.Assembly.RealRepresentations

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Steinberg
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Main.Top
open GeneralLinearForms.WhittakerRays (IsUnramifiedCharacterOff)
open GaussianFoundations GaussianFoundations.Integers LanglandsGroupTheory
namespace DeterminantTwistRemoval₂

def twist {Z : GaussianFoundations.Flow} {Γ : Subgroup Z} {m : ℕ} (s : ℂ) (hs : s.re = 0) (ρ : LanglandsGroupStatements.Param Γ m) : LanglandsGroupStatements.Param Γ m where
  toFun u := ⟨exp (s * Z.pos u) • (ρ u).val, by
    have e : exp (s * Z.pos u) * star (exp (s * Z.pos u)) = 1 := by
      rw [star_def, ← exp_conj, ← exp_add, add_conj]; simp [hs]
    rw [mem_unitaryGroup_iff, star_smul, smul_mul_smul_comm, e, one_smul]
    exact mem_unitaryGroup_iff.1 (ρ u).2⟩
  map_one' := Subtype.ext (by
    have : Z.pos 1 = 0 := by have := Z.pos_mul 1 1; rw [one_mul] at this; linarith
    simp [this])
  map_mul' u w := Subtype.ext (by
    change exp (s * Z.pos (u.1 * w.1)) • (ρ (u * w)).val = (exp (s * Z.pos u) • (ρ u).val) * (exp (s * Z.pos w) • (ρ w).val)
    rw [smul_mul_smul_comm, ← exp_add, map_mul, Z.pos_mul, ofReal_add, mul_add]; rfl)
  continuous_toFun := Continuous.subtype_mk
    ((continuous_const.mul (continuous_ofReal.comp (Z.continuous_pos.comp continuous_subtype_val))).cexp.smul
      (continuous_subtype_val.comp ρ.continuous_toFun)) _

end DeterminantTwistRemoval₂

theorem determinantTwistRemoval_holds (k : Type) [Field k] [NumberField k] : DeterminantTwistRemoval k := by
  intro un cov bi m hm
  refine (cov bi m hm).mono ?_
  rintro ℓ ⟨p, d, H⟩
  refine ⟨p, d, fun α hα L _ _ Θ Z N hE hA Λ => ?_⟩
  obtain ⟨s, hs, ht⟩ := un m (by omega) ℓ α hα
  obtain ⟨ρ, ⟨m0, irr⟩, hρ⟩ := H _ ht L Θ Z N hE hA Λ
  refine ⟨DeterminantTwistRemoval₂.twist s hs ρ, ⟨m0, fun M hM => irr M fun g => ?_⟩, hρ.mono fun v hv u hu => ?_⟩
  · have h : Commute M (exp (s * Z.pos g) • (ρ g).val) := hM g
    have := h.smul_right (exp (s * Z.pos g))⁻¹
    rwa [inv_smul_smul₀ (exp_ne_zero _)] at this
  · change (exp (s * Z.pos u) • (ρ u).val).charpoly.roots = _
    rw [FiniteCoverTheory.Join.roots_smul, hv u hu, Multiset.map_map]
    refine Multiset.map_congr rfl fun i _ => ?_
    have n0 : (GaussianFoundations.Ideles.pnorm v : ℂ) ≠ 0 := by
      have := NumberField.HeightOneSpectrum.one_lt_absNorm v
      exact Nat.cast_ne_zero.2 (by unfold GaussianFoundations.Ideles.pnorm; omega)
    change exp (s * Z.pos u) * (Arcs.placeNormNegPow v s * α v i) = α v i
    rw [hu.pos, Arcs.placeNormNegPow, cpow_def_of_ne_zero n0, ← mul_assoc, ← exp_add, natCast_log]
    simp [mul_comm]

end GeneralLinearForms.Steinberg
