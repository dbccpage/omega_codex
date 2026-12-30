import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.Defs
import Gln.ArtinConjecture.AllFields.PadicFamilies.RefinedPairs.Characters.Lemmas
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Annihilation.PowerSeriesValues
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.DomainFamilies.IntegralExtensions
noncomputable section
namespace ArtinAllFieldsProofs.UnramifiedCyclotomicTwist
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal IsLocalRing
variable {p : ℕ} [Fact p.Prime]

theorem deg_iff (s : PadicAbsoluteGaloisGroup₂ p) (k : ℕ) : HasDeg s k ↔ PadicHodge.Deg s 0 k := by
  simp [HasDeg, PadicHodge.Deg]

theorem exists_degree (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦] : ∃ d : 𝒦.fixingSubgroup → ℤ_[p], Continuous d ∧
    (∀ g h, d (g * h) = d g + d h) ∧ (∀ s, HasDeg s.1 0 → d s = 0) ∧ ∀ s, HasDeg s.1 (resDeg 𝒦) → d s = 1 := by
  obtain ⟨⟨H, o, f, f0, t, ht, dvd⟩, e⟩ := ArtinAllFields.SL.Loc.Base.exists_base (p := p) 𝒦.fixingSubgroup_isOpen
  obtain rfl : H = 𝒦.fixingSubgroup := e
  obtain ⟨d, c, m, one, ine⟩ := ArtinAllFields.SL.Loc.Base.exists_degree (⟨_, o, f, f0, t, ht, dvd⟩ : ArtinAllFields.SL.Loc.Base p)
  have hf : resDeg 𝒦 = f := IsLeast.csInf_eq
    ⟨⟨f0, t.1, t.2, (deg_iff _ _).2 ht⟩, fun k ⟨k0, s, hs, h⟩ => Nat.le_of_dvd k0 (dvd s hs k ((deg_iff _ _).1 h))⟩
  refine ⟨d, c, m, fun s h => ine s ((deg_iff _ _).1 h), fun s h => ?_⟩
  rw [hf] at h
  have z := ine (t⁻¹ * s) (SemistableCompatibility.SemistableTwistWeilDeligne.deg_comp ht ((deg_iff _ _).1 h))
  have := m t (t⁻¹ * s)
  rwa [mul_inv_cancel_left, z, one, add_zero] at this

variable {E : PField p} (B : Dom E)

theorem p_mem : (p : B) ∈ maximalIdeal B := by
  simpa using map_nonunit (algebraMap (IntegerSubring₂ E) B) (p : IntegerSubring₂ E) (DomainFamilyAlgebra.p_nonunit E)

def scal : ℤ_[p] →+* B := (algebraMap (IntegerSubring₂ E) B).comp (DomainFamilyAlgebra.zp E)

theorem pt_scal (b : B.Pt) (a : ℤ_[p]) : b.f (scal B a) = algebraMap ℤ_[p] (PadicAlgCl p) a := b.lin _

theorem continuous_localCyclotomicCharacter : Continuous fun s : PadicAbsoluteGaloisGroup₂ p => epsL s :=
  cyclotomicCharacter.continuous p ℚ_[p] (PadicAlgCl p)

theorem exists_char (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦] (c : B) (hc : c - 1 ∈ maximalIdeal B) (h : ℤ) :
    ∃ δ : 𝒦.fixingSubgroup →* B, IsCont B δ ∧
      (∀ (b : B.Pt) (s : 𝒦.fixingSubgroup), HasDeg s.1 0 → b.f (δ s) = toQ (epsL s.1) ^ h) ∧
      ∀ (b : B.Pt) (s : 𝒦.fixingSubgroup), HasDeg s.1 (resDeg 𝒦) → b.f (δ s) = toQ (epsL s.1) ^ h * b.f c := by
  obtain ⟨d, cd, add, ine, one⟩ := exists_degree 𝒦
  have : PComplete p B := .of_mem (maximalIdeal B) (p_mem B)
  let u : 𝒦.fixingSubgroup →* ℤ_[p]ˣ := (zpowGroupHom h).comp (epsL.comp 𝒦.fixingSubgroup.subtype)
  let dd : 𝒦.fixingSubgroup →* Multiplicative ℤ_[p] := .mk' (fun s => .ofAdd (d s)) fun g g' => by simp [add]
  let A : 𝒦.fixingSubgroup →* B :=
    (Units.coeHom B).comp ((MC.Annihilation.power (c - 1)).comp dd)
  let U : 𝒦.fixingSubgroup →* B := (scal B).toMonoidHom.comp ((Units.coeHom _).comp u)
  have cu : Continuous fun s => (u s : ℤ_[p]) :=
    Units.continuous_val.comp ((continuous_zpow h).comp (continuous_localCyclotomicCharacter.comp continuous_subtype_val))
  have eU (b : B.Pt) (s) : b.f (U s) = toQ (epsL s.1) ^ h := by
    change b.f (scal B (u s : ℤ_[p])) = _
    rw [pt_scal]
    exact map_zpow ((Units.coeHom (PadicAlgCl p)).comp (Units.map (algebraMap ℤ_[p] (PadicAlgCl p)).toMonoidHom)) (epsL s.1) h
  refine ⟨U * A, ((IsCont.padic (p_mem B) (scal B) cu).mul ((MC.Annihilation.isCont_power (c - 1)).comp cd)).congr fun _ => rfl,
    fun b s hs => ?_, fun b s hs => ?_⟩
  · have a1 : A s = 1 := by simp [A, dd, ine s hs]
    rw [MonoidHom.mul_apply, map_mul, eU, a1, map_one, mul_one]
  · have ac : A s = c := by simp [A, dd, one s hs, MC.Annihilation.power_one hc]
    rw [MonoidHom.mul_apply, map_mul, eU, ac]

end ArtinAllFieldsProofs.UnramifiedCyclotomicTwist
