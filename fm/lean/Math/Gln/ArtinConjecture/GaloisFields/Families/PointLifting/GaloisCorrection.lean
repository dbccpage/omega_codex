import Gln.ArtinConjecture.GaloisFields.Families.PointLifting.PadicAutomorphism
set_option autoImplicit false
open ArtinSoluble ArtinSoluble.R IsLocalRing Polynomial Filter
noncomputable section
namespace ArtinGaloisProofs.AnchorLifting
open ArtinGalois.ReciprocityTheoremAssembly

section coef
variable {B : ArtinGalois.Fam.Base}

theorem mem_integerRing_of_norm_le_one {c : ArtinGalois.Fam.Coef B} {x : DworkFamily.St.Ql B.p} (h1 : x ∈ c.Ep) (h2 : ‖x‖ ≤ 1) : x ∈ ArtinGalois.Fam.Oof B c.Ep :=
  Subring.mem_inf.2 ⟨h1, by
    show (Valued.v : Valuation (DworkFamily.St.Ql B.p) NNReal) x ≤ 1
    exact_mod_cast h2⟩

theorem norm_coe_integer_le_one₄ {c : ArtinGalois.Fam.Coef B} (o : c.O) : ‖(o : DworkFamily.St.Ql B.p)‖ ≤ 1 := by
  have h := Subring.mem_inf.1 o.2
  have h2 : (Valued.v : Valuation (DworkFamily.St.Ql B.p) NNReal) o ≤ 1 := h.2
  exact_mod_cast h2

theorem coe_integer_mem_coefficientField {c : ArtinGalois.Fam.Coef B} (o : c.O) : (o : DworkFamily.St.Ql B.p) ∈ c.Ep := by
  exact (Subring.mem_inf.1 o.2).1

def zpO (c : ArtinGalois.Fam.Coef B) : ℤ_[B.p] →+* c.O :=
  ((algebraMap ℚ_[B.p] (DworkFamily.St.Ql B.p)).comp PadicInt.Coe.ringHom).codRestrict (ArtinGalois.Fam.Oof B c.Ep) fun x =>
    mem_integerRing_of_norm_le_one (c.Ep.algebraMap_mem _) (by
      simp only [RingHom.comp_apply, norm_algebraMap']
      exact PadicInt.norm_le_one x)

theorem coe_padicIntMap (c : ArtinGalois.Fam.Coef B) (x : ℤ_[B.p]) : (zpO c x : DworkFamily.St.Ql B.p) = algebraMap ℚ_[B.p] _ x := rfl

theorem inc_padicIntMap {c c' : ArtinGalois.Fam.Coef B} (h : c.Ep ≤ c'.Ep) (x : ℤ_[B.p]) : ArtinGalois.Fam.Coef.inc h (zpO c x) = zpO c' x :=
  Subtype.ext rfl

theorem h2O (c : ArtinGalois.Fam.Coef B) (o : c.O) (ho : o ≠ 0) : ∃ (o' : c.O) (m : ℕ), o * o' = (B.p : c.O) ^ m := by
  have hp1 : (1 : ℝ) < B.p := by exact_mod_cast (Fact.out : B.p.Prime).one_lt
  have hne : (o : DworkFamily.St.Ql B.p) ≠ 0 := fun h => ho (Subtype.ext h)
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt ‖(o : DworkFamily.St.Ql B.p)⁻¹‖ hp1
  have hpn : ‖(B.p : DworkFamily.St.Ql B.p)‖ = (B.p : ℝ)⁻¹ := by
    rw [← map_natCast (algebraMap ℚ_[B.p] (DworkFamily.St.Ql B.p)), norm_algebraMap', Padic.norm_p]
  have hmem : (B.p : DworkFamily.St.Ql B.p) ^ m * (o : DworkFamily.St.Ql B.p)⁻¹ ∈ ArtinGalois.Fam.Oof B c.Ep := by
    refine mem_integerRing_of_norm_le_one (c.Ep.mul_mem (pow_mem (c.Ep.natCast_mem B.p) m) (c.Ep.inv_mem (coe_integer_mem_coefficientField o))) ?_
    rw [norm_mul, norm_pow, hpn, inv_pow]
    rw [inv_mul_le_iff₀ (by positivity), mul_one]
    exact hm.le
  refine ⟨⟨_, hmem⟩, m, Subtype.ext ?_⟩
  show (o : DworkFamily.St.Ql B.p) * ((B.p : DworkFamily.St.Ql B.p) ^ m * (o : DworkFamily.St.Ql B.p)⁻¹) = ((B.p : c.O) ^ m : c.O)
  rw [mul_comm, mul_assoc, inv_mul_cancel₀ hne, mul_one]
  simp

end coef
variable [ArtinGalois.Fam.CanP]
section world
variable {B : ArtinGalois.Fam.Base} {Δ : FamilySystemData B} {D₀ : ArtinGalois.Fam.Datum B} {𝓦 : FamilySystem B.p} (hW : IsPadicFamilySystem Δ D₀ 𝓦)

theorem sig_pt (fi : FIn) (i : 𝓦.I) {k₀ k : 𝓦.Kf} (hk : (𝓦.cf k₀).O ≤ (𝓦.cf k).O)
    (x'' : (hW.𝓕 i k).TT →+* DworkFamily.St.Ql B.p) (x₀ : (hW.𝓕 i k₀).TT →+* DworkFamily.St.Ql B.p)
    (hx : x''.comp (eT hW i hk) = x₀)
    (hx₀ : ∀ o : (hW.c k₀).O,
      x₀ (algebraMap (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra (hW.D i) (hW.c k₀)) _ (algebraMap _ (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra (hW.D i) (hW.c k₀)) o)) = o) :
    ∃ σ : DworkFamily.St.Ql B.p ≃ₐ[ℚ_[B.p]] DworkFamily.St.Ql B.p, ∀ o : (hW.c k).O,
      σ (x'' (algebraMap (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra (hW.D i) (hW.c k)) _ (algebraMap _ (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra (hW.D i) (hW.c k)) o))) = o := by
  let j : (hW.c k).O →+* DworkFamily.St.Ql B.p := x''.comp ((algebraMap (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra (hW.D i) (hW.c k)) (hW.𝓕 i k).TT).comp
    (algebraMap (hW.c k).O _))
  have hj : ∀ o : (hW.c k₀).O, j (ArtinGalois.Fam.Coef.inc (hc hW hk) o) = o := by
    intro o
    show x'' (algebraMap _ _ (algebraMap _ (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra (hW.D i) (hW.c k)) (ArtinGalois.Fam.Coef.inc (hc hW hk) o))) = o
    rw [← Iwasawa.mapCoeff_algebraMap, ← eT_alg hW fi i hk, ← RingHom.comp_apply x'' (eT hW i hk), hx, hx₀]
  obtain ⟨σ, hσ⟩ := sigma_ex (ArtinGalois.Fam.Oof B (hW.c k).Ep) j (zpO (hW.c k)) (coe_padicIntMap _)
    (fun x => by rw [← inc_padicIntMap (hc hW hk), hj]; rfl) (h2O _)
  exact ⟨σ, hσ⟩

end world
end ArtinGaloisProofs.AnchorLifting
