import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.PeriodRingExistence.NormScalarMul
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.PeriodRingExistence.ResiduesGaloisFixed

noncomputable section
open Classical

namespace PadicSections.G.TiltAutomorphismLift
open PadicSections.G.SectionDatumSenTheory PadicSections.G.HilbertFormsHodgeTate PadicSections.G.IdealPowerFiltration PadicSections.G.FiltrationRingNorm PadicSections.G.ThetaNormBound PadicSections.G.FiltrationNormScalars PadicSections.G.ResiduesGaloisFixed

variable {l : ℕ} [Fact l.Prime] {B : Type} [Field B] {O : ValuationSubring B} {sh : B →*₀ ℂ_[l]}
  {θ₀ : WittVector l O →+* ℂ_[l]} {k : FinitePadicSubfield l} {ϖ : k.1} {q : ℕ} {R0 : Type} [CommRing R0]
  {al : k.1 →+* R0} {A : Subring R0} {pr : A →+* O} {te : O →* A} {θ : R0 →+* ℂ_[l]}

def gO (hT : IsTiltOf O sh θ₀) (σ : Au l) (hσ : IsIsometryFixingField k σ) (g : B ≃+* B) (hg : ∀ b, sh (g b) = σ (sh b)) : O →+* O :=
  g.toRingHom.restrict O O (fun x hx => (hT.mem _).mpr (by
    rw [RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, hg, hσ.1]; exact (hT.mem x).mp hx))

theorem gO_apply (hT : IsTiltOf O sh θ₀) (σ : Au l) (hσ : IsIsometryFixingField k σ) (g : B ≃+* B) (hg : ∀ b, sh (g b) = σ (sh b))
    (x : O) : (gO hT σ hσ g hg x : B) = g x := rfl

def valuationSubringIterateFrobenius [CharP B l] (f : ℕ) : O →+* O where
  toFun x := x ^ (l ^ f)
  map_one' := one_pow _
  map_mul' x y := mul_pow x y _
  map_zero' := zero_pow (pow_ne_zero _ (Fact.out : l.Prime).ne_zero)
  map_add' x y := Subtype.ext (by
    simp only [MulMemClass.coe_mul, AddMemClass.coe_add, SubmonoidClass.coe_pow]
    exact add_pow_char_pow (x : B) (y : B) l f)

theorem lift_σ (hS : IsStrictRingLocalization sh ϖ q al A pr te θ) (hT : IsTiltOf O sh θ₀) (hU : IsUniformizerWithResiduePower k ϖ q) (t : O) (ht : sh t = ϖ)
    (σ : Au l) (hσ : IsIsometryFixingField k σ) (g : B ≃+* B) (hg : ∀ b, sh (g b) = σ (sh b)) :
    ∃ G : R0 →+* R0, (∀ c, G (al c) = al c) ∧ (∀ a : A, ∃ h : G a ∈ A, pr ⟨_, h⟩ = gO hT σ hσ g hg (pr a)) ∧
      ∀ y, N ‖(ϖ : ℂ_[l])‖ A (Ideal.span {πA hS hU, te t}) (πA hS hU) (G y) ≤
        N ‖(ϖ : ℂ_[l])‖ A (Ideal.span {πA hS hU, te t}) (πA hS hU) y := by
  obtain ⟨G, hG1, hG2⟩ := hS.lft (gO hT σ hσ g hg) (fun c h => Subtype.ext (by
    rw [gO_apply]; exact fix_σ hS hT hU σ hσ g hg c h))
  refine ⟨G, hG1, hG2, fun y => N_map (hyp hS hT hU t ht) (r_pos hU) hU.2.1 G ?_ y⟩
  intro y z hz
  refine E_map hS hT hU t ht G _ hG1 hG2 ?_ y z hz
  rw [gO_apply, hg, hσ.1, ht]

theorem lift_Φ [CharP B l] (hS : IsStrictRingLocalization sh ϖ q al A pr te θ) (hT : IsTiltOf O sh θ₀) (hU : IsUniformizerWithResiduePower k ϖ q) (t : O) (ht : sh t = ϖ) :
    ∃ G : R0 →+* R0, (∀ c, G (al c) = al c) ∧ (∀ a : A, ∃ h : G a ∈ A, pr ⟨_, h⟩ = pr a ^ q) ∧
      ∀ y, N ‖(ϖ : ℂ_[l])‖ A (Ideal.span {πA hS hU, te t}) (πA hS hU) (G y) ≤
        N ‖(ϖ : ℂ_[l])‖ A (Ideal.span {πA hS hU, te t}) (πA hS hU) y := by
  obtain ⟨f, hf, hq⟩ := hU.2.2.1
  obtain ⟨G, hG1, hG2⟩ := hS.lft (valuationSubringIterateFrobenius f) (fun c h => by
    show (pr ⟨al c, h⟩) ^ (l ^ f) = _
    rw [← hq]; exact residue_constant_pow_eq_self hS hU c h)
  refine ⟨G, hG1, fun a => ⟨(hG2 a).1, by rw [(hG2 a).2, hq]; rfl⟩,
    fun y => N_map (hyp hS hT hU t ht) (r_pos hU) hU.2.1 G ?_ y⟩
  intro y z hz
  refine E_map hS hT hU t ht G _ hG1 hG2 ?_ y z hz
  show ‖sh ((t : B) ^ (l ^ f))‖ ≤ _
  rw [map_pow, norm_pow, ht, ← hq]
  exact pow_le_of_le_one (norm_nonneg _) hU.2.1.le (by rw [hq]; exact (pow_pos (Fact.out : l.Prime).pos _).ne')

theorem norm_sharp_proj_sub_lt_one (hS : IsStrictRingLocalization sh ϖ q al A pr te θ) (hU : IsUniformizerWithResiduePower k ϖ q) (c : k.1) (h : al c ∈ A) :
    ‖sh (pr ⟨al c, h⟩) - c‖ < 1 := by
  have hk : pr (⟨al c, h⟩ - te (pr ⟨al c, h⟩)) = 0 := by rw [map_sub, (hS.str.1 _).1, sub_self]
  obtain ⟨a', ha'⟩ := (ker_iff hS hU _).mp hk
  have := congrArg (fun z : A => θ z) ha'
  simp only [AddSubgroupClass.coe_sub, MulMemClass.coe_mul, map_sub, map_mul, πA, (hS.cst _).1,
    (hS.str.1 _).2] at this
  rw [norm_sub_rev, this, norm_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (hS.str.2.1 a').1) hU.2.1

end PadicSections.G.TiltAutomorphismLift
