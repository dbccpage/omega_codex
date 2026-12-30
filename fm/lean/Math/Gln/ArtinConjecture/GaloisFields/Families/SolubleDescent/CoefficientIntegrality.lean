import Gln.ArtinConjecture.GaloisFields.Families.DescentComponent.Statement
import Gln.ArtinConjecture.GaloisFields.Families.FormBaseChange.PlacesBelow
import Gln.ArtinConjecture.GaloisFields.Families.FormBaseChange.PullbackCharacter
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicBaseChange.PlacesBelow
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Filter Polynomial
noncomputable section
namespace ArtinGaloisProofs.FamilyInductionStep
open ArtinGalois.Fam ArtinGalois.Fam.SubfieldDescentStep
open DworkFamily.St (Fld Ql AbsGaloisRat Gal)

theorem baseChange_of_isDescent_of_reach (hS : WeightRingProperties) (hdesc : DescentsExistUnique) (hF10 : AxisWeightMapUnique) {B : Base} {D : Datum B} (c : Coef B) (A : F0 D)
    (K1 K2 : Fld) [NumberField K1] [NumberField K2] (h1 : D.kF ≤ K1) (h12 : K1 ≤ K2) (h2 : K2 ≤ D.K) (hreach : Reach K1 K2)
    (φ1 : RamanujanSelberg.G K1 D.N → ℂ) (φ2 : RamanujanSelberg.G K2 D.N → ℂ) (hφ1 : A.IsDesc K1 φ1) (hφ2 : A.IsDesc K2 φ2) : IsCuspidalBaseChange₃ φ1 φ2 := by
  obtain ⟨⟨j0, hj0, -⟩, -⟩ := hF10 B D A
  obtain ⟨-, -, -, hchar, -⟩ := hS B D c
  obtain ⟨χ, hχμ, -, -, -⟩ := hchar 1 1 IsOfFinOrder.one IsOfFinOrder.one
  have hari : A.Ari 1 := ⟨continuous_const, j0, χ, hj0, by rw [hχμ, MonoidHom.one_comp]⟩
  obtain ⟨σ, hσ1, hσ2, hσ3⟩ := A.onto 1 1 (Or.inl rfl)
  have hmid : ∀ (K : Fld), D.kF ≤ K → K ≤ D.K → A.Mid K := fun K hk hkK =>
    ⟨⟨hk, σ, IntermediateField.fixingSubgroup_antitone hkK hσ1, hσ2, hσ3⟩, hkK.trans le_sup_left⟩
  exact (hdesc B D A 1 hari K1 (hmid K1 h1 (h12.trans h2))).2.2.1 K2 φ1 φ2 hreach (hmid K2 (h1.trans h12) h2) hφ1 hφ2

theorem root_step {B : Base} {D : Datum B} (c : Coef B) (K1 K2 : Fld) (h12 : K1 ≤ K2) (h2 : K2 ≤ D.K)
    (hroot : ∀ z : Ql B.p, z ^ (Gal D.K).relIndex (Gal K1) = 1 → z ∈ Oof B c.Ep) :
    ∀ z : Ql B.p, z ^ (Gal D.K).relIndex (Gal K2) = 1 → z ∈ Oof B c.Ep := by
  intro z hz
  apply hroot
  have hle1 : Gal D.K ≤ Gal K2 := IntermediateField.fixingSubgroup_antitone h2
  have hle2 : Gal K2 ≤ Gal K1 := IntermediateField.fixingSubgroup_antitone h12
  rw [← Subgroup.relIndex_mul_relIndex _ _ _ hle1 hle2, pow_mul, hz, one_pow]

theorem coef_step (hIns : AutomorphicInputs) (hTow : BaseChangeTowerProperties) (hSP : SatPow) {B : Base} {D : Datum B} (c : Coef B) (A : F0 D)
    (K1 K2 : Fld) [NumberField K1] [NumberField K2] (h1 : D.kF ≤ K1) (h12 : K1 ≤ K2) (h2 : K2 ≤ D.K) (hreach : Reach K1 K2)
    (φ1 : RamanujanSelberg.G K1 D.N → ℂ) (φ2 : RamanujanSelberg.G K2 D.N → ℂ) (hφ1 : A.IsDesc K1 φ1) (hbc : IsCuspidalBaseChange₃ φ1 φ2)
    (hcoef : ∀ (w : RamanujanSelberg.Pl K1) a i, (B.p : 𝓞 K1) ∉ w.asIdeal → SatAt w φ1 a → (hp B a).coeff i ∈ Oof B c.Ep) :
    ∀ (w : RamanujanSelberg.Pl K2) a i, (B.p : 𝓞 K2) ∉ w.asIdeal → SatAt w φ2 a → (hp B a).coeff i ∈ Oof B c.Ep := by
  intro w a i hw ha
  obtain ⟨f, hf⟩ := ArtinGaloisProofs.F8T_form.exists_liesOverWithResidueDegree_below h12 w
  set v := AutomorphicTensorProduct.und h12 w
  have hv : (B.p : 𝓞 K1) ∉ v.asIdeal := by
    intro hp'
    apply hw
    let _ := ArtinGaloisProofs.F8B_loc.alg h12
    have hu := ArtinGaloisProofs.F8B_loc.under_of_liesOver h12 hf.1
    rw [← hu, Ideal.mem_comap, map_natCast] at hp'
    exact hp'
  obtain ⟨-, ψ, hψ, hne, a1, hsat1⟩ := hφ1.2.1 v hv
  have : NumberField.IsTotallyComplex K1 := ArtinGaloisProofs.F8T_form.tcK (D.sub K1 h1 (h12.trans h2))
  have hpos : 0 < D.N := B.fp.out.pos
  have h2' := (hTow B K1 K2 D.N hpos hreach φ1 φ2 hbc).1 w v f a1 hf ⟨ψ, hψ, hne, hsat1⟩
  obtain ⟨ar, ε, r, hL⟩ := hIns.llc.2.2.1
  obtain ⟨⟨V, hV⟩, -, hsat⟩ := (hIns.smo K2 D.N φ2 hpos ⟨hbc.2.1, hbc.2.2.2.1⟩).1 ar ε r hL w
  obtain ⟨-, -, Φ, hΦ⟩ := hIns.llc.2.1.1 (LocalCorrespondence.lf w)
  have e1 := ((hsat V a hV).1 ha).2 Φ hΦ
  have e2 := ((hsat V _ hV).1 h2').2 Φ hΦ
  have hae : a = a1.map (· ^ f) := e1.symm.trans e2
  rw [hae]
  exact hSP B (Oof B c.Ep) a1 f (fun k => hcoef v a1 k hv ⟨ψ, hψ, hne, hsat1⟩) i
end ArtinGaloisProofs.FamilyInductionStep
