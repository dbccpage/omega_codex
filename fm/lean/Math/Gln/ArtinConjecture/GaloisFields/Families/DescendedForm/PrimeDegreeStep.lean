import Gln.ArtinConjecture.GaloisFields.Families.DescendedForm.Statement
import Gln.ArtinConjecture.GaloisFields.Families.FamilyBaseChange.LevelIndependence
import Gln.ArtinConjecture.GaloisFields.Families.FamilyBaseChange.EigensystemUniqueness
import Gln.ArtinConjecture.GaloisFields.Families.AuxiliaryFamilies.Recognition
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicDescent.CharacterTwists
import Gln.ArtinConjecture.GaloisFields.Families.SolubleDescent.PowerRootsTransitivity
set_option autoImplicit false
open NumberField Filter Polynomial
noncomputable section
namespace ArtinGaloisProofs.DescendedFormExistence
open ArtinGalois.Fam ArtinGalois.Fam.SubfieldDescentStep
open DworkFamily.St (Fld Ql AbsGaloisRat Gal)

theorem zero_not_mem (hI : AutomorphicInputs) {K : Fld} [NumberField K] {n : ℕ} {φ : RamanujanSelberg.G K n → ℂ} (hn : 0 < n) (hφ : IsAlmostSphericalCuspForm φ)
    {w : RamanujanSelberg.Pl K} {a : Multiset ℂ} (ha : SatAt w φ a) : (0 : ℂ) ∉ a := by
  obtain ⟨-, -, ⟨ar, ε, r, hL⟩, -⟩ := hI.llc
  obtain ⟨⟨V, hV⟩, -, hS⟩ := (hI.smo K n φ hn hφ).1 ar ε r hL w
  have hA := (hS V a hV).1 ha
  by_cases hΦ : ∃ Φ : (LocalCorrespondence.lf w).W, LocalCorrespondence.LF.deg Φ = -1
  · obtain ⟨Φ, hΦ⟩ := hΦ
    rw [← hA.2 Φ hΦ]
    intro h0
    have hroot : ((V.ρ Φ).charpoly).eval 0 = 0 := (Polynomial.mem_roots'.1 h0).2
    have hdet : (V.ρ Φ).det = 0 := by
      rw [Matrix.det_eq_sign_charpoly_coeff, Polynomial.coeff_zero_eq_eval_zero, hroot, mul_zero]
    have hu : IsUnit (V.ρ Φ) := (Group.isUnit Φ).map V.ρ
    exact ((Matrix.isUnit_iff_isUnit_det _).1 hu).ne_zero hdet
  · push Not at hΦ
    exfalso
    have hc : SatAt w φ (Multiset.replicate (n + 1) 0) :=
      (hS V _ hV).2 ⟨hA.1, fun Φ h => absurd h (hΦ Φ)⟩
    obtain ⟨ψ, -, -, hψ⟩ := hc
    have := hψ.1
    simp at this

theorem esymm_card_ne {a : Multiset ℂ} (h : (0 : ℂ) ∉ a) : a.esymm a.card ≠ 0 := by
  rw [Multiset.esymm, Multiset.powersetCard_self, Multiset.map_singleton, Multiset.sum_singleton]
  exact Multiset.prod_ne_zero h

theorem exists_evaluation_of_isForm (hI : AutomorphicInputs) (hS : WeightRingProperties) {B : Base} {D : Datum B} (c : Coef B) {n : ℕ} {χ : Arith D}
    {φ : RamanujanSelberg.G D.K D.N → ℂ} (hφ : IsForm n χ φ) : ∃ f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p, EvF n χ φ f := by
  classical
  obtain ⟨s, hs, -⟩ := (((hS B D c).2.2.1 χ).2 n hφ.2.1).1
  have hN : 0 < D.N := by have := B.h7; unfold Datum.N; omega
  have hcu : IsAlmostSphericalCuspForm φ := ⟨hφ.1, ArtinGaloisProofs.F8F_rec.sph_of_form hφ⟩
  have hsat : ∀ w : PlaceOutsideLevel D n, ∃ a, HasSatakeParameters₂ w.1 φ a := fun w => by
    obtain ⟨-, ψ, hψ, h0, a, ha⟩ := hφ.2.2.2.1 w.1 w.2
    exact ⟨a, ψ, hψ, h0, ha⟩
  choose a ha using hsat
  let v : PlaceOutsideLevel D n → ℕ → Ql B.p := fun w i =>
    B.iC.symm ((Real.sqrt (RamanujanSelberg.q w.1) : ℂ) ^ (i * (D.N - i)) * (a w).esymm i)
  have hv : ∀ w, v w D.N ≠ 0 := fun w => by
    obtain ⟨ψ, -, -, hψ⟩ := ha w
    have hc : (a w).card = D.N := hψ.1
    have h0 := esymm_card_ne (zero_not_mem hI hN hcu (ha w))
    rw [hc] at h0
    simp only [v, Nat.sub_self, mul_zero, pow_zero, one_mul]
    exact (map_ne_zero B.iC.symm).2 h0
  let g : Gen D n → Ql B.p := Sum.elim (fun j => v j.1 (j.2.val + 1)) (fun w => (v w D.N)⁻¹)
  let F := MvPolynomial.eval₂Hom s g
  have hlast : (lastIndex₂ D).val + 1 = D.N := by simp only [lastIndex₂]; omega
  have hker : heckeRelationIdeal D c n ≤ RingHom.ker F := by
    rw [Ideal.span_le]
    rintro _ ⟨w, rfl⟩
    simp only [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_mul, map_one, F, MvPolynomial.eval₂Hom_X', g,
      Sum.elim_inl, Sum.elim_inr, hlast]
    rw [mul_inv_cancel₀ (hv w), sub_self]
  let f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p := Ideal.Quotient.lift (heckeRelationIdeal D c n) F (fun x hx => hker hx)
  refine ⟨f, ?_, ?_⟩
  · have hfs : f.comp (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n)) = s := by
      ext x
      show F (MvPolynomial.C x) = s x
      simp [F]
    rw [hfs]
    exact hs
  · intro w i b hi hiN hb
    have hab : b = a w := ArtinGaloisProofs.F9_one.satAt_unique hI hN hcu hb (ha w)
    subst hab
    simp only [T, dif_pos (And.intro hi hiN)]
    show F _ = _
    simp only [F, MvPolynomial.eval₂Hom_X', g, Sum.elim_inl, v]
    have : i - 1 + 1 = i := by omega
    rw [this]

theorem pt_nonempty {B : Base} (hS : WeightRingProperties) (D : Datum B) (c : Coef B) (n : ℕ) : Nonempty (AbstractLevelHeckeAlgebra D c n →+* Ql B.p) := by
  obtain ⟨χ, -, hδ, -⟩ := (hS B D c).2.2.2.1 1 1 IsOfFinOrder.one IsOfFinOrder.one
  have hlev : χ.Lev n := fun x => by rw [hδ]; rfl
  obtain ⟨s, -, -⟩ := (((hS B D c).2.2.1 χ).2 n hlev).1
  let F := MvPolynomial.eval₂Hom s (fun _ : Gen D n => (1 : Ql B.p))
  have hker : heckeRelationIdeal D c n ≤ RingHom.ker F := by
    rw [Ideal.span_le]
    rintro _ ⟨w, rfl⟩
    simp [F]
  exact ⟨Ideal.Quotient.lift (heckeRelationIdeal D c n) F (fun x hx => hker hx)⟩

theorem step_data (K1 K2 : Fld) [NumberField K1] [NumberField K2] (l : ℕ) (hl : l.Prime)
    (hc : ArtinGalois.Data.CycExt l K1 K2) :
    ∃ (g : Gal K1) (η : Gal K1 →* ℂˣ), (g : AbsGaloisRat) ∉ Gal K2 ∧ ∀ h : Gal K1, η h = 1 ↔ h.1 ∈ Gal K2 := by
  obtain ⟨η1, hη1, -⟩ := b1_b91.exists_char hl hc
  let η0 : Gal K1 →* Circle := η1
  have hη0 : ∀ g : Gal K1, η0 g = 1 ↔ (g : AbsGaloisRat) ∈ Gal K2 := hη1
  have hidx : (Gal K2).relIndex (Gal K1) = l := b1_b91.relIndex_cyc hc
  have hex : ∃ g : Gal K1, (g : AbsGaloisRat) ∉ Gal K2 := by
    by_contra hno
    push Not at hno
    have hle : Gal K1 ≤ Gal K2 := fun x hx => hno ⟨x, hx⟩
    rw [Subgroup.relIndex_eq_one.2 hle] at hidx
    exact hl.one_lt.ne hidx
  obtain ⟨g, hg⟩ := hex
  refine ⟨g, Circle.toUnits.comp η0, hg, fun h => ?_⟩
  rw [← hη0 h, MonoidHom.comp_apply]
  constructor
  · intro h1
    apply Subtype.ext
    have := congrArg Units.val h1
    simpa using this
  · intro h1
    rw [h1, map_one]

end ArtinGaloisProofs.DescendedFormExistence
