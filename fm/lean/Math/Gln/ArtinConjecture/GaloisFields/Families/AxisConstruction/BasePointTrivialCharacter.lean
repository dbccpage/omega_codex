import Gln.ArtinConjecture.GaloisFields.Families.AxisConstruction.Statements
import Gln.ArtinConjecture.GaloisFields.Families.AxisMap.BasePointCharacter
import Gln.ArtinConjecture.GaloisFields.Families.OccurringSystems.FiniteOrderExponents
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TrivialCharacterAtOrigin
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal DecompositionGroupAt)
open LocalCorrespondence (lf WD)

variable {B : Base} {D : Datum B} (A : F0 D) (hins : AutomorphicInputs)
include A hins

set_option maxHeartbeats 800000 in
theorem chi_one {χ : Arith D} {φ : RamanujanSelberg.G D.K D.N → ℂ} (hS : ArtinGalois.Aut.Sph φ) (hunr : ∀ w, UnrAt w φ)
    (hf : IsForm 0 χ φ) (v : D.P) (x : (v.1.adicCompletionIntegers D.F)ˣ) : χ.χ v x = 1 := by
  have hle : D.F ≤ D.K := D.hFK
  have hvp : (B.p : 𝓞 D.F) ∈ v.1.asIdeal := ArtinGaloisProofs.CharFieldExtFamilyAxis.mem_P v.2
  obtain ⟨P, hP, hPv⟩ := ArtinGaloisProofs.F13_zero.lies_ex v.1
  have hover : ArtinGalois.Data.Over B.p P := by
    refine ⟨hP, ?_⟩
    rw [← hPv, Ideal.under, Ideal.mem_comap, map_natCast] at hvp
    exact hvp
  have hD : DecompositionGroupAt P ⊓ Gal D.F ≤ Gal D.K := fun k hk =>
    IntermediateField.fixingSubgroup_antitone (le_sup_left : D.K ≤ D.K ⊔ A.Mt) (A.spl P hover hk)
  obtain ⟨w, hw⟩ := ArtinGaloisProofs.F13_zero.exists_place_under_of_le hle v.1 P hP hPv
  obtain ⟨-, ⟨e, he⟩, hval⟩ := ArtinGaloisProofs.F13_zero.deg_one hle P hw hPv hD
  have hdeg : e.deg = 1 := by
    have : IsScalarTower D.F D.K Qb := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have hu : v.1 = w.under (𝓞 D.F) := HeightOneSpectrum.ext (by
      show v.1.asIdeal = w.asIdeal.under (𝓞 D.F)
      rw [← hw, Ideal.under_under, hPv])
    have hd := (CharactersWithLocalConditions.dict D.F D.K P).2.2 (by rw [CharactersWithLocalConditions.galoisFixingSubgroupOfAlgebra_eq_gal, CharactersWithLocalConditions.galoisFixingSubgroupOfAlgebra_eq_gal]; exact hD)
    rw [hw] at hd
    have key : ∀ (v' : RamanujanSelberg.Pl D.F) (e' : LocalCorrespondence.Ext (lf v') (lf w)), v' = w.under (𝓞 D.F) → e'.Over →
        e'.deg = 1 := by
      rintro v' e' rfl he'
      rw [(ArtinGaloisProofs.e_deg.deg_eq w e' he').1, hd.1, hd.2]
    exact key v.1 e hu he
  obtain ⟨hC, -, -, -, -, hord, -⟩ := hf
  have hCu : IsAlmostSphericalCuspForm φ := ⟨hC, hS⟩
  obtain ⟨-, -, ⟨ar, ε, r, hL⟩, -⟩ := hins.llc
  obtain ⟨⟨V, hV⟩, -, hiff⟩ := (hins.smo D.K D.N φ B.fp.out.pos hCu).1 ar ε r hL w
  obtain ⟨a, ha⟩ := hunr w
  have hVu : V.Unr := ((hiff V a hV).1 ha).1
  have hov : PlaceLiesAbove w v.1 := ⟨P, hP, hw, hPv⟩
  have hdual : ∃ V' : WD (lf w) D.N, (D.AbP w → V' = V) ∧ (¬ D.AbP w → WD.IsDual V V') := by
    by_cases hab : D.AbP w
    · exact ⟨V, fun _ => rfl, fun hn => absurd hab hn⟩
    · obtain ⟨V', hV'⟩ := ArtinGaloisProofs.F13_zero.ex_dual hVu.1
      exact ⟨V', fun hy => absurd hy hab, fun _ => hV'⟩
  obtain ⟨V', hV'1, hV'2⟩ := hdual
  obtain ⟨U, hU, -, hχ, -⟩ := hord v w hov ar ε r hL V V' hV hV'1 hV'2
  let xv : v.1.adicCompletion D.F := (x : v.1.adicCompletionIntegers D.F).1
  have hx1 : Valued.v xv = 1 := ArtinGaloisProofs.CharFieldExtFamilyAxis.val_unit v.1 x
  have hy : Valued.v (e.f xv) = 1 := (hval e he xv).trans hx1
  let u : (lf w).Kˣ := Units.mk0 (e.f xv) fun e0 => by rw [e0, map_zero] at hy; exact zero_ne_one hy
  obtain ⟨g, hg⟩ := (hL.1 (lf w)).1 u
  have hg0 : LocalCorrespondence.LF.deg g = 0 := ArtinGaloisProofs.F13_zero.deg_of_val hL.1 (congrArg Units.val hg)
    (hy.trans WithZero.exp_zero.symm)
  have h1 : V'.ρ g = 1 := by
    by_cases hab : D.AbP w
    · rw [hV'1 hab]; exact ArtinGaloisProofs.CharFieldExtFamilyAxis.one_of_unr hVu hg0
    · exact ArtinGaloisProofs.CharFieldExtFamilyAxis.dual_one (hV'2 hab) (ArtinGaloisProofs.CharFieldExtFamilyAxis.one_of_unr hVu hg0)
  have := hχ e he x u (by rw [Units.val_mk0, ArtinGaloisProofs.l3b.norm_embedding_eq_pow_deg, hdeg, pow_one]) g hg
  rw [ArtinGaloisProofs.CharFieldExtFamilyAxis.sum_one hU h1] at this
  exact Units.ext (B.iC.injective (this.symm.trans (map_one B.iC).symm))

theorem mu_one {χ : Arith D} {φ : RamanujanSelberg.G D.K D.N → ℂ} (hS : ArtinGalois.Aut.Sph φ) (hunr : ∀ w, UnrAt w φ)
    (hf : IsForm 0 χ φ) (hμ : IsOfFinOrder χ.μ) : χ.μ = 1 := by
  have hm : ∀ τ, χ.m τ = 0 := fun τ => ArtinGaloisProofs.IsobaricFromComparison.m_eq_zero χ hμ τ
  have : Finite D.P := Set.Finite.to_subtype
    (D.S0.finite_toSet.subset fun v hv => D.hS0 v (ArtinGaloisProofs.CharFieldExtFamilyAxis.mem_P hv))
  have : Fintype D.P := Fintype.ofFinite _
  refine MonoidHom.ext fun y => ?_
  induction y using QuotientGroup.induction_on with
  | H z =>
    rw [← Finset.univ_prod_mulSingle z]
    show χ.μ (QuotientGroup.mk' _ _) = 1
    rw [map_prod, map_prod]
    refine Finset.prod_eq_one fun v _ => ?_
    ext
    show (χ.μ (QuotientGroup.mk (atv v (z v))) : Ql B.p) = 1
    rw [χ.eq, chi_one A hins hS hunr hf]
    simp [hm]

end ArtinGaloisProofs.TrivialCharacterAtOrigin

theorem ArtinGalois.Fam.F10_one.trivialCharacterAtOrigin_holds : ArtinGalois.Fam.F10_one.TrivialCharacterAtOrigin₂ := by
  unfold ArtinGalois.Fam.F10_one.TrivialCharacterAtOrigin₂
  intro _ hins _ _ B D A c φ0 hseed hunr χ hf hμ
  obtain ⟨-, -, -, _, hbel, -, -⟩ := hseed
  exact ArtinGaloisProofs.TrivialCharacterAtOrigin.mu_one A hins hbel.1 hunr hf hμ
