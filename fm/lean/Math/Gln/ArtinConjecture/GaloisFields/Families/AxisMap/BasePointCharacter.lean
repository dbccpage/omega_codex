import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.Implications
import Gln.ArtinConjecture.GaloisFields.LocalFields.Completions.LocalDegree
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.InductionSupport.ArtinMapTransfer
import Gln.ArtinConjecture.GaloisFields.Families.SolubleDescent.UnramifiedCharacterSums
import Gln.ArtinConjecture.GaloisFields.Families.SolubleDescent.DegreeOnePlaces
import Gln.ArtinConjecture.GaloisFields.Families.AxisMap.FiniteOrderPoints
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CharFieldExtFamilyAxis
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal DecompositionGroupAt)
open LocalCorrespondence (lf WD)

theorem one_of_unr {x : LocalCorrespondence.LF} {n : ℕ} {V : WD x n} (hV : V.Unr) {g : x.W} (hg : LocalCorrespondence.LF.deg g = 0) : V.ρ g = 1 := by
  refine Matrix.ext_of_mulVec_single fun i => ?_
  have h : (Pi.single i 1 : Fin n → ℂ) ∈ V.inv := hV.2.symm ▸ Submodule.mem_top
  simp only [WD.inv, Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec, sub_eq_zero] at h
  exact h g hg

theorem dual_one {x : LocalCorrespondence.LF} {n : ℕ} {V V' : WD x n} (hd : V.IsDual V') {g : x.W} (hg : V.ρ g = 1) : V'.ρ g = 1 := by
  obtain ⟨X, -, h⟩ := hd
  have e := h g
  rw [hg, Matrix.transpose_one, one_mul] at e
  calc V'.ρ g = (X⁻¹).val * (X.val * V'.ρ g) := (Units.inv_mul_cancel_left X _).symm
    _ = 1 := by rw [e, Units.inv_mul]

theorem sum_one {x : LocalCorrespondence.LF} {n : ℕ} {U : Fin n → WD x 1} {V' : WD x n} (hs : WD.IsSum U 0 V') {g : x.W}
    (hg : V'.ρ g = 1) (i : Fin n) : (U i).ρ g 0 0 = 1 := by
  obtain ⟨-, j, hj, hrel⟩ := hs
  let f : Fin n → Fin n → ℂ := fun k a => j k a 0
  have hspan : ⊤ ≤ Submodule.span ℂ (Set.range f) := by
    rw [← hj]
    refine iSup_le fun k => ?_
    rintro _ ⟨y, rfl⟩
    have e : (j k).mulVecLin y = y 0 • f k := by
      funext a
      simp [Matrix.mulVec, dotProduct, f, mul_comm]
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  have hne := (linearIndependent_of_top_le_span_of_card_eq_finrank hspan (by simp)).ne_zero i
  obtain ⟨a, ha⟩ := Function.ne_iff.1 hne
  have e := congrFun (congrFun ((hrel i).2 g) a) 0
  rw [hg, Matrix.one_mul] at e
  have e2 : j i a 0 = j i a 0 * (U i).ρ g 0 0 := by simpa [LocalCorrespondence.LF.nrm, Matrix.mul_apply] using e
  exact (mul_eq_left₀ ha).1 e2.symm

theorem val_unit {K : Type} [Field K] [NumberField K] (v : RamanujanSelberg.Pl K) (x : (v.adicCompletionIntegers K)ˣ) :
    Valued.v (x : v.adicCompletionIntegers K).1 = 1 := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, hab, -⟩ := x
  have h3 : a * b = 1 := congrArg Subtype.val hab
  have h4 : Valued.v a * Valued.v b = 1 := by rw [← map_mul, h3, map_one]
  exact le_antisymm ha (h4.symm.le.trans (mul_le_of_le_one_right' hb))

variable [CanP] {B : Base} {D : Datum B} (A : F0 D)
variable {K2 : Fld} [NumberField K2] (h : D.kF ≤ K2)

omit [CanP] in
theorem mem_P {v : RamanujanSelberg.Pl D.F} (hv : v ∈ D.P) : (B.p : 𝓞 D.F) ∈ v.asIdeal := by
  have hu : D.usesPlaceSet = true := by
    by_contra h0
    simp [Datum.P, h0] at hv
  simp only [Datum.P, hu, if_true] at hv
  obtain ⟨w, ⟨Q, _, hQ, hQ'⟩, -, ⟨R, _, hR, hR'⟩⟩ := hv
  have h1 : (B.p : Zb) ∈ R := by
    have := D.hvv
    rw [← hR', Ideal.under, Ideal.mem_comap, map_natCast] at this
    exact this
  have h2 : (B.p : 𝓞 D.kF) ∈ w.asIdeal := by
    rw [← hR, Ideal.under, Ideal.mem_comap, map_natCast]
    exact h1
  rw [← hQ, Ideal.under, Ideal.mem_comap, map_natCast] at h2
  rw [← hQ', Ideal.under, Ideal.mem_comap, map_natCast]
  exact h2

variable (hins : AutomorphicInputs) (hkw : A.IsCharFieldExtension K2)
include hins hkw

set_option maxHeartbeats 800000 in
theorem chi_one {χ : Arith (D.noR K2 h)} {φ : RamanujanSelberg.G K2 B.p → ℂ} (hC : IsAlmostSphericalCuspForm φ) (hunr : ∀ w, UnrAt w φ)
    (hf : IsForm (D := D.noR K2 h) 0 χ φ) (v : (D.noR K2 h).P)
    (x : (v.1.adicCompletionIntegers (D.noR K2 h).F)ˣ) : χ.χ v x = 1 := by
  have hle : (D.noR K2 h).F ≤ K2 := (D.noR K2 h).hFK
  have hvp : (B.p : 𝓞 (D.noR K2 h).F) ∈ v.1.asIdeal := mem_P (D := D.noR K2 h) v.2
  obtain ⟨P, hP, hPv⟩ := ArtinGaloisProofs.F13_zero.lies_ex v.1
  have hover : ArtinGalois.Data.Over B.p P := by
    refine ⟨hP, ?_⟩
    rw [← hPv, Ideal.under, Ideal.mem_comap, map_natCast] at hvp
    exact hvp
  have hD : DecompositionGroupAt P ⊓ Gal (D.noR K2 h).F ≤ Gal K2 := fun k hk => by
    have h1 := A.spl P hover hk
    have hkK := IntermediateField.fixingSubgroup_antitone (le_sup_left : D.K ≤ D.K ⊔ A.Mt) h1
    have hkM := IntermediateField.fixingSubgroup_antitone (le_sup_right : A.Mt ≤ D.K ⊔ A.Mt) h1
    exact (hkw k).2 ⟨hkK, ((A.hMt k).1 hkM).2.2⟩
  obtain ⟨w, hw⟩ := ArtinGaloisProofs.F13_zero.exists_place_under_of_le hle v.1 P hP hPv
  obtain ⟨-, ⟨e, he⟩, hval⟩ := ArtinGaloisProofs.F13_zero.deg_one hle P hw hPv hD
  have hdeg : e.deg = 1 := by
    letI : Algebra (D.noR K2 h).F K2 := (IntermediateField.inclusion hle).toRingHom.toAlgebra
    haveI : IsScalarTower (D.noR K2 h).F K2 Qb := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have hu : v.1 = w.under (𝓞 (D.noR K2 h).F) := HeightOneSpectrum.ext (by
      show v.1.asIdeal = w.asIdeal.under (𝓞 (D.noR K2 h).F)
      rw [← hw, Ideal.under_under, hPv])
    have hd := (CharactersWithLocalConditions.dict (D.noR K2 h).F K2 P).2.2 (by rw [CharactersWithLocalConditions.galoisFixingSubgroupOfAlgebra_eq_gal, CharactersWithLocalConditions.galoisFixingSubgroupOfAlgebra_eq_gal]; exact hD)
    rw [hw] at hd
    have key : ∀ (v' : RamanujanSelberg.Pl (D.noR K2 h).F) (e' : LocalCorrespondence.Ext (lf v') (lf w)), v' = w.under (𝓞 (D.noR K2 h).F) → e'.Over →
        e'.deg = 1 := by
      rintro v' e' rfl he'
      rw [(ArtinGaloisProofs.e_deg.deg_eq w e' he').1, hd.1, hd.2]
    exact key v.1 e hu he
  obtain ⟨-, -, -, -, -, hord, -⟩ := hf
  obtain ⟨-, -, ⟨ar, ε, r, hL⟩, -⟩ := hins.llc
  obtain ⟨⟨V, hV⟩, -, hiff⟩ := (hins.smo K2 B.p φ B.fp.out.pos hC).1 ar ε r hL w
  obtain ⟨a, ha⟩ := hunr w
  have hVu : V.Unr := ((hiff V a hV).1 ha).1
  have hov : PlaceLiesAbove w v.1 := ⟨P, hP, hw, hPv⟩
  have hdual : ∃ V' : WD (lf w) B.p, ((D.noR K2 h).AbP w → V' = V) ∧ (¬ (D.noR K2 h).AbP w → WD.IsDual V V') := by
    by_cases hab : (D.noR K2 h).AbP w
    · exact ⟨V, fun _ => rfl, fun hn => absurd hab hn⟩
    · obtain ⟨V', hV'⟩ := ArtinGaloisProofs.F13_zero.ex_dual hVu.1
      exact ⟨V', fun hy => absurd hy hab, fun _ => hV'⟩
  obtain ⟨V', hV'1, hV'2⟩ := hdual
  obtain ⟨U, hU, -, hχ, -⟩ := hord v w hov ar ε r hL V V' hV hV'1 hV'2
  let xv : v.1.adicCompletion (D.noR K2 h).F := (x : v.1.adicCompletionIntegers (D.noR K2 h).F).1
  have hx1 : Valued.v xv = 1 := val_unit v.1 x
  have hy : Valued.v (e.f xv) = 1 := (hval e he xv).trans hx1
  let u : (lf w).Kˣ := Units.mk0 (e.f xv) fun e0 => by rw [e0, map_zero] at hy; exact zero_ne_one hy
  obtain ⟨g, hg⟩ := (hL.1 (lf w)).1 u
  have hg0 : LocalCorrespondence.LF.deg g = 0 := ArtinGaloisProofs.F13_zero.deg_of_val hL.1 (congrArg Units.val hg)
    (hy.trans WithZero.exp_zero.symm)
  have h1 : V'.ρ g = 1 := by
    by_cases hab : (D.noR K2 h).AbP w
    · rw [hV'1 hab]; exact one_of_unr hVu hg0
    · exact dual_one (hV'2 hab) (one_of_unr hVu hg0)
  have := hχ e he x u (by rw [Units.val_mk0, ArtinGaloisProofs.l3b.norm_embedding_eq_pow_deg, hdeg, pow_one]) g hg
  rw [sum_one hU h1] at this
  exact Units.ext (B.iC.injective (this.symm.trans (map_one B.iC).symm))

theorem mu_one {χ : Arith (D.noR K2 h)} {φ : RamanujanSelberg.G K2 B.p → ℂ} (hC : IsAlmostSphericalCuspForm φ) (hunr : ∀ w, UnrAt w φ)
    (hf : IsForm (D := D.noR K2 h) 0 χ φ) (hm : ∀ τ, χ.m τ = 0) : χ.μ = 1 := by
  have : Finite (D.noR K2 h).P := Set.Finite.to_subtype
    ((D.noR K2 h).S0.finite_toSet.subset fun v hv => (D.noR K2 h).hS0 v (mem_P (D := D.noR K2 h) hv))
  have : Fintype (D.noR K2 h).P := Fintype.ofFinite _
  refine MonoidHom.ext fun y => ?_
  induction y using QuotientGroup.induction_on with
  | _ z =>
    rw [← Finset.univ_prod_mulSingle z]
    show χ.μ (QuotientGroup.mk' _ _) = 1
    rw [map_prod, map_prod]
    refine Finset.prod_eq_one fun v _ => ?_
    ext
    show (χ.μ (QuotientGroup.mk (atv v (z v))) : Ql B.p) = 1
    rw [χ.eq, chi_one A h hins hkw hC hunr hf]
    simp [hm]

end ArtinGaloisProofs.CharFieldExtFamilyAxis
