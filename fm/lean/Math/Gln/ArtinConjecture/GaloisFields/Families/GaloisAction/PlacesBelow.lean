import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.ComparisonAndCount
import Gln.ArtinConjecture.GaloisFields.Families.CoefficientLattice.FactorPlaces
import Gln.ArtinConjecture.GaloisFields.Families.LevelSubgroups.OpenCompact
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.BasePoint.PlacesAboveP
import Gln.ArtinConjecture.GaloisFields.Families.GaloisAction.AdelicAutomorphisms
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.LevelGaloisStability
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat)
open ArtinGaloisProofs.NormalizedDiagonalPreservesLattice (incl mem_asIdeal_iff_incl_mem_of_liesOver)

theorem mem_gal {k : Fld} {g : AbsGaloisRat} : g ∈ DworkFamily.St.Gal k ↔ ∀ x ∈ k, g x = x := CharactersWithLocalConditions.mem_Gal

theorem triv_sup {A C : Fld} {g : AbsGaloisRat} (hA : ∀ x ∈ A, g x = x) (hC : ∀ x ∈ C, g x = x) : ∀ x ∈ A ⊔ C, g x = x := by
  intro x hx
  have h : A ⊔ C ≤ IntermediateField.fixedField (Subgroup.zpowers g) := by
    refine sup_le (fun y hy => ?_) (fun y hy => ?_) <;>
    · rintro ⟨f, hf⟩
      have : f ∈ MulAction.stabilizer AbsGaloisRat y := Subgroup.zpowers_le.2 (by first | exact hA y hy | exact hC y hy) hf
      exact this
  exact h hx ⟨g, Subgroup.mem_zpowers g⟩

variable {B : Base} {D : Datum B}

theorem E_sup_F_le_K : B.E ⊔ D.F ≤ D.K := sup_le D.hEK D.hFK

theorem quad {g γ : AbsGaloisRat} (hg : ¬ FixesBaseFieldPointwise (B := B) g) (hγ : ¬ FixesBaseFieldPointwise (B := B) γ) : ∀ x ∈ B.E, g x = γ x := by
  have hn : Normal ℚ B.E := by
    have : Algebra.IsQuadraticExtension ℚ B.E := ⟨B.dE⟩
    infer_instance
  intro x hx
  let r : AbsGaloisRat →* (B.E ≃ₐ[ℚ] B.E) := AlgEquiv.restrictNormalHom B.E
  have hr : ∀ g : AbsGaloisRat, ∀ y : B.E, ((r g y : B.E) : Qb) = g (y : Qb) := fun g y =>
    AlgEquiv.restrictNormal_commutes g B.E y
  have hcard : Nat.card (B.E ≃ₐ[ℚ] B.E) = 2 := by
    have : IsGalois ℚ B.E := ⟨⟩
    rw [IsGalois.card_aut_eq_finrank, B.dE]
  have hne : ∀ g : AbsGaloisRat, ¬ FixesBaseFieldPointwise (B := B) g → r g ≠ 1 := fun g h e => h fun y hy => by
    rw [← hr g ⟨y, hy⟩, e]; rfl
  have he : r g = r γ := by
    have := (Nat.card_eq_two_iff' (1 : B.E ≃ₐ[ℚ] B.E)).1 hcard
    obtain ⟨z, -, hz⟩ := this
    rw [hz _ (hne g hg), hz _ (hne γ hγ)]
  rw [← hr g ⟨x, hx⟩, ← hr γ ⟨x, hx⟩, he]

theorem quad_inv {g γ : AbsGaloisRat} (hg : ¬ FixesBaseFieldPointwise (B := B) g) (hγ : ¬ FixesBaseFieldPointwise (B := B) γ) : FixesBaseFieldPointwise (B := B) (g * γ⁻¹) := by
  have hγi : ¬ FixesBaseFieldPointwise (B := B) γ⁻¹ := fun h => hγ fun x hx => by
    have h1 : γ⁻¹ x = x := h x hx
    conv_lhs => rw [← h1]
    exact γ.apply_symm_apply x
  intro x hx
  have h1 := quad hγi hγ x hx
  show g (γ⁻¹ x) = x
  have h2 : γ⁻¹ x ∈ B.E := by
    have hn : Normal ℚ B.E := by
      have : Algebra.IsQuadraticExtension ℚ B.E := ⟨B.dE⟩
      infer_instance
    have e := AlgEquiv.restrictNormal_commutes γ⁻¹ B.E ⟨x, hx⟩
    rw [show γ⁻¹ x = γ⁻¹ (algebraMap B.E Qb ⟨x, hx⟩) from rfl, ← e]
    exact SetLike.coe_mem _
  rw [quad hg hγ _ h2]
  exact γ.apply_symm_apply x

def dn {A : Fld} (h : A ≤ D.K) (w : RamanujanSelberg.Pl D.K) : Ideal (𝓞 A) := w.asIdeal.comap (incl h)

theorem under_dn {A : Fld} (h : A ≤ D.K) {w : RamanujanSelberg.Pl D.K} {P : Ideal Zb} (hP : P.under (𝓞 D.K) = w.asIdeal) :
    P.under (𝓞 A) = dn h w := by
  ext x
  rw [dn, ← hP, Ideal.under_def, Ideal.under_def, Ideal.mem_comap, Ideal.mem_comap, Ideal.mem_comap,
    show algebraMap (𝓞 A) Zb x = algebraMap (𝓞 D.K) Zb (incl h x) from RingOfIntegers.ext rfl]

theorem exists_over {A : Fld} [NumberField A] (w : RamanujanSelberg.Pl A) : ∃ P : Ideal Zb, P.IsMaximal ∧ P.under (𝓞 A) = w.asIdeal := by
  have : w.asIdeal.IsMaximal := w.isMaximal
  have : Algebra.IsIntegral (𝓞 A) Zb := Algebra.IsIntegral.tower_top (R := ℤ)
  have : FaithfulSMul (𝓞 A) Zb := (faithfulSMul_iff_algebraMap_injective _ _).2 fun x y h =>
    RingOfIntegers.ext (Subtype.ext (congrArg (fun z : Zb => (z : Qb)) h))
  obtain ⟨P, hP, hl⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := Zb) w.asIdeal
  exact ⟨P, hP, hl.over.symm⟩

theorem ov_iff_asIdeal_eq_dn {A : Fld} (h : A ≤ D.K) (w : RamanujanSelberg.Pl D.K) (v : RamanujanSelberg.Pl A) : PlaceLiesAbove w v ↔ v.asIdeal = dn h w := by
  constructor
  · rintro ⟨P, _, h1, h2⟩
    rw [← h2, under_dn h h1]
  · intro e
    obtain ⟨P, hP, hw⟩ := exists_over w
    exact ⟨P, hP, hw, by rw [e, under_dn h hw]⟩

theorem gRes_surj {γ : AbsGaloisRat} (hγ : GalK D γ) (y : D.K) : ∃ x : D.K, gRes D γ hγ x = y :=
  (Algebra.IsAlgebraic.algHom_bijective (RingHom.toRatAlgHom (gRes D γ hγ))).2 y

variable {γ : AbsGaloisRat}

def Rel (hγ : GalK D γ) (w w' : RamanujanSelberg.Pl D.K) : Prop :=
  ∀ x y : 𝓞 D.K, (y : D.K) = gRes D γ hγ x → (x ∈ w.asIdeal ↔ y ∈ w'.asIdeal)

theorem rel_smul {hγ : GalK D γ} {w w' : RamanujanSelberg.Pl D.K} (hr : Rel hγ w w') {P : Ideal Zb}
    (hP : P.under (𝓞 D.K) = w.asIdeal) : (γ • P).under (𝓞 D.K) = w'.asIdeal := by
  ext y
  obtain ⟨x, hx⟩ := gRes_surj hγ (y : D.K)
  have hxQ : γ (x : Qb) = ((y : D.K) : Qb) := congrArg Subtype.val hx
  have hxi : IsIntegral ℤ x := by
    have h1 : IsIntegral ℤ (gRes D γ hγ x) := hx ▸ y.isIntegral_coe
    exact (isIntegral_algHom_iff (gRes D γ hγ).toIntAlgHom (RingHom.injective _)).1 h1
  let x' : 𝓞 D.K := ⟨x, hxi⟩
  rw [← hr x' y hx.symm, ← hP, Ideal.under_def, Ideal.under_def, Ideal.mem_comap, Ideal.mem_comap,
    Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  have : γ⁻¹ • algebraMap (𝓞 D.K) Zb y = algebraMap (𝓞 D.K) Zb x' := RingOfIntegers.ext (by
    show γ⁻¹ ((y : D.K) : Qb) = (x : Qb)
    rw [← hxQ]; exact γ.symm_apply_apply _)
  rw [this]

theorem dn_eq {hγ : GalK D γ} {w w' : RamanujanSelberg.Pl D.K} (hr : Rel hγ w w') {A : Fld} (h : A ≤ D.K)
    (hA : ∀ x ∈ A, γ x = x) : dn h w' = dn h w := by
  ext x
  rw [dn, dn, Ideal.mem_comap, Ideal.mem_comap]
  exact (hr (incl h x) (incl h x) (Subtype.ext (hA _ (x : A).2).symm)).symm

theorem dnF {hγ : GalK D γ} {w w' : RamanujanSelberg.Pl D.K} (hr : Rel hγ w w') : dn D.hFK w' = dn D.hFK w :=
  dn_eq hr _ (mem_gal.1 hγ.1)

theorem In_iff {hγ : GalK D γ} {w w' : RamanujanSelberg.Pl D.K} (hr : Rel hγ w w') (Z : Set (RamanujanSelberg.Pl D.F)) :
    D.LiesAbovePlaceSet₂ Z w' ↔ D.LiesAbovePlaceSet₂ Z w := by
  simp only [Datum.LiesAbovePlaceSet₂, ov_iff_asIdeal_eq_dn D.hFK, dnF hr]

theorem two {k A : Fld} [FiniteDimensional ℚ k] (hkA : ∀ g : AbsGaloisRat, g ∈ DworkFamily.St.Gal k → FixesBaseFieldPointwise (B := B) g → ∀ x ∈ A, g x = x)
    (hγk : γ ∈ DworkFamily.St.Gal k) (hne : ¬ FixesBaseFieldPointwise (B := B) γ) (P Q : Ideal Zb) [P.IsPrime] [Q.IsPrime]
    (h : P.under (𝓞 k) = Q.under (𝓞 k)) : Q.under (𝓞 A) = P.under (𝓞 A) ∨ Q.under (𝓞 A) = (γ • P).under (𝓞 A) := by
  obtain ⟨g, hg, e⟩ := ArtinGaloisProofs.InducedHodgeTateWeightStep.trans_F k P Q h
  by_cases ht : FixesBaseFieldPointwise (B := B) g
  · left; rw [e]; exact ArtinGaloisProofs.InducedHodgeTateWeightStep.same_smul (mem_gal.2 (hkA g hg ht)) P
  · right
    rw [e, show g • P = (g * γ⁻¹) • (γ • P) by rw [smul_smul, inv_mul_cancel_right]]
    exact ArtinGaloisProofs.InducedHodgeTateWeightStep.same_smul (mem_gal.2 (hkA _ (mul_mem hg (inv_mem hγk)) (quad_inv ht hne))) _

theorem absP_exists : ∃ e : RamanujanSelberg.Pl B.E, Ind (B.jp.comp (algebraMap B.E Qb)) e ∧ (B.p : 𝓞 B.E) ∈ e.asIdeal := by
  let j : B.E →+* Ql B.p := B.jp.comp (algebraMap B.E Qb)
  have hle : ∀ x : 𝓞 B.E, ‖j x‖ ≤ 1 := fun x => ArtinGaloisProofs.NormalizedDiagonalPreservesLattice.norm_int (x.isIntegral_coe.map j.toIntAlgHom)
  let I : Ideal (𝓞 B.E) :=
    { carrier := {x | ‖j x‖ < 1}
      zero_mem' := by simp
      add_mem' := fun {x y} hx hy => by
        simp only [Set.mem_setOf_eq, map_add] at hx hy ⊢
        exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hx hy)
      smul_mem' := fun r x hx => by
        simp only [Set.mem_setOf_eq, smul_eq_mul, map_mul, norm_mul] at hx ⊢
        exact mul_lt_one_of_nonneg_of_lt_one_right (hle r) (norm_nonneg _) hx }
  have hp : (B.p : 𝓞 B.E) ∈ I := by
    show ‖j ((B.p : 𝓞 B.E) : B.E)‖ < 1
    simpa using ArtinGaloisProofs.NormalizedDiagonalPreservesLattice.norm_p_lt (p := B.p)
  have hI : I.IsPrime := by
    refine ⟨fun h => ?_, fun {x y} hxy => ?_⟩
    · have h1 : ‖j ((1 : 𝓞 B.E) : B.E)‖ < 1 := show (1 : 𝓞 B.E) ∈ I by rw [h]; trivial
      simp at h1
    · by_contra h
      push Not at h
      have hx : ¬ ‖j x‖ < 1 := h.1
      have hy : ¬ ‖j y‖ < 1 := h.2
      have hxy' : ‖j ((x * y : 𝓞 B.E) : B.E)‖ < 1 := hxy
      simp only [map_mul, norm_mul] at hxy'
      rw [le_antisymm (hle x) (not_lt.1 hx), le_antisymm (hle y) (not_lt.1 hy), mul_one] at hxy'
      exact lt_irrefl _ hxy'
  refine ⟨⟨I, hI, fun h => ?_⟩, fun x => Iff.rfl, hp⟩
  rw [h, Ideal.mem_bot, Nat.cast_eq_zero] at hp
  exact (Fact.out : B.p.Prime).ne_zero hp

end ArtinGaloisProofs.LevelGaloisStability
