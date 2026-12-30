import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DihedralDescent.PlacesAndFrobenius
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealBaseChange.QuadraticSteps

set_option autoImplicit false
open NumberField IsDedekindDomain Filter IntermediateField
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.DescentsExistUnique
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob)
open ArtinGalois.Fam

variable {B : Base} {D : Datum B} (A : F0 D)

theorem mid_le_F {K : Fld} (hK : A.Mid K) {g : AbsGaloisRat} (hg : g ∈ Gal K) : g ∈ Gal D.F :=
  IntermediateField.fixingSubgroup_antitone (le_trans (le_sup_right : D.F ≤ D.kF) hK.1.1) hg

theorem omega_one : A.ω 1 = 1 := ((A.hMt 1).1 (one_mem _)).2.2

theorem omega_inv {g : AbsGaloisRat} (hg : g ∈ Gal D.F) : A.ω g⁻¹ = A.ω g := by
  have h := A.ωmul g⁻¹ (inv_mem hg) g hg
  rw [inv_mul_cancel, omega_one] at h
  rcases A.ωpm g with e | e <;> rcases A.ωpm g⁻¹ with e' | e' <;> rw [e, e'] at h ⊢ <;> norm_num at h

theorem omega_eq_one_of_mem_gal_Kt {g : AbsGaloisRat} (hg : g ∈ Gal A.TildeCompositumField) : A.ω g = 1 :=
  ((A.hMt g).1 (IntermediateField.fixingSubgroup_antitone (le_sup_right : A.Mt ≤ A.TildeCompositumField) hg)).2.2

theorem tc {K : Fld} [NumberField K] (hK : A.Mid K) : IsTotallyComplex K := by
  have h : B.E ≤ K := le_trans (le_sup_left : B.E ≤ D.kF) hK.1.1
  refine ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.1 fun hw => ?_⟩
  exact InfinitePlace.not_isReal_iff_isComplex.2
    (IsTotallyComplex.isComplex (w.comap (IntermediateField.inclusion h).toRingHom)) (hw.comap _)

def omegaCharacter {K : Fld} (hK : A.Mid K) : Gal K →* ℂˣ where
  toFun g := if A.ω g.1 = 1 then 1 else -1
  map_one' := by simp [omega_one A]
  map_mul' a b := by
    rw [Subgroup.coe_mul, A.ωmul _ (mid_le_F A hK a.2) _ (mid_le_F A hK b.2)]
    rcases A.ωpm a.1 with e | e <;> rcases A.ωpm b.1 with e' | e' <;> simp [e, e']

theorem omegaCharacter_eq_one {K : Fld} (hK : A.Mid K) (g : Gal K) : omegaCharacter A hK g = 1 ↔ A.ω g.1 = 1 := by
  show (if A.ω g.1 = 1 then (1 : ℂˣ) else -1) = 1 ↔ _
  rcases A.ωpm g.1 with e | e
  · simp [e]
  · simp only [e, show ((-1 : ℤ) = 1) ↔ False by decide, if_false, iff_false]
    intro h
    have := congrArg Units.val h
    norm_num at this

theorem ex_quad {K : Fld} [NumberField K] (hK : A.Mid K) {s : AbsGaloisRat} (hs : s ∈ Gal K) (hs1 : A.ω s = -1) :
    ∃ (K' : Fld) (_ : NumberField K'), A.Mid K' ∧ ArtinGalois.Data.CycExt 2 K K' ∧ ∀ g, g ∈ Gal K' ↔ g ∈ Gal K ∧ A.ω g = 1 := by
  let U : Subgroup AbsGaloisRat :=
    { carrier := {g | g ∈ Gal K ∧ A.ω g = 1}
      one_mem' := ⟨one_mem _, omega_one A⟩
      mul_mem' := fun {a b} ha hb => ⟨mul_mem ha.1 hb.1, by
        rw [A.ωmul a (mid_le_F A hK ha.1) b (mid_le_F A hK hb.1), ha.2, hb.2, one_mul]⟩
      inv_mem' := fun {a} ha => ⟨inv_mem ha.1, by rw [omega_inv A (mid_le_F A hK ha.1)]; exact ha.2⟩ }
  have hle : U ≤ Gal K := fun g hg => hg.1
  have hKt : Gal A.TildeCompositumField ≤ U := fun g hg => ⟨IntermediateField.fixingSubgroup_antitone hK.2 hg, omega_eq_one_of_mem_gal_Kt A hg⟩
  have := A.finiteDimensional_Mt
  have fKt : FiniteDimensional ℚ A.TildeCompositumField := IntermediateField.finiteDimensional_sup D.K A.Mt
  have hopen : IsOpen (U : Set AbsGaloisRat) := Subgroup.isOpen_mono hKt (IntermediateField.fixingSubgroup_isOpen A.TildeCompositumField)
  let K' : Fld := IntermediateField.fixedField U
  have hG : Gal K' = U := InfiniteGalois.fixingSubgroup_fixedField ⟨U, Subgroup.isClosed_of_isOpen U hopen⟩
  have h12 : K ≤ K' := (IntermediateField.le_iff_le _ _).2 hle
  have h2 : K' ≤ A.TildeCompositumField := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup A.TildeCompositumField]
    exact IntermediateField.fixedField_le hKt
  have fd : FiniteDimensional ℚ K' := FiniteDimensional.of_injective (IntermediateField.inclusion h2).toLinearMap
    (IntermediateField.inclusion h2).injective
  have nf : NumberField K' := ⟨⟩
  have mem : ∀ g, g ∈ Gal K' ↔ g ∈ Gal K ∧ A.ω g = 1 := fun g => by rw [hG]; rfl
  have fix : ∀ g ∈ U, ∀ x ∈ K', g x = x := fun g hg x hx => (IntermediateField.mem_fixedField_iff _ _).1 hx g hg
  have hrel : (Gal K').relIndex (Gal K) = 2 := by
    rw [hG]
    show (U.subgroupOf (Gal K)).index = 2
    refine Subgroup.index_eq_two_iff.2 ⟨⟨s, hs⟩, fun b => ?_⟩
    simp only [Subgroup.mem_subgroupOf, Subgroup.coe_mul]
    have e : A.ω (b.1 * s) = -A.ω b.1 := by
      rw [A.ωmul _ (mid_le_F A hK b.2) s (mid_le_F A hK hs), hs1, mul_neg_one]
    rcases A.ωpm b.1 with h | h
    · exact Or.inr ⟨⟨b.2, h⟩, fun c => by have := c.2; rw [e, h] at this; norm_num at this⟩
    · exact Or.inl ⟨⟨mul_mem b.2 hs, by rw [e, h]; norm_num⟩, fun c => by have := c.2; rw [h] at this; norm_num at this⟩
  refine ⟨K', nf, ⟨⟨le_trans hK.1.1 h12, ?_⟩, h2⟩, ⟨h12, fd, ?_, ?_, s, hs, ?_⟩, mem⟩
  · obtain ⟨σ, h1, h3, h4⟩ := hK.1.2
    exact ⟨σ, (mem σ).2 ⟨h1, h4⟩, h3, h4⟩
  · rw [← hrel, show (Gal K').relIndex (Gal K) = K.relfinrank K' from (TotallyRealFunctoriality.QuadraticStepLifting.rf h12).symm, mul_comm,
      IntermediateField.finrank_bot_mul_relfinrank h12]
  · intro g hg x hx
    refine (IntermediateField.mem_fixedField_iff _ _).2 fun a ha => ?_
    have hc : g⁻¹ * a * g ∈ U := ⟨mul_mem (mul_mem (inv_mem hg) ha.1) hg, by
      rw [A.ωmul _ (mid_le_F A hK (mul_mem (inv_mem hg) ha.1)) g (mid_le_F A hK hg),
        A.ωmul _ (mid_le_F A hK (inv_mem hg)) a (mid_le_F A hK ha.1), ha.2, omega_inv A (mid_le_F A hK hg)]
      rcases A.ωpm g with e | e <;> simp [e]⟩
    have e : (g⁻¹ * a * g) x = x := fix _ hc x hx
    show a (g x) = g x
    conv_rhs => rw [← e]
    exact (g.apply_symm_apply _).symm
  · intro g hg
    rcases A.ωpm g with e | e
    · exact ⟨0, fun x hx => by rw [fix g ⟨hg, e⟩ x hx, pow_zero]; rfl⟩
    · refine ⟨1, fun x hx => ?_⟩
      rw [pow_one]
      have hh : s⁻¹ * g ∈ U := ⟨mul_mem (inv_mem hs) hg, by
        rw [A.ωmul _ (mid_le_F A hK (inv_mem hs)) g (mid_le_F A hK hg), omega_inv A (mid_le_F A hK hs), hs1, e]; norm_num⟩
      have e2 : (s⁻¹ * g) x = x := fix _ hh x hx
      conv_rhs => rw [← e2]
      exact (s.apply_symm_apply _).symm

end ArtinGaloisProofs.DescentsExistUnique
