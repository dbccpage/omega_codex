import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.AxisInjectivity.FinitePlaces
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.GaloisReciprocityTransfer
open ArtinGalois.Fam ArtinGalois.Fam.GaloisReciprocityTransfer
open DworkFamily.St (Qb Zb Ql AbsGaloisRat Gal Ine Fld DecompositionGroupAt)
open ArtinGalois.Data (LieOverSamePlace)

theorem eq_one_of_isOfFinOrder_padicInt {p : ℕ} [Fact p.Prime] (x : Multiplicative ℤ_[p]) (h : IsOfFinOrder x) : x = 1 := by
  obtain ⟨m, hm, hx⟩ := h.exists_pow_eq_one
  have e : m • Multiplicative.toAdd x = 0 := by rw [← toAdd_pow, hx, toAdd_one]
  have := (smul_eq_zero.1 e).resolve_left hm.ne'
  rw [← ofAdd_toAdd x, this, ofAdd_zero]

theorem over_smul {p : ℕ} (c : AbsGaloisRat) {P : Ideal Zb} (h : ArtinGalois.Data.Over p P) : ArtinGalois.Data.Over p (c • P) := by
  have := h.1
  refine ⟨max_smul c P, ?_⟩
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem,
    show (c⁻¹ • (p : Zb)) = p from map_natCast (MulSemiringAction.toRingHom AbsGaloisRat Zb c⁻¹) p]
  exact h.2

section unit
variable {B : Base} {D : Datum B} {A : F0 D} (X : CompositeFieldPlaceFacts A) {v0 : RamanujanSelberg.Pl D.F} [NumberField (compositeField A)] [IsCMField (compositeField A)]
include X

theorem unit_id (hconj : ∀ x : compositeField A, ((IsCMField.complexConj (compositeField A) x : compositeField A) : Qb) = A.c0 (x : Qb))
    (eq_zero_of_refineMap_eq_zero_of_cocycle : ∀ (w : RamanujanSelberg.Pl (compositeField A)) (P : Ideal Zb) (hP : P.IsMaximal) (hv : P.under (𝓞 D.F) = v0.asIdeal)
      (hw : P.under (𝓞 (compositeField A)) = w.asIdeal), DecompositionGroupAt P ⊓ Gal D.F ≤ Gal (compositeField A) → ∃ ν, CarriesReciprocity D.F (compositeField A) v0 w ν)
    (hdec : ∀ P : Ideal Zb, ArtinGalois.Data.Over B.p P → DecompositionGroupAt P ⊓ Gal D.F ≤ Gal (compositeField A))
    (hrel : ∀ (v : RamanujanSelberg.Pl D.F) (w w' : RamanujanSelberg.Pl (compositeField A)) (P : Ideal Zb) (σ : AbsGaloisRat), P.IsMaximal →
      P.under (𝓞 D.F) = v.asIdeal → P.under (𝓞 (compositeField A)) = w.asIdeal → DecompositionGroupAt P ⊓ Gal D.F ≤ Gal (compositeField A) →
      σ ∈ Gal D.F → (∀ x ∈ compositeField A, σ x ∈ compositeField A) → (σ • P).under (𝓞 (compositeField A)) = w'.asIdeal →
      ∀ ν ν', CarriesReciprocity D.F (compositeField A) v w ν → CarriesReciprocity D.F (compositeField A) v w' ν' →
      ∀ u u' : (𝓞 (compositeField A))ˣ, ((u' : compositeField A) : Qb) = σ⁻¹ ((u : compositeField A) : Qb) → ν' (gU w' u) = ν (gU w u'))
    (S : Finset (RamanujanSelberg.Pl (compositeField A))) (hS : ∀ w, w ∈ S ↔ w ∈ S0 A v0 ∪ S1 A v0)
    (l : (v0.adicCompletionIntegers D.F)ˣ →* Multiplicative ℤ_[B.p]) (u : (𝓞 (compositeField A))ˣ) :
    ∏ w ∈ S, chi A v0 l w (gU w u) = 1 := by
  have hci : A.c0⁻¹ = A.c0 := inv_eq_of_mul_eq_one_right X.cc
  set u' := IsCMField.unitsComplexConj (compositeField A) u with hu'def
  have hu' : ((u' : compositeField A) : Qb) = A.c0⁻¹ ((u : compositeField A) : Qb) := by
    rw [hci, ← hconj]; rfl
  rw [← Finset.prod_filter_mul_prod_filter_not S (· ∈ S0 A v0)]
  set T0 := S.filter (· ∈ S0 A v0) with hT0
  set T1 := S.filter (· ∉ S0 A v0) with hT1
  have c0' : ∀ w ∈ T0, chi A v0 l w (gU w u) = l (nu A v0 w (gU w u)) := fun w hw => by
    rw [chi, if_pos (Finset.mem_filter.1 hw).2]; rfl
  have c1' : ∀ w ∈ T1, chi A v0 l w (gU w u) = (l (nu A v0 w (gU w u)))⁻¹ := fun w hw => by
    have h1 := Finset.mem_filter.1 hw
    have h2 : w ∈ S1 A v0 := ((hS w).1 h1.1).resolve_left h1.2
    rw [chi, if_neg h1.2, if_pos h2]; rfl
  rw [Finset.prod_congr rfl c0', Finset.prod_congr rfl c1']
  have hP0 : ∀ w ∈ T0, ∃ P, IsSmallPrimeOver A v0 P ∧ P.under (𝓞 (compositeField A)) = w.asIdeal := fun w hw => (Finset.mem_filter.1 hw).2
  choose Pw hPw using hP0
  have hmax : ∀ w (hw : w ∈ T0), (A.c0 • Pw w hw).IsMaximal := fun w hw => @max_smul _ _ (hPw w hw).1.1
  let iw : ∀ w ∈ T0, RamanujanSelberg.Pl (compositeField A) := fun w hw => @pl _ _ (A.c0 • Pw w hw) (hmax w hw)
  have key : ∏ w ∈ T0, (l (nu A v0 w (gU w u')))⁻¹ = ∏ w ∈ T1, (l (nu A v0 w (gU w u)))⁻¹ := by
    refine Finset.prod_bij iw (fun w hw => ?_) (fun a1 h1 a2 h2 e => ?_) (fun b hb => ?_) (fun a ha => ?_)
    · have hS1 : iw w hw ∈ S1 A v0 := ⟨Pw w hw, (hPw w hw).1, rfl⟩
      exact Finset.mem_filter.2 ⟨(hS _).2 (Or.inr hS1), fun h0 => disj X h0 hS1⟩
    · have e1 : (A.c0 • Pw a1 h1).under (𝓞 (compositeField A)) = (A.c0 • Pw a2 h2).under (𝓞 (compositeField A)) := congrArg (·.asIdeal) e
      have e2 := under_eq_smul _ A.c0 X.ck X.ck' e1
      rw [smul_smul_inv _ X.cc, smul_smul_inv _ X.cc] at e2
      exact HeightOneSpectrum.ext ((hPw a1 h1).2.symm.trans (e2.trans (hPw a2 h2).2))
    · have hb' := Finset.mem_filter.1 hb
      obtain ⟨P', hsm, hb2⟩ := ((hS b).1 hb'.1).resolve_left hb'.2
      have := hsm.1
      have ha0 : pl (compositeField A) P' ∈ S0 A v0 := ⟨P', hsm, rfl⟩
      have ha : pl (compositeField A) P' ∈ T0 := Finset.mem_filter.2 ⟨(hS _).2 (Or.inl ha0), ha0⟩
      refine ⟨pl (compositeField A) P', ha, HeightOneSpectrum.ext ?_⟩
      show (A.c0 • Pw _ ha).under (𝓞 (compositeField A)) = b.asIdeal
      rw [← hb2]
      exact under_eq_smul _ A.c0 X.ck X.ck' ((hPw _ ha).2.trans rfl)
    · obtain ⟨⟨hP, hs, hv⟩, hw⟩ := hPw a ha
      have hd := hdec _ (X.sp _ hP hs)
      have hcv : (A.c0 • Pw a ha).under (𝓞 D.F) = v0.asIdeal := (smul_same' (cGal X) _).trans hv
      have hd' := hdec _ (over_smul A.c0 (X.sp _ hP hs))
      have n1 := carriesReciprocity_nu_of_exists A (eq_zero_of_refineMap_eq_zero_of_cocycle a _ hP hv hw hd)
      have n2 := carriesReciprocity_nu_of_exists A (eq_zero_of_refineMap_eq_zero_of_cocycle (iw a ha) _ (hmax a ha) hcv rfl hd')
      rw [hrel v0 a (iw a ha) _ A.c0 hP hv hw hd (cGal X) X.ck rfl _ _ n1 n2 u u' hu']
  rw [← key, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun w _ => ?_
  rw [← map_inv, ← map_mul, ← map_inv, ← map_mul, ← map_inv, ← map_mul]
  apply eq_one_of_isOfFinOrder_padicInt
  refine (l.comp ((nu A v0 w).comp (gU w))).isOfFinOrder ?_
  have : u * u'⁻¹ = ((IsCMField.unitsMulComplexConjInv (compositeField A) u : NumberField.Units.torsion (compositeField A)) : (𝓞 (compositeField A))ˣ) := rfl
  rw [this]
  exact (CommGroup.mem_torsion _).1 (IsCMField.unitsMulComplexConjInv (compositeField A) u).2
end unit

end ArtinGaloisProofs.GaloisReciprocityTransfer
