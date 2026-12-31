import Gln.ArtinConjecture.GaloisFields.Families.DatumExtension.IntegerRingMap
set_option autoImplicit false
open NumberField IsDedekindDomain
open DworkFamily.St (Fld Qb Zb AbsGaloisRat Gal DecompositionGroupAt IsFrob)
open ArtinGalois.Fam (PlaceLiesAbove Lies Base Datum)
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinGaloisProofs.DatumExtensionRelation

theorem asIdeal_eq_comap_of_liesOver {F F' : Fld} (h : F ≤ F') {v' : RamanujanSelberg.Pl F'} {v : RamanujanSelberg.Pl F} (hv : PlaceLiesAbove v' v) :
    v.asIdeal = v'.asIdeal.comap (mo h) := by
  obtain ⟨Q, -, a, b⟩ := hv
  rw [← b, under_eq_comap_integerRingMap h, a]

def rmap {F F' : Fld} (h : F ≤ F') {v' : RamanujanSelberg.Pl F'} {v : RamanujanSelberg.Pl F} (hv : PlaceLiesAbove v' v) :
    (𝓞 F ⧸ v.asIdeal) →+* (𝓞 F' ⧸ v'.asIdeal) :=
  Ideal.quotientMap v'.asIdeal (mo h) (asIdeal_eq_comap_of_liesOver h hv).le

theorem rmap_mk {F F' : Fld} (h : F ≤ F') {v' : RamanujanSelberg.Pl F'} {v : RamanujanSelberg.Pl F} (hv : PlaceLiesAbove v' v) (y : 𝓞 F) :
    rmap h hv (Ideal.Quotient.mk _ y) = Ideal.Quotient.mk _ (mo h y) := rfl

theorem rmap_bij {F F' : Fld} (h : F ≤ F') {v' : RamanujanSelberg.Pl F'} {v : RamanujanSelberg.Pl F} (hv : PlaceLiesAbove v' v)
    (hs : ∀ y' : 𝓞 F', ∃ y : 𝓞 F, y' - mo h y ∈ v'.asIdeal) : Function.Bijective (rmap h hv) := by
  refine ⟨Ideal.quotientMap_injective' (asIdeal_eq_comap_of_liesOver h hv).ge, fun z => ?_⟩
  obtain ⟨y', rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨y, hy⟩ := hs y'
  exact ⟨Ideal.Quotient.mk _ y, by rw [rmap_mk]; exact (Ideal.Quotient.eq.2 hy).symm⟩

theorem card_eq (a b c : ℕ) (ha : 0 < a) (h : c * a = b) : c = b / a := by
  rw [← h, Nat.mul_div_cancel _ ha]

section bc
variable {B : Base} (D : Datum B) {F' : Fld} [NumberField F'] [IsTotallyReal F'] (h : D.F ≤ F')
  (hPl : ArtinGaloisProofs.rks_one.Places) (hspl : ∀ i n (P : Ideal Zb), Lies P (D.q i n) → DecompositionGroupAt P ⊓ Gal D.F ≤ Gal F')

def dd (D : Datum B) (F' : Fld) : ℕ := Module.finrank ℚ F' / Module.finrank ℚ D.F

include h hPl hspl in
theorem card_S (i : Fin D.r) (n : ℕ) : Nat.card {v' : RamanujanSelberg.Pl F' // PlaceLiesAbove v' (D.q i n)} = dd D F' :=
  card_eq _ _ _ Module.finrank_pos (hPl B D.F F' h (D.q i n) (hspl i n)).1

include h hPl hspl in
theorem fin_S (i : Fin D.r) (n : ℕ) : Finite {v' : RamanujanSelberg.Pl F' // PlaceLiesAbove v' (D.q i n)} := by
  apply Nat.finite_of_card_ne_zero
  have h1 := (hPl B D.F F' h (D.q i n) (hspl i n)).1
  intro h0
  rw [h0, zero_mul] at h1
  exact (Module.finrank_pos (R := ℚ) (M := F')).ne' h1.symm

def rho (D : Datum B) (F' : Fld) (j : Fin (D.r * dd D F')) : Fin D.r := (finProdFinEquiv.symm j).1

def eqv (i : Fin D.r) (n : ℕ) : Fin (dd D F') ≃ {v' : RamanujanSelberg.Pl F' // PlaceLiesAbove v' (D.q i n)} :=
  haveI := fin_S D h hPl hspl i n
  (finCongr (card_S D h hPl hspl i n).symm).trans (Finite.equivFin _).symm

def q' (j : Fin (D.r * dd D F')) (n : ℕ) : RamanujanSelberg.Pl F' :=
  (eqv D h hPl hspl (rho D F' j) n (finProdFinEquiv.symm j).2).1

theorem extendedPrime_liesOver (j : Fin (D.r * dd D F')) (n : ℕ) : PlaceLiesAbove (q' D h hPl hspl j n) (D.q (rho D F' j) n) :=
  (eqv D h hPl hspl (rho D F' j) n (finProdFinEquiv.symm j).2).2

theorem q'_eq (i : Fin D.r) (k : Fin (dd D F')) (n : ℕ) :
    q' D h hPl hspl (finProdFinEquiv (i, k)) n = (eqv D h hPl hspl i n k).1 := by
  unfold q' rho
  rw [Equiv.symm_apply_apply]

theorem rho_eq (i : Fin D.r) (k : Fin (dd D F')) : rho D F' (finProdFinEquiv (i, k)) = i := by
  simp only [rho, Equiv.symm_apply_apply]

theorem q'_inj : Function.Injective fun x : Fin (D.r * dd D F') × ℕ => q' D h hPl hspl x.1 x.2 := by
  rintro ⟨j, n⟩ ⟨j', n'⟩ hx
  simp only at hx
  obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective j
  obtain ⟨⟨i', k'⟩, rfl⟩ := finProdFinEquiv.surjective j'
  have o1 := extendedPrime_liesOver D h hPl hspl (finProdFinEquiv (i, k)) n
  have o2 := extendedPrime_liesOver D h hPl hspl (finProdFinEquiv (i', k')) n'
  rw [hx] at o1
  have e1 := liesOver_unique₄ h o1 o2
  rw [rho_eq, rho_eq] at e1
  have e2 := @D.hq (i, n) (i', n') e1
  simp only [Prod.mk.injEq] at e2
  obtain ⟨rfl, rfl⟩ := e2
  rw [q'_eq, q'_eq] at hx
  have := (eqv D h hPl hspl i n).injective (Subtype.ext hx)
  rw [this]

theorem exists_completion_image_valuation_eq (j : Fin (D.r * dd D F')) (n : ℕ) :
    Ideal.absNorm (q' D h hPl hspl j n).asIdeal = Ideal.absNorm (D.q (rho D F' j) n).asIdeal ∧
    (∀ y' : 𝓞 F', ∃ y : 𝓞 D.F, y' - mo h y ∈ (q' D h hPl hspl j n).asIdeal) ∧
    (∀ vt : RamanujanSelberg.Pl ↥(B.E ⊔ D.F), PlaceLiesAbove vt (D.q (rho D F' j) n) →
      ∃ vt' : RamanujanSelberg.Pl ↥(B.E ⊔ F'), PlaceLiesAbove vt' (q' D h hPl hspl j n) ∧ PlaceLiesAbove vt' vt) ∧
    ∀ u : (D.q (rho D F' j) n).adicCompletion D.F, ∃ u' : (q' D h hPl hspl j n).adicCompletion F',
      Valued.v u' = Valued.v u ∧ ∀ e : LocalCorrespondence.Ext (LocalCorrespondence.lf (D.q (rho D F' j) n)) (LocalCorrespondence.lf (q' D h hPl hspl j n)),
        ArtinGalois.Fam.EOv h e → e.f u = u' :=
  (hPl B D.F F' h (D.q (rho D F' j) n) (hspl _ n)).2 (q' D h hPl hspl j n) (extendedPrime_liesOver D h hPl hspl j n)

end bc
end ArtinGaloisProofs.DatumExtensionRelation
