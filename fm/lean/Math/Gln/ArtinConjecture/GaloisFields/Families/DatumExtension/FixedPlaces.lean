import Gln.ArtinConjecture.GaloisFields.Families.DatumExtension.ResidueMap
set_option autoImplicit false
open NumberField IsDedekindDomain
open DworkFamily.St (Fld Qb Zb AbsGaloisRat Gal DecompositionGroupAt IsFrob)
open ArtinGalois.Fam (PlaceLiesAbove Lies Base Datum)
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinGaloisProofs.DatumExtensionRelation

section bc
variable {B : Base} (D : Datum B) {F' : Fld} [NumberField F'] [IsTotallyReal F'] (h : D.F ≤ F')
  (hPl : ArtinGaloisProofs.rks_one.Places) (hspl : ∀ i n (P : Ideal Zb), Lies P (D.q i n) → DecompositionGroupAt P ⊓ Gal D.F ≤ Gal F')

def qt' (j : Fin (D.r * dd D F')) (n : ℕ) : RamanujanSelberg.Pl ↥(B.E ⊔ F') :=
  Classical.choose ((exists_completion_image_valuation_eq D h hPl hspl j n).2.2.1 (D.qt (rho D F' j) n) (D.hqt _ n))

theorem qt'_spec (j : Fin (D.r * dd D F')) (n : ℕ) :
    PlaceLiesAbove (qt' D h hPl hspl j n) (q' D h hPl hspl j n) ∧ PlaceLiesAbove (qt' D h hPl hspl j n) (D.qt (rho D F' j) n) :=
  Classical.choose_spec ((exists_completion_image_valuation_eq D h hPl hspl j n).2.2.1 (D.qt (rho D F' j) n) (D.hqt _ n))

def unif' (j : Fin (D.r * dd D F')) (n : ℕ) : (q' D h hPl hspl j n).adicCompletion F' :=
  Classical.choose ((exists_completion_image_valuation_eq D h hPl hspl j n).2.2.2 (D.unif (rho D F' j) n))

theorem unif'_spec (j : Fin (D.r * dd D F')) (n : ℕ) :
    Valued.v (unif' D h hPl hspl j n) = Valued.v (D.unif (rho D F' j) n) ∧
      ∀ e : LocalCorrespondence.Ext (LocalCorrespondence.lf (D.q (rho D F' j) n)) (LocalCorrespondence.lf (q' D h hPl hspl j n)),
        ArtinGalois.Fam.EOv h e → e.f (D.unif (rho D F' j) n) = unif' D h hPl hspl j n :=
  Classical.choose_spec ((exists_completion_image_valuation_eq D h hPl hspl j n).2.2.2 (D.unif (rho D F' j) n))

def res (j : Fin (D.r * dd D F')) (n : ℕ) :
    (𝓞 D.F ⧸ (D.q (rho D F' j) n).asIdeal) ≃+* (𝓞 F' ⧸ (q' D h hPl hspl j n).asIdeal) :=
  RingEquiv.ofBijective (rmap h (extendedPrime_liesOver D h hPl hspl j n)) (rmap_bij h _ (exists_completion_image_valuation_eq D h hPl hspl j n).2.1)

def lg' (j : Fin (D.r * dd D F')) (n : ℕ) :
    (𝓞 F' ⧸ (q' D h hPl hspl j n).asIdeal)ˣ →* Multiplicative (ZMod (B.p ^ n)) :=
  (D.lg (rho D F' j) n).comp (Units.map (res D h hPl hspl j n).symm.toMonoidHom)

theorem lg'_surj (j : Fin (D.r * dd D F')) (n : ℕ) : Function.Surjective (lg' D h hPl hspl j n) := by
  intro z
  obtain ⟨t, rfl⟩ := D.hlg (rho D F' j) n z
  refine ⟨Units.map (res D h hPl hspl j n).toMonoidHom t, ?_⟩
  show D.lg _ n (Units.map _ (Units.map _ t)) = _
  congr 1
  ext
  simp

theorem lg'_eq (j : Fin (D.r * dd D F')) (n : ℕ) (y : 𝓞 D.F) (y' : 𝓞 F')
    (t : (𝓞 D.F ⧸ (D.q (rho D F' j) n).asIdeal)ˣ) (t' : (𝓞 F' ⧸ (q' D h hPl hspl j n).asIdeal)ˣ)
    (hy : ((y' : F') : Qb) = ((y : D.F) : Qb))
    (ht : (t : 𝓞 D.F ⧸ (D.q (rho D F' j) n).asIdeal) = Ideal.Quotient.mk _ y)
    (ht' : (t' : 𝓞 F' ⧸ (q' D h hPl hspl j n).asIdeal) = Ideal.Quotient.mk _ y') :
    lg' D h hPl hspl j n t' = D.lg (rho D F' j) n t := by
  have hy' : y' = mo h y := RingOfIntegers.ext (Subtype.ext hy)
  have e : Units.map (res D h hPl hspl j n).symm.toMonoidHom t' = t := by
    ext
    simp only [Units.coe_map]
    rw [ht', ht]
    show (res D h hPl hspl j n).symm _ = _
    rw [RingEquiv.symm_apply_eq, hy']
    rfl
  show D.lg _ n _ = _
  rw [e]

def S0' (B : Base) (F' : Fld) [NumberField F'] : Finset (RamanujanSelberg.Pl F') :=
  (fin_p F' B.p B.fp.out.ne_zero).toFinset

theorem mem_S0' (v : RamanujanSelberg.Pl F') : v ∈ S0' B F' ↔ (B.p : 𝓞 F') ∈ v.asIdeal := Set.Finite.mem_toFinset _

theorem q'_S (j : Fin (D.r * dd D F')) (n : ℕ) : q' D h hPl hspl j n ∉ S0' B F' := by
  intro hm
  rw [mem_S0'] at hm
  apply D.qS (rho D F' j) n
  apply D.hS0
  rw [asIdeal_eq_comap_of_liesOver h (extendedPrime_liesOver D h hPl hspl j n), Ideal.mem_comap, map_natCast]
  exact hm

def bcD (K' : Fld) [NumberField K'] (hEK : B.E ≤ K') (hFK : F' ≤ K') (hEF : B.E ⊓ F' = ⊥)
    (hK : ∀ P : Ideal Zb, DecompositionGroupAt P ⊓ Gal D.F ≤ Gal D.K → DecompositionGroupAt P ⊓ Gal F' ≤ Gal K') : Datum B where
  F := F'
  K := K'
  hEK := hEK
  hFK := hFK
  hEF := hEF
  kk := D.kk
  hkk := D.hkk.trans (sup_le_sup_left h _)
  vv := D.vv
  hvv := D.hvv
  usesPlaceSet := D.usesPlaceSet
  S0 := S0' B F'
  hS0 := fun v hv => (mem_S0' v).2 hv
  nn := D.nn.map (mo h)
  hnn := by rw [Ne, Ideal.map_eq_bot_iff_of_injective (integerRingMap_injective h)]; exact D.hnn
  r := D.r * dd D F'
  q := q' D h hPl hspl
  hq := q'_inj D h hPl hspl
  qS := q'_S D h hPl hspl
  qt := qt' D h hPl hspl
  hqt := fun j n => (qt'_spec D h hPl hspl j n).1
  q_splitsCompletely := fun j n P hP hu => hK P (D.q_splitsCompletely (rho D F' j) n P hP (lies_of_lies_of_liesOver h ⟨hP, hu⟩ (extendedPrime_liesOver D h hPl hspl j n)).2)
  qnorm := fun j n => by rw [(exists_completion_image_valuation_eq D h hPl hspl j n).1]; exact D.qnorm _ n
  unif := unif' D h hPl hspl
  hunif := fun j n => by rw [(unif'_spec D h hPl hspl j n).1]; exact D.hunif _ n
  lg := lg' D h hPl hspl
  hlg := lg'_surj D h hPl hspl

end bc
end ArtinGaloisProofs.DatumExtensionRelation
