import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Block.SupportDefs
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.DomainFamilies
import Gln.ArtinConjecture.AllFields.Monodromy.Lemmas
set_option autoImplicit false

noncomputable section
namespace ArtinAllFieldsProofs.InducedTowerSupport.Family
open ArtinAllFields.EF ArtinAllFields.EF.An ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc CategoryTheory ArtinAllFields.EF.Sh

theorem isUnit_of_sub_one {R : Type} [CommRing R] [IsLocalRing R] {a : R} (h : ¬IsUnit (a - 1)) : IsUnit a := by
  by_contra ha
  have := IsLocalRing.nonunits_add (a := a) (b := -(a - 1)) ha (fun hu => h (IsUnit.neg_iff _ |>.1 hu))
  have e : a + -(a - 1) = 1 := by ring
  exact this (by rw [e]; exact isUnit_one)

def oneSub (R : Type) [CommRing R] [IsLocalRing R] : Subgroup Rˣ :=
  (Units.map (IsLocalRing.residue R).toMonoidHom).ker

theorem mem_oneSub {R : Type} [CommRing R] [IsLocalRing R] {u : Rˣ} : u ∈ oneSub R ↔ ¬IsUnit ((u : R) - 1) := by
  rw [oneSub, MonoidHom.mem_ker, Units.ext_iff, Units.coe_map, Units.val_one, RingHom.toMonoidHom_eq_coe,
    MonoidHom.coe_coe, ← sub_eq_zero, ← map_one (IsLocalRing.residue R), ← map_sub, IsLocalRing.residue_eq_zero_iff,
    IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]

theorem charpolyRev_map {R R' : Type} [CommRing R] [CommRing R'] [Nontrivial R'] {n : Type} [Fintype n] [DecidableEq n]
    (M : Matrix n n R) (f : R →+* R') : (M.map f).charpolyRev = M.charpolyRev.map f := by
  rw [← Matrix.reverse_charpoly, ← Matrix.reverse_charpoly, Matrix.charpoly_map, Polynomial.reverse, Polynomial.reverse,
    (Matrix.charpoly_monic M).natDegree_map, Polynomial.reflect_map]

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {E : PField p} {B : EveryFieldAutomorphy.Dom E}

def toDec (q : D.K.Prime) (v : EveryFieldAutomorphy.PrimeOutsideSet D) (hv : v.1.1 = q) (g : q.D) : ArtinAllFields.Gal.Dec v.1.1 :=
  ⟨⟨g.1, (Subgroup.mem_inf.1 g.2).2⟩, Subgroup.mem_subgroupOf.2 (hv ▸ (Subgroup.mem_inf.1 g.2).1)⟩

theorem toDec_one (q : D.K.Prime) (v : EveryFieldAutomorphy.PrimeOutsideSet D) (hv : v.1.1 = q) : toDec q v hv 1 = 1 := rfl
theorem toDec_mul (q : D.K.Prime) (v : EveryFieldAutomorphy.PrimeOutsideSet D) (hv : v.1.1 = q) (g h : q.D) :
    toDec q v hv (g * h) = toDec q v hv g * toDec q v hv h := rfl

def clId (K : Subgroup (𝔾 p)) (T : Set (Place p)) : Cl K T →* (K ⧸ clKer K T) where
  toFun x := x
  map_one' := rfl
  map_mul' _ _ := rfl

def psi (δ : EveryFieldAutomorphy.Chars D B) (hδ : EveryFieldAutomorphy.IsChars δ) (i : Fin D.N) (q : D.K.Prime) (v : EveryFieldAutomorphy.PrimeOutsideSet D) (hv : v.1.1 = q) :
    q.D →* Bˣ where
  toFun g := (isUnit_of_sub_one ((hδ v i).2 (toDec q v hv g))).unit
  map_one' := by
    refine Units.ext ?_
    rw [IsUnit.unit_spec, Units.val_one, toDec_one]
    have hm := (hδ v i).1.mul 1 1
    have hu := isUnit_of_sub_one ((hδ v i).2 1)
    rw [mul_one] at hm
    exact hu.mul_left_cancel (hm.symm.trans (mul_one _).symm)
  map_mul' g h := by
    refine Units.ext ?_
    rw [Units.val_mul, IsUnit.unit_spec, IsUnit.unit_spec, IsUnit.unit_spec, toDec_mul]
    exact (hδ v i).1.mul _ _

theorem val_psi (δ : EveryFieldAutomorphy.Chars D B) (hδ : EveryFieldAutomorphy.IsChars δ) (i : Fin D.N) (q : D.K.Prime) (v : EveryFieldAutomorphy.PrimeOutsideSet D) (hv : v.1.1 = q)
    (g : q.D) : ((psi δ hδ i q v hv g : Bˣ) : B) = δ v (toDec q v hv g) i :=
  IsUnit.unit_spec _

variable {S : D.K.Lev}

theorem psi_clKer (δ : EveryFieldAutomorphy.Chars D B) (hδ : EveryFieldAutomorphy.IsChars δ)
    (hrel : ∀ (v : EveryFieldAutomorphy.PrimeOutsideSet D) (g : ArtinAllFields.Gal.Dec v.1.1) i, S.loc v.1.1.place g.1 = 1 → δ v g i = 1)
    (i : Fin D.N) (q : D.K.Prime) (v : EveryFieldAutomorphy.PrimeOutsideSet D) (hv : v.1.1 = q) :
    clKer q.D Set.univ ≤ (psi δ hδ i q v hv).ker := by
  subst hv
  intro x hx
  rw [MonoidHom.mem_ker, ← Units.val_eq_one, val_psi]
  refine hrel v _ i ?_
  show S.loc v.1.1.place (x : 𝔾 p) = 1
  rw [S.loc_place, cl_of_mem x.2]
  convert map_one (S.incl v.1.1)
  exact (QuotientGroup.eq_one_iff x).2 hx

open Classical in
def phi (δ : EveryFieldAutomorphy.Chars D B) (hδ : EveryFieldAutomorphy.IsChars δ)
    (hrel : ∀ (v : EveryFieldAutomorphy.PrimeOutsideSet D) (g : ArtinAllFields.Gal.Dec v.1.1) i, S.loc v.1.1.place g.1 = 1 → δ v g i = 1)
    (i : Fin D.N) (q : D.K.Prime) : q.H →* Bˣ :=
  if h : ∃ v : EveryFieldAutomorphy.PrimeOutsideSet D, v.1.1 = q then
    (QuotientGroup.lift (clKer q.D Set.univ) (psi δ hδ i q h.choose h.choose_spec) (psi_clKer δ hδ hrel i q _ _)).comp
      (clId q.D Set.univ)
  else 1

theorem phi_eq (δ : EveryFieldAutomorphy.Chars D B) (hδ : EveryFieldAutomorphy.IsChars δ)
    (hrel : ∀ (v : EveryFieldAutomorphy.PrimeOutsideSet D) (g : ArtinAllFields.Gal.Dec v.1.1) i, S.loc v.1.1.place g.1 = 1 → δ v g i = 1)
    (i : Fin D.N) (q : D.K.Prime) (v : EveryFieldAutomorphy.PrimeOutsideSet D) (hv : v.1.1 = q) (y : q.D) :
    phi δ hδ hrel i q (toCl q.D Set.univ y) = psi δ hδ i q v hv y := by
  have key : ∀ (w : EveryFieldAutomorphy.PrimeOutsideSet D) (hw : w.1.1 = q) pf,
      ((QuotientGroup.lift (clKer q.D Set.univ) (psi δ hδ i q w hw) pf).comp (clId q.D Set.univ)) (toCl q.D Set.univ y) =
        psi δ hδ i q v hv y := by
    intro w hw pf
    obtain rfl : w = v := Subtype.ext (Subtype.ext (hw.trans hv.symm))
    rfl
  unfold phi
  rw [dif_pos ⟨v, hv⟩]
  exact key _ _ _

theorem phi_one_sub (δ : EveryFieldAutomorphy.Chars D B) (hδ : EveryFieldAutomorphy.IsChars δ)
    (hrel : ∀ (v : EveryFieldAutomorphy.PrimeOutsideSet D) (g : ArtinAllFields.Gal.Dec v.1.1) i, S.loc v.1.1.place g.1 = 1 → δ v g i = 1)
    (i : Fin D.N) (q : D.K.Prime) (x : q.H) : phi δ hδ hrel i q x ∈ oneSub B := by
  obtain ⟨y, rfl⟩ := toCl_surjective q.D Set.univ x
  by_cases hq : ∃ w : EveryFieldAutomorphy.PrimeOutsideSet D, w.1.1 = q
  · obtain ⟨w, hw⟩ := hq
    rw [phi_eq δ hδ hrel i q w hw y, mem_oneSub, val_psi]
    exact (hδ w i).2 _
  · unfold phi
    rw [dif_neg hq]
    exact one_mem _

def dl (δ : EveryFieldAutomorphy.Chars D B) (hδ : EveryFieldAutomorphy.IsChars δ)
    (hrel : ∀ (v : EveryFieldAutomorphy.PrimeOutsideSet D) (g : ArtinAllFields.Gal.Dec v.1.1) i, S.loc v.1.1.place g.1 = 1 → δ v g i = 1)
    (i : Fin D.N) : S.H →* Bˣ :=
  MonoidHom.mk' (fun h => ∏ u : S.primes, phi δ hδ hrel i u.1 (S.proj u h)) fun a b => by
    simp only [map_mul, Finset.prod_mul_distrib]

theorem not_isUnit_familyCharacter_sub_one (δ : EveryFieldAutomorphy.Chars D B) (hδ : EveryFieldAutomorphy.IsChars δ)
    (hrel : ∀ (v : EveryFieldAutomorphy.PrimeOutsideSet D) (g : ArtinAllFields.Gal.Dec v.1.1) i, S.loc v.1.1.place g.1 = 1 → δ v g i = 1)
    (i : Fin D.N) (h : S.H) : ¬IsUnit (((dl δ hδ hrel i h : Bˣ) : B) - 1) := by
  rw [← mem_oneSub]
  simp only [dl, MonoidHom.mk'_apply]
  exact Subgroup.prod_mem _ fun u _ => phi_one_sub δ hδ hrel i u.1 _

theorem dl_apply_loc_eq (δ : EveryFieldAutomorphy.Chars D B) (hδ : EveryFieldAutomorphy.IsChars δ)
    (hrel : ∀ (v : EveryFieldAutomorphy.PrimeOutsideSet D) (g : ArtinAllFields.Gal.Dec v.1.1) i, S.loc v.1.1.place g.1 = 1 → δ v g i = 1)
    (i : Fin D.N) (v : EveryFieldAutomorphy.PrimeOutsideSet D) (g : ArtinAllFields.Gal.Dec v.1.1) :
    ((dl δ hδ hrel i (S.loc v.1.1.place g.1) : Bˣ) : B) = δ v g i := by
  have hm : v.1.1 ∈ S.primes := S.mem_primes.2 (S.isLevel.pPlaces_subset v.1.2)
  have hg : ((g.1 : 𝔾 p)) ∈ v.1.1.D := Subgroup.mem_inf.2 ⟨Subgroup.mem_subgroupOf.1 g.2, g.1.2⟩
  rw [S.loc_place, cl_of_mem hg]
  simp only [dl, MonoidHom.mk'_apply]
  rw [Fintype.prod_eq_single (⟨v.1.1, hm⟩ : S.primes) fun u hu => by
    rw [S.proj_incl_of_ne (fun e => hu (Subtype.ext e)), map_one]]
  rw [S.proj_incl (⟨v.1.1, hm⟩ : S.primes), phi_eq δ hδ hrel i v.1.1 v rfl, val_psi]
  rfl

end ArtinAllFieldsProofs.InducedTowerSupport.Family
