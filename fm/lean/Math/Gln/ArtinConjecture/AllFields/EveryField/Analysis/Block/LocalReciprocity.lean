import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.FixedFieldDefs
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.GlobalReciprocity.ClassFieldTheory
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Stages.LocalReciprocity
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LimitFieldLemmas
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.An.BlockExistence
open _root_.ArtinAllFields.Cx Sh
open ArtinSoluble hiding eps
open ArtinSoluble.Z.K.Ad (val)
variable {p : ℕ} [Fact p.Prime]

section
variable (p) {k : IntermediateField ℚ Qb} [NumberField k]
open GlobalReciprocity.ArtinSymbolMap

theorem eps_sym (_ : NumberField.IsTotallyComplex k) (P) (x : (Af k)ˣ) (h : part {C.Zeta.pl k P} x = x) : eps p .univ ℤ_[p] x = Cheb.padicCyclotomicCharacter₂ p (sym P x).1 := by
  have c : Continuous ((Cheb.padicCyclotomicCharacter₂ p).toMonoidHom.comp k.fixingSubgroup.subtype) := (Cheb.padicCyclotomicCharacter₂ p).continuous.comp continuous_subtype_val
  have := heckeCharacter_part_singleton c P x
  rw [h, heckeCharacter_apply c] at this
  exact (eps_eq_epsQ_artin x).trans this

theorem exists_weil (tc : NumberField.IsTotallyComplex (FieldType₂ k)) {P} {x : (Af (FieldType₂ k))ˣ} (h : part {FieldType₂.under k P} x = x) :
    ∃ g ∈ P.D ⊓ k.fixingSubgroup, IsWeil P g x ∧ eps p .univ ℤ_[p] x = Cheb.padicCyclotomicCharacter₂ p g ∧ WeilDeligneTheory.IsDeg k P.ideal g (WithZero.log (val (FieldType₂.under k P) x.1)) :=
  ⟨_, sym_mem (k := k) P x, ⟨h, sym (k := k) P x, rfl, congrArg Units.val (localReciprocity_symbol (k := k) P x).symm⟩, eps_sym p (k := k) tc P x h, isDeg_sym (k := k) P x⟩
end

variable {E : ImagQuad p} {F : Fld E} (𝔫 : Num F) {v : F.Prime} {P : QPlace}

theorem mem_G {g : 𝔾 p} : g ∈ F.G ↔ toAbsoluteGalois p g ∈ 𝔫.fld.fixingSubgroup := SetLike.ext_iff.1 𝔫.eq g

include 𝔫 in
theorem exists_inducedPlace (B : L.Base p) (h : Gal.Wild v) : ∃ x : GQ, x B.root = B.root ∧ F.prime (.ofQ p (B.toZ.inducedPlace x)) = v := by
  obtain ⟨g, m, e⟩ := B.exists_place h
  refine ⟨_, B.mem_E₀.1 m, .trans (F.prime_eq_iff.2 ⟨(ofAbsGaloisRat p (toAbsoluteGalois p g))⁻¹ * g, (mem_G 𝔫).2 (by rw [map_mul, map_inv, toAbsGaloisRat_ofAbsGaloisRat, inv_mul_cancel]; exact one_mem _), ?_⟩) (F.prime_place v)⟩
  rw [← e, B.place_eq, mul_smul, smul_inv_smul, ← B.toZ.place_mul, one_mul]; rfl

theorem prime_eq {P'} (h : FieldType₂.under 𝔫.fld P = FieldType₂.under 𝔫.fld P') : F.prime (.ofQ p P) = F.prime (.ofQ p P') := by
  have key {g} (m : g ∈ 𝔫.fld.fixingSubgroup) (P) : F.prime (.ofQ p (g • P)) = F.prime (.ofQ p P) :=
    F.prime_eq_iff.2 ⟨ofAbsGaloisRat p g, by rwa [mem_G 𝔫, toAbsGaloisRat_ofAbsGaloisRat], (StageFunctoriality.ofQ_smul ..).symm⟩
  obtain ⟨g, m, rfl⟩ := (C.Zeta.place_eq_iff_exists_smul ..).1 (show C.Zeta.pl 𝔫.fld P = C.Zeta.pl 𝔫.fld P' from h)
  rw [key m]

theorem resDeg_eq (P) : (F.prime (.ofQ p P)).place.resDeg F.G = Z.resDeg 𝔫.fld.fixingSubgroup P := by
  obtain ⟨m, a, b⟩ := ((F.field_const 𝔫.eq).and ((StageFunctoriality.fieldSeq F).resDeg fun _ => P)).exists
  rw [← F.mover_smul, Place.Aux.resDeg_conj (Place.Aux.conj_iff (F.mover_mem _)), ← a]; exact b.symm

theorem exists_sym (S : F.Lev) (e : F.prime (.ofQ p P) = v) {x : (Af 𝔫.K)ˣ} (h : part {𝔫.pl v 0} x = x) (wi : part (wild p 𝔫.K) x = x) :
    ∃ g : Gal.Dec v, 𝔫.toH S x = S.loc v.place g.1 ∧ eps p .univ ℤ_[p] x = F.ε g.1 ∧ (val (𝔫.pl v 0) x.1 = 1 → g.1.1 ∈ v.place.I) ∧
      (val (𝔫.pl v 0) x.1 = WithZero.exp (-1) → v.place.IsFrob F.G g.1) := by
  rw [show 𝔫.pl v 0 = FieldType₂.under 𝔫.fld P from e ▸ 𝔫.gen_const P 0] at h ⊢
  obtain ⟨s, m, w, a, d⟩ := exists_weil p 𝔫.X.totallyComplex h
  obtain ⟨γ, k, e⟩ := F.prime_eq_iff.1 ((F.prime_place v).trans e.symm)
  have D : γ * ofAbsGaloisRat p s * γ⁻¹ ∈ v.place.D := e ▸ Place.conj_mem_D_smul.2 (Place.ofAbsGaloisRat_mem_D_ofQ.2 m.1)
  refine ⟨⟨⟨γ * ofAbsGaloisRat p s * γ⁻¹, (Place.Aux.conj_iff k _).2 (by rw [mem_G 𝔫, toAbsGaloisRat_ofAbsGaloisRat]; exact m.2)⟩, D⟩, ?_⟩
  dsimp only
  rw [← e, S.loc_smul k]
  refine ⟨𝔫.lim_weil S (fun _ => P) (fun _ => s) (fun _ => part (wild p 𝔫.K) x) fun _ => wi.symm ▸ w, a.trans ?_, fun u => ?_, fun u => ?_⟩
  · show _ = ArtinSoluble.eps p (γ * ofAbsGaloisRat p s * γ⁻¹)
    rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm]; exact congrArg (Cheb.padicCyclotomicCharacter₂ p) (toAbsGaloisRat_ofAbsGaloisRat (p := p) s).symm
  · rw [u, WithZero.log_one] at d
    exact Place.conj_mem_I_smul.2 (Place.ofAbsGaloisRat_mem_I_ofQ.2 (WeilDeligneTheory.isDeg_zero.1 d).1)
  · rw [u, WithZero.log_exp] at d
    exact (StageFunctoriality.isFrob_seq (u := fun _ => P) (s := fun _ => s) ((F.field_const 𝔫.eq).mono fun m e => by rw [e]; exact C.Zeta.ArtinReciprocity.isFrob d)).smul k

theorem gal_unr {R : Type} [CommRing R] [Algebra ℤ_[p] R] {S : F.Lev} (δ : S.H →* Rˣ) (a b : ℤ) (z : Rˣ) (c : Gal.Dec v → R)
    (e : ∀ g, c g = (δ (S.loc v.place g.1) ^ a : Rˣ) * algebraMap ℤ_[p] R (F.ε g.1 ^ b : ℤ_[p]ˣ))
    (h : ∀ g : Gal.Dec v, (g.1.1 ∈ v.place.I → c g = 1) ∧ (g.1 = Gal.frob v → c g = z)) (g : Gal.Dec v) (f : v.place.IsFrob F.G g.1) : c g = z := by
  have mul (g k) : c (g * k) = c g * c k := by
    simp only [e, Subgroup.coe_mul, S.loc_mul (w := v.place) (a := g.1) (b := k.1) ⟨g.2, g.1.2⟩ ⟨k.2, k.1.2⟩, MonoidHom.map_mul, mul_zpow, Units.val_mul, RingHom.map_mul]
    exact mul_mul_mul_comm ..
  have fr : v.place.IsFrob F.G (Gal.frob v) :=
    Classical.epsilon_spec (p := fun g : F.G => v.place.IsFrob F.G g) ((Place.exists_isFrob F.K v.place).elim fun g h => ⟨⟨g, h.1⟩, h⟩)
  rw [← mul_inv_cancel_left (⟨Gal.frob v, fr.mem_D⟩ : Gal.Dec v) g, mul, (h (_ * g)).1 (fr.isFrob_iff.1 f).1, mul_one]
  exact (h _).2 rfl

theorem chr_wild {R : Type} [CommRing R] {S : F.Lev} (δ : S.H →* Rˣ) (m) {x} (h : part (wild p 𝔫.K) x = x) : 𝔫.chr δ m x = δ (𝔫.toH S x) := by
  by_cases k : ∃ χ, 𝔫.IsChr δ m χ
  · rw [Num.chr, dif_pos k, ← k.choose_spec.wild x, h]
  · rw [Num.chr, dif_neg k, MonoidHom.comp_apply]

theorem chr_unr {R : Type} [CommRing R] [Algebra ℤ_[p] R] {S : F.Lev} (e : F.prime (.ofQ p P) = v) {w} (hw : 𝔫.pl v 0 = w) (wi : w ∈ wild p 𝔫.K)
    (δ : S.H →* Rˣ) (a b : ℤ) (z : Rˣ) (h : ∀ g : Gal.Dec v,
      let c : R := (δ (S.loc v.place g.1) ^ a : Rˣ) * algebraMap ℤ_[p] R (F.ε g.1 ^ b : ℤ_[p]ˣ)
      (g.1.1 ∈ v.place.I → c = 1) ∧ (g.1 = Gal.frob v → c = z)) (m : ℕ) (x : (Af 𝔫.K)ˣ) (hx : part {w} x = x) :
    let c := 𝔫.chr δ m x ^ a * eps p .univ R x ^ b
    (val w x.val = 1 → c = 1) ∧ (val w x.val = WithZero.exp (-1) → c = z) := by
  replace wi : part (wild p 𝔫.K) x = x := by rw [← hx, part_part, Set.inter_singleton_of_mem wi]
  subst hw
  obtain ⟨g, A, B, i, f⟩ := exists_sym 𝔫 S e hx wi
  have E : (𝔫.chr δ m x ^ a * eps p .univ R x ^ b).val = (δ (S.loc v.place g.1) ^ a : Rˣ) * algebraMap ℤ_[p] R (F.ε g.1 ^ b : ℤ_[p]ˣ) := by
    have {u : Rˣ} {t : ℤ_[p]ˣ} (e : u.1 = algebraMap _ R t.1) : (u ^ b).1 = algebraMap _ R (t ^ b).1 := by
      rw [show u = t.map (algebraMap _ R).toMonoidHom from Units.ext e, ← map_zpow]; rfl
    rw [chr_wild 𝔫 δ m wi, A, Units.val_mul, this (EpsilonCharacter.val_eps (p := p) _ x), B]
  exact ⟨fun u => Units.ext (E.trans ((h g).1 (i u))), fun u => Units.ext (E.trans (gal_unr δ a b z _ (fun _ => rfl) h g (f u)))⟩

end ArtinAllFields.EF.An.BlockExistence
