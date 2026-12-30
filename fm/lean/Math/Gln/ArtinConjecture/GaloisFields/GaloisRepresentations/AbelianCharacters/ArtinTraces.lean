import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.AbelianCharacters.RegularRepresentation
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.RanksAndTraces.Main
set_option autoImplicit false
open NumberField
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
namespace ArtinGaloisProofs.CyclicStepCharacters
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.BaseChangeIntermediate
open LocalCorrespondence (lf WD)
open DworkFamily.St (Fld AbsGaloisRat Qb)

theorem tr_of_artin {F : Fld} [NumberField F] {n : ℕ} {ρ : AbsGaloisRat → GL (Fin n) ℂ} {A : Fam F} (hA : OfArtin F ρ A)
    (v : RamanujanSelberg.Pl F) (a : (lf v).W) : ∃ g ∈ F.fixingSubgroup, (A.fin v).tr a = (ρ g).val.trace := by
  obtain ⟨i, hi⟩ := ArtinGaloisProofs.e_ranks.ext_emb F ((algebraMap (lf v).K (lf v).Kb).comp (algebraMap F (lf v).K))
  have hov : RegularReciprocity.St.Over v i := hi
  obtain ⟨g, hg⟩ := ArtinGaloisProofs.e_ranks.img i a.1.1.toRingEquiv
  have him : RegularReciprocity.St.IsWeilGroupImage i a g := hg
  exact ⟨g, img_gal hov him, (hA.2.1 v i hov).2 a g him⟩

theorem deg_pow {x : LocalCorrespondence.LF} (Φ : x.W) (m : ℕ) : LocalCorrespondence.LF.deg (Φ ^ m) = m * LocalCorrespondence.LF.deg Φ := by
  unfold LocalCorrespondence.LF.deg
  simp [toAdd_pow]

theorem dat_of (hL : LocalCorrespondence.LLC) {F : Type} [Field F] [NumberField F] {φ : Fam F} {a : Dat F} (h : HasDat φ a)
    (P : ℂ → Prop) (hP : ∀ v w, P ((φ.fin v).tr w)) : ∀ᶠ v in Filter.cofinite, ∀ m, 0 < m → P (a v m) := by
  filter_upwards [h] with v hv m hm
  obtain ⟨Φ, hΦ⟩ := (hL.2.1.1 (lf v)).2.2
  rw [← hv (Φ ^ m) m (by rw [deg_pow, hΦ]; ring) hm]
  exact hP v _

theorem trace_property_transfer (hL : LocalCorrespondence.LLC) {A B : Type} [Field A] [NumberField A] [Field B] [NumberField B] [Algebra A B]
    {φ : Fam A} {φ' : Fam B} (h : IsFamilyRestriction φ φ') (P : ℂ → Prop) (hP : ∀ v a, P ((φ.fin v).tr a)) (w : RamanujanSelberg.Pl B)
    (b : (lf w).W) : P ((φ'.fin w).tr b) := by
  obtain ⟨e, he⟩ := hL.2.1.2.2 A B w
  obtain ⟨a, ha, -⟩ := hL.2.1.2.1 _ _ e b
  rw [h.1 w e he b a ha]
  exact hP _ a

theorem sameSemisimplification_symm {F : Type} [Field F] [NumberField F] {φ ψ : Fam F} (h : SameSemisimplification φ ψ) : SameSemisimplification ψ φ :=
  ⟨fun v => (h.1 v).symm, h.2.1.symm, h.2.2.symm⟩

theorem sameSemisimplification_trans {F : Type} [Field F] [NumberField F] {φ ψ η : Fam F} (h : SameSemisimplification φ ψ) (h' : SameSemisimplification ψ η) : SameSemisimplification φ η :=
  ⟨fun v => (h.1 v).trans (h'.1 v), h.2.1.trans h'.2.1, h.2.2.trans h'.2.2⟩

def triv : AbsGaloisRat → GL (Fin 1) ℂ := fun _ => 1

theorem triv_artin (F : Fld) : ArtinRep F triv := ⟨fun _ _ _ _ => (mul_one _).symm, continuousOn_const⟩

theorem triv_tr (g : AbsGaloisRat) : (triv g).val.trace = 1 := by simp [triv]

end ArtinGaloisProofs.CyclicStepCharacters
