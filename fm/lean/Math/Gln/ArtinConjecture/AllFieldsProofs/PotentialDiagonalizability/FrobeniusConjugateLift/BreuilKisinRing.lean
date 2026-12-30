import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.Main
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.Filtrations
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.Defs
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.DworkArgument
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.DiagonalPoint
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.TiltNorm
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.AinfCompleteness
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.AinfWithCoefficients
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.SpecialFibre
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.FrobeniusConjugateBasisChange
open PadicHodge
open scoped TensorProduct
variable {p : ℕ} [Fact p.Prime]

theorem exists_subring_eq_breuilKisinRing {K : PadicCoeffField p} {u : Fl p} (hu : BreuilKisin.Un K u) :
    ∃ S : Subring (Ainf p), (S : Set (Ainf p)) = Sfr K u := by
  obtain ⟨S, hS⟩ := (BreuilKisin.sf' p K u hu).ring 1 one_pos
  exact ⟨S, by rw [hS, pow_one]⟩

theorem breuilKisinCoeffSubmodule_mul {K E : PadicCoeffField p} {u : Fl p} (hu : BreuilKisin.Un K u) {r s : IntegersTensorAinf E} (hr : r ∈ BreuilKisinCoeffSubmodule K E u)
    (hs : s ∈ BreuilKisinCoeffSubmodule K E u) : r * s ∈ BreuilKisinCoeffSubmodule K E u := by
  obtain ⟨S, hS⟩ := exists_subring_eq_breuilKisinRing hu
  rw [← BreuilKisin.E.SO_eq S hS] at hr hs ⊢
  exact (Subalgebra.mem_toSubmodule _).2
    (mul_mem ((Subalgebra.mem_toSubmodule _).1 hr) ((Subalgebra.mem_toSubmodule _).1 hs))

theorem breuilKisinCoeffSubmodule_one {K E : PadicCoeffField p} {u : Fl p} (hu : BreuilKisin.Un K u) : (1 : IntegersTensorAinf E) ∈ BreuilKisinCoeffSubmodule K E u := by
  obtain ⟨S, hS⟩ := exists_subring_eq_breuilKisinRing hu
  rw [← BreuilKisin.E.SO_eq S hS]
  exact (Subalgebra.mem_toSubmodule _).2 (one_mem _)

theorem breuilKisinCoeffSubmodule_phi {K E : PadicCoeffField p} {u : Fl p} (hu : BreuilKisin.Un K u) {r : IntegersTensorAinf E} (hr : r ∈ BreuilKisinCoeffSubmodule K E u) :
    coeffTensorMap (OE E) φA r ∈ BreuilKisinCoeffSubmodule K E u :=
  BreuilKisin.E.cmap_mem_breuilKisinCoeffSubmodule φA (fun _ ha =>
    (BreuilKisin.sf' p K u hu).phi.2.1 ((BreuilKisin.sf' p K u hu).phi.1.mapsTo ha)) hr

theorem constantTerm_mem_wittSubring {K : PadicCoeffField p} {u : Fl p} (hu1 : nF u < 1) {x : Ainf p} (hx : x ∈ Sfr K u) :
    piA p x ∈ WittResidueFieldSet K := by
  obtain ⟨a, h1, h2⟩ := hx
  obtain ⟨c, hc⟩ := h2 1
  simp only [pow_one, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one] at hc
  have e : piA p x = a 0 := by
    rw [eq_add_of_sub_eq hc, map_add, map_mul, ainfProj_teichmuller_eq_zero fl1 hu1, zero_mul, zero_add]
    exact WittVector.ext fun i => by
      obtain ⟨f, f1, f2⟩ := (h1 0 i).1
      exact (fl1.pi0_fix _ f f1 f2).1
  rw [e]; exact h1 0

theorem breuilKisinCoeffSubmodule_pi_fix {K E : PadicCoeffField p} {u : Fl p} (hu1 : nF u < 1) {r : IntegersTensorAinf E} (hr : r ∈ BreuilKisinCoeffSubmodule K E u)
    {g : Γ p} (hg : g ∈ K.fixingSubgroup) :
    coeffTensorMap (OE E) (σA g) (coeffTensorMap (OE E) (piA p) r) = coeffTensorMap (OE E) (piA p) r := by
  induction hr using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    have hw := constantTerm_mem_wittSubring hu1 ha
    have : σA g (piA p a) = piA p a := WittVector.ext fun i => (hw i).2 g hg
    simp [coeffTensorMap, this]
  | zero => simp
  | add a b _ _ ha hb => simp only [map_add, ha, hb]
  | smul o a _ ha => simp only [map_smul, ha]

theorem galois_fixes_constantTerm {K E : PadicCoeffField p} {u : Fl p} (hu1 : nF u < 1) {A : Type} [CommRing A] [Algebra ℤ_[p] A]
    (o : OE E →ₐ[ℤ_[p]] A) {r : IntegersTensorAinf E} (hr : r ∈ BreuilKisinCoeffSubmodule K E u) {g : Γ p} (hg : g ∈ K.fixingSubgroup) :
    (mσ A g).R ((mπ p A).R (toR o r)) = (mπ p A).R (toR o r) := by
  have e1 : (mπ p A).R (toR o r) = toR o (coeffTensorMap (OE E) (piA p) r) := by
    rw [mπ_eq ai]; exact O.morphism_tensorAinfMap o _ (fun _ => rfl) r
  rw [e1, O.morphism_tensorAinfMap o _ (fun _ => rfl)]
  exact congrArg _ (breuilKisinCoeffSubmodule_pi_fix hu1 hr hg)

theorem c0_fix {K E : PadicCoeffField p} {u : Fl p} (hu1 : nF u < 1) {A : Type} [CommRing A] [Algebra ℤ_[p] A]
    (o : OE E →ₐ[ℤ_[p]] A) {r : IntegersTensorAinf E} (hr : r ∈ BreuilKisinCoeffSubmodule K E u) {g : Γ p} (hg : g ∈ K.fixingSubgroup) :
    (mσ A g).B ((rB p A).comp ((mφ p A).R.comp (mπ p A).R) (toR o r)) =
      (rB p A).comp ((mφ p A).R.comp (mπ p A).R) (toR o r) := by
  simp only [RingHom.comp_apply]
  rw [Mor.morphism_map_toBmax, σR_φR, galois_fixes_constantTerm hu1 o hr hg]

end ArtinAllFieldsProofs.FrobeniusConjugateBasisChange
