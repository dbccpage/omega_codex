import Gln.ArtinConjecture.GaloisFields.Families.GoodLocus.IdempotentConstant
import Gln.ArtinConjecture.GaloisFields.Families.GoodLocus.Density
set_option autoImplicit false
open NumberField Filter Matrix Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.f7_74
open ArtinGalois.Fam
open DworkFamily.St (Ql AbsGaloisRat Gal)
variable {B : Base} {D : Datum B} {c : Coef B} {H : Type} {C : Cx D c H}

theorem not_inE_iff_exists_ne_zero {L : Type} [Field L] (y : bT D c →+* L) : ¬ C.InE y ↔ ∃ a ∈ C.EisensteinClosureIdeal, y a ≠ 0 := by
  rw [Cx.InE, ← PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure, PrimeSpectrum.mem_zeroLocus, Set.not_subset]
  rfl

theorem goodJ_iff_good {L : Type} [Field L] (y : bT D c →+* L) : C.IsUnobstructedOutside C.EisensteinClosureIdeal y ↔ C.Good y := by
  rw [Cx.IsUnobstructedOutside, Cx.Good, not_inE_iff_exists_ne_zero]

end ArtinGaloisProofs.f7_74

namespace ArtinGalois.Fam
open ArtinGaloisProofs.f7_74
open DworkFamily.St (Ql AbsGaloisRat Gal)

theorem goodPointFamilyImplication_holds : ArtinGalois.Fam.GoodPointFamilyImplication := by
  unfold ArtinGalois.Fam.GoodPointFamilyImplication
  intro h62 h64 h71 _ B D c H C hC _ hgal n b hn hb
  obtain ⟨h1, h2⟩ := h71 B D c H C hC
  obtain ⟨hcomp, hfam⟩ := h64 B D c H C hC C.EisensteinClosureIdeal b
  refine ⟨fun χ φ f y' hμ hform hsph hinv hev hnE hy' => hcomp (Ql B.p) y' ?_, fun Z => ?_⟩
  · rw [hy', goodJ_iff_good]
    exact ⟨charZero_of_injective_algebraMap (algebraMap ℚ_[B.p] (Ql B.p)).injective,
      (h1 n χ φ f hμ hform hsph hev).2 hgal hinv, hnE⟩
  obtain ⟨-, hinj, hfin, ⟨J', hJ', -⟩, -⟩ := hfam Z
  have hgood : ∀ (L : Type) [Field L] (y : Z.Z →+* L),
      C.Good ((y.comp Z.π).comp b.incl) ↔ ∃ a ∈ J', y a ≠ 0 := fun L _ y => (goodJ_iff_good _).symm.trans (hJ' L y)
  obtain ⟨a₀, ha₀, ha₀0⟩ : ∃ a ∈ J', a ≠ 0 := by
    obtain ⟨L, _, y, hy⟩ := Z.good
    obtain ⟨a, ha, hya⟩ := (hJ' L y).1 hy
    exact ⟨a, ha, fun h => hya (by rw [h, map_zero])⟩
  refine ⟨?_, fun χ y hμ habove hg => ?_, fun w hw => ?_⟩
  · refine eq_bot_iff.2 fun z hz => Ideal.mem_bot.2 ?_
    by_contra hz0
    obtain ⟨χ, y, hμ, habove, hy⟩ := exists_point hb Z hinj hfin (mul_ne_zero hz0 ha₀0)
    rw [map_mul, mul_ne_zero_iff] at hy
    exact hy.1 (RingHom.mem_ker.1 (Submodule.mem_sInf.1 hz (RingHom.ker y)
      ⟨χ, y, hμ, habove, (hgood _ y).2 ⟨a₀, ha₀, hy.2⟩, rfl⟩))
  · obtain ⟨f, hf, hev⟩ := habove
    obtain ⟨φ, hform, hsph, hinv, hF⟩ := h2 n χ f hn (level_of_evS hn hev) hμ hev (hf ▸ hg)
    exact ⟨φ, f, hform, hsph, hinv, hF, hf⟩
  · obtain ⟨h, k, hh, hbern⟩ := hC.bernK w hw
    have hGd : Gd C (Z.π.comp b.incl) J' := fun L _ y hy => by
      obtain ⟨hc, hu, -⟩ := (hgood L y).2 hy
      exact ⟨hc, hu.1⟩
    have key : ∀ χ φ f (y : Z.Z →+* Ql B.p), IsOfFinOrder χ.μ → IsForm n χ φ → ArtinGalois.Aut.Sph φ → EvF n χ φ f →
        C.Good ((y.comp Z.π).comp b.incl) → (y.comp Z.π).comp b.incl = f.comp (prT D c n) →
        (UnrAt w φ ↔ Pred C h D.β ((algebraMap Z.Z (⊥ : Ideal Z.Z).ResidueField).comp (Z.π.comp b.incl))) := by
      intro χ φ f y hμ hform hsph hev hg heq
      rw [← pred_const (Z.π.comp b.incl) J' h62 hC hGd hh y ((hgood _ y).1 hg)]
      exact (hbern n χ φ f _ hμ hform hsph hev heq).symm
    rintro ⟨χ, φ, f, y, hμ, hform, hsph, hev, hg, heq, hur⟩ χ' φ' f' y' hμ' hform' hsph' hev' hg' heq'
    exact (key χ' φ' f' y' hμ' hform' hsph' hev' hg' heq').2 ((key χ φ f y hμ hform hsph hev hg heq).1 hur)

end ArtinGalois.Fam
end
