import Gln.ArtinConjecture.GaloisFields.Families.FamilyThroughPoint.FiniteOrderCharacters
import Gln.ArtinConjecture.GaloisFields.Families.SimplePoints.UniquePointOfForm
set_option autoImplicit false
open Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.f2_21y
open ArtinGalois.Fam
open DworkFamily.St (Ql)
variable {B : Base} {D : Datum B} {c : Coef B} {H : Type}

theorem over_cls (Z : Cmp D c) (χ : Arith D) (x : Z.A →+* Ql B.p)
    (h : EvSr χ (x.comp (algebraMap (WeightDiamondIwasawaAlgebra D c) Z.A))) : LiesOverCharacter χ (x.comp Z.π) :=
  ⟨_, h, fun s z hz => by simp only [RingHom.comp_apply, Z.compat s z hz]⟩

end ArtinGaloisProofs.f2_21y

theorem ArtinGalois.Fam.denseClassicalOfInputs_holds : ArtinGalois.Fam.DenseClassicalOfInputs := by
  unfold ArtinGalois.Fam.DenseClassicalOfInputs
  intro _ _ _ _ h73 B D c H C hC _ _ χ0 φ0 _ _ _ _ _ Z hA
  obtain ⟨_, hi, hfin, -, x0, -, J, -, ⟨j, hjJ, hj0⟩, hgood, -⟩ := hA
  haveI := hfin
  have hj : j ≠ 0 := fun h => hj0 (by rw [h, map_zero])
  refine ⟨eq_bot_iff.2 fun a ha => ?_, fun χ x hx => ?_⟩
  · rw [Ideal.mem_bot]
    by_contra ha0
    obtain ⟨χ, x, hμ, he, hx⟩ := ArtinGaloisProofs.f2_21y.exists_point Z hi (a * j) (mul_ne_zero ha0 hj)
    rw [map_mul] at hx
    have hg : C.Good (x.comp Z.π) := (hgood _ x).2 ⟨j, hjJ, right_ne_zero_of_mul hx⟩
    have hm := Ideal.mem_sInf.1 ha (I := RingHom.ker x) ⟨χ, x, ⟨hg, hμ, he⟩, rfl⟩
    exact left_ne_zero_of_mul hx hm
  · obtain ⟨hg, hμ, he⟩ := hx
    have ho : ArtinGalois.Fam.LiesOverCharacter χ (x.comp Z.π) := ArtinGaloisProofs.f2_21y.over_cls Z χ x he
    have hs : C.Simple D.β (x.comp Z.π) := hg.2.1.1
    obtain ⟨ha, hb⟩ := h73 B D c H C hC χ (x.comp Z.π) hμ ho hs.2.1
    refine ⟨?_, fun Fs Fs' h h' => ?_⟩
    · obtain ⟨Fs, hl, hev⟩ := hb hg
      exact ⟨Fs, hl, hev.mono fun n hn => ⟨hn.1, hn.2.1⟩⟩
    · obtain ⟨⟨f, hf, hlim⟩, hinv⟩ := h
      obtain ⟨⟨f', hf', hlim'⟩, hinv'⟩ := h'
      have key : ∀ᶠ n in ArtinGalois.Fam.NatHyperfilter₂, f n = f' n :=
        ha hs f f'
          ((hf.and hinv).mono fun n hn => ⟨hn.1.2.1, (hC.form n χ _ (f n) _ hμ hn.1.1 hn.2.1 hn.1.2 rfl).2.1⟩)
          ((hf'.and hinv').mono fun n hn => ⟨hn.1.2.1, (hC.form n χ _ (f' n) _ hμ hn.1.1 hn.2.1 hn.1.2 rfl).2.1⟩)
          hlim hlim'
      filter_upwards [key, hf, hinv, hf', hinv'] with n hn hfn hin hfn' hin' g g' hg1 hg2
      rw [ArtinGalois.Fam.formPointUnique_holds B D c n χ (Fs n) g (f n) hfn.1 hin.1 hg1 hfn.2,
        ArtinGalois.Fam.formPointUnique_holds B D c n χ (Fs' n) g' (f' n) hfn'.1 hin'.1 hg2 hfn'.2, hn]
