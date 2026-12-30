import Gln.ArtinConjecture.GaloisFields.Families.HidaPoints.PointSequences
import Gln.ArtinConjecture.GaloisFields.Families.HidaPoints.SameSatakeParameters
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.IwasawaFiniteOrderFactorization
open ArtinSoluble ArtinSoluble.Z ArtinSoluble.Iwasawa ArtinGalois.Fam Filter
open DworkFamily.St (Ql Gal)

theorem fieldSeq_eq {p : ℕ} [Fact p.Prime] {L : Subgroup (𝔾 p)} {G1 G2 : ℕ → Subgroup GQ} (h1 : IsFieldSeq L G1)
    (h2 : IsFieldSeq L G2) : ∀ᶠ m in (ArtinSoluble.NatHyperfilter : Filter ℕ), G1 m = G2 m := by
  classical
  have key : ∀ {H1 H2 : ℕ → Subgroup GQ}, IsFieldSeq L H1 → IsFieldSeq L H2 →
      ¬ ∀ᶠ m in (ArtinSoluble.NatHyperfilter : Filter ℕ), ∃ s ∈ H1 m, s ∉ H2 m := fun {H1 H2} k1 k2 hc => by
    let s : ℕ → GQ := fun m => if h : ∃ s ∈ H1 m, s ∉ H2 m then h.choose else 1
    have hs1 : ∀ᶠ m in (ArtinSoluble.NatHyperfilter : Filter ℕ), s m ∈ H1 m := Filter.Eventually.of_forall fun m => by
      by_cases h : ∃ s ∈ H1 m, s ∉ H2 m
      · simp only [s, dif_pos h]; exact h.choose_spec.1
      · simp only [s, dif_neg h]; exact (H1 m).one_mem
    have hs2 := (k2 s).1 ((k1 s).2 hs1)
    obtain ⟨m, hm, hm'⟩ := (hs2.and hc).exists
    simp only [s, dif_pos hm'] at hm
    exact hm'.choose_spec.2 hm
  by_contra hne
  have hne' : ∀ᶠ m in (ArtinSoluble.NatHyperfilter : Filter ℕ), G1 m ≠ G2 m := Ultrafilter.eventually_not.2 hne
  have hor : ∀ᶠ m in (ArtinSoluble.NatHyperfilter : Filter ℕ), (∃ s ∈ G1 m, s ∉ G2 m) ∨ ∃ s ∈ G2 m, s ∉ G1 m := hne'.mono fun m hm => by
    by_contra hc
    push Not at hc
    exact hm (le_antisymm (fun s hs => hc.1 s hs) fun s hs => hc.2 s hs)
  rcases Ultrafilter.eventually_or.1 hor with h | h
  · exact key h1 h2 h
  · exact key h2 h1 h

theorem le_of_G' {K K' : DworkFamily.St.Fld} (h : K'.fixingSubgroup ≤ K.fixingSubgroup) : K ≤ K' := by
  have := IntermediateField.fixedField_antitone h
  rwa [InfiniteGalois.fixedField_fixingSubgroup, InfiniteGalois.fixedField_fixingSubgroup] at this

theorem finOrder_of_inj {M N : Type} [Monoid M] [Monoid N] (f : M →* N) (hf : Function.Injective f) {a : M}
    (h : IsOfFinOrder (f a)) : IsOfFinOrder a := by
  obtain ⟨n, hn, e⟩ := (isOfFinOrder_iff_pow_eq_one).1 h
  exact (isOfFinOrder_iff_pow_eq_one).2 ⟨n, hn, hf (by rw [map_pow, e, map_one])⟩

section pt
variable [CanP] {B : Base} {D : Datum B} {c : Coef B} {A : F0 D} {𝔊 : Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ}
  {𝓕 : FamilyThroughAnchor 𝔊 φ0} {b : FiniteOrderDiamondBase D c}

theorem classicalPoint_of {Z : Over b 𝓕.A} {χ : Arith D} {yx : 𝓕.TT →+* Ql B.p} {Fs : ℕ → RamanujanSelberg.G D.K D.N → ℂ}
    (h : 𝓕.Appr χ yx Fs) (y : Z.bar →+* Ql B.p) (hyT : y.comp Z.bT = yx.comp (algebraMap 𝓕.A 𝓕.TT))
    (hyO : ∀ o : b.c'.O, y (Z.bB (algebraMap b.c'.O _ o)) = o) : 𝓕.ZAppr Z χ y Fs := by
  obtain ⟨⟨hg, hμ, hS⟩, hL, hI⟩ := h
  have e1 : y.comp (Z.bT.comp 𝓕.π) = yx.comp 𝓕.πT := by rw [← RingHom.comp_assoc, hyT]; rfl
  have e2 : y.comp (Z.bT.comp (algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.A)) = yx.comp (algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.TT) := by
    rw [← RingHom.comp_assoc, hyT]; rfl
  refine ⟨hyO, ?_, hμ, ?_, ?_, hI⟩
  · rw [e1]; exact hg
  · rw [e2]; exact hS
  · rw [e1]; exact hL
end pt
end ArtinGaloisProofs.IwasawaFiniteOrderFactorization
