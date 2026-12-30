import Gln.ArtinConjecture.GaloisFields.Assembly.PrimeRankTowers.GammaData
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.GrunwaldPrimeDegree
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.g1true
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.PW

variable {k : Fld} [NumberField k] [IsCMField k]

theorem isConjugatePlace_cv (w : RamanujanSelberg.Pl k) : UnitaryTraceFormula.IsConjugatePlace w (AutomorphicTensorProduct.cv w) := by
  intro x y h
  rw [AutomorphicTensorProduct.cv, AutomorphicTensorProduct.mem_below]
  have hy : RingOfIntegers.mapRingHom (IsCMField.complexConj k).toRingEquiv.toRingHom y = x := by
    apply RingOfIntegers.ext
    show IsCMField.complexConj k (y : k) = (x : k)
    rw [h, IsCMField.complexConj_apply_apply]
  rw [hy]

theorem conjPl_eq {v v' : RamanujanSelberg.Pl k} (h : UnitaryTraceFormula.IsConjugatePlace v v') : v' = AutomorphicTensorProduct.cv v := by
  refine HeightOneSpectrum.ext (Ideal.ext fun y => ?_)
  rw [AutomorphicTensorProduct.cv, AutomorphicTensorProduct.mem_below]
  exact (h _ y (IsCMField.complexConj_apply_apply k (y : k)).symm).symm

theorem conjOf_eq (w : RamanujanSelberg.Pl k) : conjOf w = AutomorphicTensorProduct.cv w := by
  have h : ∃ w', UnitaryTraceFormula.IsConjugatePlace w w' := ⟨_, isConjugatePlace_cv w⟩
  rw [conjOf, dif_pos h]
  exact conjPl_eq h.choose_spec

theorem conjOf_conjOf (w : RamanujanSelberg.Pl k) : conjOf (conjOf w) = w := by
  rw [conjOf_eq, conjOf_eq, AutomorphicTensorProduct.conjPlace_conjPlace₂]

theorem absNorm_conjOf (w : RamanujanSelberg.Pl k) : Ideal.absNorm (conjOf w).asIdeal = Ideal.absNorm w.asIdeal := by
  let f := RingOfIntegers.mapRingHom (IsCMField.complexConj k).toRingEquiv.toRingHom
  have hs : Function.Surjective f := fun y => ⟨f y, by
    apply RingOfIntegers.ext
    exact IsCMField.complexConj_apply_apply k (y : k)⟩
  rw [conjOf_eq, AutomorphicTensorProduct.conjPlace_asIdeal_eq_comap, Ideal.absNorm_apply, Submodule.cardQuot_apply, Ideal.absNorm_apply,
    Submodule.cardQuot_apply]
  exact Nat.card_eq_of_bijective _ ⟨Ideal.quotientMap_injective (I := w.asIdeal) (f := f),
    Ideal.quotientMap_surjective (H := le_refl _) hs⟩

theorem chosen_or (w : RamanujanSelberg.Pl k) : Chosen w ∨ Chosen (conjOf w) := by
  by_contra h
  simp only [Chosen, not_or, not_not, conjOf_conjOf] at h
  exact asymm h.1 h.2

theorem conjOf_of_chosen {w : RamanujanSelberg.Pl k} (h : Chosen w) (h' : Chosen (conjOf w)) : conjOf w = w := by
  simp only [Chosen, conjOf_conjOf] at h h'
  rcases trichotomous_of WellOrderingRel (conjOf w) w with h1 | h1 | h1
  · exact absurd h1 h
  · exact h1
  · exact absurd h1 h'

def toPlaceNat (p : (places k).P) : RamanujanSelberg.Pl k × ℕ := (wOf p, ArtinGalois.AW.Places.deg p - 1)

theorem toPlaceNat_bij : Function.Bijective (toPlaceNat (k := k)) := by
  constructor
  · rintro ⟨⟨v, b, m⟩, hb⟩ ⟨⟨v', b', m'⟩, hb'⟩ h
    simp only [toPlaceNat, Prod.mk.injEq, ArtinGalois.AW.Places.deg] at h
    obtain ⟨hw, hm⟩ := h
    have em : m = m' := by
      apply PNat.coe_injective
      have h1 := m.pos; have h2 := m'.pos
      omega
    subst em
    cases b <;> cases b' <;> simp only [wOf, Bool.false_eq_true, if_true, if_false] at hw
    · obtain rfl : v = v' := Subtype.ext hw
      rfl
    · exact absurd (conjOf_of_chosen v'.2 (hw ▸ v.2)) (hb' rfl)
    · exact absurd (conjOf_of_chosen v.2 (hw.symm ▸ v'.2)) (hb rfl)
    · obtain rfl : v = v' := Subtype.ext (by
        have := congrArg conjOf hw
        rwa [conjOf_conjOf, conjOf_conjOf] at this)
      rfl
  · rintro ⟨w, j⟩
    by_cases hc : Chosen w
    · exact ⟨⟨(⟨w, hc⟩, false, ⟨j + 1, Nat.succ_pos j⟩), fun h => absurd h Bool.false_ne_true⟩,
        Prod.ext rfl (Nat.add_sub_cancel j 1)⟩
    · have hc' := (chosen_or w).resolve_left hc
      refine ⟨⟨(⟨conjOf w, hc'⟩, true, ⟨j + 1, Nat.succ_pos j⟩), fun _ e => hc ?_⟩,
        Prod.ext (conjOf_conjOf w) (Nat.add_sub_cancel j 1)⟩
      rw [conjOf_conjOf] at e
      exact e.symm ▸ hc'

theorem conjOf_mem_iff (Tw : Tower2 k) (w : RamanujanSelberg.Pl k) : conjOf w ∈ Tw.S ↔ w ∈ Tw.S := by
  have key : ∀ w, w ∈ Tw.S → conjOf w ∈ Tw.S := by
    intro w hw
    rw [conjOf_eq]
    rcases Finset.mem_union.1 hw with h | h
    · exact Finset.mem_union_left _ ((Tw.splitD w h).2 _ (isConjugatePlace_cv w))
    · exact Finset.mem_union_right _ ((Tw.splitF w h).2 _ (isConjugatePlace_cv w))
  exact ⟨fun h => conjOf_conjOf w ▸ key _ h, key w⟩

theorem wOf_mem_iff (Tw : Tower2 k) (p : (places k).P) :
    ArtinGalois.AW.Places.pl p ∈ PlacesOfRealSubfield Tw ↔ wOf p ∈ Tw.S := by
  simp only [PlacesOfRealSubfield, ArtinGalois.AW.Places.pl, wOf]
  split_ifs
  · exact Finset.mem_subtype.trans (conjOf_mem_iff Tw _).symm
  · exact Finset.mem_subtype

theorem absNorm_wOf (p : (places k).P) :
    ArtinGalois.AW.Places.nm p = Ideal.absNorm (wOf p).asIdeal ^ ArtinGalois.AW.Places.deg p := by
  simp only [ArtinGalois.AW.Places.nm, ArtinGalois.AW.Places.pl, wOf]
  split_ifs
  · rw [absNorm_conjOf]; rfl
  · rfl

theorem tsum_pairs (Tw : Tower2 k) (f : {w : RamanujanSelberg.Pl k // w ∉ Tw.S} × ℕ → ℂ) :
    ∑' p, f p = ∑' p : (places k).P, if h : wOf p ∈ Tw.S then 0 else f (⟨wOf p, h⟩, ArtinGalois.AW.Places.deg p - 1) := by
  let F : RamanujanSelberg.Pl k × ℕ → ℂ := fun q => if h : q.1 ∈ Tw.S then 0 else f (⟨q.1, h⟩, q.2)
  show _ = ∑' p, F (Equiv.ofBijective _ toPlaceNat_bij p)
  rw [Equiv.tsum_eq (Equiv.ofBijective _ toPlaceNat_bij) F]
  have hi : Function.Injective fun q : {w : RamanujanSelberg.Pl k // w ∉ Tw.S} × ℕ => ((q.1 : RamanujanSelberg.Pl k), q.2) :=
    fun a b h => Prod.ext (Subtype.ext (Prod.ext_iff.1 h).1) (Prod.ext_iff.1 h).2
  rw [← hi.tsum_eq (f := F)]
  · exact tsum_congr fun q => by simp only [F]; rw [dif_neg q.1.2]
  · intro q hq
    have hn : q.1 ∉ Tw.S := fun h => hq (dif_pos h)
    exact ⟨(⟨q.1, hn⟩, q.2), rfl⟩

end ArtinGaloisProofs.g1true
