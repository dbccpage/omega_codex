import Gln.ArtinConjecture.GaloisFields.Families.AuxiliaryFamilyLevel.EulerPolynomialGerms
set_option autoImplicit false
open NumberField Filter
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.FamilyLevelEulerPolynomial
open ArtinGalois.Fam (Datum Coef Loci FamilyThroughAnchor Lies PlaceLiesAbove)

abbrev mo {F F' : DworkFamily.St.Fld} (h : F ≤ F') : 𝓞 F →+* 𝓞 F' :=
  NumberField.RingOfIntegers.mapRingHom (IntermediateField.inclusion h).toRingHom

theorem algebraMap_comp_integersInclusion {F F' : DworkFamily.St.Fld} (h : F ≤ F') : (algebraMap (𝓞 F') ArtinSoluble.AlgebraicIntegers₃).comp (mo h) = algebraMap (𝓞 F) ArtinSoluble.AlgebraicIntegers₃ :=
  RingHom.ext fun _ => RingOfIntegers.ext rfl

theorem under_eq_comap_integersInclusion {F F' : DworkFamily.St.Fld} (h : F ≤ F') (P : Ideal ArtinSoluble.AlgebraicIntegers₃) :
    P.under (𝓞 F) = (P.under (𝓞 F')).comap (mo h) := by
  simp only [Ideal.under, Ideal.comap_comap, algebraMap_comp_integersInclusion]

theorem lies_of_liesOver {F F' : DworkFamily.St.Fld} (h : F ≤ F') {P : Ideal ArtinSoluble.AlgebraicIntegers₃} {v' : RamanujanSelberg.Pl F'} {v : RamanujanSelberg.Pl F}
    (hP : Lies P v') (hv : PlaceLiesAbove v' v) : Lies P v := by
  obtain ⟨Q, -, hQ', hQ⟩ := hv
  refine ⟨hP.1, ?_⟩
  rw [under_eq_comap_integersInclusion h, hP.2, ← hQ', ← under_eq_comap_integersInclusion h, hQ]

theorem liesOver_of_lies₂ {F F' : DworkFamily.St.Fld} {P : Ideal ArtinSoluble.AlgebraicIntegers₃} {v' : RamanujanSelberg.Pl F'} {v : RamanujanSelberg.Pl F}
    (hP : Lies P v') (hv : Lies P v) : PlaceLiesAbove v' v := ⟨P, hP.1, hP.2, hv.2⟩

theorem char_eq_of_under {F : DworkFamily.St.Fld} [NumberField F] {P Q : ArtinSoluble.QPlace}
    (h : P.ideal.under (𝓞 F) = Q.ideal.under (𝓞 F)) : P.char = Q.char := by
  have hP : ((P.char : 𝓞 F) ∈ P.ideal.under (𝓞 F)) := by
    rw [Ideal.under_def, Ideal.mem_comap, map_natCast]; exact P.char_mem
  rw [h, Ideal.under_def, Ideal.mem_comap, map_natCast] at hP
  exact (ArtinSoluble.QPlace.char_eq_of_mem P.char_prime hP).symm

def placeResidueChar {F : DworkFamily.St.Fld} (u : RamanujanSelberg.Pl F) : ℕ :=
  if h : ∃ P : ArtinSoluble.QPlace, Lies P.ideal u then (Classical.choose h).char else 0

theorem char_of_lies {F : DworkFamily.St.Fld} [NumberField F] {u : RamanujanSelberg.Pl F} {P : ArtinSoluble.QPlace} (h : Lies P.ideal u) :
    P.char = placeResidueChar u := by
  have hex : ∃ P : ArtinSoluble.QPlace, Lies P.ideal u := ⟨P, h⟩
  rw [placeResidueChar, dif_pos hex]
  exact char_eq_of_under (h.2.trans (Classical.choose_spec hex).2.symm)

theorem ultrafilter_exists_mem_finset {α : Type*} (S : Finset α) (P : α → ℕ → Prop) (h : ∀ᶠ m in ArtinSoluble.NatHyperfilter, ∃ u ∈ S, P u m) :
    ∃ u ∈ S, ∀ᶠ m in ArtinSoluble.NatHyperfilter, P u m := by
  by_contra hc
  have hn : ∀ u ∈ S, ∀ᶠ m in ArtinSoluble.NatHyperfilter, ¬ P u m := fun u hu =>
    Ultrafilter.eventually_not.2 fun h' => hc ⟨u, hu, h'⟩
  obtain ⟨m, ⟨u, hu, hp⟩, b⟩ := (h.and ((Filter.eventually_all_finset S).2 hn)).exists
  exact b u hu hp

theorem ne_zero_ae : ∀ᶠ n in ArtinSoluble.NatHyperfilter, n ≠ 0 :=
  (Filter.eventually_cofinite_ne 0).filter_mono Filter.hyperfilter_le_cofinite

variable {J : ArtinGalois.Fam.Base} (D : Datum J)

theorem mem_galoisSubgroup_iff_fixingSubgroup (g : ArtinSoluble.𝔾 J.p) : g ∈ (FamilyThroughAnchor.GaloisSubgroupOfK D : Subgroup (ArtinSoluble.𝔾 J.p)) ↔ ArtinSoluble.toAbsoluteGalois J.p g ∈ D.K.fixingSubgroup :=
  Iff.rfl

theorem off_of_not_mem_levelPlaces (v : ℕ → ArtinSoluble.QPlace) (w : ℕ → RamanujanSelberg.Pl D.K)
    (hw : ∀ m, (v m).ideal.under (𝓞 D.K) = (w m).asIdeal) (hv : ArtinSoluble.Place.ofSeq J.p v ∉ FamilyThroughAnchor.SR D) :
    ArtinGalois.Fam.Off D w := by
  have h : ∀ᶠ m in ArtinSoluble.NatHyperfilter, (∀ s ∈ D.S0, ¬ Lies (v m).ideal s) ∧ ∀ i, ¬ Lies (v m).ideal (D.q i m) := by
    refine Filter.Eventually.and ((Filter.eventually_all_finset _).2 fun s hs => ?_) (Filter.eventually_all.2 fun i => ?_)
    · refine Ultrafilter.eventually_not.2 fun h => hv ?_
      obtain ⟨m0, hm0⟩ := h.exists
      let u' : ℕ → ArtinSoluble.QPlace := fun m => if Lies (v m).ideal s then v m else v m0
      have e : ArtinSoluble.Place.ofSeq J.p v = ArtinSoluble.Place.ofSeq J.p u' :=
        ArtinSoluble.Place.ofSeq_congr (h.mono fun m hm => by simp [u', hm])
      refine ⟨1, u', (FamilyThroughAnchor.GaloisSubgroupOfK D).one_mem, by rw [one_smul, e], Or.inl ⟨s, hs, fun n => ?_⟩⟩
      by_cases hn : Lies (v n).ideal s
      · simp [u', hn]
      · simp [u', hn, hm0]
    · exact Ultrafilter.eventually_not.2 fun h => hv ⟨1, v, (FamilyThroughAnchor.GaloisSubgroupOfK D).one_mem, by rw [one_smul], Or.inr ⟨i, h⟩⟩
  filter_upwards [h] with m hm
  rintro ⟨u, hu, hov⟩
  have hl : Lies (v m).ideal u := lies_of_liesOver D.hFK ⟨(v m).isMaximal, hw m⟩ hov
  rcases hu with hu | hu
  · exact hm.1 u (Finset.mem_coe.1 hu) hl
  · unfold ArtinGalois.Fam.Datum.AuxiliaryPlaceSet₂ at hu
    split_ifs at hu with h0
    · exact hu
    · obtain ⟨i, rfl⟩ := hu
      exact hm.2 i hl

theorem not_off_of_mem_levelPlaces (v : ℕ → ArtinSoluble.QPlace) (w : ℕ → RamanujanSelberg.Pl D.K)
    (hw : ∀ m, (v m).ideal.under (𝓞 D.K) = (w m).asIdeal) (hin : ArtinSoluble.Place.ofSeq J.p v ∈ FamilyThroughAnchor.SR D) :
    ¬ ArtinGalois.Fam.Off D w := by
  obtain ⟨g, v', hg, he, hc⟩ := hin
  have h1 : ArtinSoluble.toAbsoluteGalois J.p 1 ∈ D.K.fixingSubgroup := by rw [map_one]; exact one_mem _
  have hae := wd (K := D.K) h1 ((mem_galoisSubgroup_iff_fixingSubgroup D g).1 hg) (v1 := v) (v2 := v') (by rw [one_smul]; exact he)
  intro hoff
  have hL : ∀ᶠ n in ArtinSoluble.NatHyperfilter, Lies (v' n).ideal (w n) :=
    hae.mono fun n hn => ⟨(v' n).isMaximal, hn.symm.trans (hw n)⟩
  have hIn : ∀ᶠ n in ArtinSoluble.NatHyperfilter, D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) (w n) := by
    rcases hc with ⟨s, hs, hls⟩ | ⟨i, hi⟩
    · exact hL.mono fun n hn => ⟨s, Or.inl (Finset.mem_coe.2 hs), liesOver_of_lies₂ hn (hls n)⟩
    · filter_upwards [hL, hi, ne_zero_ae] with n hn hin hn0
      exact ⟨D.q i n, Or.inr (by simp [ArtinGalois.Fam.Datum.AuxiliaryPlaceSet₂, hn0]), liesOver_of_lies₂ hn hin⟩
  obtain ⟨n, a, b⟩ := (hoff.and hIn).exists
  exact a b

end ArtinGaloisProofs.FamilyLevelEulerPolynomial
