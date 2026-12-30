import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.TameConductor.Defs
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantExtensions.Existence
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantExtensions.Uniformizers
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantExtensions.FinitelyManyPlacesOver
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.HeckeCharacterPullback.Main
import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldExtension.Main02
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LevelTransport.Continuity
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.RepresentationPullback.Reduction
import Gln.AnabelianGeometry.Foundations.LFunctions.GeometricTower.PlaceDegree
import Gln.AnabelianGeometry.Foundations.Valuations.FunctionFieldPlaces.ConstantsInValuationRing
import Gln.AnabelianGeometry.Foundations.Valuations.FunctionFieldPlaces.InfinitelyManyPlaces
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.TameDescent.TransportStatements

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace PuncturedLineFrobeniusOrbits

open FunctionFieldLFunctionRoots

def ConstantExtensionPlaceDegreeOne : Prop :=
  ∀ (p : ℕ), p.Prime →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (f : ℕ) (K1 : IntermediateField K (HE.Cl K)), IsConstantExtensionOfDegree ka K1 f → FiniteDimensional K K1 →
  ∀ (ka1 : Type) [Field ka1] [Finite ka1] [CharP ka1 p] [Algebra ka1 K1], B.IsFunField ka1 K1 →
    Nat.card ka1 = Nat.card ka ^ f →
  ∀ (y : B.HPlace ka K), y.deg = f → ∀ x1 : B.HPlace ka1 K1, PlaceLiesOver₄ x1 y → x1.deg = 1

def placeBelowValuationRing {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K]
    (W : ValuationSubring (HE.Cl K)) (hW : W ≠ ⊤) : B.HPlace ka K :=
  ⟨HE.below W, fun c => FunctionFieldLFunctionRoots.constantsMemValuationRing_holds ka K _ c, PlaceBelowFiniteField.below_ne_top W hW⟩

theorem valuationSubring_comap_symm_comap {A B : Type} [Field A] [Field B] (φ : HE.Cl A ≃+* HE.Cl B)
    (W1 : ValuationSubring (HE.Cl A)) :
    (W1.comap φ.symm.toRingHom).comap φ.toRingHom = W1 := by
  ext a
  show φ.symm (φ a) ∈ W1 ↔ a ∈ W1
  rw [RingEquiv.symm_apply_apply]

theorem below_comap_algebraMap_eq_below_comap {K : Type} [Field K] {K1 : IntermediateField K (HE.Cl K)}
    (φ : HE.Cl K1 ≃+* HE.Cl K)
    (hφ : ∀ x : K1, φ (algebraMap K1 (HE.Cl K1) x) = ((RingEquiv.refl K1) x : HE.Cl K))
    (W1 : ValuationSubring (HE.Cl K1)) :
    (HE.below W1).comap (algebraMap K K1) = HE.below (W1.comap φ.symm.toRingHom) := by
  have h := FunctionFieldLFunctionRoots.comap_below_comap_eq_below φ hφ (W1.comap φ.symm.toRingHom)
  rw [valuationSubring_comap_symm_comap] at h
  exact h

theorem ne_top_of_below_ne_top₂ {K : Type} [Field K] {w : ValuationSubring (HE.Cl K)} {s : ValuationSubring K}
    (hw : HE.below w = s) (hs : s ≠ ⊤) : w ≠ ⊤ := by
  intro htop
  apply hs
  rw [← hw, htop, below_top_eq_top]

theorem tameConductorNoRationalPlace_of_inertia_frobenius (hI : InertiaFixesClosureConstants) (hFr : FrobeniusOfFiniteExtension) (hD : ConstantExtensionPlaceDegreeOne) :
    TameConductorNoRationalPlace := by
  intro l p _ hp hlp ka K _ _ _ _ _ hK pi hpi xi hopen hord M' ch hch hG hr x hx hloc w hw i hi
  have : Fact p.Prime := ⟨hp⟩
  have : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  set S := M'.erase x with hSdef
  have hchS : IsHecke S ch := isHecke_erase hch x hloc
  have : Infinite (B.HPlace ka K) := infPl_holds ka K hK
  obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset M'
  have hfpos : 0 < y.deg := place_deg_pos_of_isFunField hp hK y
  obtain ⟨K1, hCE, hfd, hsep, ka1, _, _, _, _, hK1, hcard⟩ := existsSepConstantExtension_holds p hp ka K hK y.deg hfpos
  obtain ⟨pi1, hpi1⟩ := cFDUnifL_holds p hp ka1 K1 hK1
  obtain ⟨M1, hM1⟩ := cFDOverFinL_holds p hp ka K hK K1 hfd ka1 hK1 M'
  obtain ⟨S1, hS1⟩ := cFDOverFinL_holds p hp ka K hK K1 hfd ka1 hK1 S
  have hS1M1 : S1 ⊆ M1 := by
    intro z hz
    obtain ⟨v, hv, hov⟩ := (hS1 z).1 hz
    exact (hM1 z).2 ⟨v, Finset.mem_of_mem_erase hv, hov⟩
  obtain ⟨ch1, hch1, hrel, -, -⟩ := FunctionFieldLFunctionRoots.heckeCharacterPullback_of tameClassFieldCharacter_bId l p hp hlp ka K hK pi hpi K1 hfd hsep
    ka1 hK1 pi1 hpi1 S S1 hS1 ch hchS
  obtain ⟨φ, hφ, Φ, hΦ, -, hcomp⟩ := galois_group_transport K K1 K1 (RingEquiv.refl K1)
  set xi1 : HE.GK K1 →* (PadicAlgCl l)ˣ :=
    (xi.comp K1.fixingSubgroup.subtype).comp Φ.toMonoidHom with hxi1
  have hxi1v : ∀ g, xi1 g = xi (Φ g : HE.GK K) := fun g => rfl
  have hovIn : ∀ (z : B.HPlace ka1 K1) (v : B.HPlace ka K), PlaceLiesOver₄ z v → v ∈ M' → z ∈ M1 :=
    fun z v hov hv => (hM1 z).2 ⟨v, hv, hov⟩
  have hG1 : GalOf pi1 M1 ch1 xi1 := by
    refine ⟨?_, fun W1 hW1 hb1 i1 hi1 => ?_, fun z hz g hg => ?_⟩
    · have hc : Continuous fun g : HE.GK K1 => (Φ g : HE.GK K) := continuous_subtype_val.comp hΦ
      have heq : ((xi1.ker : Subgroup (HE.GK K1)) : Set (HE.GK K1)) =
          (fun g : HE.GK K1 => (Φ g : HE.GK K)) ⁻¹' ((xi.ker : Subgroup (HE.GK K)) : Set (HE.GK K)) := by
        ext g
        simp [MonoidHom.mem_ker, hxi1v]
      rw [heq]
      exact hopen.preimage hc
    · rw [hxi1v]
      have hin := inertAt_comap_symm_of_compatible φ i1 (Φ i1 : HE.GK K) (hcomp i1) W1 hi1
      have hWne := comap_symm_ne_top φ W1 hW1
      refine hG.2.1 _ hWne (fun v hv hbv => ?_) _ hin
      let z : B.HPlace ka1 K1 := placeBelowValuationRing W1 hW1
      have hov : PlaceLiesOver₄ z v := by
        show (HE.below W1).comap (algebraMap K K1) = v.1
        rw [below_comap_algebraMap_eq_below_comap φ hφ W1, hbv]
      exact hb1 z (hovIn z v hov hv) rfl
    · obtain ⟨W1, hbW1, hF1⟩ := hg
      have hW1 : W1 ≠ ⊤ := ne_top_of_below_ne_top₂ hbW1 z.2.2
      have hWne := comap_symm_ne_top φ W1 hW1
      let v : B.HPlace ka K := placeBelowValuationRing _ hWne
      have hov : PlaceLiesOver₄ z v := by
        show z.1.comap (algebraMap K K1) = HE.below (W1.comap φ.symm.toRingHom)
        rw [← hbW1, below_comap_algebraMap_eq_below_comap φ hφ W1]
      have hvM : v ∉ M' := fun hv => hz (hovIn z v hov hv)
      have hzS : z ∉ S1 := fun h => hz (hS1M1 h)
      obtain ⟨r, hr, hval⟩ := hrel z hzS v hov
      simp only at hval
      obtain ⟨F, W', hW'ne, hbW', hFW', j, hj, hgeq⟩ :=
        hFr p hp ka K hK K1 hfd ka1 hK1 φ hφ Φ hcomp z v hov g ⟨W1, hbW1, hF1⟩ r hr
      rw [hxi1v, hgeq, map_mul, map_pow, hval, hG.2.2 v hvM F ⟨W', hbW', hFW'⟩,
        hG.2.1 W' hW'ne (fun y' hy' hb => hvM (by
          have : v = y' := Subtype.ext (hbW'.symm.trans hb)
          exact this ▸ hy')) j hj, mul_one]
  have hiK1 : i ∈ K1.fixingSubgroup := by
    have hwne : w ≠ ⊤ := ne_top_of_below_ne_top₂ hw x.2.2
    haveI : Fintype ka := Fintype.ofFinite ka
    obtain ⟨s, -, hs⟩ := FiniteField.card ka p
    refine (hCE.2 i).2 fun c hc => hI p hp K w hwne i hi c ?_
    refine ⟨(s : ℕ) * y.deg, Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero s.ne_zero hfpos.ne'), ?_⟩
    rw [pow_mul, ← hs, ← Nat.card_eq_fintype_card]
    exact hc
  set g1 : HE.GK K1 := Φ.symm ⟨i, hiK1⟩ with hg1
  have hΦg1 : (Φ g1 : HE.GK K) = i := by rw [hg1, MulEquiv.apply_symm_apply]
  have hcomp' : ∀ a, φ.symm (i a) = g1 (φ.symm a) := by
    intro a
    apply φ.injective
    rw [RingEquiv.apply_symm_apply, hcomp g1, hΦg1, RingEquiv.apply_symm_apply]
  have hwne : w ≠ ⊤ := ne_top_of_below_ne_top₂ hw x.2.2
  have hin1 := inertAt_comap_symm_of_compatible φ.symm i g1 hcomp' w hi
  have hWcne := comap_symm_ne_top φ.symm w hwne
  let x1 : B.HPlace ka1 K1 := placeBelowValuationRing _ hWcne
  have hox1 : PlaceLiesOver₄ x1 x := by
    show (HE.below (w.comap φ.symm.symm.toRingHom)).comap (algebraMap K K1) = x.1
    rw [← hw]
    exact FunctionFieldLFunctionRoots.comap_below_comap_eq_below φ hφ w
  have hx1M : x1 ∈ M1 := hovIn x1 x hox1 hx
  have hx1S : x1 ∉ S1 := by
    intro h
    obtain ⟨v, hv, hov⟩ := (hS1 x1).1 h
    have : v = x := Subtype.ext (hov.symm.trans hox1)
    exact (Finset.mem_erase.1 hv).1 this
  have hloc1 : ∀ u : Ide ka1 K1, IsLocU x1 u → ch1 u = 1 := by
    intro u hu
    refine hch1.2.2 u (fun v => ?_) (fun v hv => ?_)
    · by_cases hvx : v = x1
      · subst hvx; exact hu.2
      · rw [hu.1 v hvx]; simp
    · have hvx : v ≠ x1 := fun h => hx1S (h ▸ hv)
      rw [hu.1 v hvx]; simp
  obtain ⟨w0, hbw0, -⟩ := isFrobeniusOverPlace_chosenFrobenius hp hK y
  have hw0ne : w0 ≠ ⊤ := ne_top_of_below_ne_top₂ hbw0 y.2.2
  have hyp326 := comap_symm_ne_top φ.symm w0 hw0ne
  let x0 : B.HPlace ka1 K1 := placeBelowValuationRing _ hyp326
  have hox0 : PlaceLiesOver₄ x0 y := by
    show (HE.below (w0.comap φ.symm.symm.toRingHom)).comap (algebraMap K K1) = y.1
    rw [← hbw0]
    exact FunctionFieldLFunctionRoots.comap_below_comap_eq_below φ hφ w0
  have hx0M : x0 ∉ M1 := by
    intro h
    obtain ⟨v, hv, hov⟩ := (hM1 x0).1 h
    have : v = y := Subtype.ext (hov.symm.trans hox0)
    exact hy (this ▸ hv)
  have hd0 : x0.deg = 1 := hD p hp ka K hK y.deg K1 hCE hfd ka1 hK1 hcard y rfl x0 hox0
  have key := character_eq_one_on_inertia_of_rational_place hp hlp hK1 pi1 hpi1 xi1 M1 ch1 (isHecke_mono hch1 hS1M1) hG1 x1
    hloc1 x0 hx0M hd0 _ rfl g1 hin1
  rw [hxi1v, hΦg1] at key
  exact key

end PuncturedLineFrobeniusOrbits
end G
end PadicSections
