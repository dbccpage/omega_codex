import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.StabiliserMatching.FieldIsomorphisms

noncomputable section

namespace PadicSections
namespace G
namespace ClosureIsomorphism

open B FixedFieldRange

variable {k L A k' L' A' : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
  [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A'] {l : ℕ}

def onRange {R T : Type} [Field R] [Field T] (f : R →+* T) : R ≃+* f.range :=
  RingEquiv.ofBijective f.rangeRestrict
    ⟨fun a b h => f.injective (congrArg Subtype.val h), f.rangeRestrict_surjective⟩

theorem onRange_val {R T : Type} [Field R] [Field T] (f : R →+* T) (w : f.range) :
    f ((onRange f).symm w) = w := by
  have := congrArg Subtype.val ((onRange f).apply_symm_apply w)
  exact this

theorem mem_iff {R T R' T' : Type} [Field R] [Field T] [Field R'] [Field T'] (f : R →+* T)
    (f' : R' →+* T') (th : T ≃+* T') (h : f.range.map th.toRingHom = f'.range) (x : T) :
    x ∈ f.range ↔ th x ∈ f'.range := by
  rw [← h]
  constructor
  · intro hx
    exact ⟨x, hx, rfl⟩
  · rintro ⟨z, hz, hzx⟩
    rwa [th.injective hzx] at hz

def onMap {R T R' T' : Type} [Field R] [Field T] [Field R'] [Field T'] (f : R →+* T) (f' : R' →+* T')
    (th : T ≃+* T') (h : f.range.map th.toRingHom = f'.range) : R ≃+* R' :=
  (onRange f).trans ((th.restrict f.range f'.range (mem_iff f f' th h)).trans (onRange f').symm)

theorem onMap_spec {R T R' T' : Type} [Field R] [Field T] [Field R'] [Field T'] (f : R →+* T)
    (f' : R' →+* T') (th : T ≃+* T') (h : f.range.map th.toRingHom = f'.range) (x : R) :
    f' (onMap f f' th h x) = th (f x) := by
  unfold onMap
  rw [RingEquiv.trans_apply, RingEquiv.trans_apply, onRange_val]
  rfl

theorem range_map_k (al : fullTowerGaloisGroup k L A l ≃ₜ* fullTowerGaloisGroup k' L' A' l) (th : maximalProLExtension k L A l ≃+* maximalProLExtension k' L' A' l)
    (h : isEquivariantTowerIso al th) :
    ((algebraMap L (maximalProLExtension k L A l)).comp (algebraMap k L)).range.map th.toRingHom =
      ((algebraMap L' (maximalProLExtension k' L' A' l)).comp (algebraMap k' L')).range := by
  ext y
  simp only [Subring.mem_map, RingHom.mem_range, RingHom.comp_apply]
  constructor
  · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
    obtain ⟨c', hc'⟩ := h.1 c
    exact ⟨c', hc'.symm⟩
  · rintro ⟨c', rfl⟩
    obtain ⟨c, hc⟩ := h.2.1 c'
    exact ⟨_, ⟨c, rfl⟩, hc⟩

def thK (al : fullTowerGaloisGroup k L A l ≃ₜ* fullTowerGaloisGroup k' L' A' l) (th : maximalProLExtension k L A l ≃+* maximalProLExtension k' L' A' l)
    (h : isEquivariantTowerIso al th) : k ≃+* k' :=
  onMap _ _ th (range_map_k al th h)

def thL (al : fullTowerGaloisGroup k L A l ≃ₜ* fullTowerGaloisGroup k' L' A' l) (th : maximalProLExtension k L A l ≃+* maximalProLExtension k' L' A' l)
    (h : isEquivariantTowerIso al th) : L ≃+* L' :=
  onMap _ _ th (range_map al th h)

theorem algebraMap_inducedConstantsMap (al : fullTowerGaloisGroup k L A l ≃ₜ* fullTowerGaloisGroup k' L' A' l) (th : maximalProLExtension k L A l ≃+* maximalProLExtension k' L' A' l)
    (h : isEquivariantTowerIso al th) (c : k) :
    algebraMap L' _ (algebraMap k' L' (thK al th h c)) = th (algebraMap L _ (algebraMap k L c)) :=
  onMap_spec _ _ th (range_map_k al th h) c

theorem algebraMap_inducedFunctionFieldMap (al : fullTowerGaloisGroup k L A l ≃ₜ* fullTowerGaloisGroup k' L' A' l) (th : maximalProLExtension k L A l ≃+* maximalProLExtension k' L' A' l)
    (h : isEquivariantTowerIso al th) (x : L) :
    algebraMap L' (maximalProLExtension k' L' A' l) (thL al th h x) = th (algebraMap L _ x) :=
  onMap_spec _ _ th (range_map al th h) x

theorem inducedFunctionFieldMap_algebraMap (al : fullTowerGaloisGroup k L A l ≃ₜ* fullTowerGaloisGroup k' L' A' l) (th : maximalProLExtension k L A l ≃+* maximalProLExtension k' L' A' l)
    (h : isEquivariantTowerIso al th) (c : k) :
    thL al th h (algebraMap k L c) = algebraMap k' L' (thK al th h c) := by
  apply (algebraMap L' (maximalProLExtension k' L' A' l)).injective
  rw [algebraMap_inducedFunctionFieldMap, algebraMap_inducedConstantsMap]

theorem isAlgClosure (hA : IsAlgClosed A) (halg : Algebra.IsAlgebraic L A) :
    IsAlgClosure (maximalProLExtension k L A l) A :=
  ⟨hA, Algebra.IsAlgebraic.tower_top (K := L) _⟩

def thA (th : maximalProLExtension k L A l ≃+* maximalProLExtension k' L' A' l) (hA : IsAlgClosed A) (halg : Algebra.IsAlgebraic L A)
    (hA' : IsAlgClosed A') (halg' : Algebra.IsAlgebraic L' A') : A ≃+* A' :=
  letI := isAlgClosure (k := k) (l := l) hA halg
  letI := isAlgClosure (k := k') (l := l) hA' halg'
  IsAlgClosure.equivOfEquiv A A' th

theorem inducedClosureMap_coe (th : maximalProLExtension k L A l ≃+* maximalProLExtension k' L' A' l) (hA : IsAlgClosed A)
    (halg : Algebra.IsAlgebraic L A) (hA' : IsAlgClosed A') (halg' : Algebra.IsAlgebraic L' A')
    (y : maximalProLExtension k L A l) : thA th hA halg hA' halg' (y : A) = ((th y : maximalProLExtension k' L' A' l) : A') := by
  letI := isAlgClosure (k := k) (l := l) hA halg
  letI := isAlgClosure (k := k') (l := l) hA' halg'
  exact IsAlgClosure.equivOfEquiv_algebraMap A A' th y

end ClosureIsomorphism
end G
end PadicSections
