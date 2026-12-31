import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceGroupDuality.ExtensionSections.ExtensionGroup

namespace AbsoluteGrothendieck.ProPSurfaceGroupDuality.ExtensionSections
open Topology Filter
noncomputable section

variable {V R : Type} [Group V] [CommRing R] [TopologicalSpace V] [TopologicalSpace R] (D : twistedCocycleData V R)

instance [IsTopologicalGroup V] [IsTopologicalRing R] : IsTopologicalGroup (twistedExtension D) where
  continuous_mul := by
    have h1 : Continuous fun q : twistedExtension D × twistedExtension D => (q.1.1 : V × R) :=
      continuous_subtype_val.comp continuous_fst
    have h2 : Continuous fun q : twistedExtension D × twistedExtension D => (q.2.1 : V × R) :=
      continuous_subtype_val.comp continuous_snd
    have hc : Continuous fun q : twistedExtension D × twistedExtension D => D.c q.1.1.1 q.2.1.1 :=
      D.hc.comp ((continuous_fst.comp h1).prodMk (continuous_fst.comp h2))
    have hp : Continuous fun q : twistedExtension D × twistedExtension D => (D.ps q.1.1.1 : R) :=
      D.hps.comp (continuous_fst.comp h1)
    exact Continuous.subtype_mk (((continuous_fst.comp h1).mul (continuous_fst.comp h2)).prodMk
      (((continuous_snd.comp h1).add (hp.mul (continuous_snd.comp h2))).add hc)) _
  continuous_inv := by
    have h1 : Continuous fun q : twistedExtension D => (q.1 : V × R) := continuous_subtype_val
    have hi : Continuous fun q : twistedExtension D => q.1.1⁻¹ := (continuous_fst.comp h1).inv
    have hc : Continuous fun q : twistedExtension D => D.c q.1.1⁻¹ q.1.1 :=
      D.hc.comp (hi.prodMk (continuous_fst.comp h1))
    exact Continuous.subtype_mk (hi.prodMk (((D.hps.comp hi).mul (continuous_snd.comp h1)).neg.sub hc)) _

instance [T2Space V] [T2Space R] : T2Space (twistedExtension D) := inferInstanceAs (T2Space {x : V × R // x.2 ∈ D.A})

instance [TotallyDisconnectedSpace V] [TotallyDisconnectedSpace R] : TotallyDisconnectedSpace (twistedExtension D) :=
  inferInstanceAs (TotallyDisconnectedSpace {x : V × R // x.2 ∈ D.A})

theorem compactSpace_twistedExtension [CompactSpace V] (hA : IsCompact (D.A : Set R)) : CompactSpace (twistedExtension D) := by
  have e : {x : V × R | x.2 ∈ D.A} = Set.univ ×ˢ (D.A : Set R) := by ext; simp
  have h : IsCompact {x : V × R | x.2 ∈ D.A} := by rw [e]; exact isCompact_univ.prod hA
  exact isCompact_iff_compactSpace.mp h

def twistedExtensionProj : twistedExtension D →* V where
  toFun x := x.1.1
  map_one' := rfl
  map_mul' _ _ := rfl

theorem twistedExtensionProj_apply (x : twistedExtension D) : twistedExtensionProj D x = x.1.1 := rfl

theorem continuous_twistedExtensionProj : Continuous (twistedExtensionProj D) := continuous_fst.comp continuous_subtype_val

def twistedExtensionZeroSection (v : V) : twistedExtension D := ⟨(v, 0), D.A.zero_mem⟩

theorem cont_j0 : Continuous (twistedExtensionZeroSection D) :=
  Continuous.subtype_mk (continuous_id.prodMk continuous_const) _

def twistedExtensionInclusion (a : R) (ha : a ∈ D.A) : twistedExtension D := ⟨(1, a), ha⟩

theorem twistedExtensionInclusion_pow_val (a : R) (ha : a ∈ D.A) (m : ℕ) :
    ((twistedExtensionInclusion D a ha ^ m).1 : V × R) = (1, (m : R) * a) := by
  induction m with
  | zero => rw [pow_zero, twistedExtension_val_one, Nat.cast_zero, zero_mul]
  | succ m ih =>
    rw [pow_succ, twistedExtension_val_mul, ih]
    show twistedCocycleMul D (1, (m : R) * a) (1, a) = _
    simp only [twistedCocycleMul, mul_one, map_one, Units.val_one, one_mul, D.c11, add_zero, Nat.cast_succ]
    ring_nf

end
end AbsoluteGrothendieck.ProPSurfaceGroupDuality.ExtensionSections
