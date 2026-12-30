import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.SeqRel
import Gln.AlgebraicGeometry.Resolution.Coordinates.ConstantCodim
import Gln.AlgebraicGeometry.Resolution.Coordinates.SNC
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace Hironaka

abbrev PrincAlg : Type (u + 1) :=
  ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p]
    (I : X.IdealSheafData), NonzeroOnComponents I →
      ∀ E : List X.IdealSheafData, CoordinatesDef2 p E → MarkedSeq p I E

abbrev specMapField (k K : Type u) [Field k] [Field K] (f : k →+* K) :
    Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k) :=
  Spec.map (CommRingCat.ofHom f)

theorem specMapField_eq (k K : Type u) [Field k] [Field K] (f : k →+* K) :
    specMapField k K f = Spec.map (CommRingCat.ofHom f) := rfl

instance specMapField_surjective (k K : Type u) [Field k] [Field K] (f : k →+* K) :
    Surjective (specMapField k K f) := by
  have hk : Subsingleton (PrimeSpectrum k) := by
    refine ⟨fun x y => ?_⟩
    have hx : x.asIdeal = ⊥ := x.asIdeal.eq_bot_or_top.resolve_right x.isPrime.ne_top
    have hy : y.asIdeal = ⊥ := y.asIdeal.eq_bot_or_top.resolve_right y.isPrime.ne_top
    exact PrimeSpectrum.ext (hx.trans hy.symm)
  obtain ⟨x⟩ : Nonempty (PrimeSpectrum K) := inferInstance
  refine ⟨fun y => ⟨x, ?_⟩⟩
  exact Subsingleton.elim (α := PrimeSpectrum k) _ _

instance specMapField_flat (k K : Type u) [Field k] [Field K] (f : k →+* K) :
    Flat (specMapField k K f) := by
  show Flat (Spec.map (CommRingCat.ofHom f))
  let _inst : Algebra k K := f.toAlgebra
  have hflat : Module.Flat k K := inferInstance
  have hf : RingHom.Flat (CommRingCat.ofHom f).hom := hflat
  exact HasRingHomProperty.Spec_iff.mpr hf

structure IsPrincAlg (A : PrincAlg.{u}) : Prop where
  pushforward :
    ∀ (k : Type u) [Field k] [CharZero k] (S X : Scheme.{u})
      (pS : S ⟶ Spec (CommRingCat.of k)) (p : X ⟶ Spec (CommRingCat.of k))
      [AlgebraicGeometry.Smooth pS] [AlgebraicGeometry.LocallyOfFiniteType pS]
      [AlgebraicGeometry.QuasiCompact pS]
      [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
      [AlgebraicGeometry.QuasiCompact p]
      (j : S ⟶ X) [IsClosedImmersion j] (_ : j ≫ p = pS)
      (c : ℕ) (_ : 1 ≤ c) (_ : HasConstantCodim p j c)
      (I : S.IdealSheafData) (hI : NonzeroOnComponents I)
      (hIX : NonzeroOnComponents (imageIdeal j I))
      (hES : CoordinatesDef2 pS ([] : List S.IdealSheafData))
      (hEX : CoordinatesDef2 p ([] : List X.IdealSheafData)),
      IsPushforwardSeq j (A k S pS I hI [] hES).toBlowupSeq
        (A k X p (imageIdeal j I) hIX [] hEX).toBlowupSeq
  base_change :
    ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
      (p : X ⟶ Spec (CommRingCat.of k))
      [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
      [AlgebraicGeometry.QuasiCompact p]
      (I : X.IdealSheafData) (hI : NonzeroOnComponents I)
      (E : List X.IdealSheafData) (hE : CoordinatesDef2 p E)
      (K : Type u) [Field K] [CharZero K] (f : k →+* K)
      [AlgebraicGeometry.Smooth (pullback.snd p (specMapField k K f))]
      [AlgebraicGeometry.LocallyOfFiniteType (pullback.snd p (specMapField k K f))]
      [AlgebraicGeometry.QuasiCompact (pullback.snd p (specMapField k K f))]
      (hI' : NonzeroOnComponents (I.comap (pullback.fst p (specMapField k K f))))
      (hE' : CoordinatesDef2 (pullback.snd p (specMapField k K f))
        (E.map fun D => D.comap (pullback.fst p (specMapField k K f)))),
      IsPullbackSeq (pullback.fst p (specMapField k K f))
        (A K (pullback p (specMapField k K f)) (pullback.snd p (specMapField k K f))
          (I.comap (pullback.fst p (specMapField k K f))) hI'
          (E.map fun D => D.comap (pullback.fst p (specMapField k K f))) hE').toBlowupSeq
        (A k X p I hI E hE).toBlowupSeq
  base_change_strict :
    ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
      (p : X ⟶ Spec (CommRingCat.of k))
      [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
      [AlgebraicGeometry.QuasiCompact p]
      (I : X.IdealSheafData) (hI : NonzeroOnComponents I)
      (E : List X.IdealSheafData) (hE : CoordinatesDef2 p E)
      (K : Type u) [Field K] [CharZero K] (f : k →+* K)
      [AlgebraicGeometry.Smooth (pullback.snd p (specMapField k K f))]
      [AlgebraicGeometry.LocallyOfFiniteType (pullback.snd p (specMapField k K f))]
      [AlgebraicGeometry.QuasiCompact (pullback.snd p (specMapField k K f))]
      (hI' : NonzeroOnComponents (I.comap (pullback.fst p (specMapField k K f))))
      (hE' : CoordinatesDef2 (pullback.snd p (specMapField k K f))
        (E.map fun D => D.comap (pullback.fst p (specMapField k K f)))),
      IsStrictPullbackSeq (pullback.fst p (specMapField k K f))
        (A K (pullback p (specMapField k K f)) (pullback.snd p (specMapField k K f))
          (I.comap (pullback.fst p (specMapField k K f))) hI'
          (E.map fun D => D.comap (pullback.fst p (specMapField k K f))) hE').toBlowupSeq
        (A k X p I hI E hE).toBlowupSeq
  final_eq_top :
    ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
      (p : X ⟶ Spec (CommRingCat.of k))
      [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
      [AlgebraicGeometry.QuasiCompact p]
      (I : X.IdealSheafData) (hI : NonzeroOnComponents I)
      (E : List X.IdealSheafData) (hE : CoordinatesDef2 p E),
      (A k X p I hI E hE).finalIdeal = ⊤
  smooth_pullback :
    ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
      (p : X ⟶ Spec (CommRingCat.of k))
      [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
      [AlgebraicGeometry.QuasiCompact p]
      (I : X.IdealSheafData) (hI : NonzeroOnComponents I)
      (E : List X.IdealSheafData) (hE : CoordinatesDef2 p E)
      (X' : Scheme.{u}) (p' : X' ⟶ Spec (CommRingCat.of k))
      [AlgebraicGeometry.Smooth p'] [AlgebraicGeometry.LocallyOfFiniteType p']
      [AlgebraicGeometry.QuasiCompact p']
      (φ : X' ⟶ X) [AlgebraicGeometry.Smooth φ] (_ : φ ≫ p = p')
      (hI' : NonzeroOnComponents (I.comap φ))
      (hE' : CoordinatesDef2 p' (E.map fun D => D.comap φ)),
      IsPullbackSeq φ
        (A k X' p' (I.comap φ) hI' (E.map fun D => D.comap φ) hE').toBlowupSeq
        (A k X p I hI E hE).toBlowupSeq
  smooth_pullback_strict :
    ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
      (p : X ⟶ Spec (CommRingCat.of k))
      [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
      [AlgebraicGeometry.QuasiCompact p]
      (I : X.IdealSheafData) (hI : NonzeroOnComponents I)
      (E : List X.IdealSheafData) (hE : CoordinatesDef2 p E)
      (X' : Scheme.{u}) (p' : X' ⟶ Spec (CommRingCat.of k))
      [AlgebraicGeometry.Smooth p'] [AlgebraicGeometry.LocallyOfFiniteType p']
      [AlgebraicGeometry.QuasiCompact p']
      (φ : X' ⟶ X) [AlgebraicGeometry.Smooth φ] [AlgebraicGeometry.Surjective φ]
      (_ : φ ≫ p = p')
      (hI' : NonzeroOnComponents (I.comap φ))
      (hE' : CoordinatesDef2 p' (E.map fun D => D.comap φ)),
      IsStrictPullbackSeq φ
        (A k X' p' (I.comap φ) hI' (E.map fun D => D.comap φ) hE').toBlowupSeq
        (A k X p I hI E hE).toBlowupSeq

namespace IsPrincAlg

theorem resolves {A : PrincAlg.{u}} (h : IsPrincAlg A)
    (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p]
    (I : X.IdealSheafData) (hI : NonzeroOnComponents I)
    (E : List X.IdealSheafData) (hE : CoordinatesDef2 p E) :
    (A k X p I hI E hE).Resolves :=
  (MarkedSeq.resolves_iff _).mpr (h.final_eq_top k X p I hI E hE)

end IsPrincAlg

end Hironaka
