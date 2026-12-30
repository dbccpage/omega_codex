import Gln.ForMathlib.LFunction.Artin.Frobenius
import Gln.GaussianModel.AbcAndZeta.Lift.FiltrationCone.LocalPairing
import Gln.GaussianModel.AbcAndZeta.Lift.DigitPoint.Periods
import Gln.GaussianModel.AbcAndZeta.Lift.DigitPoint.Basic
later_mathlib

open NumberField Function Discrete CatZeroCone EuclideanCone ModP Filter FastGrowingBounds Module LatticeBox
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace FiltrationCone

structure LocalFrame {F : Type} [Field F] [NumberField F] (G : FiltrationCone F)
    (R κ δ : Type) [CommRing R]
    extends SplittingHoms F R κ, place : ResiduePoint (𝓞 F) where
  basis : Basis δ ℤ R

namespace LocalFrame

variable {F R κ δ : Type} [Field F] [NumberField F] [CommRing R] {G : FiltrationCone F}
  (Φ : LocalFrame G R κ δ) {s s' : κ}

def residueMap (s : κ) : R →+* AlgebraicClosure (ZMod Φ.p) :=
  Φ.toResidue.comp ((Pi.evalRingHom _ s).comp Φ.hom)

structure IsFrobenius (φ : Frobenius κ Φ.p) : Prop where
  exists_injOn : ∀ k₀, ∃ r, Set.InjOn Φ.toResidue (Set.range (Φ.hom r)) ∧
    ∀ k, Φ.hom r k = Φ.hom r k₀ → k = k₀
  residueMap_apply : ∀ s x, Φ.residueMap (φ.c s) x = Φ.residueMap s x ^ Φ.p

variable {Φ} {φ : Frobenius κ Φ.p} (h : Φ.IsFrobenius φ)
include h

theorem IsFrobenius.residueMap_pow_apply (k : ℕ) (s : κ) (v : R) :
    Φ.residueMap ((φ.c ^ k) s) v = Φ.residueMap s v ^ Φ.p ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, h.residueMap_apply, ih, pow_succ, pow_mul]

end LocalFrame

variable {F R κ δ β : Type} [Field F] [NumberField F] [CommRing R] [Fintype κ] [DecidableEq κ]
  {A : FiltrationCone F} {Φ : LocalFrame A R κ δ}

namespace UniformMod

variable [Fintype δ] {ω : Basis δ ℤ R} {m : ℕ} {V U : SampleSpace → R} {Z : SampleSpace → β}
  (h : UniformMod (ω.prod ω) m (pair V U) Z)
include h

theorem _root_.LatticeBox.UniformMod.fst :
    UniformMod ω m V Z := h.map (.fst R R) Prod.fst_surjective

theorem _root_.LatticeBox.UniformMod.snd :
    UniformMod ω m U Z := h.map (.snd R R) Prod.snd_surjective

theorem _root_.LatticeBox.UniformMod.swap : UniformMod (ω.prod ω) m (pair U V) Z :=
  h.map (.mk' Prod.swap fun _ _ => rfl) Prod.swap_surjective

theorem _root_.LatticeBox.UniformMod.pair_add_smul (u : R) :
    UniformMod (ω.prod ω) m (pair (V + u • U) U) Z :=
  h.map (.mk' (fun x => (x.1 + u * x.2, x.2)) fun x y => by simp [mul_add, add_add_add_comm])
    fun x => ⟨(x.1 - u * x.2, x.2), by simp⟩

end UniformMod

namespace LocalFrame

variable (Φ) in
abbrev pairing : LocalPairing A Φ.place := localPairing _

variable (Φ)

abbrev reducedDigitPoint (a : κ → DigitProfile) (V : SampleSpace → R) : A.LimitFibre Φ.place :=
  Φ.place.red (Φ.digitPoint A a V)

abbrev reducedInfo (Z : SampleSpace → β) : A.LimitFibre Φ.place := Φ.place.red (info _ Z)

abbrev pairSheetImages (V U : SampleSpace → R) := concat (Φ.hom ∘ V) (Φ.hom ∘ U)

variable {Φ} {V U : SampleSpace → R}

omit [Fintype κ] [DecidableEq κ] in
theorem isLocal_pairSheetImages (hV : IsLocal V) (hU : IsLocal U) : IsLocal (Φ.pairSheetImages V U) :=
  (hV.comp _).concat (hU.comp _)

end LocalFrame

omit [Fintype κ] in
theorem isFrobenius_intCoordinates [Finite κ] (P : ResiduePoint (𝓞 F)) :
    LocalFrame.IsFrobenius (G := A) ⟨.intCoordinates F κ, P, Pi.basisFun ℤ κ⟩
      ⟨1, P.prime.out.one_lt⟩ where
  exists_injOn k₀ := by
    have value (k) : (SplittingHoms.intCoordinates F κ).hom (Pi.single k₀ 1) k =
        if k = k₀ then 1 else 0 := by simp [SplittingHoms.intCoordinates, Pi.single_apply]
    refine ⟨Pi.single k₀ 1, ?_, by simp [value]⟩
    rintro _ ⟨k, rfl⟩ _ ⟨k', rfl⟩
    by_cases k = k₀ <;> by_cases k' = k₀ <;> simp [*]
  residueMap_apply k x := by
    simp [LocalFrame.residueMap, SplittingHoms.intCoordinates, ← frobenius_def]

theorem eventually_isFrobenius (ω : Basis δ ℤ (𝓞 F)) :
    ∀ᶠ p in atTop, ∀ (κ : Type) [Fintype κ] {𝔭 c}, 𝔭.residueChar = p → ActsAsPow c p 𝔭 →
      LocalFrame.IsFrobenius (G := A) ⟨.pi .galois κ, 𝔭.point, ω.power κ⟩ (.ofMul _ κ c) := by
  classical
  obtain ⟨v, -⟩ := PadicPoint.exists_lt_p F 0
  choose u hu using fun τ : Gal(F/ℚ) => SplittingHoms.galois.surjective v 1 (Pi.single τ 1)
  replace hu (τ τ') : v.toZModPow 1 (τ' • u τ) = if τ' = τ then 1 else 0 :=
    (congrFun (hu τ) τ').trans (Pi.single_apply ..)
  let S := insert 0 (Set.range fun x : Gal(F/ℚ) × Gal(F/ℚ) => x.1 • u x.2)
  filter_upwards [ResiduePoint.eventually_injOn_toResidue (S := S) ((Set.finite_range _).insert 0)]
    with _ apart κ _ 𝔭 c rfl hc
  refine { exists_injOn := fun (i, τ) => ?_, residueMap_apply := ?_ }
  ·
    let r : κ → 𝓞 F := Pi.single i (u τ)
    have values (k : κ × Gal(F/ℚ)) : k.2 • r k.1 ∈ S := by
      by_cases eq : k.1 = i <;> simp [S, r, eq]
    refine ⟨r, (apart _ rfl).mono (Set.range_subset_iff.2 values), ?_⟩
    rintro ⟨i', τ'⟩ (same : τ' • r i' = τ • r i)
    have : Fact (1 < v.p ^ 1) := ⟨by simpa using v.prime.out.one_lt⟩
    have one : v.toZModPow 1 (τ' • r i') = 1 := by simp [same, r, hu]
    obtain rfl : i' = i := by_contra fun ne => by simp [r, ne] at one
    simpa [r, hu] using one
  ·
    rintro ⟨i, τ⟩ x
    show 𝔭.point.toResidue ((c * τ) • x i) = 𝔭.point.toResidue (τ • x i) ^ 𝔭.residueChar
    have ker_eq : RingHom.ker 𝔭.point.toResidue = 𝔭.asIdeal := 𝔭.exists_ringHom_ker_eq.choose_spec
    have congruent : c • τ • x i - (τ • x i) ^ 𝔭.residueChar ∈ 𝔭.asIdeal := hc (τ • x i)
    rwa [← map_pow, ← RingHom.sub_mem_ker_iff, ker_eq, mul_smul]

end FiltrationCone
