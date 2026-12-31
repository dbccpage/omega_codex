import Gln.ArtinConjecture.AllFields.Monodromy.CharacterPoints
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Overconvergence
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Ultrapowers.FaithfulFlatness
noncomputable section
namespace ArtinAllFields.EF.MC
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing Iwasawa PowerSeries
variable {p : ℕ} [Fact p.Prime] (R : Type) {R' : Type} [CommRing R] [IsCNL R] [CommRing R'] [IsCNL R']

def 𝕆 : Type := Bdry ((maximalIdeal R).map (PowerSeries.C (R := R))) X

namespace 𝕆
instance instCommRing : CommRing (𝕆 R) := inferInstanceAs (CommRing (Bdry _ _))
instance instAlgebra : Algebra R (𝕆 R) := inferInstanceAs (Algebra R (Bdry _ _))
def of : R⟦X⟧ →+* 𝕆 R := algebraMap _ (Bdry _ _)
variable {R}
def map (f : R →+* R') [IsLocalHom f] : 𝕆 R →+* 𝕆 R' :=
  Bdry.lift (B := Bdry ((maximalIdeal R').map (PowerSeries.C (R := R'))) X) (Bdry.ideal ((maximalIdeal R').map (PowerSeries.C (R := R'))) X) ((algebraMap R'⟦X⟧ _).comp (PowerSeries.map f))
    (by
      rw [Ideal.map_map, Ideal.map_le_iff_le_comap]
      intro a h
      simp only [Ideal.mem_comap, RingHom.comp_apply, map_C]
      exact Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem (PowerSeries.C (R := R')) (map_nonunit f a h)))
    (by simpa using Bdry.isUnit_T _ _)
def coeff (k : ℤ) (x : 𝕆 R) : R := Classical.epsilon fun c => ∀ (e m l : ℕ) (s : R⟦X⟧), k + m = l →
  x * of R X ^ m - of R s ∈ (maximalIdeal R ^ e).map (algebraMap R _) → c - s.coeff l ∈ maximalIdeal R ^ e
end 𝕆

open Classical in
def asHom {M N : Type} [Monoid M] [Monoid N] (f : M → N) : M →* N := if h : ∃ φ : M →* N, ⇑φ = f then h.choose else 1

variable (G : Type) [CommGroup G] [TopologicalSpace G]
scoped instance instPCompletePowerSeries [PComplete p R] : PComplete p R⟦X⟧ := .of_mem (maximalIdeal _) fun h =>
  PComplete.mem_maximalIdeal p R (by simpa using h.map constantCoeff)
scoped instance instIsCNLIwasawaOfZpFiniteOfPComplete [IsFiniteZpModule p G] [PComplete p R] : IsCNL (Iwasawa R G) := {}
scoped instance instIsCNLUltraRing : IsCNL (UltraRing R) := {}
scoped instance instPCompleteUltraRing [PComplete p R] : PComplete p (UltraRing R) := .of_mem (maximalIdeal _) <| by
  simpa using map_nonunit (algebraMap R (UltraRing R)) _ (PComplete.mem_maximalIdeal p R)
abbrev 𝕀 : Type := Iwasawa R⟦X⟧ G
abbrev 𝔸 : Type := Iwasawa (𝕆 R) G
def inc : 𝕀 R G →+* 𝔸 R G := mapCoeff G (𝕆.of R)
def onePow [PComplete p R] : Multiplicative ℤ_[p] →* R⟦X⟧ˣ := MonoidHom.toHomUnits
  { toFun a := (binomialSeries ℤ_[p] a.toAdd).map (padicIntHom p R), map_one' := by simp, map_mul' := by simp }

variable {R G}
def measureRingMap (f : R →+* R') [IsLocalHom f] : 𝔸 R G →+* 𝔸 R' G := mapCoeff G (𝕆.map f)
def co (θ : 𝔸 R G) (U : OpenSubgroup G) (g : G) (k : ℤ) : R := ((proj U θ).coeff (g : G ⧸ U.toSubgroup)).coeff k
def HasPole (N : ℕ → ℕ) (θ : 𝔸 R G) : Prop := ∀ e (U : OpenSubgroup G), (∀ g : G, g ^ ringChar (ResidueField R) ^ e ∈ U) →
  ∀ g (k : ℤ), k + N e < 0 → co θ U g k ∈ maximalIdeal R ^ e

section
variable {A : Type} [CommRing A]
def Supp (s : Set G) (θ : Iwasawa A G) : Prop := ∀ U q, (proj U θ).coeff q ≠ 0 → ∃ g ∈ s, (g : G ⧸ U.toSubgroup) = q
def part (s : Set G) (θ : Iwasawa A G) : Iwasawa A G := Classical.epsilon fun a => Supp s a ∧ Supp sᶜ (θ - a)
open Classical in
def nm [IsFiniteZpModule p G] (U : OpenSubgroup G) (θ : Iwasawa A G) : Iwasawa A G :=
  letI := Fintype.ofFinite (G ⧸ U.toSubgroup)
  (Matrix.of fun a b : G ⧸ U.toSubgroup => part {g : G | (g : G ⧸ U.toSubgroup) = a / b} θ).det
end

def Star [IsFiniteZpModule p G] (J : Ideal R) (U : OpenSubgroup G) (θ Ξ : 𝔸 R G) : Prop :=
  ∃ u, nm U θ * Ξ ^ U.index - inc R G u * θ ^ U.index * nm U Ξ ∈ J.map (algebraMap R _)

def Sim (H : Subgroup G) (θ Ξ : 𝔸 R G) : Prop := ∃ u b, IsUnit u ∧ IsUnit b ∧ Supp H b ∧ θ = inc R G u * b * Ξ

end ArtinAllFields.EF.MC
