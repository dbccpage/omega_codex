import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Main
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Defs
noncomputable section
namespace ArtinAllFields
open ArtinSoluble Iwasawa IsLocalRing

class IsCoef (p : outParam ℕ) (O : Type) [CommRing O] : Prop extends CA.IsCNL O where
  [isDomain : IsDomain O]
  [charZero : CharZero O]
  [isAlgClosed : IsAlgClosed (ResidueField O)]
  maximalIdeal_eq : maximalIdeal O = Ideal.span {(p : O)}

attribute [instance 50] IsCoef.isDomain IsCoef.charZero IsCoef.isAlgClosed

variable {p : ℕ} {O R R' Γ Δ : Type} [CommRing O] [CommRing R] [CommRing R'] [CommGroup Γ] [TopologicalSpace Γ]
  [CommGroup Δ] [TopologicalSpace Δ]

instance (priority := high) IsCoef.isLocalRing' [h : IsCoef p O] : IsLocalRing O := h.isLocalRing

instance (priority := high) IsCoef.pComplete [IsCoef p O] : PComplete p O :=
  .of_mem (maximalIdeal O) (IsCoef.maximalIdeal_eq.ge (Ideal.mem_span_singleton_self _))

variable (p O) in
theorem nonempty_padicIntHom [Fact p.Prime] [h : PComplete p O] : Nonempty (ℤ_[p] →+* O) := by
  have := h.out
  have f : ∀ n, ZMod (p ^ n) →+* O ⧸ Ideal.span {(p : O)} ^ n := fun n =>
    ZMod.castHom (m := ringChar (O ⧸ Ideal.span {(p : O)} ^ n)) (ringChar.dvd (by
      rw [← map_natCast (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem, Nat.cast_pow]
      exact Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) n)) _
  refine ⟨IsAdicComplete.liftRingHom (Ideal.span {(p : O)}) (fun n => (f n).comp (PadicInt.toZModPow n)) fun {m n} h => ?_⟩
  rw [← PadicInt.zmod_cast_comp_toZModPow m n h, ← RingHom.comp_assoc, ← RingHom.comp_assoc]
  exact congrArg (RingHom.comp · _) (Subsingleton.elim _ _)

variable (p O) in
def padicIntHom [Fact p.Prime] [PComplete p O] : ℤ_[p] →+* O := (nonempty_padicIntHom p O).some

def measureIntegral [Fact p.Prime] (μ : Iwasawa R Γ) (f : Γ → ℤ_[p]) : R :=
  Classical.epsilon fun r => ∀ (n : ℕ) (U : OpenSubgroup Γ) (c : Γ ⧸ U.toSubgroup → ℤ),
    (∀ g : Γ, (p : ℤ_[p]) ^ n ∣ f g - c g) → (p : R) ^ n ∣ r - (proj U μ).coeff.sum fun g a => a * c g

variable (O Γ) in
def tors : Ideal (Iwasawa O Γ) := augIdeal O (CommGroup.torsion Γ : Set Γ)

abbrev Pt (O Γ R : Type) [CommRing O] [CommGroup Γ] [TopologicalSpace Γ] [CommRing R] : Type := Iwasawa O Γ →+* R

namespace Pt
variable (O Γ) in
def univ : Pt O Γ (Iwasawa O Γ) := RingHom.id _
variable (x : Pt O Γ R)
def chr : Γ →* Rˣ := (Units.map x.toMonoidHom).comp (univChar O Γ)
def map (g : R →+* R') : Pt O Γ R' := g.comp x
def pull (φ : Δ →ₜ* Γ) : Pt O Δ R := x.comp (push O φ).toRingHom
abbrev fst (y : Pt O (Γ × Δ) R) : Pt O Γ R := y.pull (.inl Γ Δ)
abbrev snd (y : Pt O (Γ × Δ) R) : Pt O Δ R := y.pull (.inr Γ Δ)
abbrev centre [IsLocalRing R] : Ideal (Iwasawa O Γ) := (maximalIdeal R).comap x
def zp [Fact p.Prime] [IsFiniteZpModule p Γ] [PComplete p O] : Pt ℤ_[p] Γ R := x.comp (mapCoeff Γ (padicIntHom p O))

variable [IsFiniteZpModule p Γ]
open Classical in
def ofChr (ι : O →+* R) (η : Γ →* Rˣ) : Pt O Γ R :=
  let J : Ideal R := Ideal.span (insert (p : R) (Set.range fun g => (η g : R) - 1))
  if _ : IsAdicComplete J R then
    eval ι J η (.of_sub_one_mem (Ideal.subset_span (.inl rfl)) fun g => Ideal.subset_span (.inr ⟨g, rfl⟩))
  else ι.comp (aug O Γ).toRingHom

variable [PComplete p O]
def germ (Δ : Type) [CommGroup Δ] [TopologicalSpace Δ] [IsFiniteZpModule p Δ] : Pt O (Γ × Δ) (Iwasawa R Δ) :=
  (mapCoeff Δ x).comp (prodEquiv O Γ Δ).toAlgHom.toRingHom
def taylor : Pt O Γ (Iwasawa R Γ) := (x.germ Γ).pull (.diag Γ)
def twist (η : Γ →* Rˣ) : Pt O Γ R := x.taylor.map (ofChr (.id R) η)

end Pt
end ArtinAllFields
