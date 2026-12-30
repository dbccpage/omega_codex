import Gln.ArtinConjecture.AllFields.EveryField.Companions.GlobalTwistDefs
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Annihilation
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Determinant.Edge
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical PowerSeries
namespace ArtinAllFieldsProofs.RetractionZeroLocus.FamilySpecialization
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Companions₂ ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing ArtinAllFields.EF.MC
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {B : Base p} {F : Fld E} [B.Over F.G] {u : B.PrimesAboveP F.K} {𝒯 : Torus u.K}
  {R ν : Type} [CommRing R] [IsCNL R] [PComplete p R] [Fintype ν] [DecidableEq ν] {X S T T₁ : F.Lev}

def low (h : T₁ ≤ T) : T.LevelClassGroup →ₜ* T₁.LevelClassGroup := Cl.map le_rfl h

theorem low_toCl (h : T₁ ≤ T) (g : F.G) : low h (T.toCl g) = T₁.toCl g := congrArg (toCl _ _) (Subtype.ext (by simp))

def lift (r : Retr 𝒯 X T₁) (h : T₁ ≤ T) : Retr 𝒯 X T where
  φ := r.φ.comp (low h)
  here g := by simp only [ContinuousMonoidHom.comp_toFun, low_toCl]; exact r.here g
  away := ⟨fun w hw g hg => by simp only [ContinuousMonoidHom.comp_toFun, low_toCl]; exact r.away.triv w hw g hg,
    fun _ h => h.elim⟩

theorem lift_comp (r : Retr 𝒯 X T₁) (h : T₁ ≤ T) : (lift r h).φ.comp T.toCl = r.φ.comp T₁.toCl :=
  ContinuousMonoidHom.ext fun g => by simp [lift, low_toCl]

theorem rep_lift (x : MatRep F.G ν R) (r : Retr 𝒯 X T₁) (h : T₁ ≤ T) : (lift r h).rep x = r.rep x := by
  unfold Retr.rep; rw [lift_comp]

def dlift (r : CyclotomicRetraction 𝒯 X S T₁) (h : T₁ ≤ T) : CyclotomicRetraction 𝒯 X S T :=
  ⟨lift r.1 h, fun g => by simpa [lift, low_toCl] using r.2 g⟩


def tw (r : Retr 𝒯 X T) (γ : T.LevelClassGroup →ₜ* Multiplicative ℤ_[p]) (hγ : Tame X.set X.set γ) (hu : B.place u.emb ∈ X.set)
    (ψ : Multiplicative ℤ_[p] →ₜ* 𝒯.G) : Retr 𝒯 X T where
  φ := r.φ * ψ.comp γ
  here g := by
    have : γ (T.toCl (B.loc F.K u.emb g)) = 1 := hγ.triv _ hu _ (Annihilation.loc_mem_D u g)
    simp [this, r.here g]
  away := ⟨fun w hw g hg => by simp [r.away.triv w hw g hg, hγ.triv w hw.1 g hg], fun _ h => h.elim⟩

theorem d_psi (ψ : Multiplicative ℤ_[p] →ₜ* 𝒯.G) (h : 𝒯.d (ψ (.ofAdd 1)) = 1) (z) : 𝒯.d (ψ z) = 1 := by
  have e1 : ∀ a : ℤ_[p], 𝒯.E.ℓ (ψ (.ofAdd a)) = 1 := fun a =>
    PadicInt.denseRange_natCast.induction_on a
      (isClosed_eq ((𝒯.E.ℓ.continuous.comp ψ.continuous).comp continuous_ofAdd) continuous_const) fun n => by
        have := 𝒯.ℓ_eq (ψ (.ofAdd 1))
        rw [h, toAdd_one, PadicInt.coe_zero] at this
        rw [← nsmul_one, ofAdd_nsmul, map_pow, map_pow, ← ofAdd_toAdd (𝒯.E.ℓ _), ← this, ofAdd_zero, one_pow]
  have e2 : 𝒯.E.ℓ (ψ z) = 1 := by simpa using e1 z.toAdd
  have := 𝒯.ℓ_eq (ψ z)
  rw [e2, toAdd_one] at this
  exact toAdd_eq_zero.1 (PadicInt.coe_eq_zero.1 this)

def twistedCyclotomicRetraction (r : CyclotomicRetraction 𝒯 X S T) (γ : T.LevelClassGroup →ₜ* Multiplicative ℤ_[p]) (hγ : Tame X.set X.set γ) (hu : B.place u.emb ∈ X.set)
    (ψ : Multiplicative ℤ_[p] →ₜ* 𝒯.G) (hd : 𝒯.d (ψ (.ofAdd 1)) = 1) : CyclotomicRetraction 𝒯 X S T :=
  ⟨tw r.1 γ hγ hu ψ, fun g => by simp [tw, d_psi ψ hd, r.2 g]⟩

theorem rep_tw (x : MatRep F.G ν R) (r : Retr 𝒯 X T) (γ : T.LevelClassGroup →ₜ* Multiplicative ℤ_[p]) (hγ : Tame X.set X.set γ)
    (hu : B.place u.emb ∈ X.set) (ψ : Multiplicative ℤ_[p] →ₜ* 𝒯.G) (hd : 𝒯.d (ψ (.ofAdd 1)) = 1) :
    (tw r γ hγ hu ψ).rep x = (r.rep x).twist ((Iwasawa.univChar (PowerSeries R) 𝒯.G).comp ((ψ.comp γ).comp T.toCl).toMonoidHom) := by
  have h1 : 𝒯.d.comp ((tw r γ hγ hu ψ).φ.comp T.toCl).toMonoidHom = 𝒯.d.comp (r.φ.comp T.toCl).toMonoidHom :=
    MonoidHom.ext fun g => by simp [tw, d_psi ψ hd]
  have h2 : (Iwasawa.univChar (PowerSeries R) 𝒯.G).comp ((tw r γ hγ hu ψ).φ.comp T.toCl).toMonoidHom =
      (Iwasawa.univChar (PowerSeries R) 𝒯.G).comp ((ψ.comp γ).comp T.toCl).toMonoidHom *
      (Iwasawa.univChar (PowerSeries R) 𝒯.G).comp (r.φ.comp T.toCl).toMonoidHom :=
    MonoidHom.ext fun g => by simp [tw, mul_comm]
  unfold Retr.rep; simp only; rw [h1, h2, Annihilation.twist_mul]

section power
open ArtinAllFields.EF.MC.Annihilation
local instance isCNL_iwasawaAlgebra₂ : IsCNL (𝕀 R 𝒯.G) := {}

theorem univ_power (ψ : Multiplicative ℤ_[p] →ₜ* 𝒯.G) {g₀ : 𝒯.G} (h1 : ψ (.ofAdd 1) = g₀) (a : Multiplicative ℤ_[p]) :
    ((Iwasawa.univChar (PowerSeries R) 𝒯.G (ψ a) : (𝕀 R 𝒯.G)ˣ) : 𝕀 R 𝒯.G) =
      (Annihilation.power (Iwasawa.of (PowerSeries R) g₀ - 1 : 𝕀 R 𝒯.G) a : 𝕀 R 𝒯.G) := by
  have c : IsCont (𝕀 R 𝒯.G) fun z : ℤ_[p] => ((Iwasawa.univChar (PowerSeries R) 𝒯.G (ψ (.ofAdd z)) : (𝕀 R 𝒯.G)ˣ) : 𝕀 R 𝒯.G) :=
    (Det.isCont_char (Iwasawa.univChar (PowerSeries R) 𝒯.G) fun g => by simpa using Det.of_sub (R := PowerSeries R) g).comp
      (ψ.continuous.comp continuous_ofAdd)
  have := Annihilation.power_eq (Det.of_sub (R := PowerSeries R) g₀) c (fun n => by
    rw [← nsmul_one, ofAdd_nsmul, map_pow, h1, map_pow, Units.val_pow_eq_pow_val, add_sub_cancel]; simp) a.toAdd
  simpa using this.symm
end power

end ArtinAllFieldsProofs.RetractionZeroLocus.FamilySpecialization
