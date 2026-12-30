import Gln.ArtinConjecture.AllFields.SphereSpectrum.OperatorDefs
noncomputable section
namespace ArtinAllFields.SphereSpectrum.SmithTheory
open Matrix Ch ArtinAllFields.Cx
variable {p N : ℕ} {K L R Q Q' : Type} [Field K] [NumberField K] [Field L] [NumberField L] [CommRing R] (X : Side p K) (S : Set (Pl K))

variable (K N) in
abbrev Torus : Type := Fin N → (Af K)ˣ

variable (θ : Torus N K →* Equiv.Perm Q) (χ : Torus N K →* Rˣ)

def permRep : Representation R (Torus N K) (Q → R) where
  toFun t := (χ t : R) • LinearMap.funLeft R R (θ t).symm
  map_one' := by ext; simp [Equiv.Perm.one_def]
  map_mul' s t := by ext; simp [Equiv.Perm.mul_def]; ring

@[simp] theorem permRep_apply (t w q) : permRep θ χ t w q = χ t * w ((θ t).symm q) := rfl

abbrev inducedCoefficientModule : Submodule R (GA K N → Q → R) := coef S (cong p K N) (ind X S (permRep θ χ))

def Smooth {Y : Type} (f : Torus N K → Y) : Prop := IsLocallyConstant fun t => f (part S ∘ t)

variable (p) in
def IsNeatAction : Prop := ∀ (t : Torus N K) q, t ^ p = 1 → θ (part S ∘ t) q = q → ∃ v ∈ S, ∀ i, ev v (t i).val = 1

variable (p N) in
abbrev Lat : Type := GA K N ⧸ (cong p K N).comap (part Sᶜ)

inductive Space.Rel : (Σ _ : Q, GA K N) → (Σ _ : Q, GA K N) → Prop
  | flag (q a b t) : X.IsTri b t → Rel ⟨q, a * part S b⟩ ⟨θ (part S ∘ t) q, a⟩
  | lat (q a u) : u ∈ cong p K N → Rel ⟨q, a * part Sᶜ u⟩ ⟨q, a⟩

def Space : Type := Quot (Space.Rel X S θ)

instance : TopologicalSpace (Space X S θ) := inferInstanceAs (TopologicalSpace (Quot _))

def Space.mk (a : GA K N) (q : Q) : Space X S θ := Quot.mk _ ⟨q, a⟩

def supp (f : GA K N → Q → R) : Set (Space X S θ) := {y | ∃ a q, Space.mk X S θ a q = y ∧ f a q ≠ 0}

variable {X S θ}

theorem Space.mk_surjective (y : Space X S θ) : ∃ a q, mk X S θ a q = y := Quot.inductionOn y fun x => ⟨x.2, x.1, rfl⟩

def Space.lat (y : Space X S θ) : Lat p N S := (Quot.out y).2

def Space.map (Y : Side p L) (T : Set (Pl L)) (θ' : Torus N L →* Equiv.Perm Q') (g : GA L N) (i : K →+* L) (m : Q → Q') (y : Space X S θ) :
    Space Y T θ' := .mk Y T θ' (g * adelicGeneralLinearMap i (Quot.out y).2) (m (Quot.out y).1)

@[simps] def pullFn (g : GA L N) (i : K →+* L) (m : Q → Q') : (GA L N → Q' → R) →ₗ[R] GA K N → Q → R :=
  ⟨⟨fun f a q => f (g * adelicGeneralLinearMap i a) (m q), fun _ _ => rfl⟩, fun _ _ => rfl⟩

variable (X S θ)

structure IsOver (Y : Side p L) (T : Set (Pl L)) (θ' : Torus N L →* Equiv.Perm Q') (i : K →+* L) (m : Q → Q') : Prop where
  side : below i ⁻¹' X.P = Y.P
  lev : below i ⁻¹' S = T
  eqv : ∀ t q, m (θ (part S ∘ t) q) = θ' (part T ∘ ideleMap i ∘ t) (m q)

end ArtinAllFields.SphereSpectrum.SmithTheory
