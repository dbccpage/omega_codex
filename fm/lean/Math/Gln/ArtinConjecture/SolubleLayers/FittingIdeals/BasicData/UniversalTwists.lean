import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Complexes.Axis

noncomputable section
namespace ArtinSoluble

def MatRep.twistBy {G T ι A : Type} [Group G] [TopologicalSpace G] [CommGroup T] [TopologicalSpace T] [Fintype ι]
    [DecidableEq ι] [CommRing A] (ρ : MatRep G ι A) (γ : G →ₜ* T) : MatRep G ι (Iwasawa A T) :=
  (ρ.base (Iwasawa A T)).twist ((Iwasawa.univChar A T).comp γ.toMonoidHom)

theorem MatRep.twistBy_apply {G T ι A : Type} [Group G] [TopologicalSpace G] [CommGroup T] [TopologicalSpace T] [Fintype ι]
    [DecidableEq ι] [CommRing A] (ρ : MatRep G ι A) (γ : G →ₜ* T) (g : G) (i j : ι) :
    ρ.twistBy γ g i j = Iwasawa.of A (γ g) * algebraMap A _ (ρ g i j) := rfl

namespace R.Setting
open Polynomial

variable {p : ℕ} [Fact p.Prime] (D : Setting p) (A : Type) [CommRing A]

def side : Bool → ImagQuad p
  | false => D.E
  | true => D.E.star

@[simp] theorem side_false : D.side false = D.E := rfl
@[simp] theorem side_true : D.side true = D.E.star := rfl
@[simp] theorem side_E (t : Bool) : (D.side t).E = D.E.E := by cases t <;> rfl

def branch : Bool → D.GK →* Aˣ
  | false => 1
  | true => D.ωK A

@[simp] theorem branch_false : D.branch A false = 1 := rfl
@[simp] theorem branch_true : D.branch A true = D.ωK A := rfl

variable {A}

@[simp] theorem map_branch {B : Type} [CommRing B] (f : A →+* B) (b : Bool) (g : D.GK) :
    f (D.branch A b g) = D.branch B b g := by cases b <;> simp

abbrev univ {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : MatRep D.GK ι A) (b : Bool) (S : Set (Place p)) :
    MatRep D.GK ι (Iwasawa A (Cl D.K.toSubgroup S)) :=
  (ρ.twist (D.branch A b)).twistBy (toCl D.K.toSubgroup S)

def someFrob (U : LimitField p) (h : U ≤ D.K) (w : Place p) : D.GK :=
  ⟨(w.exists_isFrob U).choose, h (w.exists_isFrob U).choose_spec.1⟩

theorem isFrob_someFrob (U : LimitField p) (h : U ≤ D.K) (w : Place p) : w.IsFrob U (D.someFrob U h w) :=
  (w.exists_isFrob U).choose_spec

def eulerPoly [Algebra ℤ_[p] A] (b : Bool) (φ : D.GK) (H : A[X]) : A[X] :=
  H.comp (C (algebraMap ℤ_[p] A (D.sqrtEps φ) * D.branch A b φ) * X)

variable {D} in
theorem CStable.mem_of_c_smul {S : Set (Place p)} (h : D.CStable S) (hS : IsStable D.K S) (w : Place p)
    (hw : D.c • w ∈ S) : w ∈ S :=
  (hS.smul_mem_iff (D.N_le_K D.c_sq)).1 (mul_smul D.c D.c w ▸ h _ hw)

def clFlip {S : Set (Place p)} (hS : IsStable D.K S) (h : D.CStable S) :
    Cl D.K.toSubgroup S →ₜ* Cl D.K.toSubgroup S :=
  (Cl.conj D.c (fun _ hx => D.conj_mem_K D.c_mem_F hx) (h.mem_of_c_smul hS))⁻¹

end R.Setting
end ArtinSoluble
