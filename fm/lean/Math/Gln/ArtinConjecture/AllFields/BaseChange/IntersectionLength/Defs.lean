import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Main
noncomputable section
namespace ArtinAllFields.BaseChange₃
open ArtinSoluble Iwasawa

def MemAt {A : Type} [CommRing A] (𝔭 I : Ideal A) (x : A) : Prop := ∃ s ∉ 𝔭, s * x ∈ I

def Cuts {A : Type} [CommRing A] (J : Ideal A) (m R : ℕ) : Prop :=
  ∃ h : Fin m → A, (∀ i, ¬ IsUnit (h i)) ∧ Module.length A (A ⧸ J ⊔ Ideal.span (Set.range h)) ≤ R

variable {p : ℕ} (W Γ : Type) [CommRing W] [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [PComplete p W]

def comul : Iwasawa W Γ →ₐ[W] Iwasawa (Iwasawa W Γ) Γ :=
  (prodEquiv W Γ Γ).toAlgHom.comp (push W ((ContinuousMonoidHom.id Γ).prod (ContinuousMonoidHom.id Γ)))

variable {W Γ}

theorem comul_of (g : Γ) : comul W Γ (of W g) = algebraMap (Iwasawa W Γ) _ (of W g) * of (Iwasawa W Γ) g := by
  simp [comul, prodEquiv_of]

def CutsAt (𝔭 : Ideal (Iwasawa W Γ)) [𝔭.IsPrime] (I : Ideal (Iwasawa W Γ)) (A : Set Γ) (m R : ℕ) : Prop :=
  Cuts ((I.map (comul W Γ) ⊔ augIdeal _ A).map (mapCoeff Γ (algebraMap _ 𝔭.ResidueField))) m R

end ArtinAllFields.BaseChange₃
