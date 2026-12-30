import Gln.GaussianModel.Cohomology.Motive.IntersectionNumbers
noncomputable section
namespace GaussianCohomology
open RamanujanBound Variety GaussianFoundations.Laurent ClassSpace
open ContinuousLinearMap (compL)
variable {k R : Type} [Field k] [OpField R] [Algebra k R] {X Y Z X' Y' : Variety k} [X.Projective] [Y.Projective] [Z.Projective] [X'.Projective] [Y'.Projective]

variable (X Y) in
abbrev CorrespondenceSpace (R : Type) [OpField R] [Algebra k R] := ClassSpace (X.prod Y) R

namespace CorrespondenceSpace

@[irreducible] def app : CorrespondenceSpace X Y R →L[ℝ] ClassSpace X R →L[ℝ] ClassSpace Y R := compL ℝ _ _ _ (push (X.snd Y)) ∘L (mulL _ R).bilinearComp (.id ..) (pull (X.fst Y))

@[irreducible] def comp : CorrespondenceSpace Y Z R →L[ℝ] CorrespondenceSpace X Y R →L[ℝ] CorrespondenceSpace X Z R := compL ℝ _ _ _ (push ((X.prod Z).fst Y)) ∘L
  (mulL _ R).bilinearComp (pull ((snd ..).pair ((snd ..).comp (fst ..)))) (pull (((fst ..).comp (fst ..)).pair (snd ..)))

@[irreducible] def transpose : CorrespondenceSpace X Y R →L[ℝ] CorrespondenceSpace Y X R := pull ((Y.snd X).pair (Y.fst X))

@[irreducible] def trace : CorrespondenceSpace X X R →L[ℝ] ℝ := chi ∘L pull ((Map.id X).pair (.id X))

@[irreducible] def mult : ClassSpace X R →L[ℝ] CorrespondenceSpace X X R := push ((Map.id X).pair (.id X))

variable (X) in
def Δ : CorrespondenceSpace X X R := mult 1

def graph (f : Map X Y) [f.Linear] : CorrespondenceSpace X Y R := push ((Map.id X).pair f) 1

@[irreducible] def tensor : CorrespondenceSpace X Y R →L[ℝ] CorrespondenceSpace X' Y' R →L[ℝ] CorrespondenceSpace (X.prod X') (Y.prod Y') R :=
  (mulL _ R).bilinearComp (pull ((fst ..).prodMap (fst ..))) (pull ((snd ..).prodMap (snd ..)))

scoped notation3:80 ψ:81 " ⊚ " φ:80 => CorrespondenceSpace.comp ψ φ
scoped notation3:max φ:max "ᵀ" => CorrespondenceSpace.transpose φ
scoped notation3:74 φ:75 " ⊛ " ψ:75 => CorrespondenceSpace.tensor φ ψ

structure _root_.GaussianCohomology.IsProj (e : CorrespondenceSpace X X R) : Prop where
  idem : e ⊚ e = e
  symm : eᵀ = e

variable [X.IsSmooth] [Y.IsSmooth] [Z.IsSmooth] [X'.IsSmooth] [Y'.IsSmooth] (φ : CorrespondenceSpace X Y R) (x : ClassSpace X R)

theorem app_def : app φ x = push (X.snd Y) (φ * pull (fst ..) x) := by simp [app]
theorem comp_def (ψ : CorrespondenceSpace Y Z R) :
    ψ ⊚ φ = push ((X.prod Z).fst Y) (pull ((snd ..).pair ((snd ..).comp (fst ..))) ψ * pull (((fst ..).comp (fst ..)).pair (snd ..)) φ) := by simp [comp]
theorem transpose_def : φᵀ = pull ((Y.snd X).pair (Y.fst X)) φ := by rw [transpose]
theorem trace_def (φ : CorrespondenceSpace X X R) : trace φ = chi (pull ((Map.id X).pair (.id X)) φ) := by simp [trace]
theorem mult_def : mult x = push ((Map.id X).pair (.id X)) x := by rw [mult]
theorem Δ_def : Δ X = push ((Map.id X).pair (.id X)) (1 : ClassSpace X R) := mult_def 1
theorem tensor_def (ψ : CorrespondenceSpace X' Y' R) : φ ⊛ ψ = pull ((fst ..).prodMap (fst ..)) φ * pull ((snd ..).prodMap (snd ..)) ψ := by simp [tensor]

end CorrespondenceSpace
end GaussianCohomology
