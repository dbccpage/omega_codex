import Gln.ArtinConjecture.GaloisFields.LFunctions.PolarDecomposition.AbstractDecomposition
import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.BasicEstimates
set_option autoImplicit false
open Complex Filter Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.ContourPairFactorBound
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6

def tf (k : Fin 4) (x : ℂ) : ℂ :=
  match k with
  | 0 => x
  | 1 => -x
  | 2 => conj x
  | 3 => -conj x

theorem abs_re_tf (k : Fin 4) (x : ℂ) : |(tf k x).re| = |x.re| := by
  fin_cases k <;> simp [tf]
theorem abs_im_tf (k : Fin 4) (x : ℂ) : |(tf k x).im| = |x.im| := by
  fin_cases k <;> simp [tf]
theorem fourfoldTransform_sub (k : Fin 4) (x y : ℂ) : tf k (x - y) = tf k x - tf k y := by
  fin_cases k <;> simp [tf] <;> ring

def hs (k : Fin 4) : Bool :=
  match k with
  | 0 => false
  | 1 => true
  | 2 => true
  | 3 => false

def mp {B : Base} (sg : Bool) (k : Fin 4) (a : Ptc B) : Ptc B := (if sg then B.star a.1 else a.1, tf k a.2)

variable {B : Base} (W : TowerWithFamilies B) (c : Consts) (i : W.Fam)

theorem halves_eq (hst : ∀ π : B.Form, B.star (B.star π) = π) {ξ : KindPoint B} {l : List (Ptc B)}
    (hl : l ∈ Halves ξ) : ∃ k : Fin 4, l = (kindPointMembers ξ).map (mp (hs k) k) := by
  simp only [Halves, Set.mem_insert_iff, Set.mem_singleton_iff] at hl
  rcases hl with rfl | rfl | rfl | rfl
  · exact ⟨0, by rw [List.map_congr_left (f := mp (hs 0) 0) (g := id) (fun a _ => rfl), List.map_id]⟩
  · exact ⟨1, by simp [hmL, mp, hs, tf]⟩
  · exact ⟨2, by simp [cjL, mp, hs, tf]⟩
  · exact ⟨3, by simp [cjL, hmL, mp, hs, tf, hst]⟩

theorem hat_eq (hst : ∀ π : B.Form, B.star (B.star π) = π) (l : List (Ptc B)) (sg : Bool) (k : Fin 4) :
    (l.map (mp sg k)).map (fun b => (B.star b.1, b.2)) = l.map (mp (!sg) k) := by
  simp only [List.map_map]
  congr 1
  funext a
  cases sg <;> simp [mp, hst]

end ArtinGaloisProofs.ContourPairFactorBound
