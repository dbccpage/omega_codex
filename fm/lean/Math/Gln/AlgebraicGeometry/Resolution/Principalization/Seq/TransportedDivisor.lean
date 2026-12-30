import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.StrictTransform
import Gln.AlgebraicGeometry.Resolution.Blowup.Transforms
import Gln.AlgebraicGeometry.Resolution.Charts.SmoothDivisorOps
import Gln.AlgebraicGeometry.Resolution.Coordinates.SNC
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.BlowupData
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace Hironaka

namespace TransportedDivisor

def transported {X : Scheme.{u}} (d : BlowupData X) (B : (d.obj 0).IdealSheafData) (t : ℕ) :
    (d.obj t).IdealSheafData :=
  Nat.rec (motive := fun n => (d.obj n).IdealSheafData) B
    (fun n ih => ih.comap (d.map n)) t

@[simp]
theorem transported_zero {X : Scheme.{u}} (d : BlowupData X) (B : (d.obj 0).IdealSheafData) :
    transported d B 0 = B := rfl

@[simp]
theorem transported_succ {X : Scheme.{u}} (d : BlowupData X) (B : (d.obj 0).IdealSheafData)
    (t : ℕ) : transported d B (t + 1) = (transported d B t).comap (d.map t) := rfl

theorem support_strictTransform_subset {Y Y' : Scheme.{u}} [IsLocallyNoetherian Y']
    (π : Y' ⟶ Y) (Z D : Y.IdealSheafData) :
    ((strictTransform π Z D).support : Set Y') ⊆ ⇑π.base ⁻¹' (D.support : Set Y) := by
  have h2 : (((D.comap π).support : Closeds Y') : Set Y') = ⇑π.base ⁻¹' (D.support : Set Y) := by
    rw [Scheme.IdealSheafData.support_comap]; rfl
  have hcl : IsClosed (((D.comap π).support : Closeds Y') : Set Y') :=
    (D.comap π).support.2
  rw [support_strictTransform_comap π Z D, ← h2]
  exact closure_minimal Set.sdiff_subset hcl

theorem isSmoothDivisor_transported {k : Type u} [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (d : BlowupData X) (L : ℕ) (hL : L ≤ d.length)
    (hsm : ∀ t, t ≤ L → AlgebraicGeometry.Smooth (BlowupData.proj d t ≫ p))
    (B₀ : (d.obj 0).IdealSheafData)
    (hB₀ : IsSmoothDivisor (BlowupData.proj d 0 ≫ p) B₀)
    (hcent : ∀ t, t < L →
      Disjoint (((d.center t).support : Set (d.obj t)))
        ((transported d B₀ t).support : Set (d.obj t))) :
    ∀ t, t ≤ L → IsSmoothDivisor (BlowupData.proj d t ≫ p) (transported d B₀ t) := by
  intro t
  induction t with
  | zero =>
    intro _
    exact hB₀
  | succ n ih =>
    intro hn
    have hnL : n < L := Nat.lt_of_succ_le hn
    have hnle : n ≤ L := le_of_lt hnL
    have h1 : AlgebraicGeometry.Smooth (BlowupData.proj d n ≫ p) := hsm n hnle
    have hcomp : BlowupData.proj d (n + 1) ≫ p = d.map n ≫ BlowupData.proj d n ≫ p := by
      rw [BlowupData.proj_succ, Category.assoc]
    have h2 : AlgebraicGeometry.Smooth (d.map n ≫ BlowupData.proj d n ≫ p) := by
      rw [← hcomp]
      exact hsm (n + 1) hn
    have hbl : IsBlowup (d.map n) (d.center n) := d.isBlowup n (lt_of_lt_of_le hnL hL)
    have hres := isSmoothDivisor_comap_of_isBlowup (BlowupData.proj d n ≫ p) (d.map n)
      (d.center n) (transported d B₀ n) hbl (ih hnle) (hcent n hnL)
    rw [transported_succ, hcomp]
    exact hres

theorem factorization {X : Scheme.{u}} (d : BlowupData X) (L : ℕ)
    (hnoeth : ∀ t, t ≤ L → IsLocallyNoetherian (d.obj t))
    (K A : ∀ t : ℕ, (d.obj t).IdealSheafData) (B₀ : (d.obj 0).IdealSheafData)
    (hK0 : K 0 = A 0 * B₀)
    (hdisj0 : Disjoint ((A 0).support : Set (d.obj 0)) ((B₀).support : Set (d.obj 0)))
    (hKsucc : ∀ t, t < L → K (t + 1) = strictTransform (d.map t) (d.center t) (K t))
    (hAsucc : ∀ t, t < L → A (t + 1) = strictTransform (d.map t) (d.center t) (A t))
    (hcent : ∀ t, t < L →
      Disjoint (((d.center t).support : Set (d.obj t)))
        ((transported d B₀ t).support : Set (d.obj t))) :
    ∀ t, t ≤ L →
      K t = A t * transported d B₀ t ∧
        Disjoint ((A t).support : Set (d.obj t))
          ((transported d B₀ t).support : Set (d.obj t)) := by
  intro t
  induction t with
  | zero =>
    intro _
    exact ⟨hK0, hdisj0⟩
  | succ n ih =>
    intro hn
    have hnL : n < L := Nat.lt_of_succ_le hn
    have hnle : n ≤ L := le_of_lt hnL
    obtain ⟨hKn, hdn⟩ := ih hnle
    have hnoe : IsLocallyNoetherian (d.obj (n + 1)) := hnoeth (n + 1) hn
    have hmul : K (n + 1) = A (n + 1) * transported d B₀ (n + 1) := by
      rw [hKsucc n hnL, hKn, strictTransform_mul_of_disjoint_support (d.map n) (d.center n)
        (A n) (transported d B₀ n) (hcent n hnL).symm, hAsucc n hnL, transported_succ]
    refine ⟨hmul, ?_⟩
    have hsubA : ((A (n + 1)).support : Set (d.obj (n + 1))) ⊆
        ⇑(d.map n).base ⁻¹' ((A n).support : Set (d.obj n)) := by
      rw [hAsucc n hnL]
      exact support_strictTransform_subset (d.map n) (d.center n) (A n)
    have hTeq : ((((transported d B₀ n).comap (d.map n)).support : Closeds (d.obj (n + 1))) :
          Set (d.obj (n + 1))) =
        ⇑(d.map n).base ⁻¹' ((transported d B₀ n).support : Set (d.obj n)) := by
      rw [Scheme.IdealSheafData.support_comap]; rfl
    rw [transported_succ, hTeq]
    rw [Set.disjoint_left] at hdn ⊢
    intro x hx hx'
    exact hdn (hsubA hx) hx'

theorem isSmoothDivisor_kernel {k : Type u} [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (d : BlowupData X) (L : ℕ) (hL : L ≤ d.length)
    (hnoeth : ∀ t, t ≤ L → IsLocallyNoetherian (d.obj t))
    (hsm : ∀ t, t ≤ L → AlgebraicGeometry.Smooth (BlowupData.proj d t ≫ p))
    (K A : ∀ t : ℕ, (d.obj t).IdealSheafData) (B₀ : (d.obj 0).IdealSheafData)
    (hK0 : K 0 = A 0 * B₀)
    (hdisj0 : Disjoint ((A 0).support : Set (d.obj 0)) ((B₀).support : Set (d.obj 0)))
    (hKsucc : ∀ t, t < L → K (t + 1) = strictTransform (d.map t) (d.center t) (K t))
    (hAsucc : ∀ t, t < L → A (t + 1) = strictTransform (d.map t) (d.center t) (A t))
    (hB₀ : IsSmoothDivisor (BlowupData.proj d 0 ≫ p) B₀)
    (hA : ∀ t, t ≤ L → IsSmoothDivisor (BlowupData.proj d t ≫ p) (A t))
    (hcent : ∀ t, t < L →
      Disjoint (((d.center t).support : Set (d.obj t)))
        ((transported d B₀ t).support : Set (d.obj t))) :
    ∀ t, t ≤ L → IsSmoothDivisor (BlowupData.proj d t ≫ p) (K t) := by
  intro t ht
  have hst : AlgebraicGeometry.Smooth (BlowupData.proj d t ≫ p) := hsm t ht
  have hf := factorization d L hnoeth K A B₀ hK0 hdisj0 hKsucc hAsucc hcent t ht
  have hB := isSmoothDivisor_transported p d L hL hsm B₀ hB₀ hcent t ht
  rw [hf.1]
  exact isSmoothDivisor_mul_of_disjoint_support (BlowupData.proj d t ≫ p) (A t)
    (transported d B₀ t) (hA t ht) hB hf.2

end TransportedDivisor

end Hironaka

end
