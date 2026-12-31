import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Cocycles.LeftTranslation

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative ProPGrothendieck.MeasureValuedCocycles
theorem surfaceDualityFormula_of_boundaryPairsWithRelation : SurfaceGroupBasicProperties → BoundaryPairsWithRelation → SurfaceDualityFormula := by
  intro hK hB p _ g Q _ _ _ S q c k z ψ ω hq ⟨cm, _, cc⟩ ⟨zl, zq, zc⟩ hD
  obtain ⟨-, hU, hZ, -⟩ := hK
  obtain ⟨hPf, hPp, -⟩ := hZ p
  obtain ⟨l, ⟨la, lb, -⟩, -⟩ := hU p _ 0 Q S _ hPp (fun i => ofAdd (if i = 0 then 1 else 0)) (fun _ => 1) (fun _ => 1) (by simp [rel])
  let f : Q → ZMod (p ^ k) := fun x => PadicInt.toZModPow k (toAdd (l x)) * z q 1
  have fl : IsLocallyConstant f :=
    ((isLocallyConstant_toZModPow₉ k).comp_continuous (f := fun x => toAdd (l x)) (continuous_toAdd.comp l.continuous)).comp (· * z q 1)
  have fm : ∀ x y, f (x * y) = f x + f y := fun x y => by simp [f, add_mul]
  have fq : f q = z q 1 := by simp [f, hq l, la]
  have fA : ∀ i, f (dA S.a S.b i) = 0 := fun i => by simp [f, dA, lb]
  have fB : ∀ i, f (dB S.a S.b i) = - if i = 0 then z q 1 else 0 := fun i => by
    by_cases h : i = 0 <;> simp [f, dB, lb, la, h]
  let ξ : LocallyConstant Q (ZMod (p ^ k)) := ⟨fun t => z t t - f t, (zl.comp_continuous (f := fun t => (t, t)) (by fun_prop)).sub fl⟩
  have hξ : ∀ x t, ξ t - ξ (x⁻¹ * t) = z x t - f x := fun x t => by
    change z t t - f t - (z _ _ - f _) = _
    have h1 := zc x (x⁻¹ * t) t
    have h2 := fm x (x⁻¹ * t)
    rw [mul_inv_cancel_left] at h1 h2
    rw [h1, h2]; abel
  let V : AddSubgroup (LocallyConstant Q (ZMod (p ^ k))) :=
    { carrier := {φ | ∀ t, φ (t * q) = φ t}
      zero_mem' := fun _ => rfl
      add_mem' := fun h h' t => by simp [h t, h' t]
      neg_mem' := fun h t => by simp [h t] }
  have hV : ξ ∈ V := fun t => by
    change z _ _ - f _ = z _ _ - f _
    rw [zq, zc, fm, fq, inv_mul_cancel]; abel
  have := hB _ Q _ Q (MonoidHom.id Q) V (fun x => c x k) S.a S.b (fun i => S.c i (ofAdd 1)) ξ ψ
    (fun i => ω i + LocallyConstant.const _ (if i = 0 then z q 1 else 0))
    (fun x φ h φ' e t => by rw [e, e, ← mul_assoc, h]) (fun x φ _ φ' _ => (cm x).1 k φ φ') (fun x y φ h φ' e => cc x y k φ φ' h e) hV
    (fun i t => ⟨(hξ _ t).trans (by
      change z (dA S.a S.b i) t - f (dA S.a S.b i) = _
      rw [fA, sub_zero]; exact (hD i t).1), (hξ _ t).trans (by
      change z (dB S.a S.b i) t - f (dB S.a S.b i) = _
      rw [fB, sub_neg_eq_add, (hD i t).2]; rfl)⟩)
  have o1 : c 1 k ξ = 0 := by simpa using cc 1 1 k ξ ξ hV (by simp)
  have c0 : ∀ x, c x k (LocallyConstant.const _ 0) = 0 := fun x => by
    have := (cm x).1 k 0 0
    rw [add_zero] at this
    exact left_eq_add.1 this
  simp only [S.one, o1, neg_zero, (cm _).1, ← add_assoc] at this
  rw [Finset.sum_add_distrib, Finset.sum_eq_single (s := Finset.univ) (f := fun i => c (S.b i) k (LocallyConstant.const _ (if i = 0 then z q 1 else 0))) 0
    (fun i _ h => by simp only [if_neg h, c0]) (by simp), if_pos rfl] at this
  exact eq_neg_of_add_eq_zero_left this
end ProPGrothendieck.CuspidalExtension
