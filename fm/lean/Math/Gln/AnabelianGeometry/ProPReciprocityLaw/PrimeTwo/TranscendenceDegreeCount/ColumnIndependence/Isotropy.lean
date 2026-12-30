import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Edges.Remez
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.TranscendenceDegreeCount.ColumnIndependence.IsotropicStiefelVarieties
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.TranscendenceDegreeCount.ColumnsAndPeriodBound

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Count.Columns
open Filter Matrix ProP.Family ProP.Count ProP.Count.Edges
open ProP.Reduction.Rosati (transpose_riemannForm map_riemannForm)

variable {l g n r : ℕ} [Fact l.Prime] {Ω : Mat g ℂ} {M : Monodromy l Ω n} {κ : ℂ ≃+* ℂ_[l]}

lemma eventually_similitude (hM : IsSymplectic M) (R : Summand Ω r) :
    letI B := (R.inclᵀ * riemannForm ℂ g * R.incl).map κ
    ∀ᶠ j in M.filter, ∀ γ ∈ M.group j, ∀ i, ∃ χ : ℂ_[l],
      (R.block κ (γ i).val)ᵀ * B * R.block κ (γ i).val = χ • B := by
  filter_upwards [hM, eventually_commute M κ R] with j hj commute γ hγ i
  obtain ⟨χ, hχ⟩ := hj γ hγ i
  have moves : R.incl.map κ * R.block κ (γ i).val = frame γ i * R.incl.map κ := by
    have := congrArg (· * R.incl.map κ) (commute γ hγ i).eq
    rw [Matrix.mul_assoc, ← Matrix.map_mul, Matrix.mul_assoc, R.proj_mul_incl, Matrix.mul_one] at this
    rw [this]
    simp only [block_eq, frame, Matrix.map_mul, Matrix.mul_assoc]
  have form : (riemannForm ℂ g).map κ = riemannForm ℂ_[l] g := map_riemannForm (κ : ℂ →+* ℂ_[l])
  refine ⟨inclusion l χ, ?_⟩
  calc _ = (R.incl.map κ * R.block κ (γ i).val)ᵀ * riemannForm ℂ_[l] g *
        (R.incl.map κ * R.block κ (γ i).val) := by
        simp only [Matrix.map_mul, form, transpose_map, transpose_mul, Matrix.mul_assoc]
    _ = (R.incl.map κ)ᵀ * ((frame γ i)ᵀ * riemannForm ℂ_[l] g * frame γ i) * R.incl.map κ := by
        simp only [moves, transpose_mul, Matrix.mul_assoc]
    _ = _ := by
        rw [frame, hχ.map (inclusion l)]
        simp only [Matrix.map_mul, form, transpose_map, Matrix.mul_smul, Matrix.smul_mul]

open MvPolynomial in
theorem isIsotropic_of_isDenseOn {V : Type} [Finite V] {R : V → Summand Ω r} {i : V → Fin (n + 1)} (hr : 3 ≤ r)
    (hM : IsSymplectic M) (dense : M.IsDenseOn κ R i) (v : V) : IsIsotropic (R v).incl := by
  have similitude := eventually_similitude (κ := κ) hM (R v)
  set B := ((R v).inclᵀ * riemannForm ℂ g * (R v).incl).map κ with hB
  have skew : Bᵀ = -B := by
    rw [hB, ← transpose_map, ← Matrix.map_neg _ (map_neg κ)]
    simp [transpose_riemannForm, Matrix.mul_assoc]
  have diagonal (x) : B x x = 0 := CharZero.eq_neg_self_iff.1 congr($skew x x)
  refine Matrix.ext fun x y => (map_eq_zero κ).1 (show B x y = 0 from ?_)
  clear_value B
  obtain ⟨z, hx, hy⟩ := Fin.exists_ne_and_ne_of_two_lt x y hr
  let q (t : Fin r) : MvPolynomial (V × Fin r × Fin r) ℂ_[l] := ∑ b, (∑ a, C (B a b) * X (v, a, x)) * X (v, b, t)
  have value (Y : V → Mat r ℂ_[l]) (t) : eval (fun w => Y w.1 w.2.1 w.2.2) (q t) = ((Y v)ᵀ * B * Y v) x t := by
    simp [q, Matrix.mul_apply, mul_comm]
  have homogeneous (w : V → ℕ) (t) : (q t).IsWeightedHomogeneous (fun u => w u.1) (w v + w v) :=
    .sum _ _ _ fun b _ => .mul (.sum _ _ _ fun a _ => .C_mul (isWeightedHomogeneous_X _ _ (v, a, x)) _)
      (isWeightedHomogeneous_X _ _ (v, b, t))
  have zero : C (B x y) * q z + C (-B x z) * q y = 0 := by
    by_contra ne
    obtain ⟨Θ, remez⟩ := remez_of_linearIndependent dense
    obtain ⟨D, hD⟩ := remez 2 1 Unit (fun _ => C (B x y) * q z + C (-B x z) * q y) one_pos
      (linearIndependent_unique_iff.2 ne) fun w hw => ⟨_, add_le_add (hw v) (hw v), fun _ =>
        ((homogeneous w z).C_mul _).add ((homogeneous w y).C_mul _)⟩
    obtain ⟨j, hj, similitude⟩ := (hD.and similitude).exists
    have := hj 1 0 (fun γ hγ => by
      obtain ⟨χ, hχ⟩ := similitude γ (powers_le_group M 1 j hγ) (i v)
      simp [value fun v => (R v).block κ (γ (i v)).val, hχ]
      ring) ()
    norm_num at this
  let Y : Mat r ℂ_[l] := of fun a t => if a = (if t = z then y else x) then 1 else 0
  have := congrArg (eval fun w => Y w.2.1 w.2.2) zero
  simp only [map_add, map_mul, value fun _ => Y] at this
  simpa [Y, Matrix.mul_apply, hx.symm, hy.symm, diagonal] using this

end MainClauses.AnabelianReciprocity.ProP.Two.Count.Columns
