import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TriangularTateAlgebras.IndexPStep.TransformedLaw

namespace AbsoluteGrothendieck.UltrametricPolydiscs

open MvPowerSeries

noncomputable section

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] {g : ℕ}

def doubledPolyFamily {k : Type} [CommRing k] (Ab : Fin g → MvPolynomial (Fin g) k) :
    Fin g ⊕ Fin g → MvPolynomial (Fin g ⊕ Fin g) k :=
  Sum.elim (fun i => MvPolynomial.rename Sum.inl (Ab i)) (fun i => MvPolynomial.rename Sum.inr (Ab i))

theorem doubledPolyFamily_mem_supported {k : Type} [Field k] {Ab : Fin g → MvPolynomial (Fin g) k}
    (hAbs : ∀ l, Ab l ∈ MvPolynomial.supported k {m : Fin g | m ≤ l}) (i : Fin g) :
    ∀ v ∈ lowerDoubledVariables i, doubledPolyFamily Ab v ∈ MvPolynomial.supported k (lowerDoubledVariables i) := by
  rintro (l | l) hv <;> simp only [lowerDoubledVariables, Set.mem_ofPred_eq, Sum.elim_inl, Sum.elim_inr, id] at hv <;>
    simp only [doubledPolyFamily, Sum.elim_inl, Sum.elim_inr] <;> rw [← st_bind_X_comp] <;>
    refine st_bind_supp _ (hAbs l) (fun m hm => MvPolynomial.X_mem_supported.2 ?_) <;>
    simp only [lowerDoubledVariables, Set.mem_ofPred_eq, Sum.elim_inl, Sum.elim_inr, id] <;>
    exact lt_of_le_of_lt hm hv

theorem st_Fn_j {a b c : MvPowerSeries (Fin g ⊕ Fin g) K} {β : K} (hβ : β ≠ 0) :
    C β⁻¹ * ((1 + C β * a) * (1 + C β * b) * (1 + C β * c) - 1) =
      a + b + c + C β * (a * b + a * c + b * c + C β * (a * b * c)) := by
  have h : (1 + C β * a) * (1 + C β * b) * (1 + C β * c) - 1 =
      C β * (a + b + c + C β * (a * b + a * c + b * c + C β * (a * b * c))) := by ring
  rw [h, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hβ, map_one, one_mul]

theorem st_newTri {p : ℕ} [Fact p.Prime] (r : Red p K) {A : Fin g → MvPowerSeries (Fin g) K}
    {F : Fin g → MvPowerSeries (Fin g ⊕ Fin g) K} {Fb : Fin g → MvPolynomial (Fin g ⊕ Fin g) r.k}
    {Ab : Fin g → MvPolynomial (Fin g) r.k} {η : MvPowerSeries (Fin g ⊕ Fin g) K}
    {ηb : MvPolynomial (Fin g ⊕ Fin g) r.k} {β : K} {j : Fin g} (hT : Tri F)
    (hFb : ∀ i, IsRed r (F i) (Fb i)) (hTP : IsTriangularPolyLaw Fb) (hA0 : ∀ i, constantCoeff (A i) = 0)
    (hAr : ∀ i, IsRed r (A i) (Ab i)) (hAbj : ∀ i, i ≠ j → Ab i = MvPolynomial.X i)
    (hAbs : ∀ l, Ab l ∈ MvPolynomial.supported r.k {m : Fin g | m ≤ l})
    (hηr : IsRed r η ηb) (hηs : ηb ∈ MvPolynomial.supported r.k (lowerDoubledVariables j))
    (hη0 : constantCoeff η = 0) (hβ0 : β ≠ 0) (hβ : ‖β‖ < 1) : Tri (st_Fn A F η β j) := by
  have hA20 : ∀ v, constantCoeff (both A v) = 0 := both_const hA0
  have hA2r : ∀ v, IsRed r (both A v) (doubledPolyFamily Ab v) := by
    rintro (l | l)
    · exact isRed_inL_rename (hAr l)
    · exact st_inR_red (hAr l)
  have hη' := IsRed.subst hA20 hA2r hηr
  have hc : constantCoeff (subst (both A) η) = 0 := by rw [constantCoeff_subst_of_zero hA20, hη0]
  have hres : r.res β = 0 := (r.res_eq_zero β hβ.le).2 hβ
  have hj := ((((isRed_X (Sum.inl j)).add (isRed_X (Sum.inr j))).add hη').add ((isRed_C hβ.le).mul
    (((((isRed_X (Sum.inl j)).mul (isRed_X (Sum.inr j))).add ((isRed_X (Sum.inl j)).mul hη')).add
      ((isRed_X (Sum.inr j)).mul hη')).add ((isRed_C hβ.le).mul
        (((isRed_X (Sum.inl j)).mul (isRed_X (Sum.inr j))).mul hη')))))
  rw [hres, map_zero, zero_mul, add_zero] at hj
  have hred : ∀ i, IsRed r (st_Fn A F η β j i) (Function.update
      (fun i => MvPolynomial.bind₁ (doubledPolyFamily Ab) (Fb i)) j (MvPolynomial.X (Sum.inl j) +
        MvPolynomial.X (Sum.inr j) + MvPolynomial.bind₁ (doubledPolyFamily Ab) ηb) i) := by
    intro i
    by_cases hij : i = j
    · subst hij
      rw [st_Fn, Function.update_self, Function.update_self, st_Fn_j hβ0]
      exact hj
    · rw [st_Fn, Function.update_of_ne hij, Function.update_of_ne hij]
      exact IsRed.subst hA20 hA2r (hFb i)
  have h0 : ∀ i, constantCoeff (st_Fn A F η β j i) = 0 := by
    intro i
    by_cases hij : i = j
    · subst hij
      rw [st_Fn, Function.update_self, st_Fn_j hβ0]
      simp [hc]
    · rw [st_Fn, Function.update_of_ne hij, constantCoeff_subst_of_zero hA20]
      exact (hT i).2.2.1
  refine (tri_iff hred h0).2 (fun i => ?_)
  by_cases hij : i = j
  · subst hij
    rw [Function.update_self]
    have e : MvPolynomial.X (Sum.inl i) + MvPolynomial.X (Sum.inr i) +
        MvPolynomial.bind₁ (doubledPolyFamily Ab) ηb - MvPolynomial.X (Sum.inl i) -
        MvPolynomial.X (Sum.inr i) = MvPolynomial.bind₁ (doubledPolyFamily Ab) ηb := by ring
    rw [e]
    exact st_bind_supp _ hηs (doubledPolyFamily_mem_supported hAbs i)
  · rw [Function.update_of_ne hij]
    have e : MvPolynomial.bind₁ (doubledPolyFamily Ab) (Fb i) - MvPolynomial.X (Sum.inl i) -
        MvPolynomial.X (Sum.inr i) = MvPolynomial.bind₁ (doubledPolyFamily Ab)
          (Fb i - MvPolynomial.X (Sum.inl i) - MvPolynomial.X (Sum.inr i)) := by
      rw [map_sub, map_sub, MvPolynomial.bind₁_X_right, MvPolynomial.bind₁_X_right]
      simp only [doubledPolyFamily, Sum.elim_inl, Sum.elim_inr, hAbj i hij, MvPolynomial.rename_X]
    rw [e]
    exact st_bind_supp _ (hTP i) (doubledPolyFamily_mem_supported hAbs i)

end

end AbsoluteGrothendieck.UltrametricPolydiscs
