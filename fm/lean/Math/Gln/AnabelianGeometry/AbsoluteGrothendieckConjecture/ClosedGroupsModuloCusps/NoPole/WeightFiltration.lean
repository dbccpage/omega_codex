import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.LineEigenbases.CyclePolynomialOperators

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.NoPoleWeightFiltration
open Matrix AbsoluteGrothendieck.ClosedSurfaceClasses.LineEigenbases
noncomputable section
variable {O : Type} [CommRing O] {R q : ℕ} {E : O → O} {T : Matrix (Fin R) (Fin R) O} {la : O} {d y : Fin R → O}

theorem derivation_pow_of_map_self (hm : ∀ a b, E (a * b) = E a * b + a * E b) {s : O} (hs : E s = s) (n : ℕ) :
    E (s ^ n) = n * s ^ n := by
  induction n with
  | zero =>
    have := hm 1 1
    simp only [mul_one, one_mul] at this
    simpa using left_eq_add.mp this
  | succ n ih => rw [pow_succ, hm, ih, hs]; push_cast; ring

theorem exists_wedge_sub_pow_mul_mem (ha : ∀ a b, E (a + b) = E a + E b) (hm : ∀ a b, E (a * b) = E a * b + a * E b) {s : O}
    (hs : E s = s) (hdiv : ∀ b, ∃ b', E b = s * b') (hd : ∀ r, ∑ l, T l r * d l = E (d r))
    {ρ : Fin 1 → Fin R → O} (hρ : ∀ k, ∃ μ : O, correctedConnection E T la d y (ρ k) = μ • ρ k) {J : Ideal O}
    (hJ : ∀ g ∈ J, E g ∈ J) (v : Fin q → Fin R → O) (w : Fin q → ℕ) (hw : ∀ l, w l ≤ 1)
    (hg : ∀ r, ∃ b : Fin q → O, (Pi.single r 1 : Fin R → O) - ∑ l, b l • v l ∈ spanSupIdealColumns ρ J)
    (he : ∀ l, correctedConnection E T la d y (v l) - (w l : O) • v l ∈ spanSupIdealColumns ρ J) (V : ℕ → Fin R → O) (η : Fin R → O)
    (hη : d ⬝ᵥ η = 0) (h0 : ∀ i, V 0 i = s * η i)
    (hV : ∀ j i, V (j + 1) i = E (V j i) + ∑ l, T i l * V j l + la * V j i - ((j : O) + 1) * V j i)
    (j : ℕ) (i i' : Fin R) : ∃ g, V j i * ρ 0 i' - V j i' * ρ 0 i - s ^ j * g ∈ J := by
  let D : (Fin R → O) →+ (Fin R → O) := AddMonoidHom.mk' (correctedConnection E T la d y) (correctedConnection_add ha)
  have hD : ∀ x, D x = correctedConnection E T la d y x := fun _ => rfl
  have key : ∀ j, d ⬝ᵥ V j = 0 ∧ ∃ b : Fin q → O, V j - ∑ l, (s ^ (j + 1 - w l) * b l) • v l ∈ spanSupIdealColumns ρ J := by
    intro j
    induction j with
    | zero =>
      have e0 : V 0 = s • η := funext h0
      refine ⟨by rw [e0, dotProduct_smul, hη, smul_zero], ?_⟩
      choose b hb using hg
      refine ⟨fun l => s ^ w l * ∑ r, η r * b r l, ?_⟩
      have e : V 0 - ∑ l, (s ^ (0 + 1 - w l) * (s ^ w l * ∑ r, η r * b r l)) • v l =
          ∑ r, (s * η r) • ((Pi.single r 1 : Fin R → O) - ∑ l, b r l • v l) := by
        have e1 : ∀ l, s ^ (0 + 1 - w l) * (s ^ w l * ∑ r, η r * b r l) = ∑ r, s * η r * b r l := fun l => by
          rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (by simpa using hw l), Finset.mul_sum]
          simp only [zero_add, pow_one, mul_assoc]
        simp only [e1, smul_sub, Finset.sum_sub_distrib, Finset.sum_smul, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        congr 1
        funext i
        simp [h0, Finset.sum_apply, Pi.single_apply]
      rw [e]
      exact sum_mem fun r _ => Submodule.smul_mem _ _ (hb r)
    | succ j ih =>
      obtain ⟨h1, b, hb⟩ := ih
      have e0 : V (j + 1) = correctedConnection E T 0 d y (V j) + (la - ((j : O) + 1)) • V j := funext fun r => by
        rw [hV, Pi.add_apply, correctedConnection, h1]
        simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
        ring
      have e1 : V (j + 1) = D (V j) - ((j : O) + 1) • V j := funext fun r => by
        rw [hV, Pi.sub_apply, hD, correctedConnection, h1]
        simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
        ring
      refine ⟨by rw [e0, dotProduct_add, dotProduct_correctedConnection_eq_zero ha hm hd h1, dotProduct_smul, h1, smul_zero, add_zero], ?_⟩
      choose b' hb' using fun l => hdiv (b l)
      refine ⟨b', ?_⟩
      have e2 : ∀ l, D ((s ^ (j + 1 - w l) * b l) • v l) = (s ^ (j + 1 + 1 - w l) * b' l) • v l +
          ((j : O) + 1) • (s ^ (j + 1 - w l) * b l) • v l +
          (s ^ (j + 1 - w l) * b l) • (correctedConnection E T la d y (v l) - (w l : O) • v l) := fun l => by
        have h2 := hw l
        rw [hD, correctedConnection_smul hm, hm, derivation_pow_of_map_self hm hs, hb', show j + 1 + 1 - w l = j + 1 - w l + 1 by omega, pow_succ,
          Nat.cast_sub (by omega)]
        funext r
        simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        push_cast
        ring
      have h3 := sub_mem (D_S ha hm hρ hJ hb) (Submodule.smul_mem _ ((j : O) + 1) hb)
      have h4 := add_mem h3 (sum_mem (t := Finset.univ) fun l _ =>
        Submodule.smul_mem _ (s ^ (j + 1 - w l) * b l) (he l))
      convert h4 using 1
      rw [← hD, map_sub, map_sum, e1, smul_sub, Finset.smul_sum]
      simp only [e2, Finset.sum_add_distrib]
      abel
  obtain ⟨-, b, hb⟩ := key j
  obtain ⟨c, hc⟩ := mem_spanSupIdealColumns_iff.mp hb
  refine ⟨∑ l, s ^ (1 - w l) * b l * (v l i * ρ 0 i' - v l i' * ρ 0 i), ?_⟩
  convert sub_mem (J.mul_mem_right (ρ 0 i') (hc i)) (J.mul_mem_right (ρ 0 i) (hc i')) using 1
  have e : ∀ l, s ^ (j + 1 - w l) = s ^ j * s ^ (1 - w l) := fun l => by
    rw [← pow_add, Nat.add_sub_assoc (hw l)]
  simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, e, Fin.sum_univ_one, sub_mul,
    Finset.sum_mul, Finset.mul_sum, mul_sub, Finset.sum_sub_distrib, mul_assoc]
  ring

end
end AbsoluteGrothendieck.ClosedSurfaceClasses.NoPoleWeightFiltration
