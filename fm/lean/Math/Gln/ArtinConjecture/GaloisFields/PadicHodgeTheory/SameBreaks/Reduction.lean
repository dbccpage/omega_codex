import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.SameBreaks.CharacterSumWeights
set_option autoImplicit false
open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LarsenPink TensorProductLifting PadicHodge

namespace ArtinGaloisProofs.PotentiallyCrystallineBreaks
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem repAt_single {n : ℕ} {k : Fld} {P : Ideal Zb} {χ : Fin n → G → (Ql p)ˣ}
    (h : ArtinGalois.Loc.RepAt k P (TensorProductLifting.dg χ)) (a : Fin n) : ArtinGalois.Loc.RepAt k P (TensorProductLifting.dg fun _ : Fin 1 => χ a) := by
  have hom : ∀ x ∈ loc k P, ∀ y ∈ loc k P, χ a (x * y) = χ a x * χ a y := fun x hx y hy => Units.ext (by
    have := congrArg (fun M : GL (Fin n) (Ql p) => M.val a a) (h.1 x hx y hy)
    simpa [TensorProductLifting.dg, Matrix.diagonal_mul_diagonal] using this)
  have cont : ContinuousOn (fun g => (χ a g : Ql p)) (loc k P) := by
    refine ContinuousOn.congr (((continuous_apply a).comp (continuous_apply a)).comp_continuousOn h.2)
      fun g _ => ?_
    exact (Matrix.diagonal_apply_eq (fun l => (χ l g : Ql p)) a).symm
  refine ⟨fun x hx y hy => ?_, ?_⟩
  · refine Units.ext ?_
    ext i j
    fin_cases i; fin_cases j
    simp [TensorProductLifting.dg, hom x hx y hy]
  · refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_
    fin_cases i; fin_cases j
    simpa [TensorProductLifting.dg] using cont

theorem crys_single {n : ℕ} {k : Fld} {P : Ideal Zb} [FiniteDimensional ℚ k] {χ : Fin n → G → (Ql p)ˣ}
    (c : ArtinGalois.Loc.CrysAt k P (TensorProductLifting.dg χ)) (a : Fin n) : ArtinGalois.Loc.CrysAt k P (TensorProductLifting.dg fun _ : Fin 1 => χ a) :=
  fun j hj => ((local_admissibility_laws p).diag n (localGaloisComap j k P) (fun a γ => χ a (res j γ)) (isOpen_localGaloisSubgroup hj k)).1.1 (c j hj) a

theorem main (WW : ArtinGalois.AutomorphyLiftingGlobalData.ExteriorTwistWeilDeligne) : ArtinGalois.AutomorphyLiftingGlobalData.SlopeBreakOfCharacterSumsConnected := by
  unfold ArtinGalois.AutomorphyLiftingGlobalData.SlopeBreakOfCharacterSumsConnected
  intro hPD AF B52 B101 SR p b κ _ k P U U' hat hκ pU pU' sU sU' sb
  have fk : FiniteDimensional ℚ k := hat.1
  obtain ⟨k1, l1, f1, χ, rχ, cχ, aχ⟩ := hPD p _ k P U hat pU
  obtain ⟨k2, l2, f2, χ', rχ', cχ', aχ'⟩ := hPD p _ k P U' hat pU'
  have fK : FiniteDimensional ℚ (k1 ⊔ k2 : Fld) := fd_sup f1 f2
  have lK : k ≤ k1 ⊔ k2 := l1.trans le_sup_left
  have hatK : ArtinGalois.Loc.IsPadicPlace p (k1 ⊔ k2) P := ⟨fK, hat.2.1, hat.2.2⟩
  have a1 := approx_up AF ⟨f1, hat.2⟩ (le_sup_left (b := k2)) fK aχ
  have a2 := approx_up AF ⟨f2, hat.2⟩ (le_sup_right (a := k1)) fK aχ'
  have pUK := isPotentiallyCrystallineAt_of_le lK fK pU
  have pU'K := isPotentiallyCrystallineAt_of_le lK fK pU'
  have sUK := step_up fk lK fK pU sU
  have sU'K := step_up fk lK fK pU' sU'
  have rK := rep_up (le_sup_left (b := k2)) rχ
  have rK' := rep_up (le_sup_right (a := k1)) rχ'
  have cK := crys_up (le_sup_left (b := k2)) fK cχ
  have cK' := crys_up (le_sup_right (a := k1)) fK cχ'
  have sχ := step_of_approx pUK sUK cK a1
  have sχ' := step_of_approx pU'K sU'K cK' a2
  have sb1 := B52 p b κ (k1 ⊔ k2) P U (TensorProductLifting.dg χ) hatK hκ pUK ⟨rK, _, le_rfl, fK, cK⟩ sUK sχ a1
  have sb2 := B52 p b κ (k1 ⊔ k2) P U' (TensorProductLifting.dg χ') hatK hκ pU'K ⟨rK', _, le_rfl, fK, cK'⟩ sU'K sχ' a2
  have sbK := sameBreaks_up SR WW hκ lK pU pU' sU sU' sb
  have sbχ : ArtinGalois.BEnd.SameBreaks (k1 ⊔ k2) P κ (TensorProductLifting.dg χ) (TensorProductLifting.dg χ') := fun j h i =>
    ((sb1 j h i).symm.trans (sbK j h i)).trans (sb2 j h i)
  have ab := B101 p (k1 ⊔ k2) P b κ χ χ' hκ hatK
    (fun a => ⟨repAt_single rK a, _, le_rfl, fK, crys_single cK a⟩)
    (fun a => ⟨repAt_single rK' a, _, le_rfl, fK, crys_single cK' a⟩) sχ sχ' sbχ
  exact approx_down lK (AF.trans p _ _ P U (TensorProductLifting.dg χ) U' hatK a1
    (AF.trans p _ _ P _ _ _ hatK ab (AF.symm p _ _ P _ _ hatK a2)))

end
end ArtinGaloisProofs.PotentiallyCrystallineBreaks
