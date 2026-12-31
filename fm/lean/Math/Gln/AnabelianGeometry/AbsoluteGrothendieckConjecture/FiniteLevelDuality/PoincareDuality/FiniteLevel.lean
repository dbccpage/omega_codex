import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FiniteLevelDuality.PoincareDuality.GroupAlgebraUnits

namespace AbsoluteGrothendieck.DualityKoszulLatticeNorm
open AbsoluteGrothendieck.SecondMomentDistributions MonoidAlgebra Matrix

noncomputable section

variable {p : ℕ} [Fact p.Prime]

section
variable {Φ : Type} [Group Φ]

theorem pi_aug_single' (U : Subgroup Φ) [U.Normal] (t : Φ ⧸ U) (a : ZMod p) :
    aug p U (single t a) = a :=
  pi_aug_single t a

def pi_dHom (U : Subgroup Φ) [U.Normal] (e : Φ ⧸ U → ZMod p) : QuotientGroupAlgebra p U →+ ZMod p where
  toFun := coeffWeightedSum p U e
  map_zero' := by simp [coeffWeightedSum]
  map_add' a b := by
    simp only [coeffWeightedSum, MonoidAlgebra.coeff_add]
    exact Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)

theorem pi_dHom_apply (U : Subgroup Φ) [U.Normal] (e : Φ ⧸ U → ZMod p) (a : QuotientGroupAlgebra p U) :
    pi_dHom U e a = coeffWeightedSum p U e a := rfl

theorem pi_delta_single (U : Subgroup Φ) [U.Normal] (e : Φ ⧸ U → ZMod p) (t : Φ ⧸ U)
    (a : ZMod p) : coeffWeightedSum p U e (single t a) = a * e t := by
  simp [coeffWeightedSum, MonoidAlgebra.coeff_single]

theorem pi_delta_mul (U : Subgroup Φ) [U.Normal] (e : Φ ⧸ U → ZMod p)
    (he : ∀ a b, e (a * b) = e a + e b) (a b : QuotientGroupAlgebra p U) :
    coeffWeightedSum p U e (a * b) = coeffWeightedSum p U e a * aug p U b + aug p U a * coeffWeightedSum p U e b := by
  simp only [← pi_dHom_apply]
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a a' ha ha' => rw [add_mul, map_add, ha, ha', map_add, map_add]; ring
  | single t r =>
    induction b using MonoidAlgebra.induction_linear with
    | zero => simp
    | add b b' hb hb' => rw [mul_add, map_add, hb, hb', map_add, map_add]; ring
    | single t' r' =>
      rw [single_mul_single]
      simp only [pi_dHom_apply, pi_delta_single, pi_aug_single', he]
      ring

theorem pi_eps_mk (U : Subgroup Φ) [U.Normal] (f : Φ → ZMod p)
    (hf : ∀ g h, f (g * h) = f g + f h) (hU : ∀ u ∈ U, f u = 0) (g : Φ) :
    quotientOutFun p U f (g : Φ ⧸ U) = f g := by
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul U g
  simp only [quotientOutFun]
  rw [show Quotient.out (g : Φ ⧸ U) = g * h from hh, hf, hU h h.2, add_zero]

theorem pi_eps_mul (U : Subgroup Φ) [U.Normal] (f : Φ → ZMod p)
    (hf : ∀ g h, f (g * h) = f g + f h) (hU : ∀ u ∈ U, f u = 0) (a b : Φ ⧸ U) :
    quotientOutFun p U f (a * b) = quotientOutFun p U f a + quotientOutFun p U f b := by
  induction a using QuotientGroup.induction_on with
  | H a =>
    induction b using QuotientGroup.induction_on with
    | H b =>
      rw [← QuotientGroup.mk_mul, pi_eps_mk U f hf hU, pi_eps_mk U f hf hU,
        pi_eps_mk U f hf hU, hf]

variable [TopologicalSpace Φ]

theorem pi_crossed_zero (U : Subgroup Φ) [U.Normal] : Crossed p U (0 : Φ → QuotientGroupAlgebra p U) :=
  ⟨IsLocallyConstant.const 0, fun g h => by simp⟩

theorem pi_crossed_add (U : Subgroup Φ) [U.Normal] {c c' : Φ → QuotientGroupAlgebra p U}
    (hc : Crossed p U c) (hc' : Crossed p U c') : Crossed p U (c + c') :=
  ⟨hc.1.add hc'.1, fun g h => by
    simp only [Pi.add_apply, hc.2, hc'.2, mul_add]
    abel⟩

theorem pi_crossed_smul (U : Subgroup Φ) [U.Normal] (k : ZMod p) {c : Φ → QuotientGroupAlgebra p U}
    (hc : Crossed p U c) : Crossed p U (k • c) :=
  ⟨hc.1.comp (k • ·), fun g h => by
    simp only [Pi.smul_apply, hc.2, smul_add, mul_smul_comm]⟩

end

theorem pi_level : levelMatrixInvertible p := by
  intro hF hDE hINJ Φ _ _ _ _ _ _ d x R β₀ ε₁ ε₂ U _ hP hPicZeroTorsionFree _ _ hE1 hR1 hE2 hU _ hUk
    hLev r hr hβr
  classical
  obtain ⟨n, hn⟩ := hP U hU inferInstance
  have hcard : Nat.card (Φ ⧸ U) = p ^ n := hn
  have hfinG : Finite (Φ ⧸ U) := Nat.finite_of_card_ne_zero (by
    rw [hcard]; exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  have hpG : IsPGroup p (Φ ⧸ U) := IsPGroup.of_card hcard
  obtain ⟨hI1, hI2, hI3⟩ := hINJ (Φ ⧸ U) hpG
  obtain ⟨dd, hddc, hddx, hddu⟩ := hF Φ d x U hP hPicZeroTorsionFree hU
  have hde := hDE Φ d x U ε₁ ε₂ dd hP hPicZeroTorsionFree hU hE1 hE2 hUk hddc hddx
  obtain ⟨β, -, -, hβ0, hβc⟩ := hLev
  have hext : ∀ a : QuotientGroupAlgebra p U, aug p U a = 0 →
      ∃ c, Crossed p U c ∧ ∀ r' ∈ R, c r' = β r' * a := by
    intro a ha
    have hmem := hI3 a ha
    clear ha
    induction hmem using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨t, rfl⟩ := hy
      obtain ⟨c, hc, hcr⟩ := hβc (Quotient.out t)
      refine ⟨c, hc, fun r' hr' => ?_⟩
      rw [hcr r' hr']
      have hb : bar p U (Quotient.out t) = single t 1 := by
        simp only [bar]
        rw [QuotientGroup.out_eq']
      rw [hb]
    | zero => exact ⟨0, pi_crossed_zero U, fun r' _ => by simp⟩
    | add y z _ _ hy hz =>
      obtain ⟨c, hc, hcr⟩ := hy
      obtain ⟨c', hc', hcr'⟩ := hz
      exact ⟨c + c', pi_crossed_add U hc hc', fun r' hr' => by
        simp only [Pi.add_apply, hcr r' hr', hcr' r' hr', mul_add]⟩
    | smul k y _ hy =>
      obtain ⟨c, hc, hcr⟩ := hy
      exact ⟨k • c, pi_crossed_smul U k hc, fun r' hr' => by
        simp only [Pi.smul_apply, hcr r' hr', mul_smul_comm]⟩
  have hu : IsUnit (β r) := hI2 _ (by
    show aug p U (β r) ≠ 0
    rw [hβ0 r hr]; exact hβr)
  set ui : QuotientGroupAlgebra p U := ((hu.unit⁻¹ : (QuotientGroupAlgebra p U)ˣ) : QuotientGroupAlgebra p U) with hui
  have hβu : β r * ui = 1 := hu.mul_val_inv
  set X : Fin d → QuotientGroupAlgebra p U := fun j => bar p U (x j) - 1 with hX
  have hXaug : ∀ j, aug p U (X j) = 0 := by
    intro j
    simp only [hX, bar, map_sub, pi_aug_single', map_one, sub_self]
  have hψ : ∀ j, ∃ ψ, Crossed p U ψ ∧ ∀ r' ∈ R, ψ r' = β r' * (ui * X j) := fun j =>
    hext _ (by rw [map_mul, hXaug j, mul_zero])
  choose ψ hψc hψr using hψ
  set Ψ : Matrix (Fin d) (Fin d) (QuotientGroupAlgebra p U) := Matrix.of fun i j => ψ j (x i) with hΨ
  have hrow : ∀ r' ∈ R, (fun i => dd i r') ᵥ* Ψ = fun j => (β r' * ui) * X j := by
    intro r' hr'
    funext j
    simp only [Matrix.vecMul, dotProduct, hΨ, Matrix.of_apply]
    rw [← hddu (ψ j) (hψc j) r', hψr j r' hr', mul_assoc]
  have hkey : (Matrix.of fun l i => ε₂ l i r) * Ψ.map (groupAlgebraAugmentation p (Φ ⧸ U)) = 1 := by
    ext l j
    have h := congrFun (hrow r hr) j
    simp only [Matrix.vecMul, dotProduct, hβu, one_mul] at h
    have h2 := congrArg (pi_dHom U (quotientOutFun p U (ε₁ l))) h
    rw [map_sum] at h2
    simp only [pi_dHom_apply] at h2
    have hf : ∀ g h, ε₁ l (g * h) = ε₁ l g + ε₁ l h := (hE1 l).2.1
    have hUl : ∀ u ∈ U, ε₁ l u = 0 := hUk l
    rw [Finset.sum_congr rfl (fun i _ => pi_delta_mul U _ (pi_eps_mul U _ hf hUl) _ _)] at h2
    simp only [(hde _ r).1, ((hde _ r).2 l), hR1 _ r hr, zero_mul, add_zero] at h2
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.of_apply, Matrix.map_apply]
    rw [show (∑ i, ε₂ l i r * groupAlgebraAugmentation p (Φ ⧸ U) (Ψ i j)) =
      ∑ i, ε₂ l i r * aug p U (Ψ i j) from rfl, h2]
    simp only [hX, bar, ← pi_dHom_apply, map_sub]
    simp only [pi_dHom_apply, pi_delta_single, one_mul]
    rw [MonoidAlgebra.one_def, pi_delta_single, one_mul, ← QuotientGroup.mk_one,
      pi_eps_mk U _ hf hUl, pi_eps_mk U _ hf hUl, (hE1 l).2.2 j, hUl 1 U.one_mem, sub_zero]
  have hdet := congrArg Matrix.det hkey
  rw [Matrix.det_mul, Matrix.det_one] at hdet
  have hdetE : IsUnit (Matrix.of fun l i => ε₂ l i r).det :=
    ⟨Units.mkOfMulEqOne _ _ hdet, rfl⟩
  have hdetA : IsUnit (Ψ.map (groupAlgebraAugmentation p (Φ ⧸ U))).det :=
    ⟨Units.mkOfMulEqOne _ _ (by rw [mul_comm]; exact hdet), rfl⟩
  have hinj := hI1 d Ψ hdetA
  have hdd : ∀ r' ∈ R, ∀ i, dd i r' = (β r' * ui) * dd i r := by
    intro r' hr'
    have : (fun i => dd i r') = fun i => (β r' * ui) * dd i r := by
      apply hinj
      simp only
      rw [pi_left_vecMul, hrow r' hr', hrow r hr]
      funext j
      simp only [hβu, one_mul]
    exact fun i => congrFun this i
  refine ⟨hdetE, fun r' hr' => ⟨β r' * ui, fun c hc => ?_⟩⟩
  rw [hddu c hc r', hddu c hc r, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hdd r' hr' j, mul_assoc]

end
end AbsoluteGrothendieck.DualityKoszulLatticeNorm
