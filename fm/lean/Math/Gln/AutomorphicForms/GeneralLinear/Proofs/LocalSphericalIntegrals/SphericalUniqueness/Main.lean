import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalSphericalIntegrals.SphericalUniqueness.HeckeRelation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalSphericalUniqueness
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.LocalSphericalIntegrals

theorem main : NumberFieldPlaces.St_q1 → AdelicAnalysis.St_cmp → ReductionTheory.St_mat → SymmetricFunctions.St_cos → CartanDecompositionLocal → LocalHaarMeasureProperties → SphericalFunctionUniqueness := by
  intro hq hcmp hmat hcos hcart hmuv k _ _ v n ϖ a ω hϖ hcard hprod hS hL h1
  have hc := hcmp k n
  have hm := hmat (kv v) n
  have hq2 : 2 ≤ q v := (hq k).1 v
  obtain ⟨-, hn, -, hod, -⟩ := (hmuv k v).2.2.2.1 ϖ
  rw [hod hϖ] at hn
  have hϖ0 : 0 < ‖ϖ.val‖ := by rw [hn]; exact zpow_pos (by linarith) _
  have hϖ1 : ‖ϖ.val‖ ≤ 1 := by
    rw [hn]; exact zpow_le_one_of_nonpos₀ (by linarith) (by norm_num)
  set s : (Fin n → ℤ) → ℂ := fun l => ω (dg fun j => ϖ ^ l j) with hs
  have hsym : ∀ (σ : Equiv.Perm (Fin n)) l, s (l ∘ σ) = s l := fun σ l => sym hc hL hS.1 ϖ σ l
  have hcf : ∀ I : Finset (Fin n), 0 < cf v I := fun I => pow_pos (by linarith) _
  have hrel : ∀ l, Antitone l → ∀ i ≤ n, ∃ e : ℂ,
      ∑ I ∈ Finset.univ.powersetCard i, (cf v I : ℂ) * s (l + ind I) = e * s l := fun l hl i hi =>
    ⟨_, hecke hcos hc hm hϖ hϖ0 hϖ1 hS hL l hl i hi⟩
  have h0 : s 0 = 0 := by
    have e : (dg fun j : Fin n => ϖ ^ (0 : Fin n → ℤ) j) = 1 := by
      rw [← GeneralLinearForms.Proofs₂.MirabolicFactorization.diagonalUnits_one₃]; congr 1
    simp only [hs, e]; exact h1
  have hvan := vanish s (cf v) hcf hsym hrel h0
  have hesy : a.esymm n = a.prod := by rw [← hcard]; simp [Multiset.esymm, Multiset.powersetCard_self]
  have hP : (Finset.univ : Finset (Fin n)).powersetCard n = {Finset.univ} := by
    simpa using Finset.powersetCard_self (Finset.univ : Finset (Fin n))
  have hc1 : (cf v (Finset.univ : Finset (Fin n)) : ℂ) = 1 := by simp [cf]
  have hshift : ∀ l, Antitone l → s (l + ind Finset.univ) = a.prod * s l := fun l hl => by
    have H := hecke hcos hc hm hϖ hϖ0 hϖ1 hS hL l hl n le_rfl
    rw [hP, Finset.sum_singleton, hc1, one_mul, Nat.sub_self, mul_zero, pow_zero, one_mul, hesy] at H
    exact H
  have hshm : ∀ l, Antitone l → ∀ m : ℕ, s (l + fun _ => (m : ℤ)) = a.prod ^ m * s l := by
    intro l hl m
    induction m with
    | zero =>
      have : (l + fun _ => ((0 : ℕ) : ℤ)) = l := funext fun j => by simp
      rw [this, pow_zero, one_mul]
    | succ m ih =>
      have e : (l + fun _ => ((m + 1 : ℕ) : ℤ)) = (l + fun _ => (m : ℤ)) + ind Finset.univ := funext fun j => by
        simp [ind]; ring
      have ha : Antitone (l + fun _ => (m : ℤ)) := fun x y hxy => by
        simp only [Pi.add_apply]; linarith [hl hxy]
      rw [e, hshift _ ha, ih, pow_succ]; ring
  funext g
  obtain ⟨l, hl, x, hx, x', hx', rfl⟩ := hcart k v n ϖ hϖ g
  rw [hS.1 _ hx', hL _ hx, Pi.zero_apply]
  change s l = 0
  set C := ∑ j, (l j).natAbs
  have hnn : ∀ j, 0 ≤ (l + fun _ : Fin n => (C : ℤ)) j := fun j => by
    have : (l j).natAbs ≤ C := Finset.single_le_sum (f := fun j => (l j).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j)
    simp only [Pi.add_apply]
    omega
  have H := hshm l hl C
  rw [hvan _ hnn] at H
  exact (mul_eq_zero.1 H.symm).resolve_left (pow_ne_zero _ hprod)

end GeneralLinearForms.Proofs₂.LocalSphericalUniqueness
