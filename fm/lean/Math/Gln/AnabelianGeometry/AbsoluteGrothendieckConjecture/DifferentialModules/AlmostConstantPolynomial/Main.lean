import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.AlmostConstantPolynomial.CoefficientInduction

set_option autoImplicit false

namespace AbsoluteGrothendieck.DifferentialModuleFamily
open Polynomial
noncomputable section

theorem con_seq {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] {μ0 : ℝ} {r m : ℕ}
    (S : Fam CC μ0 r m) (hI : S.AlmostInvariantAlmostConstant₂) (H : Set S.G) (hH : S.Op H) (e : ℝ) (he0 : 0 < e) (he1 : e < 1)
    (hv : ∀ σ ∈ H, ‖S.v σ - 1‖ ≤ e) (k : ℕ) : ∃ ε : ℝ, e ≤ ε ∧ ε < 1 ∧
    ∀ (Γ : Finset CC) (x l : CC) (lam : ℝ) (a : Fin m → ℕ) (n' : ℕ), discScaleHypotheses μ0 r Γ x l lam e →
      S.Stage Γ lam a n' → (∀ σ ∈ H, ‖S.ac σ x / S.v σ - x‖ ≤ lam) →
      ∀ PR : Polynomial (T1 (S.dk (con_z0 n') (con_z0_a n')).K), PR.Monic →
      (S.pt (con_z0 n')).IsGrowthSpaceCharPoly x lam l (PR.map (S.dk (con_z0 n') (con_z0_a n')).ι) →
      (∀ j, ‖(con_P0 S n' PR).coeff j‖ ≤ 1) →
      con_Cl S x l lam a n' (con_P0 S n' PR) PR.natDegree k ε := by
  induction k with
  | zero =>
    refine ⟨e, le_rfl, he1, fun Γ x l lam a n' C hs _ PR hm hcp _ =>
      ⟨a, n', fun _ => le_rfl, le_rfl, fun z hz hn P hP j hj => ?_⟩⟩
    obtain rfl : j = 0 := by omega
    have h1 : P.coeff PR.natDegree = 1 := by
      rw [← con_deg S C hs PR hm hcp z hz hn P hP]; exact (charPoly_monic_natDegree_le_integral C _ hP).1
    have h2 : (con_P0 S n' PR).coeff PR.natDegree = 1 := by
      rw [con_P0, coeff_map, hm.coeff_natDegree, map_one]
    rw [Nat.sub_zero, h1, h2, map_one, sub_self, norm_zero]; exact he0.le
  | succ k ih =>
    obtain ⟨ε, h1, h2, h3⟩ := ih
    obtain ⟨ε', h4, h5⟩ := hI H hH ε (he0.trans_le h1) h2
    exact ⟨max ε ε', h1.trans (le_max_left _ _), max_lt h2 h4, fun Γ x l lam a n' C hs hx PR hm hcp hP =>
      con_step S C hs PR hm hcp hP H hv hx ε ε' h1 h5 k (h3 Γ x l lam a n' C hs hx PR hm hcp hP)⟩

theorem con_main (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
    [IsAlgClosed CC] (μ0 : ℝ) (r : ℕ) (hCP : PolynomialExistsApproxUnique CC μ0 r) (hEd : EdgePolynomialExists CC μ0 r)
    (hExt : ExtensionStatement CC μ0 r) (hSym : SymAuxiliaryStatement CC μ0 r) : PolynomialAlmostConstant CC μ0 r := by
  intro m S hI H hH e he0 he1 hv
  obtain ⟨ε, h1, h2, h3⟩ := con_seq S hI H hH e he0 he1 hv r
  refine ⟨ε, h2, fun Γ x l lam a n' hl0 hl1 hl2 hle hsep hxΓ hx hs => ?_⟩
  have C : discScaleHypotheses μ0 r Γ x l lam e := ⟨hCP, hEd, hExt, hSym, he0, he1, hl0, hl1, hl2, hle, hsep, hxΓ⟩
  obtain ⟨PR, hm, hle1, hcp, -⟩ := hEd _ (S.dk (con_z0 n') (con_z0_a n')) Γ x l lam hl0 hl1 hl2 hsep hxΓ
    (hs (con_z0 n') (fun _ => le_top) le_rfl)
  have hP01 : ∀ j, ‖(con_P0 S n' PR).coeff j‖ ≤ 1 := fun j => by
    rw [con_P0, coeff_map]; exact (S.ev_le _ _ _).trans (hle1 j)
  have hd0 : (con_P0 S n' PR).natDegree = PR.natDegree := hm.natDegree_map _
  obtain ⟨ak, nk, hak, hnk, hC⟩ := h3 Γ x l lam a n' C hs hx PR hm hcp hP01
  refine ⟨con_P0 S n' PR, ak, nk, hm.map _, hP01, fun z hz hn P hP => ?_⟩
  have hd : P.natDegree = PR.natDegree :=
    con_deg S C hs PR hm hcp z (fun i => (Nat.cast_le.2 (hak i)).trans (hz i)) (hnk.trans hn) P hP
  have hr : PR.natDegree ≤ r := hd ▸ (charPoly_monic_natDegree_le_integral C _ hP).2.1
  refine ⟨hd.trans hd0.symm, fun k => ?_⟩
  by_cases hk : k ≤ PR.natDegree
  · have := hC z hz hn P hP (PR.natDegree - k) (by omega)
    rwa [Nat.sub_sub_self hk] at this
  · rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < k),
      coeff_eq_zero_of_natDegree_lt (by omega : (con_P0 S n' PR).natDegree < k), map_zero, sub_zero,
      norm_zero]
    exact he0.le.trans h1

end
end AbsoluteGrothendieck.DifferentialModuleFamily
