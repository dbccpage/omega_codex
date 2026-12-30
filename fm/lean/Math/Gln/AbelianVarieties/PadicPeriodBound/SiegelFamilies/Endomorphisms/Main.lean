import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Endomorphisms.TuplesOfForms

open Complex Matrix MvPolynomial Filter Topology
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing
open B

theorem endRow_of (hS : Stk) (hC : ChowRow) (hX : ExRow) (hN : NatRow) (hHat : HatRow) (hL : LiftRow) (hH : HeatRow) (hD : DerRow) (hP : SpanRow)
    (hR : RelRow) (hZ : SiegelFamiliesDef5) (hT : TfRow) : EndRow := by
  intro K₀ n g Φ Z c₀ l _ St Fm z K M A X φ a al fK hK M0 m dφ eP tup kN
  have hz := al.1
  have h := fb_of hS hH hP hR hC St Fm hz hK
  have K0 : K ≥ K₀ := le_sup_left.trans hK
  obtain ⟨τ, _, e, H, hom, kH, pr, ne, nz⟩ := h.tup dφ eP tup
  obtain ⟨d1, d2, d3⟩ := deRhamMatrix_properties h.unit eP
  choose c G hG using h.psi eP d1 (fun k l => kN _ _) hom kH pr ne nz
  choose C kC hC' using h.unit_ideal (H := fun b : τ × Φ.ι => H b.1 b.2) (fun b => hom _ _) (fun b => kH _ _) fun v => (nz v).elim fun t a => a.elim fun i a => ⟨(t, i), a⟩
  obtain ⟨x₀, s1, s2⟩ := shift h.unit c
  obtain ⟨M₁, M1, ev⟩ := (ForAllMultiples.all fun t => ForAllMultiples.all fun i => eventually_mem_polysWithCoeffIn fK (kH t i)).and <|
    (ForAllMultiples.all fun k => ForAllMultiples.all fun t => ForAllMultiples.all fun i => ForAllMultiples.all fun j => eventually_mem_polysWithCoeffIn fK (hG k t i j).1).and <| (ForAllMultiples.all fun j => ForAllMultiples.all fun b => eventually_mem_polysWithCoeffIn fK (kC j b)).and <|
    (ForAllMultiples.all fun s => ForAllMultiples.all fun t => fieldRow.2.2.2 K fK _ (kN s t)).and <| (LO_ev fK hK).and <|
    ForAllMultiples.and ((hZ _ _ _ Φ Z c₀ l St Fm K K0 fK).2 z hz hK) ((hT _ _ _ Φ Z c₀ l St Fm K K0 fK).2 z hz hK)
  obtain ⟨b, b0, b1, b2, b3⟩ : ∃ b ≠ 0, M₁ ∣ b ∧ M ∣ b ∧ Φ.b ∣ b := ⟨M₁ * (M * Φ.b), mul_ne_zero M1 (mul_ne_zero M0 Fm.b_dvd.2.1), dvd_mul_right _ _,
    (dvd_mul_right _ _).mul_left _, (dvd_mul_left _ _).mul_left _⟩
  obtain ⟨oH, oG, oC, oN, oL, sm, tf⟩ := ev b b0 b1
  obtain ⟨⟨A', X', m'⟩, ru⟩ := (hD _ _ _ Φ Z c₀ l St Fm (IntegersAwayFrom₂ K b)).2.2 z hz
  choose cH cB cV using fun t i j => lift_poly m' (fun d => le_LO (oH t i d)) j
  choose cG gB gV using fun k t i j => lift_poly m' (fun d => le_LO (oG k t i j d)) j
  choose cC CB CV using fun j t => lift_poly m' (fun d => le_LO (oC j t d)) j
  choose N NV using fun s t => L_of m' (le_LO (oN s t))
  let P := (∏ t : τ × Φ.ι, H t.1 t.2) * ∏ i, MvPolynomial.X i
  let E := fun x => frm Φ z P (Φ.P z *ᵥ x)
  have dE : Differentiable ℂ E := (h.df P).comp (differentiable_matrix_mulVec _)
  have n0 : E ≠ 0 := fun k => h.mul_ne (h.prod_ne _ fun t : τ × Φ.ι => ne t.1 t.2) (h.prod_ne _ h.X_ne)
    (funext fun v => by obtain ⟨x, rfl⟩ := h.onto v; exact congrFun k _)
  have eE : ∀ x, E x ≠ 0 → (∀ t i, frm Φ z (H t i) (Φ.P z *ᵥ x) ≠ 0) ∧ x ∈ Dom Φ z := fun x hx => by
    simpa [E, P, frm, Dom, Finset.prod_eq_zero_iff] using hx
  obtain ⟨x₁, hx₁⟩ := Function.ne_iff.1 n0
  let w₀ := B.pt ⟨x₁, (eE _ hx₁).2⟩
  have cV' : ∀ t i j (x : Dom Φ z), (cH t i j).1 (B.pt x) = (Φ.θ j z (Φ.P z *ᵥ x))⁻¹ ^ e * frm Φ z (H t i) (Φ.P z *ᵥ x) := fun t i j x =>
    (cV t i j x).trans (D.eval_smul (hom t i) _ _)
  let H' : A' := ∏ p : (τ × Φ.ι) × Φ.ι, cH p.1.1 p.1.2 p.2
  have hH' : ∀ x : Dom Φ z, E x ≠ 0 → H'.1 (B.pt x) ≠ 0 := fun x hx => by
    simp only [H', SubmonoidClass.coe_finset_prod, Finset.prod_apply, cV']
    exact Finset.prod_ne_zero_iff.2 fun p _ => mul_ne_zero (pow_ne_zero _ (inv_ne_zero (x.2 _))) ((eE _ hx).1 _ _)
  have t1 : ∀ x, Φ.P z *ᵥ (φ.map ((↑) : ℤ → ℂ) *ᵥ x + x₀) = a *ᵥ Φ.P z *ᵥ x := fun x => by
    rw [mulVec_add, s1, add_zero, mulVec_mulVec, mulVec_mulVec]; exact congrArg (· *ᵥ x) eP
  obtain ⟨t₀, -⟩ := nz 0
  have t2 : ∀ x, E x ≠ 0 → ∀ i, Φ.θ i z (a *ᵥ Φ.P z *ᵥ x) ≠ 0 := fun x hx i => by
    obtain ⟨o, ho⟩ := h.nz (a *ᵥ Φ.P z *ᵥ x)
    exact right_ne_zero_of_mul (pr t₀ i o _ ▸ mul_ne_zero ((eE _ hx).1 t₀ i) ho)
  have hT1 : ∀ x : Dom Φ z, E x ≠ 0 → φ.map ((↑) : ℤ → ℂ) *ᵥ x + x₀ ∈ Dom Φ z := fun x hx i => (t1 x).symm ▸ t2 x hx i
  have hT0 : ∀ x : Dom Φ z, E x ≠ 0 → (1 : Mx g ℂ) *ᵥ x + 0 ∈ Dom Φ z := fun x _ => by simp
  haveI := noeth m' (oL b3)
  obtain ⟨r, r0, hr⟩ := tors (H := H') fun x k => van m' h dE n0 fun y hy => (mul_eq_zero.1 (congrFun (congrArg Subtype.val k) _)).resolve_left (hH' y hy)
  refine ⟨b + r + 3, fun q hq j ρ Y π ε F T le hρ y fr t => ?_⟩
  have qb : ¬q ∣ b := Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero b0) (by omega)
  let i : ℤ_[q] →+* ℂ_[q] := (algebraMap ℚ_[q] ℂ_[q]).comp PadicInt.Coe.ringHom
  have ii : Function.Injective i := (algebraMap ℚ_[q] ℂ_[q]).injective.comp Subtype.val_injective
  let κ : X'.L →+* ℂ := (Pi.evalRingHom _ w₀).comp (A'.subtype.comp X'.L.subtype)
  have κO : ∀ x, κ x ∈ IntegersAwayFrom₂ K b := fun x => (of_L m' x).elim fun c a => ((a.2 w₀).symm ▸ oL b3 a.1 : x.1.1 w₀ ∈ IntegersAwayFrom₂ K b)
  obtain ⟨ρ', hρ'⟩ := lift_inj i ii (j.comp κ) fun x => (Subring.closure_le (t := i.range.comap j)).2 (by
    rintro c (rfl | hc)
    · obtain ⟨u, hu⟩ := (PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2 (hq.out.coprime_iff_not_dvd.2 qb))).exists_left_inv
      exact ⟨u, by rw [map_inv₀, map_natCast]; exact eq_inv_of_mul_eq_one_left (by simpa using congrArg i hu)⟩
    · obtain ⟨f, hf⟩ := L_of m (c := c) (le_LO (Subring.subset_closure (.inr hc)))
      exact ⟨ρ f, (hρ f w₀).trans (congrArg j (hf _))⟩) (κO x)
  have fl : ρ'.Flat := S.flat_padicInt_of_between_integers_and_field K j κ ((injective_iff_map_eq_zero _).2 fun x k => (of_L m' x).elim fun c a =>
    Subtype.ext (Subtype.ext (funext fun w => (a.2 w).trans ((a.2 w₀).symm.trans k)))) (fun x => mem_field_of_mem_localizedIntegers₂ (κO x))
    (fun c hc => (L_of m' (le_LO (LevelRing.K.localisedIntegers_mono le_rfl b0 (one_dvd _) hc))).imp fun _ a => a _) ρ' hρ'
  have al : ∀ {P}, AllD P → P q X' H' ρ' := fun k => k q 0 g _ _ _ X' H' ρ' (by omega) m'.gen (ru _ _ m') (sm _ _ m') (tf _ _ m' q hq.out qb)
    (prod_mem fun p _ => chartRing_le_of_generators m' (baseRing_le_chartRing m' _) (fun _ _ => muB m' (Set.mem_univ _)) (cB _ _ _))
    (hr q (hq.out.coprime_iff_not_dvd.2 (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero r0) (by omega)))) fl
    (PadicInt.maximalIdeal_eq_span_p (p := q) ▸ inferInstance) inferInstance
  obtain ⟨Y', π', ε', y', -⟩ := al hHat Fin.elim0 (fun ν => ν.elim0) fun ν => ν.elim0
  obtain ⟨F', fr', -⟩ := al hL Y' π' ε' (RingHom.id _) y' fun x => by
    rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker]
    simp
  obtain ⟨T₁, k, nor⟩ := hX q 0 0 g _ Y' Y' y'.ok y'.ok F' fr'
  obtain ⟨T', rfl⟩ : ∃ T' : Mx g ℤ_[q], T₁ = T'.map fun x => (ε' x).1 := ⟨of fun s t => ε'.symm ⟨_, nor.1.1 s t⟩, by ext s t; simp⟩
  have hL : ∀ x : X.L, ∃ x' : X'.L, ρ' x' = ρ x ∧ ∀ w w', x.1.1 w = x'.1.1 w' := fun x => by
    obtain ⟨c, hc, a⟩ := of_L m x
    obtain ⟨x', a'⟩ := L_of m' (Subring.closure_mono (Set.union_subset_union_left _ (LevelRing.K.localisedIntegers_mono le_rfl b0 b2)) hc)
    exact ⟨x', ii ((hρ' x').trans ((congrArg j ((a' _).trans (a w₀).symm)).trans (hρ x w₀).symm)), fun w w' => (a w).trans (a' w').symm⟩
  have zw : ∀ k l : Fin g, zi k ≠ wi l := fun k l h => by
    have := congrArg Fin.val h
    simp at this
    omega
  have r1 := pull_nat m m' h dE n0 hH' hT0 hN y y' hL 1 (fun t w => by
      rw [one_mulVec, Finset.sum_eq_single t (fun s _ a => by rw [one_apply_ne a]; exact zero_smul _ _) (by simp), one_apply_eq]; exact (one_smul _ _).symm)
    (fun k l => one_apply_ne (zw k l)) (fun (_ : Unit) j => j) (fun k => ⟨(), k, rfl⟩) (fun _ _ => 1) (fun _ _ => one_mem _) (fun _ _ => one_dvd _)
    (fun j => ⟨fun _ => 1, fun _ => one_mem _, by simp⟩) (fun _ j k => ⟨_, muB m' (Set.mem_singleton j) k, fun x hx => by simp [u_val m, u_val m']⟩)
    (fun _ j k => ⟨0, zero_mem _, fun x hx => by
      rw [Finset.sum_eq_single k (fun s _ a => by rw [one_apply_ne ((Fin.natAdd_injective _ _).ne a.symm)]; exact zero_mul _) (by simp), one_apply_eq]
      simp [phi_apply_eq_thetaLogDeriv_sub m h, phi_apply_eq_thetaLogDeriv_sub m' h]⟩) fr fr' t ⟨fr'.1, k, nor.1⟩
  have r2 := pull_nat m m' h dE n0 hH' hT1 hN y y' hL (of N) (fun t w => by simp only [of_apply, NV, d3])
    (fun k l => Subtype.ext (Subtype.ext (funext fun w => (NV _ _ w).trans (d2 k l)))) (fun (b : τ × Φ.ι) _ => b.2) (fun k => ⟨(t₀, k), k, rfl⟩)
    (fun b j => cH b.1 b.2 j) (fun _ _ => cB _ _ _) (fun b j => Finset.dvd_prod_of_mem (fun p : (τ × Φ.ι) × Φ.ι => cH p.1.1 p.1.2 p.2) (Finset.mem_univ (b, j)))
    (fun j => ⟨cC j, CB j, Subtype.ext (funext fun w => by
      obtain ⟨x, rfl⟩ := pt_on w
      simpa [CV, cV, uj] using hC' j _ (x.2 j))⟩)
    (fun b j k => ⟨_, cB b.1 k j, fun x hx => by
      rw [u_val m, cV', cV', t1, mul_assoc, uj, Pi.smul_apply, smul_eq_mul, mul_left_comm (frm _ _ _ _), pr, mul_comm _ (Φ.θ _ _ _), inv_mul_cancel_left₀ (t2 x hx _)]⟩)
    (fun b j k => ⟨_, gB k b.1 b.2 j, fun x hx => by
      have := (hG k b.1 b.2 j).2 _ (x.2 j) (t2 x hx _)
      simp only [Subring.coe_add, Subring.coe_mul, AddSubmonoidClass.coe_finset_sum, Pi.add_apply, Pi.mul_apply, Finset.sum_apply, of_apply, NV, gV, cV,
        phi_apply_eq_thetaLogDeriv_sub m h, phi_apply_eq_thetaLogDeriv_sub m' h, t1, ← this, mul_sub (dRm _ _ _ _ _), Finset.sum_sub_distrib]
      rw [mulVec_add, s2, mulVec_mulVec _ (Φ.η z), d1, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
      simp only [Pi.add_apply, mulVec.eq_1 (submatrix _ wi wi), dotProduct, submatrix_apply]
      ring⟩) fr fr' t ⟨fr'.1, k, nor.1⟩
  rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul, Matrix.mul_one] at r1
  have : (dRm Φ z φ).map j = ((of N).map ρ').map i := by
    ext s t; exact ((hρ' _).trans (congrArg j (NV s t _))).symm
  rw [this]
  exact Commute.map (r1 ▸ r2 :) i.mapMatrix

end MumfordTateTateForms.LG.LevelRing
