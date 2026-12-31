import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.SubstitutionMatrices.WeightPreserving

open Filter Topology Matrix Fintype NumberField Metric
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems.S
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems Classical MumfordTateTateForms.AH
open JetTheory (NameSampleSpace Ren coord iv nm FZ)
open MumfordTateTateForms.V (UniversalCover₂)
open MumfordTateTateForms.N (mx)
open PeriodBoundJetGap (Fld)
variable {m n k l : ℕ} {Δ : Fam m n k} {A : Arith} {T : Δ.Tower l} {x : UniversalCover₂ Δ.x}
open MumfordTateTateForms.AW MvPolynomial
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
section
variable {R S σ : Type} [CommRing R] [CommRing S] [Fintype σ] {q w ν : ℕ}
variable [hq : Fact q.Prime]
theorem coeff_subst_eq_sum_substMatrix (τ : Pu w σ R →ₐ[R] Pu w σ R) {p} (h : weightedTotalDegree (wt q w) p ≤ ν) (d : Pm σ q w ν) :
    (τ p).coeff d.mo = ∑ e, matP q ν τ d e * p.coeff e.mo := by
  conv_lhs => rw [← sum_coeff_smul_weightedMonomial h]
  simp [coeff_sum, matP, mul_comm]
omit hq in
theorem aff_fil (g : ℕ → Matrix σ σ R) (a : ℕ → σ → R) {d : ℕ → AddSubgroup R} (δ : ℕ) (hd : Fil d)
    (h : ∀ r < w, ∀ y, a r y ∈ d (δ * q ^ r) ∧ ∀ z, g r y z ∈ d (δ * q ^ r)) (e e') : (aff w g a (monomial e 1)).coeff e' ∈ d (δ * Finsupp.weight (wt q w) e) := by
  rw [aff, aeval_monomial, map_one, one_mul]
  exact Fil.mono (isFiltration_coeffFiltrationSubgroup _ hd) _ (wt q w) δ (fun y => add_mem (sum_mem fun z _ => by
    rw [X, C_mul_monomial, mul_one]; exact monomial_mem_coeffFiltrationSubgroup ((h _ y.2.2 _).2 _) _) (monomial_mem_coeffFiltrationSubgroup (h _ y.2.2 _).1 0)) e e'
end
section
variable {R S : Type} [CommRing R] [CommRing S] {J : ℕ} [NeZero J]
theorem scalarBlockMatrix_mul (u u' : R) (g g' : Matrix (Fin n) (Fin n) R) : dm u g * dm u' g' = dm (u * u') (g * g') := by
  ext (_ | a) (_ | a') <;> simp [dm, mul_apply]
theorem scalarBlockMatrix_one : dm (1 : R) (1 : Matrix (Fin n) _ R) = 1 := by ext (_ | a) (_ | a') <;> simp [dm, one_apply]
theorem scalarBlockMatrix_map (f : R →+* S) (u : R) (g : Matrix (Fin n) (Fin n) R) : (dm u g).map f = dm (f u) (g.map f) := by ext (_ | a) (_ | a') <;> simp [dm]
theorem frm_mul (u u' : R) (g g') : (frm u g * frm u' g' : BlockAffineMaps n J R) = frm (u * u') (g * g') :=
  Aff.ext (by simp [frm, ← mul_kronecker_mul, scalarBlockMatrix_mul]) (by simp [frm])
theorem frm_one : (frm 1 1 : BlockAffineMaps n J R) = 1 := Aff.ext (by simp [frm, scalarBlockMatrix_one]) rfl
theorem frm_unit {g} (h : IsUnit g) : IsUnit (frm 1 g : BlockAffineMaps n J R) :=
  let ⟨u, e⟩ := h; ⟨⟨frm 1 g, frm 1 u⁻¹.1, by simp [← e, frm_mul, frm_one], by simp [← e, frm_mul, frm_one]⟩, rfl⟩
theorem frm_map (f : R →+* S) (u g) : Aff.map f (frm u g : BlockAffineMaps n J R) = frm (f u) (g.map f) :=
  Aff.ext (by ext y z; simp [Aff.map, frm, ← scalarBlockMatrix_map, one_apply, apply_ite f]) (by ext; simp [Aff.map, frm])
theorem map_shear₂ (f : R →+* S) (i i' g) : Aff.map f (blockShear₂ i i' g : BlockAffineMaps n J R) = blockShear₂ i i' (g.map f) :=
  Aff.ext (by ext y z; simp [Aff.map, blockShear₂, one_apply, single, apply_ite f]) (by ext; simp [Aff.map, blockShear₂])
theorem blockTranslation_map (f : R →+* S) (i ξ u) : Aff.map f (trc i ξ u : BlockAffineMaps n J R) = trc i ξ (f ∘ u) :=
  Aff.ext (by simp [Aff.map, trc]) (by ext ⟨_ | a, y⟩ z <;> simp [Aff.map, trc, Matrix.map, apply_ite f])
theorem map_swap_affine (f : R →+* S) (i i') : Aff.map f (swp i i' : BlockAffineMaps n J R) = swp i i' :=
  Aff.ext (by ext y z; simp [Aff.map, swp, one_apply, PEquiv.toMatrix_apply, apply_ite f]) (by ext; simp [Aff.map, swp])
theorem translation_linearPart_eq_one (i ξ u) : (trc i ξ u : BlockAffineMaps n J R).a = 1 := rfl
theorem blockTranslation_b_apply (i ξ u e s) : (trc i ξ u : BlockAffineMaps n J R).b e s = if e.2 = ix J i ∧ s = (ξ.1, ix J ξ.2) then e.1.elim 0 u else 0 := rfl
theorem blockTranslation_mul (i ξ u u') : (trc i ξ u * trc i ξ u' : BlockAffineMaps n J R) = trc i ξ (u' + u) :=
  Aff.ext (by simp [translation_linearPart_eq_one]) (by ext ⟨_ | a, y⟩ z <;> simp [translation_linearPart_eq_one, blockTranslation_b_apply, ite_add_ite])
theorem blockTranslation_zero (i ξ) : (trc i ξ 0 : BlockAffineMaps n J R) = 1 := Aff.ext rfl (by ext ⟨_ | a, y⟩ z <;> simp [trc])
theorem frame_mul_translation (i ξ u g) : (frm 1 g * trc i ξ u : BlockAffineMaps n J R) = trc i ξ (g *ᵥ u) * frm 1 g :=
  Aff.ext (by simp [translation_linearPart_eq_one]) (by ext ⟨_ | a, y⟩ z <;> by_cases h : z = (ξ.1, ix J ξ.2) <;> simp [h, translation_linearPart_eq_one, blockTranslation_b_apply, frm, dm, mul_apply, Fintype.sum_prod_type, one_apply, mulVec, dotProduct])
theorem map_int (f : R →+* S) (h : BlockAffineMaps n J ℤ) : Aff.map f (Aff.map (Int.castRingHom R) h) = Aff.map (Int.castRingHom S) h :=
  Aff.ext (by ext; simp [Aff.map]) (by ext; simp [Aff.map])
theorem Cen.map (f : R →+* S) {h : BlockAffineMaps n J R} (c : Cen h) : Cen (Aff.map f h) := let ⟨b, u, u', e⟩ := c
  ⟨by ext; simp [Aff.map, b], u.map f, u'.map f, by ext ⟨_ | a, y⟩ ⟨_ | a', z⟩ <;> simp [Aff.map, e, dm, one_apply, apply_ite f]⟩
theorem Cen.comm {h : BlockAffineMaps n J R} (c : Cen h) (g) : h * frm 1 g = frm 1 g * h := let ⟨b, u, u', e⟩ := c
  Aff.ext (by simp [frm, e, Matrix.add_mul, Matrix.mul_add, ← mul_kronecker_mul, scalarBlockMatrix_mul]) (by simp [frm, b])
end
namespace Cx
variable {c : Cx A T x} {v : Win c.F} {j : ℕ} {R S : Type} [CommRing R] [CommRing S]
theorem affineMatrix_mul_eq_one_of_inverse {g g' : ℕ → BlockAffineMaps n (c.J j) R} (h : ∀ r < 2 * k, g r * g' r = 1) : affM v j g' * affM v j g = 1 := by
  rw [← affM_mul, ← affM_one v j]; exact affM_congr v j h
theorem affM_fil {g : ℕ → BlockAffineMaps n (c.J j) R} {d : ℕ → AddSubgroup R} (δ : ℕ) (hd : Fil d)
    (h : ∀ r < 2 * k, ∀ y, (∀ z, (g r).a y z ∈ d (δ * pw v r j)) ∧ ∀ z, (g r).b y z ∈ d (δ * pw v r j)) (e e') : affM v j g e e' ∈ d (δ * c.wt (pw v 1) j) :=
  hd.1 (Nat.mul_le_mul_left _ (e'.wt_le.trans_eq (by simp [wt]))) (aff_fil _ _ δ hd (fun r l y => ⟨(h r l _).2 _, fun z => by
    rw [big, kronecker_apply, one_apply]; split_ifs; exacts [by simpa using (h r l _).1 _, by simp]⟩) _ _)
theorem tauM_unit {h : BlockAffineMaps n (c.J j) (Wt v j R)} (u : IsUnit h) : IsUnit (tauM v j h) :=
  .of_mul_eq_one (tauM v j ↑u.unit⁻¹) (by rw [← tauM_mul, u.val_inv_mul, tauM_one])
theorem tauM_fil {h : BlockAffineMaps n (c.J j) (Wt v j R)} {d : ℕ → AddSubgroup R} (δ : ℕ) (hd : Fil d)
    (a : ∀ y, (∀ z, FD _ (2 * k) d δ (h.a y z)) ∧ ∀ z, FD _ (2 * k) d δ (h.b y z)) (e e') : tauM v j h e e' ∈ d (δ * c.wt (pw v 1) j) :=
  hd.1 (Nat.mul_le_mul_left _ (e'.wt_le.trans_eq (by simp [wt]))) (tau_fil _ _ d δ hd (fun y z => by
    rw [big, kronecker_apply, one_apply]; split_ifs; exacts [by simpa using (a _).1 _, fun i _ => by simp]) (fun _ => (a _).2 _) _ _)
theorem isUnit_gammaMatrix (u : IsUnit ((v j).p.1 : R)) : IsUnit (gamM v j R) := by
  choose p a b _ using (ghostStatement_holds (q := (v j).p.1) (w := 2 * k) (c.SecondLevelIndexType j) R).2.2.2
  refine .of_mul_eq_one (.of fun d e => (p e.mo).coeff d.mo * ↑(u.unit ^ Finsupp.weight (MumfordTateTateForms.AW.wt (v j).p.1 _) e.mo)⁻¹) (Matrix.ext fun d e => ?_)
  simp only [mul_apply, of_apply, ← mul_assoc, ← Finset.sum_mul]
  rw [gamM, ← coeff_subst_eq_sum_substMatrix _ ((a _).trans e.wt_le), b, coeff_monomial, one_apply, Units.mul_inv_eq_iff_eq_mul]
  simp [Pm.weightedExponent_inj, eq_comm]
theorem affineSubstitutionMatrix_map (f : R →+* S) (h : BlockAffineMaps n (c.J j) R) : (tq v j R h).map f = tq v j S (Aff.map f h) := affM_map v j f _
theorem affineSubstitutionMatrix_mul (h h' : BlockAffineMaps n (c.J j) R) : tq v j R (h * h') = tq v j R h' * tq v j R h := affM_mul v j (fun _ => h) fun _ => h'
theorem affineSubstitutionMatrix_one : tq v j R 1 = 1 := affM_one v j
theorem isUnit_affineSubstitutionMatrix {h : BlockAffineMaps n (c.J j) R} (u : IsUnit h) : IsUnit (tq v j R h) := affM_unit v j (Pi.isUnit_iff.2 fun _ => u)
end Cx

end JetModuleSystems.S
