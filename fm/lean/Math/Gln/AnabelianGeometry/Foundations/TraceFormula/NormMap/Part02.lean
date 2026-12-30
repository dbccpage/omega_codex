import Gln.AnabelianGeometry.Foundations.TraceFormula.NormMap.Part01
import Gln.AnabelianGeometry.Foundations.TraceFormula.SpectralComparison.TestFunctionPair
noncomputable section
open Classical Polynomial Matrix TensorProduct
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics

theorem localGlobalNormPrinciple_of_premises : E0 → ClosureApproximationDescent → TwistedClassNorms → BaseChangeNormThirdClaim → LocalGlobalNormPrinciple := by
  intro h0 _ _ hN ka K _ _ _ X Om _ _ k hX hk γ hγ hL
  have : Fact (Irreducible γ.val.charpoly) := ⟨hγ⟩
  let E := AdjoinRoot γ.val.charpoly
  have : FiniteDimensional K E := (AdjoinRoot.powerBasis hγ.ne_zero).finite
  obtain ⟨ψ, r, re, hr, -⟩ := exists_regularRepresentation_det_eq_norm hk γ.val hγ (AdjoinRoot.root _ : E) (by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]) AdjoinRoot.adjoinRoot_eq_top
  have ri : Function.Injective r := fun a b h => by
    have := hr a 1
    rw [h, hr, mul_one, mul_one] at this
    exact ψ.injective this.symm
  obtain ⟨e, re, h2⟩ : ∃ e : Eˣ, r e = γ.val ∧ Algebra.adjoin K {e.1} = ⊤ := ⟨Units.mk0 (AdjoinRoot.root _) fun h => by
    have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    exact γ.ne_zero (by rw [← re, h, map_zero]), re, AdjoinRoot.adjoinRoot_eq_top⟩
  let : Algebra ka X.L := ((algebraMap K X.L).comp (algebraMap ka K)).toAlgebra
  have : IsScalarTower ka K X.L := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower ka X.kb X.L := .of_algebraMap_eq fun c => (hX.2.2.2.2.1 c).symm
  obtain ⟨Φ, hΦ⟩ := exists_tensor_linearEquiv_pi_tmul_apply (h0 ka K X ℚ k hX hk).2.2.2.2.1 hX.2.2.2.2.2.2 ψ
  have := hX.1
  have : Finite ka := .of_injective _ (algebraMap ka X.kb).injective
  have := Fintype.ofFinite ka
  let s := FiniteField.frobeniusAlgEquivOfAlgebraic ka X.kb
  let Act := fun (m : Matrix (Fin k) (Fin k) X.L) (u : X.kb ⊗[ka] E) => ∀ w, m *ᵥ Φ w = Φ (u * w)
  have A1 : ∀ y, Act (MatrixBaseChangeHom X (r y)) (1 ⊗ₜ y) := fun y w => by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => rw [map_add, mulVec_add, ha, hb, mul_add, map_add]
    | tmul c z =>
      ext i
      simp [hΦ, ← hr, mulVec, dotProduct, Finset.mul_sum, mul_left_comm]
  have Am : ∀ {m m' u u'}, Act m u → Act m' u' → Act (m * m') (u * u') := fun h h' w => by rw [← mulVec_mulVec, h', h, mul_assoc]
  have Au : ∀ {m m' u}, Act m u → Act m' u → m = m' := fun h h' => Matrix.ext_iff_mulVec.2 fun v => by
    obtain ⟨w, rfl⟩ := Φ.surjective v; rw [h, h']
  have Av : ∀ {m u u'}, Act m u → Act m u' → u = u' := fun h h' => Φ.injective (by simpa using (h 1).symm.trans (h' 1))
  have A0 : Act 1 1 := fun w => by simp
  have Cy : ∀ (g : Matrix (Fin k) (Fin k) X.L), Commute (io X γ).val g → ∀ y, Commute (MatrixBaseChangeHom X (r y)) g := fun g hg y => by
    have hl : y ∈ Algebra.adjoin K {e.1} := h2 ▸ trivial
    induction hl using Algebra.adjoin_induction with
    | mem x hx => obtain rfl := hx; rw [re]; exact hg
    | algebraMap a =>
      have : MatrixBaseChangeHom X (r (algebraMap K E a)) = algebraMap K _ a := by
        rw [AlgHom.commutes]; ext i j; by_cases h : i = j <;> simp [Matrix.algebraMap_matrix_apply, h]
      rw [this]; exact Algebra.commutes _ _
    | add a b _ _ ha hb => rw [map_add, map_add]; exact ha.add_left hb
    | mul a b _ _ ha hb => rw [map_mul, map_mul]; exact ha.mul_left hb
  have Ax : ∀ u, ∃ m, Act m u ∧ ∀ g, Commute (io X γ).val g → Commute m g := fun u => by
    induction u using TensorProduct.induction_on with
    | zero => exact ⟨0, fun w => by simp, fun g _ => Commute.zero_left g⟩
    | add a b ha hb =>
      obtain ⟨m, h, h'⟩ := ha
      obtain ⟨n, i, i'⟩ := hb
      exact ⟨m + n, fun w => by rw [add_mulVec, h, i, add_mul, map_add], fun g hg => (h' g hg).add_left (i' g hg)⟩
    | tmul c z =>
      refine ⟨c • MatrixBaseChangeHom X (r z), fun w => ?_, fun g hg => (Cy g hg z).smul_left c⟩
      rw [smul_mulVec, A1, ← map_smul, ← smul_mul_assoc, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have Ag : ∀ g, Commute (io X γ).val g → Act g (Φ.symm (g *ᵥ Φ 1)) := fun g hg w => by
    obtain ⟨m, h, h'⟩ := Ax w
    rw [mul_comm, ← h, Φ.apply_symm_apply, mulVec_mulVec, (h' g hg).eq, ← mulVec_mulVec, h, mul_one]
  have T1 : ∀ w, X.θ ∘ Φ w = Φ (tt s w) := fun w => by
    ext i
    show X.θ _ = _
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, Pi.add_apply, ha, hb]
    | tmul c z => simp [tt, hΦ, s, hX.2.2.2.2.2.1]
  have T2 : ∀ {g : G X k} {u}, Act g.val u → Act (tg X g).val (tt s u) := fun {g u} h w => by
    obtain ⟨w', e⟩ := Φ.surjective (X.θ.symm ∘ Φ w)
    obtain rfl : tt s w' = w := Φ.injective (by rw [← T1, e]; ext; simp)
    rw [← map_mul, ← T1, ← T1, ← h]
    ext i
    simp [tg, mulVec, dotProduct]
  have cv : ∀ {g : G X k}, Commute (io X γ) g ↔ Commute (io X γ).val g.val := Commute.units_val_iff.symm
  have Nn : ∀ {δ : G X k} {u}, Act δ.val u → ∀ n, Act (nm (tg X) n δ).val (nm (tt s) n u) ∧ Act ((tg X)^[n] δ).val ((tt s)^[n] u) := fun hδ n => by
    induction n with
    | zero => exact ⟨A0, hδ⟩
    | succ n ih =>
      rw [twistedNorm_succ, twistedNorm_succ, Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact ⟨Am ih.1 ih.2, T2 ih.2⟩
  let r' : Eˣ →* GL (Fin k) K := Units.map r.toMonoidHom
  have re' : r' e = γ := Units.ext re
  have hs : Subgroup.zpowers s = ⊤ := by
    rw [eq_top_iff]
    intro g _
    obtain ⟨n, rfl⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow ka X.kb).2 g
    exact pow_mem (Subgroup.mem_zpowers _) _
  have hn : ∀ u : X.kb ⊗[ka] E, nm (tt s) X.n u = ∏ σ, tt σ u := fun u => by rw [← hX.2.2.2.1, nm_tt_eq_prod hs]
  obtain ⟨u, hu⟩ := hN ka K X ℚ 1 hX le_rfl E s e hs fun w => by
    have h1 : ∀ y : Eˣ, y.1 ∈ w → y⁻¹.1 ∈ w → w.valuation y = 1 := fun y h h' => by
      rw [← w.valuation_le_one_iff] at h h'
      rw [Units.val_inv_eq_inv_val, map_inv₀, inv_le_one₀ (by simp [pos_iff_ne_zero])] at h'
      exact le_antisymm h h'
    by_cases hw : w.comap (algebraMap K E) = ⊤
    · have : ∀ y, y ∈ w := fun y => mem_valuationSubring_of_isIntegral₁₃ (R := K) w (fun a => ValuationSubring.mem_comap.1 (hw ▸ ValuationSubring.mem_top a)) (Algebra.IsIntegral.isIntegral y)
      exact ⟨1, 1, by simp [hn, ← Algebra.TensorProduct.one_def], by rw [h1 e (this _) (this _), map_one]⟩
    let x : P ka K := ⟨w.comap (algebraMap K E), fun c => FunctionFieldLFunctionRoots.mem_valuationSubring_of_pow_fixed _ (Fintype.one_lt_card (α := ka)) (by rw [← map_pow, FiniteField.pow_card]), hw⟩
    obtain ⟨δ, g, h3, h4⟩ := hL x
    obtain ⟨y, hy⟩ := exists_prod_tt_eq_one_tmul (Φ.symm (δ.val *ᵥ Φ 1))
    rw [← hn] at hy
    have h5 : (TwistedNorm₃ X δ).val = MatrixBaseChangeHom X (r y) := Au (hy ▸ (Nn (Ag _ (cv.1 h3)) X.n).1) (A1 y)
    have y0 : y ≠ 0 := fun h => by
      have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
      exact (TwistedNorm₃ X δ).ne_zero (by rw [h5, h, map_zero, map_zero])
    rw [show TwistedNorm₃ X δ = io X (r' (Units.mk0 y y0)) from Units.ext h5, ← congrArg (io X) re', ← map_inv, ← map_inv, ← map_mul, ← map_mul] at h4
    obtain ⟨t, ht, -⟩ := exists_uniformizer_unramified hX x
    have h6 := (exists_conj_integral_iff_isIntegral hX.2.1 r ri x _).1 (lattice_exists_conj_mem_maximalCompact_of_baseChange (localExtensionProperties_of_isUnif h0 hX ht) h4)
    have h7 := h1 _ (mem_valuationSubring_of_isIntegral₁₃ w (fun a => a.2) h6.1) (mem_valuationSubring_of_isIntegral₁₃ w (fun a => a.2) h6.2)
    refine ⟨_, y, hy, ?_⟩
    rwa [Units.val_mul, Units.val_inv_eq_inv_val, map_mul, map_inv₀, mul_inv_eq_one₀ (by simp)] at h7
  obtain ⟨u, rfl⟩ : IsUnit u := by
    have h := Finset.dvd_prod_of_mem (fun σ => tt σ u) (Finset.mem_univ (s ^ 0))
    rw [← hn, hu, ← tensorAction_iterate] at h
    exact isUnit_of_dvd_unit h (e.isUnit.map (Algebra.TensorProduct.includeRight (R := ka) (A := X.kb)))
  obtain ⟨m, h, h'⟩ := Ax u.1
  obtain ⟨n, i, -⟩ := Ax u⁻¹.1
  let δ : G X k := ⟨m, n, Au (by simpa using Am h i) A0, Au (by simpa using Am i h) A0⟩
  exact ⟨δ, hγ, cv.2 (h' _ rfl).symm, Units.ext (Au (hu ▸ (Nn (δ := δ) h X.n).1) (by have := A1 e; rwa [re] at this))⟩
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
