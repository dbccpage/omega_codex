import Gln.Functoriality.Statements.AutomorphicForms.EisensteinSeries.IwasawaHeightTails
import Gln.Functoriality.Statements.AutomorphicForms.EisensteinSeries.Statement
section
open NumberField Matrix Filter Topology
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace IsobaricSumTheory.RhoSumGap
open IsobaricSumTheory.IwasawaTailSums
section lin
variable {K : Type} [Field K]
theorem ex_minor {j n : ℕ} (e : Fin j → Fin n) (he : Function.Injective e) (γ : GL (Fin n) K) (b : Fin n)
    (a₀ : Fin j) (hb : γ.val (e a₀) b ≠ 0) :
    ∃ f : Fin j → Fin n, Function.Injective f ∧ (∃ a, f a = b) ∧ (γ.val.submatrix e f).det ≠ 0 := by
  set R : Matrix (Fin j) (Fin n) K := γ.val.submatrix e id with hR
  set S : Matrix (Fin n) (Fin j) K := (γ⁻¹).val.submatrix id e with hS
  have RS : R * S = 1 := by
    have : (γ.val * (γ⁻¹).val).submatrix e e = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      exact Matrix.submatrix_one _ he
    rw [← this]; rfl
  let c : Fin n → (Fin j → K) := fun b a => R a b
  have top : Submodule.span K (Set.range c) = ⊤ := by
    refine eq_top_iff.2 fun y _ => ?_
    have : y = ∑ b, (S *ᵥ y) b • c b := by
      funext a
      have := congrFun (congrArg (fun X => X *ᵥ y) RS) a
      simp only [Matrix.one_mulVec, ← Matrix.mulVec_mulVec] at this
      rw [← this]
      simp [Matrix.mulVec, dotProduct, c, mul_comm]
    rw [this]
    exact Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩)
  have cb : c b ≠ 0 := fun h => hb (congrFun h a₀)
  obtain ⟨B, -, hbB, hsp, hli⟩ := exists_linearIndepOn_extension (K := K) (v := c) (s := {b}) (t := Set.univ)
    ((linearIndepOn_singleton_iff K).2 cb) (Set.subset_univ _)
  have spB : Submodule.span K (c '' B) = ⊤ := by
    refine eq_top_iff.2 (top ▸ Submodule.span_le.2 ?_)
    rintro _ ⟨x, rfl⟩
    exact hsp ⟨x, trivial, rfl⟩
  have li : LinearIndependent K (fun x : B => c x) := hli
  have hcard : Fintype.card B = j := by
    rw [linearIndependent_iff_card_eq_finrank_span.1 li, Set.finrank, ← Set.image_eq_range, spB, finrank_top]
    simp
  let eq : Fin j ≃ B := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨fun a => (eq a).1, Subtype.val_injective.comp eq.injective,
    ⟨eq.symm ⟨b, hbB rfl⟩, by simp⟩, fun h0 => ?_⟩
  have li' : LinearIndependent K (fun a : Fin j => c (eq a).1) := li.comp eq eq.injective
  have := (Matrix.linearIndependent_cols_iff_isUnit (A := γ.val.submatrix e fun a => (eq a).1)).1 li'
  exact ((Matrix.isUnit_iff_isUnit_det _).1 this).ne_zero h0
end lin
section comb
variable {r : ℕ}
theorem rho_gap {N s : ℕ} (bl : Fin N → Fin r) (ρ : Fin r → ℝ) (hρ : ∀ i j, i < j → ρ j + 1 ≤ ρ i) (i : Fin r)
    (u v : Fin s → Fin N) (hu : Function.Injective u) (hv : Function.Injective v)
    (hvr : ∀ c, (∃ a, v a = c) ↔ i < bl c) (b : Fin N) (hbu : ∃ a, u a = b) (hbi : bl b = i) :
    ∑ a, ρ (bl (v a)) + 1 ≤ ∑ a, ρ (bl (u a)) := by
  set S := Finset.univ.image u with hS
  set E := Finset.univ.image v with hE
  have sS : ∑ a, ρ (bl (u a)) = ∑ c ∈ S, ρ (bl c) := by rw [hS, Finset.sum_image fun x _ y _ h => hu h]
  have sE : ∑ a, ρ (bl (v a)) = ∑ c ∈ E, ρ (bl c) := by rw [hE, Finset.sum_image fun x _ y _ h => hv h]
  have cS : S.card = s := by rw [hS, Finset.card_image_of_injective _ hu, Finset.card_univ, Fintype.card_fin]
  have cE : E.card = s := by rw [hE, Finset.card_image_of_injective _ hv, Finset.card_univ, Fintype.card_fin]
  have hc : (S \ E).card = (E \ S).card := Finset.card_sdiff_comm (by rw [cS, cE])
  have memE : ∀ c, c ∈ E ↔ i < bl c := fun c => by rw [← hvr]; simp [hE]
  have hd := Finset.sum_sdiff_sub_sum_sdiff (s₁ := E) (s₂ := S) (f := fun c => ρ (bl c))
  have h1 : (S \ E).card • ρ i ≤ ∑ c ∈ S \ E, ρ (bl c) := Finset.card_nsmul_le_sum _ _ _ fun c hc => by
    have hn : ¬ i < bl c := fun h => (Finset.mem_sdiff.1 hc).2 ((memE c).2 h)
    rcases eq_or_lt_of_le (not_lt.1 hn) with h | h
    · rw [h]
    · linarith [hρ _ _ h]
  have h2 : ∑ c ∈ E \ S, ρ (bl c) ≤ (E \ S).card • (ρ i - 1) := Finset.sum_le_card_nsmul _ _ _ fun c hc => by
    linarith [hρ _ _ ((memE c).1 (Finset.mem_sdiff.1 hc).1)]
  have h3 : 1 ≤ (S \ E).card := Finset.card_pos.2 ⟨b, Finset.mem_sdiff.2 ⟨by
    obtain ⟨a, rfl⟩ := hbu; simp [hS], fun h => by rw [memE, hbi] at h; exact lt_irrefl _ h⟩⟩
  rw [nsmul_eq_mul] at h1 h2
  rw [hc] at h1 h3
  have h3' : (1 : ℝ) ≤ (E \ S).card := by exact_mod_cast h3
  rw [sS, sE]
  nlinarith
end comb
section tl
variable {r : ℕ} {m : Fin r → ℕ}
theorem sum_bEmb (i : Fin r) (F : Fin r → ℝ) :
    ∑ a, F (finSigmaFinEquiv.symm (bEmb m i a)).1 = ∑ l with i < l, (m l : ℝ) * F l := by
  have e1 : ∑ a, F (finSigmaFinEquiv.symm (bEmb m i a)).1 = ∑ x : (Σ l : {l : Fin r // i < l}, Fin (m l.1)), F x.1.1 := by
    rw [← (bEquiv m i).symm.sum_comp]
    refine Fintype.sum_congr _ _ fun a => ?_
    simp only [bEmb, blk_bIn]
  rw [e1, Fintype.sum_sigma]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact (Finset.sum_subtype _ (fun l => by simp) (fun l => (m l : ℝ) * F l)).symm
end tl
end IsobaricSumTheory.RhoSumGap
end
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter Topology
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace IsobaricSumTheory.RhoSumGap
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentation (HasLeviBlocks)
open AutomorphicRepComparison (HasAdelicLeviComponent)
open RankinSelbergTheory (G)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct jG AdelicMaximalCompact₂ ideleToAdele φK)
open UnitaryWhittaker (ht)
open IsobaricSumTheory.IwasawaTailSums
theorem key_bound {K : Type} [Field K] [NumberField K] {r : ℕ} {m : Fin r → ℕ} (a0 e : ℝ) (he : 0 ≤ e)
    (hm : ∀ (M : GL (Fin (∑ l, m l)) (AdeleRingProduct K)) {j : ℕ}, j ≤ ∑ l, m l → ∀ (u v : Fin j → Fin (∑ l, m l)) (z : IdeleGroup₃ K),
      ideleToAdele z = (M.val.submatrix u v).det → Real.log (abI z) ≤ a0 + e * Real.log (ht M))
    (Ck : ℝ) {p k g : G K (∑ l, m l)} {y : ∀ l, G K (m l)} (hkC : ht (jG k) ≤ Ck)
    (hL : HasLeviBlocks (jG p) fun l => jG (y l)) (γ : GL (Fin (∑ l, m l)) K) (i : Fin r)
    (f : Fin (bCard m i) → Fin (∑ l, m l)) (hq : (γ.val.submatrix (bEmb m i) f).det ≠ 0) (τ : Fin r → ℝ)
    (hh : rationalToAdelicGL₄ K _ γ * blockSplitTorusElement m τ * g = p * k) :
    ∑ a, (dK K : ℝ) * τ (finSigmaFinEquiv.symm (f a)).1 ≤
      ∑ l with i < l, LogAbsDet (y l) + (a0 + e * Real.log (Ck * ht (jG g)⁻¹)) := by
  set q := (γ.val.submatrix (bEmb m i) f).det with hqd
  set D : Fin (∑ l, m l) → AdeleRingProduct K := fun c => LocalHarmonicAnalysis.FlathNumberField.eA (τ (finSigmaFinEquiv.symm c).1) with hD
  have hz : (jG (blockSplitTorusElement m τ : G K _)).val = diagonal D := by rw [blockSplitTorusElement, splitTorusElement, LocalHarmonicAnalysis.FlathNumberField.jG_tG_eq_self]; rfl
  have h1 : rationalToAdelicGL₄ K _ γ * blockSplitTorusElement m τ = p * (k * g⁻¹) := by rw [← mul_assoc, ← hh, mul_inv_cancel_right]
  have hφ : (GeneralLinearGroup.map (φK K) γ).val * diagonal D = (jG p).val * (jG (k * g⁻¹)).val := by
    rw [← LocalHarmonicAnalysis.FlathNumberField.adelicEmbedding_rational_eq_map, ← hz, ← Units.val_mul, ← map_mul, h1, map_mul, Units.val_mul]
  have lhs : (((GeneralLinearGroup.map (φK K) γ).val * diagonal D).submatrix (bEmb m i) f).det =
      φK K q * ∏ a, D (f a) := by
    rw [show ((GeneralLinearGroup.map (φK K) γ).val * diagonal D).submatrix (bEmb m i) f =
      (GeneralLinearGroup.map (φK K) γ).val.submatrix (bEmb m i) f * diagonal (fun a => D (f a)) from by
        exact Matrix.ext fun a c => by simp only [submatrix_apply, mul_diagonal], det_mul, det_diagonal]
    congr 1
    exact (RingHom.map_det (φK K) (γ.val.submatrix (bEmb m i) f)).symm
  set A : IdeleGroup₃ K := ∏ a, aI (τ (finSigmaFinEquiv.symm (f a)).1) with hA
  have hDA : ∏ a, D (f a) = ideleToAdele A := by
    rw [hA, map_prod]; exact Finset.prod_congr rfl fun a _ => (LocalHarmonicAnalysis.FlathNumberField.vI_aI_eq_eA _).symm
  set z := ∏ l with i < l, adelicDet (y l) with hz'
  set w := ((jG (k * g⁻¹)).val.submatrix (bEmb m i) f).det with hw
  have main : φK K q * ideleToAdele A = ideleToAdele z * w := by
    rw [← hDA, ← lhs, hφ, sub_mul hL, det_mul, det_levi hL]
  have uq : IsUnit (φK K q * ideleToAdele A) := ((IsUnit.mk0 _ hq).map _).mul ((Group.isUnit A).map ideleToAdele)
  have ux : IsUnit w := isUnit_of_mul_isUnit_right (main ▸ uq)
  obtain ⟨t, ht'⟩ := LocalHarmonicAnalysis.FlathNumberField.exists_vI_eq_of_isUnit ux
  have hb := hm (jG (k * g⁻¹)) (bCard_le i) _ _ t ht'
  have pr : z * t = principalIdele₂ K (Units.mk0 q hq) * A := LocalHarmonicAnalysis.FlathNumberField.injective_vI (by
    rw [map_mul, map_mul, ht', ← main, LocalHarmonicAnalysis.FlathNumberField.vI_ratI_eq]; rfl)
  have l1 : Real.log (abI z) + Real.log (abI t) = ∑ a, (dK K : ℝ) * τ (finSigmaFinEquiv.symm (f a)).1 := by
    rw [← Real.log_mul (ideleNorm_pos₂ _).ne' (ideleNorm_pos₂ _).ne', ← ideleNorm_mul₃, pr, ideleNorm_mul₃, ideleNorm_principal_eq_one, one_mul, hA,
      UnitaryWhittaker.B1.log_ideleNorm_prod]
    exact Finset.sum_congr rfl fun a _ => by rw [ideleNorm_archimedeanScalar, Real.log_exp]
  have l2 : Real.log (ht (jG (k * g⁻¹))) ≤ Real.log (Ck * ht (jG g)⁻¹) := by
    rw [map_mul, map_inv]
    refine Real.log_le_log (by linarith [UnitaryWhittaker.AdelicUnitaryHeight.one_le_ht (jG k * (jG g)⁻¹)]) ?_
    exact (UnitaryWhittaker.AdelicUnitaryHeight.ht_mul _ _).trans (mul_le_mul_of_nonneg_right hkC (by linarith [UnitaryWhittaker.AdelicUnitaryHeight.one_le_ht (jG g)⁻¹]))
  have l3 := mul_le_mul_of_nonneg_left l2 he
  have l4 := log_prod (Finset.univ.filter fun l => i < l) y
  rw [← hz'] at l4
  linarith
end IsobaricSumTheory.RhoSumGap
namespace IsobaricSumTheory
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentation (rho)
open LocalHarmonicAnalysis.FlathNumberField (jG AdelicMaximalCompact₂)
open AutomorphicRepComparison (HasAdelicLeviComponent)
open RankinSelbergTheory (G)
theorem rhoSumGap_holds : RhoSumGap := by
  intro hB hL K _ _ r m hm Hf hH g γ hγ
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hKK, -⟩ := hB K (∑ l, m l)
  obtain ⟨-, -, -, -, -, hLi, -, -, hIw, hPar, -, -, -, hρ⟩ := hL hB K r m hm
  have hnt : ¬ γ.val.BlockTriangular fun a => (finSigmaFinEquiv.symm a).1 := fun h => hγ ((hPar γ).2.1.2 h)
  simp only [Matrix.BlockTriangular, not_forall] at hnt
  obtain ⟨a, b, hlt, hne⟩ := hnt
  set i := (finSigmaFinEquiv.symm b).1 with hi
  obtain ⟨a', ha'⟩ := IwasawaTailSums.bEmb_range (m := m) (i := i) hlt
  obtain ⟨f, hfi, hfb, hq⟩ := RhoSumGap.ex_minor (IwasawaTailSums.bEmb m i) (IwasawaTailSums.bEmb_inj i) γ b a' (by rw [ha']; exact hne)
  obtain ⟨Ck, c1, hC⟩ := UnitaryWhittaker.B1.ht_K (K := K) (m := ∑ l, m l)
  obtain ⟨a0, e, ha, he, hmn⟩ := IwasawaTailSums.log_minor (K := K) (∑ l, m l)
  set Cg := a0 + e * Real.log (Ck * UnitaryWhittaker.ht (jG g)⁻¹) with hCg
  have hgap := RhoSumGap.rho_gap (fun c => (finSigmaFinEquiv.symm c).1) (rho m) hρ i f (IwasawaTailSums.bEmb m i) hfi (IwasawaTailSums.bEmb_inj i)
    (fun c => ⟨fun ⟨a, ha⟩ => ha ▸ IwasawaTailSums.blk_bEmb i a, IwasawaTailSums.bEmb_range⟩) b hfb rfl
  beta_reduce at hgap
  have hd : (0 : ℝ) < dK K := by exact_mod_cast AutomorphicRepresentationsGL.dK_pos
  refine ⟨i, tendsto_atTop_mono' atTop ?_
    (tendsto_atTop_add_const_right atTop (-Cg) (tendsto_id.const_mul_atTop hd))⟩
  filter_upwards [eventually_ge_atTop 0] with τ hτ
  obtain ⟨p, y, k, hk, hp, hh⟩ := hIw (rationalToAdelicGL₄ K _ γ * blockSplitTorusElement m (fun j => τ * rho m j) * g)
  have hkey := RhoSumGap.key_bound a0 e he hmn Ck (hC _ ((hKK k).1 hk)) (hLi p y hp).2.2.2 γ i f hq _ hh
  have ht1 : tail (Hf (rationalToAdelicGL₄ K _ γ * blockSplitTorusElement m (fun j => τ * rho m j) * g)) i = ∑ l with i < l, LogAbsDet (y l) := by
    rw [hh, hH.2 p y k hk hp]; rfl
  have ht2 : tail (fun j => (dK K : ℝ) * m j * (τ * rho m j)) i =
      dK K * τ * ∑ a, rho m (finSigmaFinEquiv.symm (IwasawaTailSums.bEmb m i a)).1 := by
    rw [RhoSumGap.sum_bEmb, tail, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  have hs : ∑ a, (dK K : ℝ) * (τ * rho m (finSigmaFinEquiv.symm (f a)).1) =
      dK K * τ * ∑ a, rho m (finSigmaFinEquiv.symm (f a)).1 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  have hm2 := mul_le_mul_of_nonneg_left hgap (by positivity : (0 : ℝ) ≤ dK K * τ)
  rw [ht1, ht2]
  simp only [id]
  rw [hs] at hkey
  nlinarith
end IsobaricSumTheory
end
end
