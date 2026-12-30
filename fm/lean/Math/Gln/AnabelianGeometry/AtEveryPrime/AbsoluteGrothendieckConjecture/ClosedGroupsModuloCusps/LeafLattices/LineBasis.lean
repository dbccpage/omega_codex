import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.LeafLattices.LineBasis
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.LeafSplitting.Statement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.LeafConnection.DiscBasis.LineBasis

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.LeafLattices
open AbsoluteGrothendieck.LeafAlmostInvariantDescent AbsoluteGrothendieck.T0 AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelZeroModule AbsoluteGrothendieck.LeafAlmostInvariantDescent.M1 AbsoluteGrothendieck.LeafAlmostInvariantDescent.DiscBasis AbsoluteGrothendieck.ClosedSurfaceClasses.S
  MvPowerSeries
open AbsoluteGrothendieck.TransportRankOne (IsPrimePowerTorsionPoint)

noncomputable section
variable {p : ℕ} [Fact p.Prime] {m : ℕ} (Z : LeafData₂AtEveryPrime p m) {lam ζ : Fin Z.M.h → ℂ_[p]}

theorem onL_zb_top_lg_eq_zero_atEveryPrime (hS : IsFixedTorsionPointAtEveryPrime Z lam ζ) : onL Z.G.io (zb ⊤ Z.β) (OpenSubgroupModule.lg p lam) = 0 := by
  rw [OpenSubgroupModule.lg, leafRestriction_sum_log]
  refine Finset.sum_eq_zero fun i _ => ?_
  refine mul_eq_zero_of_left ?_ _
  rw [← map_zero (C : Z.G.CC →+* PS m Z.G.CC)]
  congr 1
  refine Fin.cases ?_ (fun i => by simp [zb]) i
  have h1 := (Z.tan.2.2 0).2.2
  simp only [Fin.cons_zero, Int.cast_one, one_mul] at h1
  change ∑ j, Z.G.io (lam j) * Z.β 0 (Pi.single j 1) = 0
  have h2 : ∀ l, ∑ j, Z.G.io (lam j) * Z.G.io (Z.M.N j l) = 0 := fun l => by
    have := congrArg Z.G.io (congrFun hS.lam_N l)
    simpa only [Matrix.vecMul, dotProduct, map_sum, map_mul, Pi.zero_apply, map_zero] using this
  calc ∑ j, Z.G.io (lam j) * Z.β 0 (Pi.single j 1)
      = ∑ j, Z.G.io (lam j) * ∑ l, Z.G.io (Z.M.N j l) * Z.β 0 (Pi.single l 1) :=
        Finset.sum_congr rfl fun j _ => by rw [h1]
    _ = ∑ l, (∑ j, Z.G.io (lam j) * Z.G.io (Z.M.N j l)) * Z.β 0 (Pi.single l 1) := by
        simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
        exact Finset.sum_comm
    _ = 0 := by simp only [h2, zero_mul, Finset.sum_const_zero]

theorem lc_top_eq_degeneratePlaneSplitting_atEveryPrime (hS : IsFixedTorsionPointAtEveryPrime Z lam ζ) : LcAtEveryPrime Z lam ζ ⊤ = LeafWithoutCorrectionAtEveryPrime Z ζ ⊤ := by
  simp only [LcAtEveryPrime, lfWAtEveryPrime, onL_zb_top_lg_eq_zero_atEveryPrime Z hS, Matrix.diagonal_zero, add_zero, LeafWithoutCorrectionAtEveryPrime]

theorem exists_line_basis_common_denominator_atEveryPrime (hN : LatticeOnTorsionLineAtEveryPrime p) (hS : IsFixedTorsionPointAtEveryPrime Z lam ζ) (W : Z.M0) (hL : Z.M.L1) (hW : IsLevelZeroQuotientModuleAtEveryPrime Z lam ζ W) (n : ℕ) :
    ∃ (ψ : Fin Z.M.n → Fin Z.M.R → LeafSeriesFractionField m Z.G.CC) (B : Matrix (Fin Z.M.n) (Fin Z.M.n) (PS m Z.G.CC))
      (g : PS m Z.G.CC) (f : Fin Z.M.n → Fin Z.M.R → PS m Z.G.CC),
      LinearIndependent (LeafSeriesFractionField m Z.G.CC) ψ ∧ (∀ k, W.In ⊤ (ψ k)) ∧
      (∀ k, W.na Z.B.wt ⊤ (ψ k) = ∑ l, (ik (B l k) : LeafSeriesFractionField m Z.G.CC) • ψ l) ∧
      (∀ k l, B k l ∈ HolomorphicFunctions Z.β (rd p Z.R Z.δ n ⊤) ∧ sp ⊤ (B k l) = B k l) ∧
      g ∈ HolomorphicFunctions (lev Z.j Z.β) (rd p Z.R Z.δ n ⊤) ∧ sp ⊤ g = g ∧ g ≠ 0 ∧
      ∀ k i, f k i ∈ HolomorphicFunctions Z.β (rd p Z.R Z.δ n ⊤) ∧ sp ⊤ (f k i) = f k i ∧ ψ k i * ik g = ik (f k i) := by
  obtain ⟨n0, hn0, hζ0, -⟩ := hS.tor
  have hζ : IsPrimePowerTorsionPoint p ζ := ⟨n0, hζ0⟩
  have hW2 := hW.2.1 ⊤
  rw [lc_top_eq_degeneratePlaneSplitting_atEveryPrime Z hS] at hW2
  set r := rd p Z.R Z.δ n ⊤ with hr
  have hG := m1_gen_atEveryPrime Z n ⊤
  have hr0 : ∀ i, 0 ≤ r i := m0_Gen_nn hG
  let β1 : Fin (0 + 1) → (Fin Z.M.h → ℤ_[p]) → Z.G.CC := fun _ => Z.β 0
  let r1 : Fin (0 + 1) → ℝ := fun _ => r 0
  have hT : Z.M.Tan Z.G.io β1 (fun _ => 1) := ⟨Z.tan.1, rfl, fun _ => Z.tan.2.2 0⟩
  have hadd : ∀ i a b, β1 i (a + b) = β1 i a + β1 i b := fun _ => m1_add_atEveryPrime Z 0
  set L1 := Z.M.lfF (shift p ζ) Z.G.io β1 (fun _ => 1) with hL1
  obtain ⟨a, v, B, x, h1, h2, h3, h4, h5, -⟩ := hN Z.M Z.G.CC Z.G.io β1 (fun _ => 1) ζ L1 r1 rfl hζ hL hT
    fun _ => hG 0
  have hok : leafCompatibility L1 := leafCompatibility_lfF_shift_atEveryPrime Z.M hT hζ
  have hon : ∀ F, onL Z.G.io (zb ⊤ Z.β) F = firstVariableInclusion₂ m (onL Z.G.io β1 F) :=
    fun F => (firstVariableInclusion_leafRestriction Z.G.io (β1 := β1) (β := zb ⊤ Z.β) rfl (fun i => by simp [zb]) F).symm
  obtain ⟨c, hc1, hd⟩ : ∃ c : Fin Z.M.R → Z.G.CC, (∀ i, c i ^ p ^ Z.j = 1) ∧
      ∀ i, L1.d i = C (c i) * (ex fun _ => Z.β 0 (Z.M.δ i)) - 1 := by
    refine ⟨fun i => Z.G.io (TransportRankOne.evZ p ζ (TransportRankOne.iA p (IwasawaAlgebraModules.th p (Z.M.δ i)))), fun i => ?_, fun i => ?_⟩
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hn0
      rw [← map_pow, hk, pow_add, pow_mul, TransportRankOne.Res.torsion_evZ_iA_th_pow_eq_one hζ0, one_pow, map_one]
    · change onL Z.G.io β1 (shift p ζ (zA p (IwasawaAlgebraModules.th p (Z.M.δ i) - 1))) = _
      have e := TransportRankOne.Res.torsionShift_iA_th_sub_one hζ (Z.M.δ i)
      simp only [iA_eq_zA] at e
      rw [map_sub, map_one, e, onL_sub, onL_one, onL_mul, onL_C, tan_th_atEveryPrime Z.M hT, ← iA_eq_zA]
  set u : PS 0 Z.G.CC := C (c Z.r0) * ex fun _ => Z.β 0 (Z.M.δ Z.r0) with hu
  have hpj : ((p ^ Z.j : ℕ) : Z.G.CC) ≠ 0 := Nat.cast_ne_zero.2 (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  have hu2 : u ^ p ^ Z.j = ex fun _ => (p : Z.G.CC) ^ Z.j * Z.β 0 (Z.M.δ Z.r0) := by
    rw [hu, mul_pow, ← map_pow, hc1, map_one, one_mul, ← expSeries_nsmul]; congr 1; funext i; simp
  have hu1 : u ^ p ^ Z.j - 1 ≠ 0 := by
    rw [hu2, sub_ne_zero]
    intro e
    exact mul_ne_zero (by exact_mod_cast hpj) Z.r0_ne (congrFun (eq_zero_of_expSeries_eq_one e) 0)
  set G := ∑ i ∈ Finset.range (p ^ Z.j), u ^ i with hGd
  have hGu : G * (u - 1) = u ^ p ^ Z.j - 1 := geom_sum_mul u _
  have hd0 : L1.dK Z.r0 ≠ 0 := toFraction_ne_zero (by
    rw [hd]; intro e; rw [← hu] at e; rw [e, mul_zero] at hGu; exact hu1 hGu.symm)
  let O := holomorphicSubringOfExpAdd β1 r1 (fun _ => hr0 0) expSeries_mul_expSeries hadd
  have hexO : ∀ i, (C (c i) * ex fun _ => Z.β 0 (Z.M.δ i)) ∈ O := fun i =>
    O.mul_mem ⟨_, HLe_C (additiveForm_apply_zero hadd) _⟩ ⟨1, HLe_ex_one (β := β1) fun _ => Z.M.δ i⟩
  have hdO : ∀ i, L1.d i ∈ O := fun i => by rw [hd]; exact O.sub_mem (hexO _) O.one_mem
  have hGO : G ∈ O := O.sum_mem fun i _ => O.pow_mem (hexO _) i
  let φ : Fin Z.M.n → Fin Z.M.R → LeafSeriesFractionField 0 Z.G.CC := fun k => x k - (x k Z.r0 / L1.dK Z.r0) • L1.dK
  have hW0 : ∀ k, (x k Z.r0 / L1.dK Z.r0) • L1.dK ∈ L1.W0 := fun k => L1.W0.smul_mem _ (dK_mem_W0 L1)
  have hφ0 : ∀ k, φ k Z.r0 = 0 := fun k => by
    simp only [φ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hd0, sub_self]
  have hIn : ∀ k, W.In ⊤ fun i => firstVariableFractionInclusion m (φ k i) := fun k => ((hW2 _).1).2
    ⟨firstVariableFractionInclusion_mem_cocycles (fun _ _ => hon _) (L1.W1.sub_mem (h3 k) (W0_le_W1 hok (hW0 k))), by rw [hφ0, map_zero]⟩
  have hemH : ∀ F ∈ O, firstVariableInclusion₂ m F ∈ HolomorphicFunctions Z.β r := fun F hF => seriesEmbedding_mem_Hl (β1 := β1) (m1_add_atEveryPrime Z) rfl hr0 rfl hF
  refine ⟨fun k i => firstVariableFractionInclusion m (φ k i), B.map (firstVariableInclusion₂ m), firstVariableInclusion₂ m (X 0 ^ a * (u ^ p ^ Z.j - 1)),
    fun k i => firstVariableInclusion₂ m ((v k i * L1.d Z.r0 - v k Z.r0 * L1.d i) * G), ?_, hIn, fun k => ?_,
    fun k l => ⟨hemH _ (h2 k l), specialize_top_firstVariableInclusion _⟩, ?_, specialize_top_firstVariableInclusion _,
    (map_ne_zero_iff _ firstVariableInclusion_injective).2 (mul_ne_zero (pow_ne_zero _ (mvPowerSeries_X_ne_zero₂ 0)) hu1),
    fun k i => ⟨hemH _ (O.mul_mem (O.sub_mem (O.mul_mem (h1 k i).1 (hdO _)) (O.mul_mem (h1 k _).1 (hdO _))) hGO),
      specialize_top_firstVariableInclusion _, ?_⟩⟩
  · let _ : Algebra (LeafSeriesFractionField 0 Z.G.CC) (LeafSeriesFractionField m Z.G.CC) := (firstVariableFractionInclusion m).toAlgebra
    have : FaithfulSMul (LeafSeriesFractionField 0 Z.G.CC) (LeafSeriesFractionField m Z.G.CC) :=
      (faithfulSMul_iff_algebraMap_injective _ _).2 (firstVariableFractionInclusion m).injective
    exact (linearIndependent_algebraMap_comp_iff (S := LeafSeriesFractionField m Z.G.CC)).2 (linearIndependent_sub_smul_of_cons _ x _ h4)
  · have e1 : L1.na (φ k) - ∑ l, (ik (B l k) : LeafSeriesFractionField 0 Z.G.CC) • φ l ∈ L1.W0 := by
      have e2 := L1.W0.add_mem (L1.W0.sub_mem (h5 k) (nabla_mem_W0 hok _ (hW0 k)))
        (L1.W0.sum_mem fun l (_ : l ∈ Finset.univ) => L1.W0.smul_mem (ik (B l k)) (hW0 l))
      convert e2 using 1
      simp only [φ, nabla_row_sub, smul_sub, Finset.sum_sub_distrib]
      abel
    have e3 := firstVariableFractionInclusion_mem_coboundaries (L := LeafWithoutCorrectionAtEveryPrime Z ζ ⊤) (L1 := L1) (fun _ => hon _) e1
    obtain ⟨e4, e5⟩ := (hW2 _).2 (hIn k)
    rw [nabla_fractionEmbedding (L := LeafWithoutCorrectionAtEveryPrime Z ζ ⊤) (L1 := L1) rfl (fun _ _ => hon _)] at e5
    obtain ⟨c', hc⟩ := (mem_leafCoboundaries_iff _ _).1 ((LeafWithoutCorrectionAtEveryPrime Z ζ ⊤).W0.add_mem e5 e3)
    have e6 : (LeafWithoutCorrectionAtEveryPrime Z ζ ⊤).dK Z.r0 ≠ 0 := by
      have : (LeafWithoutCorrectionAtEveryPrime Z ζ ⊤).dK Z.r0 = firstVariableFractionInclusion m (L1.dK Z.r0) := (congrArg ik (hon _)).trans (fractionEmbedding_toFraction _).symm
      rw [this]; exact (map_ne_zero _).2 hd0
    have e7 := congrFun hc Z.r0
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, hφ0, mul_zero,
      Finset.sum_const_zero, sub_zero, ((hW2 _).1.1 e4).2, zero_sub, neg_add_cancel] at e7
    rw [(mul_eq_zero.1 e7).resolve_right e6, zero_smul] at hc
    funext i
    have e8 := congrFun hc i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, map_sub, map_sum,
      map_mul, fractionEmbedding_toFraction, Pi.zero_apply, Matrix.map_apply] at e8 ⊢
    linear_combination -e8
  · have hadd' : ∀ i a b, (fun _ : Fin (0 + 1) => lev Z.j Z.β 0) i (a + b) =
        (fun _ : Fin (0 + 1) => lev Z.j Z.β 0) i a + (fun _ : Fin (0 + 1) => lev Z.j Z.β 0) i b :=
      fun _ => levelExponent_map_add_atEveryPrime Z 0
    refine seriesEmbedding_mem_Hl (β1 := fun _ => lev Z.j Z.β 0) (r1 := r1) (levelExponent_map_add_atEveryPrime Z) rfl hr0 rfl ?_
    let O' := holomorphicSubringOfExpAdd (fun _ : Fin (0 + 1) => lev Z.j Z.β 0) r1 (fun _ => hr0 0) expSeries_mul_expSeries hadd'
    refine O'.mul_mem (O'.pow_mem ⟨_, HLe_X (additiveForm_apply_zero hadd') (fun _ => hr0 0) 0⟩ a) (O'.sub_mem ?_ O'.one_mem)
    rw [hu2]
    exact ⟨1, HLe_ex_one (β := fun _ : Fin (0 + 1) => lev Z.j Z.β 0) fun _ => Z.M.δ Z.r0⟩
  · rw [← fractionEmbedding_toFraction, ← fractionEmbedding_toFraction, ← map_mul, ← hGu, hu, ← hd]
    congr 1
    have e0 : (ik (L1.d Z.r0) : LeafSeriesFractionField 0 Z.G.CC) ≠ 0 := hd0
    simp only [φ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_mul, map_sub, map_pow, ← (h1 k _).2, LeafModule₂.dK,
      ← fractionCoord_eq_X_zero]
    field_simp

end

end AbsoluteGrothendieck.ClosedSurfaceClasses.LeafLattices
