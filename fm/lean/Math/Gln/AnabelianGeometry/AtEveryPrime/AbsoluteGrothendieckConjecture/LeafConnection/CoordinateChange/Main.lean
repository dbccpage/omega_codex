import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.CoordinateChange.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.LeafConnection.CoordinateChange.ProductConnection

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.CoordinateChange₂
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.LeafAlmostInvariantDescent.CoordinateNorm AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelZeroModule MvPowerSeries Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime] {m : ℕ} (Z : LeafData₂AtEveryPrime p m) (hN : CoordinateNormProperties p) (W : Z.M1) (μ0 : ℝ) (hS : Z.Small μ0)

def coordChangeVecAtEveryPrime {k : ℕ} (x : Fin k → LeafSeriesFractionField m Z.G.CC) : Fin k → LeafSeriesFractionField m Z.G.CC := fun i => fractionFieldAut (tpΦAtEveryPrime Z) (x i)

theorem coordChangeVec_injective_atEveryPrime {k : ℕ} {x y : Fin k → LeafSeriesFractionField m Z.G.CC} (h : coordChangeVecAtEveryPrime Z x = coordChangeVecAtEveryPrime Z y) : x = y :=
  funext fun i => (fractionFieldAut (tpΦAtEveryPrime Z)).injective (congrFun h i)

theorem coordChangeVec_surjective_atEveryPrime {k : ℕ} (y : Fin k → LeafSeriesFractionField m Z.G.CC) : ∃ x, coordChangeVecAtEveryPrime Z x = y :=
  ⟨fun i => (fractionFieldAut (tpΦAtEveryPrime Z)).symm (y i), funext fun _ => RingEquiv.apply_symm_apply _ _⟩

theorem coordChangeVec_smul_atEveryPrime {k : ℕ} (c : LeafSeriesFractionField m Z.G.CC) (x : Fin k → LeafSeriesFractionField m Z.G.CC) : coordChangeVecAtEveryPrime Z (c • x) = fractionFieldAut (tpΦAtEveryPrime Z) c • coordChangeVecAtEveryPrime Z x :=
  funext fun i => map_mul (fractionFieldAut (tpΦAtEveryPrime Z)) c (x i)

theorem coordChangeVec_sum_atEveryPrime {k : ℕ} {ι : Type} (s : Finset ι) (x : ι → Fin k → LeafSeriesFractionField m Z.G.CC) :
    coordChangeVecAtEveryPrime Z (∑ j ∈ s, x j) = ∑ j ∈ s, coordChangeVecAtEveryPrime Z (x j) := by
  funext i
  simp only [coordChangeVecAtEveryPrime, Finset.sum_apply, map_sum]

theorem productGroupConnection_mK_mapMatrix_atEveryPrime (a : Fin m → ℕ∞) (M : Matrix (Fin (Z.M.R * Z.Nx)) (Fin (Z.M.R * Z.Nx)) (PS m Z.G.CC)) (i j) :
    (productGroupConnectionAtEveryPrime Z hN W μ0 hS).mK a ((tpΦAtEveryPrime Z).mapMatrix M) i j = fractionFieldAut (tpΦAtEveryPrime Z) (W.mK a M i j) := by
  change ik (sp a (tpΦAtEveryPrime Z (M i j))) / ik (sp a (tpΦAtEveryPrime Z Z.q)) ^ W.N = fractionFieldAut (tpΦAtEveryPrime Z) (ik (sp a (M i j)) / ik (sp a Z.q) ^ W.N)
  rw [map_div₀, map_pow, fractionFieldAut_ik, fractionFieldAut_ik, sp_coordChange_atEveryPrime, sp_coordChange_atEveryPrime]

theorem productGroupConnection_mK_mulVec_coordChangeVec_atEveryPrime (a : Fin m → ℕ∞) (M : Matrix (Fin (Z.M.R * Z.Nx)) (Fin (Z.M.R * Z.Nx)) (PS m Z.G.CC)) (x) :
    ((productGroupConnectionAtEveryPrime Z hN W μ0 hS).mK a ((tpΦAtEveryPrime Z).mapMatrix M)).mulVec (coordChangeVecAtEveryPrime Z x) = coordChangeVecAtEveryPrime Z ((W.mK a M).mulVec x) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, productGroupConnection_mK_mapMatrix_atEveryPrime, coordChangeVecAtEveryPrime, map_sum, map_mul]

theorem productGroupConnection_na_coordChangeVec_atEveryPrime (a : Fin m → ℕ∞) (x) : (productGroupConnectionAtEveryPrime Z hN W μ0 hS).na a (coordChangeVecAtEveryPrime Z x) = coordChangeVecAtEveryPrime Z (W.na Z.B.wt a x) := by
  have h := productGroupConnection_mK_mulVec_coordChangeVec_atEveryPrime Z hN W μ0 hS a W.A x
  funext i
  change eulerDerivationNewCoords (tpΦAtEveryPrime Z) (coordChange_C_atEveryPrime Z) Z.B.wt (fractionFieldAut (tpΦAtEveryPrime Z) (x i)) +
    ((productGroupConnectionAtEveryPrime Z hN W μ0 hS).mK a ((tpΦAtEveryPrime Z).mapMatrix W.A)).mulVec (coordChangeVecAtEveryPrime Z x) i = fractionFieldAut (tpΦAtEveryPrime Z) (_ + _)
  rw [h, eulerDerivationNewCoords_fractionFieldAut, map_add]
  rfl

theorem productGroupConnection_na_iterate_coordChangeVec_atEveryPrime (a : Fin m → ℕ∞) (t : ℕ) (x) :
    ((productGroupConnectionAtEveryPrime Z hN W μ0 hS).na a)^[t] (coordChangeVecAtEveryPrime Z x) = coordChangeVecAtEveryPrime Z ((W.na Z.B.wt a)^[t] x) := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, productGroupConnection_na_coordChangeVec_atEveryPrime, ih]

theorem productGroupConnection_pol_coordChangeVec_atEveryPrime (a : Fin m → ℕ∞) (P : Polynomial Z.G.CC) (x) :
    (productGroupConnectionAtEveryPrime Z hN W μ0 hS).pol a P (coordChangeVecAtEveryPrime Z x) = coordChangeVecAtEveryPrime Z (W.pol Z.B.wt a P x) := by
  simp only [Con.pol, LeafModuleData.pol, Polynomial.sum, coordChangeVec_sum_atEveryPrime, coordChangeVec_smul_atEveryPrime, productGroupConnection_na_iterate_coordChangeVec_atEveryPrime, fractionFieldAut_ik, coordChange_C_atEveryPrime]

theorem productGroupConnection_In_coordChangeVec_iff_atEveryPrime (a : Fin m → ℕ∞) (x) : (productGroupConnectionAtEveryPrime Z hN W μ0 hS).In a (coordChangeVecAtEveryPrime Z x) ↔ W.In a x := by
  have h := productGroupConnection_mK_mulVec_coordChangeVec_atEveryPrime Z hN W μ0 hS a W.e x
  change ((productGroupConnectionAtEveryPrime Z hN W μ0 hS).mK a ((tpΦAtEveryPrime Z).mapMatrix W.e)).mulVec (coordChangeVecAtEveryPrime Z x) = _ ↔ _
  rw [h]
  exact ⟨coordChangeVec_injective_atEveryPrime Z, congrArg _⟩

theorem productGroupConnection_action_coordChangeVec_atEveryPrime (σ : (productGroupConnectionAtEveryPrime Z hN W μ0 hS).G) (x) :
    (productGroupConnectionAtEveryPrime Z hN W μ0 hS).g σ (coordChangeVecAtEveryPrime Z x) = coordChangeVecAtEveryPrime Z ((W.mK 0 (W.J σ)).mulVec fun i => Z.τK σ (x i)) := by
  rw [← productGroupConnection_mK_mulVec_coordChangeVec_atEveryPrime Z hN W μ0 hS]
  exact congrArg (Matrix.mulVec _) (funext fun i => tauK_fractionFieldAut_atEveryPrime Z σ (x i))

theorem Ab_fractionFieldAut_iff_AbS_atEveryPrime (n : ℕ) (a : Fin m → ℕ∞) (x : LeafSeriesFractionField m Z.G.CC) (K : ℝ) :
    IsBoundedFraction₂ a ((tpGAtEveryPrime Z).rad n a) (fractionFieldAut (tpΦAtEveryPrime Z) x) K ↔ AbS Z.Q1 a (levelRadiiAtEveryPrime Z n a) x K := by
  constructor
  · rintro ⟨f, g, hf, hg, sf, sg, g0, e, hK⟩
    obtain ⟨f, rfl⟩ := (tpΦAtEveryPrime Z).surjective f
    obtain ⟨g, rfl⟩ := (tpΦAtEveryPrime Z).surjective g
    rw [sp_coordChange_atEveryPrime] at sf sg
    rw [← fractionFieldAut_ik, ← fractionFieldAut_ik, ← map_mul] at e
    refine ⟨f, g, mem_Hl_of_isRestricted_coordChange_atEveryPrime Z hf, mem_Hl_of_isRestricted_coordChange_atEveryPrime Z hg, (tpΦAtEveryPrime Z).injective sf, (tpΦAtEveryPrime Z).injective sg,
      fun h => g0 (by rw [h, map_zero]), (fractionFieldAut (tpΦAtEveryPrime Z)).injective e, ?_⟩
    rw [← nm_coordChange_eq_nu_atEveryPrime, ← nm_coordChange_eq_nu_atEveryPrime]
    exact hK
  · rintro ⟨f, g, hf, hg, sf, sg, g0, e, hK⟩
    rw [← nm_coordChange_eq_nu_atEveryPrime, ← nm_coordChange_eq_nu_atEveryPrime] at hK
    refine ⟨tpΦAtEveryPrime Z f, tpΦAtEveryPrime Z g, isRestricted_coordChange_of_mem_Hl_atEveryPrime Z hf, isRestricted_coordChange_of_mem_Hl_atEveryPrime Z hg, by rw [sp_coordChange_atEveryPrime, sf], by rw [sp_coordChange_atEveryPrime, sg],
      (map_ne_zero_iff _ (tpΦAtEveryPrime Z).injective).2 g0, ?_, hK⟩
    rw [← fractionFieldAut_ik, ← fractionFieldAut_ik, ← map_mul, e]

theorem productGroupConnection_connection_atEveryPrime (h : W.Conn Z.B.wt Z.τK Z.v) : (productGroupConnectionAtEveryPrime Z hN W μ0 hS).Conn := by
  refine ⟨fun w hw => ?_, fun σ w hw => ?_⟩ <;> obtain ⟨x, rfl⟩ := coordChangeVec_surjective_atEveryPrime Z w <;> rw [productGroupConnection_In_coordChangeVec_iff_atEveryPrime] at hw
  · rw [productGroupConnection_na_coordChangeVec_atEveryPrime, productGroupConnection_In_coordChangeVec_iff_atEveryPrime]
    exact h.1 x hw
  · rw [productGroupConnection_na_coordChangeVec_atEveryPrime, productGroupConnection_action_coordChangeVec_atEveryPrime, productGroupConnection_action_coordChangeVec_atEveryPrime, productGroupConnection_na_coordChangeVec_atEveryPrime, h.2 σ x hw, coordChangeVec_smul_atEveryPrime, fractionFieldAut_ik, coordChange_C_atEveryPrime]
    rfl

theorem productGroupConnection_bound_atEveryPrime (h : Z.HasBoundedDirectImageGrowth W) : (productGroupConnectionAtEveryPrime Z hN W μ0 hS).HasBoundedConnectionGrowth := by
  obtain ⟨la, hla, h⟩ := h
  refine ⟨la, hla, fun n => ?_⟩
  obtain ⟨K, hK⟩ := h n
  refine ⟨K, fun t j i => ?_⟩
  have e : (fun l => (productGroupConnectionAtEveryPrime Z hN W μ0 hS).mK 0 (productGroupConnectionAtEveryPrime Z hN W μ0 hS).e l j) = coordChangeVecAtEveryPrime Z fun l => W.mK 0 W.e l j :=
    funext fun l => productGroupConnection_mK_mapMatrix_atEveryPrime Z hN W μ0 hS 0 W.e l j
  rw [e, productGroupConnection_na_iterate_coordChangeVec_atEveryPrime]
  exact (Ab_fractionFieldAut_iff_AbS_atEveryPrime Z n 0 _ _).2 (hK t j i)

theorem productGroupConnection_lattice_atEveryPrime (h : Z.Lat W) : (productGroupConnectionAtEveryPrime Z hN W μ0 hS).Lat := fun n => by
  obtain ⟨b, B, h1, h2, h3, h4⟩ := h n
  refine ⟨fun j => coordChangeVecAtEveryPrime Z (b j), fun i j => tpΦAtEveryPrime Z (B i j), ?_, fun j => ⟨(productGroupConnection_In_coordChangeVec_iff_atEveryPrime Z hN W μ0 hS _ _).2 (h2 j).1, fun i => ?_⟩,
    fun i j => ⟨isRestricted_coordChange_of_mem_Hl_atEveryPrime Z (h3 i j).1, by rw [sp_coordChange_atEveryPrime, (h3 i j).2]⟩, fun j => ?_⟩
  · rw [Fintype.linearIndependent_iff] at h1 ⊢
    intro c hc j
    obtain ⟨c, rfl⟩ := coordChangeVec_surjective_atEveryPrime Z c
    have e : ∑ j, c j • b j = 0 := by
      refine coordChangeVec_injective_atEveryPrime Z ?_
      rw [coordChangeVec_sum_atEveryPrime]
      simp only [coordChangeVec_smul_atEveryPrime]
      exact hc.trans (funext fun _ => (map_zero _).symm)
    change fractionFieldAut (tpΦAtEveryPrime Z) (c j) = 0
    rw [h1 c e j, map_zero]
  · obtain ⟨K, hK⟩ := (h2 j).2 i
    exact ⟨K, (Ab_fractionFieldAut_iff_AbS_atEveryPrime Z n ⊤ _ _).2 hK⟩
  · rw [productGroupConnection_na_coordChangeVec_atEveryPrime, h4, coordChangeVec_sum_atEveryPrime]
    simp only [coordChangeVec_smul_atEveryPrime, fractionFieldAut_ik]

theorem productGroupConnection_IP_atEveryPrime (h : Z.LeafAlmostInvariantLowLevel) : (productGroupConnectionAtEveryPrime Z hN W μ0 hS).AlmostInvariantQuotientsLowLevel := by
  rintro H ⟨U, hU, hH⟩ ε h0 h1
  obtain ⟨e, he⟩ := h U hU ε h0 h1
  refine ⟨e, fun a => ?_⟩
  obtain ⟨n1, ha, hn⟩ := he a
  refine ⟨n1, ha, fun t κ x y hκ hx hy y0 hxy hσ => ?_⟩
  obtain ⟨x, rfl⟩ := (tpΦAtEveryPrime Z).surjective x
  obtain ⟨y, rfl⟩ := (tpΦAtEveryPrime Z).surjective y
  have hnm : ∀ n f, (productGroupConnectionAtEveryPrime Z hN W μ0 hS).nm n (fin a) (tpΦAtEveryPrime Z f) = Z.Q1.nu (levelRadiiAtEveryPrime Z n (fin a)) f :=
    fun n f => nm_coordChange_eq_nu_atEveryPrime Z n _ f
  have hP : (productGroupConnectionAtEveryPrime Z hN W μ0 hS).P = (tpGAtEveryPrime Z).P := rfl
  rw [hnm, hnm] at hxy
  obtain ⟨x0, hx0, y0', hy0, hy1, hle⟩ := hn t κ x y _ rfl hκ ((coordChange_mem_levelFunctionRingImage_iff_atEveryPrime Z x).1 hx) ((coordChange_mem_levelFunctionRingImage_iff_atEveryPrime Z y).1 hy)
    (fun h => y0 (by rw [h, map_zero])) hxy fun σ hσ' => by
      have h2 := hσ σ (hH hσ')
      have e1 : ∀ f, (productGroupConnectionAtEveryPrime Z hN W μ0 hS).τ σ (tpΦAtEveryPrime Z f) = tpΦAtEveryPrime Z (Z.Y.act Z.B.wt σ f) := tau_coordChange_eq_coordChange_act_atEveryPrime Z σ
      rw [e1, e1, ← map_mul, ← map_mul, ← map_sub, hnm, hnm] at h2
      exact h2
  obtain ⟨-, -, p1⟩ := nu_sc_and_coordChange_sc_eq_iterate_atEveryPrime Z hN ha (mem_Hl_of_mem_DD_atEveryPrime Z hx0 n1 _) t
  obtain ⟨-, p2, p3⟩ := nu_sc_and_coordChange_sc_eq_iterate_atEveryPrime Z hN ha (mem_Hl_of_mem_DD_atEveryPrime Z hy0 n1 _) t
  refine ⟨tpΦAtEveryPrime Z x0, tpΦAtEveryPrime Z y0', convergesOnOpenPolydisc_coordChange_atEveryPrime Z hx0, convergesOnOpenPolydisc_coordChange_atEveryPrime Z hy0, (map_ne_zero_iff _ (tpΦAtEveryPrime Z).injective).2 hy1, ?_⟩
  rw [hP, ← p1, ← p3, ← coordChange_C_atEveryPrime, ← map_pow, ← map_pow, ← map_mul, ← map_mul, ← map_mul, ← map_sub, hnm, hnm, hnm, ← p2]
  exact hle

theorem splits_of_productGroupConnection_splits_atEveryPrime {μ : ℝ} (h : (productGroupConnectionAtEveryPrime Z hN W μ0 hS).Splits μ) : Z.Splits W μ := by
  obtain ⟨Γ, a0, n2, h⟩ := h
  refine ⟨Γ, a0, n2, fun n a h1 h2 h3 => ?_⟩
  obtain ⟨K0, hK⟩ := h n a h1 h2 h3
  refine ⟨K0, fun P B x K hP hx hb i => ?_⟩
  have h4 := hK P B (coordChangeVecAtEveryPrime Z x) K hP ((productGroupConnection_In_coordChangeVec_iff_atEveryPrime Z hN W μ0 hS a x).2 hx) (fun i => (Ab_fractionFieldAut_iff_AbS_atEveryPrime Z n a _ _).2 (hb i)) i
  rw [productGroupConnection_pol_coordChangeVec_atEveryPrime] at h4
  exact (Ab_fractionFieldAut_iff_AbS_atEveryPrime Z n a _ _).1 h4

omit Z hN W μ0 hS in
theorem of_nu_atEveryPrime (hN : CoordinateNormProperties p) : CoordinateChangeSplittingAtEveryPrime p := fun hG m Z W μ0 μ h0 h1 hS hC hB hL hI =>
  splits_of_productGroupConnection_splits_atEveryPrime Z hN W μ0 hS (hG Z.G.CC μ0 μ m _ _ (productGroupConnectionAtEveryPrime Z hN W μ0 hS) Z.G.norm_p h0 h1 (productGroupConnection_connection_atEveryPrime Z hN W μ0 hS hC)
    (productGroupConnection_bound_atEveryPrime Z hN W μ0 hS hB) (productGroupConnection_lattice_atEveryPrime Z hN W μ0 hS hL) (productGroupConnection_IP_atEveryPrime Z hN W μ0 hS hI))

omit Z hN W μ0 hS in
theorem coordinateChangeSplitting_of_normProperties_atEveryPrime (hN : CoordinateNormProperties p) (_ : IndependenceStatement p) : CoordinateChangeSplittingAtEveryPrime p := of_nu_atEveryPrime hN

end

end AbsoluteGrothendieck.LeafAlmostInvariantDescent.CoordinateChange₂
