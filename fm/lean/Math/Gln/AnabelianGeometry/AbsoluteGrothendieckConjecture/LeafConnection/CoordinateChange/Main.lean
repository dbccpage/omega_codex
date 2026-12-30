import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.CoordinateChange.ProductConnection

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.CoordinateChange₂
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.LeafAlmostInvariantDescent.CoordinateNorm AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelZeroModule MvPowerSeries Filter Topology
noncomputable section

variable {p : ℕ} [Fact p.Prime] {m : ℕ} (Z : LeafData₂ p m) (hN : CoordinateNormProperties p) (W : Z.M1) (μ0 : ℝ) (hS : Z.Small μ0)

def coordChangeVec {k : ℕ} (x : Fin k → LeafSeriesFractionField m Z.G.CC) : Fin k → LeafSeriesFractionField m Z.G.CC := fun i => fractionFieldAut (tpΦ Z) (x i)

theorem coordChangeVec_injective {k : ℕ} {x y : Fin k → LeafSeriesFractionField m Z.G.CC} (h : coordChangeVec Z x = coordChangeVec Z y) : x = y :=
  funext fun i => (fractionFieldAut (tpΦ Z)).injective (congrFun h i)

theorem coordChangeVec_surjective {k : ℕ} (y : Fin k → LeafSeriesFractionField m Z.G.CC) : ∃ x, coordChangeVec Z x = y :=
  ⟨fun i => (fractionFieldAut (tpΦ Z)).symm (y i), funext fun _ => RingEquiv.apply_symm_apply _ _⟩

theorem coordChangeVec_smul {k : ℕ} (c : LeafSeriesFractionField m Z.G.CC) (x : Fin k → LeafSeriesFractionField m Z.G.CC) : coordChangeVec Z (c • x) = fractionFieldAut (tpΦ Z) c • coordChangeVec Z x :=
  funext fun i => map_mul (fractionFieldAut (tpΦ Z)) c (x i)

theorem coordChangeVec_sum {k : ℕ} {ι : Type} (s : Finset ι) (x : ι → Fin k → LeafSeriesFractionField m Z.G.CC) :
    coordChangeVec Z (∑ j ∈ s, x j) = ∑ j ∈ s, coordChangeVec Z (x j) := by
  funext i
  simp only [coordChangeVec, Finset.sum_apply, map_sum]

theorem productGroupConnection_mK_mapMatrix (a : Fin m → ℕ∞) (M : Matrix (Fin (Z.M.R * Z.Nx)) (Fin (Z.M.R * Z.Nx)) (PS m Z.G.CC)) (i j) :
    (productGroupConnection Z hN W μ0 hS).mK a ((tpΦ Z).mapMatrix M) i j = fractionFieldAut (tpΦ Z) (W.mK a M i j) := by
  change ik (sp a (tpΦ Z (M i j))) / ik (sp a (tpΦ Z Z.q)) ^ W.N = fractionFieldAut (tpΦ Z) (ik (sp a (M i j)) / ik (sp a Z.q) ^ W.N)
  rw [map_div₀, map_pow, fractionFieldAut_ik, fractionFieldAut_ik, sp_coordChange, sp_coordChange]

theorem productGroupConnection_mK_mulVec_coordChangeVec (a : Fin m → ℕ∞) (M : Matrix (Fin (Z.M.R * Z.Nx)) (Fin (Z.M.R * Z.Nx)) (PS m Z.G.CC)) (x) :
    ((productGroupConnection Z hN W μ0 hS).mK a ((tpΦ Z).mapMatrix M)).mulVec (coordChangeVec Z x) = coordChangeVec Z ((W.mK a M).mulVec x) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, productGroupConnection_mK_mapMatrix, coordChangeVec, map_sum, map_mul]

theorem productGroupConnection_na_coordChangeVec (a : Fin m → ℕ∞) (x) : (productGroupConnection Z hN W μ0 hS).na a (coordChangeVec Z x) = coordChangeVec Z (W.na Z.B.wt a x) := by
  have h := productGroupConnection_mK_mulVec_coordChangeVec Z hN W μ0 hS a W.A x
  funext i
  change eulerDerivationNewCoords (tpΦ Z) (coordChange_C Z) Z.B.wt (fractionFieldAut (tpΦ Z) (x i)) +
    ((productGroupConnection Z hN W μ0 hS).mK a ((tpΦ Z).mapMatrix W.A)).mulVec (coordChangeVec Z x) i = fractionFieldAut (tpΦ Z) (_ + _)
  rw [h, eulerDerivationNewCoords_fractionFieldAut, map_add]
  rfl

theorem productGroupConnection_na_iterate_coordChangeVec (a : Fin m → ℕ∞) (t : ℕ) (x) :
    ((productGroupConnection Z hN W μ0 hS).na a)^[t] (coordChangeVec Z x) = coordChangeVec Z ((W.na Z.B.wt a)^[t] x) := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, productGroupConnection_na_coordChangeVec, ih]

theorem productGroupConnection_pol_coordChangeVec (a : Fin m → ℕ∞) (P : Polynomial Z.G.CC) (x) :
    (productGroupConnection Z hN W μ0 hS).pol a P (coordChangeVec Z x) = coordChangeVec Z (W.pol Z.B.wt a P x) := by
  simp only [Con.pol, LeafModuleData.pol, Polynomial.sum, coordChangeVec_sum, coordChangeVec_smul, productGroupConnection_na_iterate_coordChangeVec, fractionFieldAut_ik, coordChange_C]

theorem productGroupConnection_In_coordChangeVec_iff (a : Fin m → ℕ∞) (x) : (productGroupConnection Z hN W μ0 hS).In a (coordChangeVec Z x) ↔ W.In a x := by
  have h := productGroupConnection_mK_mulVec_coordChangeVec Z hN W μ0 hS a W.e x
  change ((productGroupConnection Z hN W μ0 hS).mK a ((tpΦ Z).mapMatrix W.e)).mulVec (coordChangeVec Z x) = _ ↔ _
  rw [h]
  exact ⟨coordChangeVec_injective Z, congrArg _⟩

theorem productGroupConnection_action_coordChangeVec (σ : (productGroupConnection Z hN W μ0 hS).G) (x) :
    (productGroupConnection Z hN W μ0 hS).g σ (coordChangeVec Z x) = coordChangeVec Z ((W.mK 0 (W.J σ)).mulVec fun i => Z.τK σ (x i)) := by
  rw [← productGroupConnection_mK_mulVec_coordChangeVec Z hN W μ0 hS]
  exact congrArg (Matrix.mulVec _) (funext fun i => tauK_fractionFieldAut Z σ (x i))

theorem Ab_fractionFieldAut_iff_AbS (n : ℕ) (a : Fin m → ℕ∞) (x : LeafSeriesFractionField m Z.G.CC) (K : ℝ) :
    IsBoundedFraction₂ a ((tpG Z).rad n a) (fractionFieldAut (tpΦ Z) x) K ↔ AbS Z.Q1 a (levelRadii Z n a) x K := by
  constructor
  · rintro ⟨f, g, hf, hg, sf, sg, g0, e, hK⟩
    obtain ⟨f, rfl⟩ := (tpΦ Z).surjective f
    obtain ⟨g, rfl⟩ := (tpΦ Z).surjective g
    rw [sp_coordChange] at sf sg
    rw [← fractionFieldAut_ik, ← fractionFieldAut_ik, ← map_mul] at e
    refine ⟨f, g, mem_Hl_of_isRestricted_coordChange Z hf, mem_Hl_of_isRestricted_coordChange Z hg, (tpΦ Z).injective sf, (tpΦ Z).injective sg,
      fun h => g0 (by rw [h, map_zero]), (fractionFieldAut (tpΦ Z)).injective e, ?_⟩
    rw [← nm_coordChange_eq_nu, ← nm_coordChange_eq_nu]
    exact hK
  · rintro ⟨f, g, hf, hg, sf, sg, g0, e, hK⟩
    rw [← nm_coordChange_eq_nu, ← nm_coordChange_eq_nu] at hK
    refine ⟨tpΦ Z f, tpΦ Z g, isRestricted_coordChange_of_mem_Hl Z hf, isRestricted_coordChange_of_mem_Hl Z hg, by rw [sp_coordChange, sf], by rw [sp_coordChange, sg],
      (map_ne_zero_iff _ (tpΦ Z).injective).2 g0, ?_, hK⟩
    rw [← fractionFieldAut_ik, ← fractionFieldAut_ik, ← map_mul, e]

theorem productGroupConnection_connection (h : W.Conn Z.B.wt Z.τK Z.v) : (productGroupConnection Z hN W μ0 hS).Conn := by
  refine ⟨fun w hw => ?_, fun σ w hw => ?_⟩ <;> obtain ⟨x, rfl⟩ := coordChangeVec_surjective Z w <;> rw [productGroupConnection_In_coordChangeVec_iff] at hw
  · rw [productGroupConnection_na_coordChangeVec, productGroupConnection_In_coordChangeVec_iff]
    exact h.1 x hw
  · rw [productGroupConnection_na_coordChangeVec, productGroupConnection_action_coordChangeVec, productGroupConnection_action_coordChangeVec, productGroupConnection_na_coordChangeVec, h.2 σ x hw, coordChangeVec_smul, fractionFieldAut_ik, coordChange_C]
    rfl

theorem productGroupConnection_bound (h : Z.HasBoundedDirectImageGrowth W) : (productGroupConnection Z hN W μ0 hS).HasBoundedConnectionGrowth := by
  obtain ⟨la, hla, h⟩ := h
  refine ⟨la, hla, fun n => ?_⟩
  obtain ⟨K, hK⟩ := h n
  refine ⟨K, fun t j i => ?_⟩
  have e : (fun l => (productGroupConnection Z hN W μ0 hS).mK 0 (productGroupConnection Z hN W μ0 hS).e l j) = coordChangeVec Z fun l => W.mK 0 W.e l j :=
    funext fun l => productGroupConnection_mK_mapMatrix Z hN W μ0 hS 0 W.e l j
  rw [e, productGroupConnection_na_iterate_coordChangeVec]
  exact (Ab_fractionFieldAut_iff_AbS Z n 0 _ _).2 (hK t j i)

theorem productGroupConnection_lattice (h : Z.Lat W) : (productGroupConnection Z hN W μ0 hS).Lat := fun n => by
  obtain ⟨b, B, h1, h2, h3, h4⟩ := h n
  refine ⟨fun j => coordChangeVec Z (b j), fun i j => tpΦ Z (B i j), ?_, fun j => ⟨(productGroupConnection_In_coordChangeVec_iff Z hN W μ0 hS _ _).2 (h2 j).1, fun i => ?_⟩,
    fun i j => ⟨isRestricted_coordChange_of_mem_Hl Z (h3 i j).1, by rw [sp_coordChange, (h3 i j).2]⟩, fun j => ?_⟩
  · rw [Fintype.linearIndependent_iff] at h1 ⊢
    intro c hc j
    obtain ⟨c, rfl⟩ := coordChangeVec_surjective Z c
    have e : ∑ j, c j • b j = 0 := by
      refine coordChangeVec_injective Z ?_
      rw [coordChangeVec_sum]
      simp only [coordChangeVec_smul]
      exact hc.trans (funext fun _ => (map_zero _).symm)
    change fractionFieldAut (tpΦ Z) (c j) = 0
    rw [h1 c e j, map_zero]
  · obtain ⟨K, hK⟩ := (h2 j).2 i
    exact ⟨K, (Ab_fractionFieldAut_iff_AbS Z n ⊤ _ _).2 hK⟩
  · rw [productGroupConnection_na_coordChangeVec, h4, coordChangeVec_sum]
    simp only [coordChangeVec_smul, fractionFieldAut_ik]

theorem productGroupConnection_IP (h : Z.LeafAlmostInvariantLowLevel) : (productGroupConnection Z hN W μ0 hS).AlmostInvariantQuotientsLowLevel := by
  rintro H ⟨U, hU, hH⟩ ε h0 h1
  obtain ⟨e, he⟩ := h U hU ε h0 h1
  refine ⟨e, fun a => ?_⟩
  obtain ⟨n1, ha, hn⟩ := he a
  refine ⟨n1, ha, fun t κ x y hκ hx hy y0 hxy hσ => ?_⟩
  obtain ⟨x, rfl⟩ := (tpΦ Z).surjective x
  obtain ⟨y, rfl⟩ := (tpΦ Z).surjective y
  have hnm : ∀ n f, (productGroupConnection Z hN W μ0 hS).nm n (fin a) (tpΦ Z f) = Z.Q1.nu (levelRadii Z n (fin a)) f :=
    fun n f => nm_coordChange_eq_nu Z n _ f
  have hP : (productGroupConnection Z hN W μ0 hS).P = (tpG Z).P := rfl
  rw [hnm, hnm] at hxy
  obtain ⟨x0, hx0, y0', hy0, hy1, hle⟩ := hn t κ x y _ rfl hκ ((coordChange_mem_levelFunctionRingImage_iff Z x).1 hx) ((coordChange_mem_levelFunctionRingImage_iff Z y).1 hy)
    (fun h => y0 (by rw [h, map_zero])) hxy fun σ hσ' => by
      have h2 := hσ σ (hH hσ')
      have e1 : ∀ f, (productGroupConnection Z hN W μ0 hS).τ σ (tpΦ Z f) = tpΦ Z (Z.Y.act Z.B.wt σ f) := tau_coordChange_eq_coordChange_act Z σ
      rw [e1, e1, ← map_mul, ← map_mul, ← map_sub, hnm, hnm] at h2
      exact h2
  obtain ⟨-, -, p1⟩ := nu_sc_and_coordChange_sc_eq_iterate Z hN ha (mem_Hl_of_mem_DD Z hx0 n1 _) t
  obtain ⟨-, p2, p3⟩ := nu_sc_and_coordChange_sc_eq_iterate Z hN ha (mem_Hl_of_mem_DD Z hy0 n1 _) t
  refine ⟨tpΦ Z x0, tpΦ Z y0', convergesOnOpenPolydisc_coordChange Z hx0, convergesOnOpenPolydisc_coordChange Z hy0, (map_ne_zero_iff _ (tpΦ Z).injective).2 hy1, ?_⟩
  rw [hP, ← p1, ← p3, ← coordChange_C, ← map_pow, ← map_pow, ← map_mul, ← map_mul, ← map_mul, ← map_sub, hnm, hnm, hnm, ← p2]
  exact hle

theorem splits_of_productGroupConnection_splits {μ : ℝ} (h : (productGroupConnection Z hN W μ0 hS).Splits μ) : Z.Splits W μ := by
  obtain ⟨Γ, a0, n2, h⟩ := h
  refine ⟨Γ, a0, n2, fun n a h1 h2 h3 => ?_⟩
  obtain ⟨K0, hK⟩ := h n a h1 h2 h3
  refine ⟨K0, fun P B x K hP hx hb i => ?_⟩
  have h4 := hK P B (coordChangeVec Z x) K hP ((productGroupConnection_In_coordChangeVec_iff Z hN W μ0 hS a x).2 hx) (fun i => (Ab_fractionFieldAut_iff_AbS Z n a _ _).2 (hb i)) i
  rw [productGroupConnection_pol_coordChangeVec] at h4
  exact (Ab_fractionFieldAut_iff_AbS Z n a _ _).1 h4

omit Z hN W μ0 hS in
theorem of_nu (hN : CoordinateNormProperties p) : CoordinateChangeSplitting p := fun hG m Z W μ0 μ h0 h1 hS hC hB hL hI =>
  splits_of_productGroupConnection_splits Z hN W μ0 hS (hG Z.G.CC μ0 μ m _ _ (productGroupConnection Z hN W μ0 hS) Z.G.norm_p h0 h1 (productGroupConnection_connection Z hN W μ0 hS hC)
    (productGroupConnection_bound Z hN W μ0 hS hB) (productGroupConnection_lattice Z hN W μ0 hS hL) (productGroupConnection_IP Z hN W μ0 hS hI))

omit Z hN W μ0 hS in
theorem coordinateChangeSplitting_of_normProperties (hN : CoordinateNormProperties p) (_ : IndependenceStatement p) : CoordinateChangeSplitting p := of_nu hN

end
end AbsoluteGrothendieck.LeafAlmostInvariantDescent.CoordinateChange₂
