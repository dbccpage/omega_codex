import Gln.ArtinConjecture.GaloisFields.Statements.FundamentalChain.TriangulationAndUnfolding
import Gln.ArtinConjecture.GaloisFields.Lattices.MahlerCriterion.Main
import Gln.ArtinConjecture.GaloisFields.Lattices.MahlerCriterion.LatticeLengthInvariance
import Gln.ArtinConjecture.GaloisFields.Lattices.MahlerCriterion.InfinitePlaceTuples
set_option autoImplicit false
open NumberField Matrix ArtinGalois.Z
open scoped Classical ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.z4trunc
variable {K : Type} [Field K] [NumberField K] {N : ℕ}

theorem comp_cpt (X : Setup K N) (c : ℝ) (hc : 0 < c) (g : FiniteAdelicGeneralLinear₂ K N) :
    ∃ (C : Set X.H) (A : Finset (FiniteAdelicGeneralLinear₂ K N)), IsCompact C ∧ C ⊆ X.cone ∧
      ∀ z : X.Z, z.1 ∈ X.cone → z.2 = (g : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) → 1 ≤ X.m z → X.m z ≤ Real.exp 1 →
        (∀ v : Fin N → K, v ≠ 0 → Setup.InLat g v → c ≤ X.scaleFreeLength z v) →
        ∃ γ : GL (Fin N) K, ∃ x ∈ C, ∃ a ∈ A, X.vertexAction₂ γ z = (x, QuotientGroup.mk a) := by
  have := isTotallyComplex_base X
  set a := Setup.adet g with ha'
  have ha : 0 < a := ArtinGaloisProofs.z6quo.adelicDet_pos₃ g
  set p : ℝ := (1 : ℝ) / (N * Fintype.card X.Φ) with hp'
  have hNd : 0 < (N : ℝ) * Fintype.card X.Φ :=
    mul_pos (Nat.cast_pos.2 X.pos) (Nat.cast_pos.2 (card_pos X))
  have hp : 0 ≤ p := by rw [hp']; exact (one_div_pos.2 hNd).le
  obtain ⟨n, hn0, hn⟩ := denom g
  have hn' : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  set lo : ℝ := (1 / a) ^ p with hlo'
  set hi : ℝ := (Real.exp 1 / a) ^ p with hhi'
  have hlo : 0 < lo := Real.rpow_pos_of_pos (by positivity) _
  set E : ℝ := Real.exp 1 ^ p with hE'
  have hE : 0 < E := Real.rpow_pos_of_pos (Real.exp_pos _) _
  obtain ⟨C₀, hC₀, hC₀s, hM⟩ := ArtinGalois.HadamardMahlerCover.mahlerX_holds K N (c * lo / ((n : ℝ) ^ 2 * E)) (by positivity)
  obtain ⟨A, hA⟩ := orbit_fin X.U X.opn g
  refine ⟨frH X '' (C₀ ×ˢ Set.Icc lo hi), A, (hC₀.prod isCompact_Icc).image (continuous_fromPlaceTuple X), ?_, ?_⟩
  · rintro _ ⟨⟨H, t⟩, ⟨hH, ht⟩, rfl⟩
    exact fromPlaceTuple_mem_cone X (hC₀s hH).1 (hlo.trans_le ht.1)
  intro z hz hz2 hm1 hm2 hshort
  have hme : X.m z = X.detProduct₂ z.1 * a := by
    conv_lhs => rw [show z = (z.1, (g : FiniteAdelicGeneralLinear₂ K N ⧸ X.U)) from Prod.ext rfl hz2]
    exact ArtinGaloisProofs.z6quo.m_eq X z.1 g
  have hd1 : 1 / a ≤ X.detProduct₂ z.1 := by rw [div_le_iff₀ ha]; linarith
  have hd2 : X.detProduct₂ z.1 ≤ Real.exp 1 / a := by rw [le_div_iff₀ ha]; linarith
  have hd : 0 < X.detProduct₂ z.1 := lt_of_lt_of_le (by positivity) hd1
  set t := X.detProduct₂ z.1 ^ p with ht'
  have ht1 : lo ≤ t := Real.rpow_le_rpow (by positivity) hd1 hp
  have ht2 : t ≤ hi := Real.rpow_le_rpow hd.le hd2 hp
  have ht : 0 < t := hlo.trans_le ht1
  have htp : t ^ (N * Fintype.card X.Φ) = X.detProduct₂ z.1 := by
    rw [ht', ← Real.rpow_natCast (_ ^ p), ← Real.rpow_mul hd.le, Nat.cast_mul, hp', one_div_mul_cancel hNd.ne',
      Real.rpow_one]
  have hH := toPlaceTuple_mem_detOne X hz ht htp
  obtain ⟨G, hG, hGC⟩ := hM _ hH fun x hx hx0 => by
    have hv0 : (fun i => (n : K) * x i) ≠ 0 := fun h => hx0 (funext fun i => by
      simpa [hn0] using congrFun h i)
    have h1 := hshort _ hv0 (hn x hx)
    rw [Setup.scaleFreeLength, vector_length_natCast_mul, ← hp'] at h1
    rw [length_toPlaceTuple X hz ht]
    have hmp : X.m z ^ p ≤ E := Real.rpow_le_rpow (by linarith) hm2 hp
    have hmp0 : 0 < X.m z ^ p := Real.rpow_pos_of_pos (by linarith) _
    have hV : 0 < X.columnLength z.1 x := by
      by_contra hV
      have := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hn'.le (not_lt.1 hV)) hmp0.le
      linarith
    have h2 : c ≤ (n : ℝ) ^ 2 * X.columnLength z.1 x * E := h1.trans (by gcongr)
    rw [div_le_iff₀ (by positivity)]
    calc c * lo ≤ ((n : ℝ) ^ 2 * X.columnLength z.1 x * E) * t := mul_le_mul h2 ht1 hlo.le (by positivity)
      _ = t * X.columnLength z.1 x * ((n : ℝ) ^ 2 * E) := by ring
  let γ : GL (Fin N) K := GeneralLinearGroup.mkOfDetNeZero G hG.2.1.ne_zero
  obtain ⟨a', ha'', he⟩ := hA γ hG
  refine ⟨γ, _, ⟨(ArtinGalois.HadamardMahlerCover.act γ.val (toP X z.1 t), t), ⟨hGC, ht1, ht2⟩, rfl⟩, a', ha'', ?_⟩
  exact Prod.ext (act_eq X γ z.1 ht) (by show iK K N γ • z.2 = _; rw [hz2]; exact he)

end ArtinGaloisProofs.z4trunc

theorem ArtinGalois.FundamentalChainSplit.truncCpt_holds : ArtinGalois.FundamentalChainSplit.TruncCpt := by
  unfold ArtinGalois.FundamentalChainSplit.TruncCpt
  intro K _ _ N X hS c hc
  obtain ⟨A₀, hA₀⟩ := ArtinGaloisProofs.z4trunc.comp_fin X.U X.opn
  choose C A hC hCs h using ArtinGaloisProofs.z4trunc.comp_cpt X c hc
  refine ⟨⋃ g ∈ A₀, C g, A₀.biUnion A, A₀.isCompact_biUnion fun g _ => hC g,
    Set.iUnion₂_subset fun g _ => hCs g, fun z hz hm1 hm2 hsh => ?_⟩
  obtain ⟨g, hg, γ, u, hu, e⟩ := hA₀ z.2.out
  set z' := ArtinGaloisProofs.z6quo.T X γ⁻¹ z with hz'
  have h2 : z'.2 = (g : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) := by
    show iK K N γ⁻¹ • z.2 = _
    rw [← QuotientGroup.out_eq' z.2, e]
    show ((iK K N γ⁻¹ * (iK K N γ * g * u) : FiniteAdelicGeneralLinear₂ K N) : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) = g
    rw [map_inv, mul_assoc (iK K N γ), inv_mul_cancel_left]
    exact (QuotientGroup.mk_mul_of_mem _ hu)
  obtain ⟨δ, x, hx, a, ha, he⟩ := h g z' (ArtinGaloisProofs.z6quo.act_cone X γ⁻¹ hz) h2
    (by rw [hz', ArtinGaloisProofs.z6quo.m_T]; exact hm1) (by rw [hz', ArtinGaloisProofs.z6quo.m_T]; exact hm2)
    (fun v hv hl => by
      have hz2 : iK K N γ • (g : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) = z.2 := by
        rw [← h2]; exact congrArg Prod.snd (ArtinGaloisProofs.z6quo.T_inv' X γ z)
      have hl' := ArtinGaloisProofs.z4trunc.inLat_smul hS γ hl
      rw [hz2] at hl'
      have hv' : γ.val *ᵥ v ≠ 0 := fun h0 => hv (by
        have := congrArg (fun w => (γ⁻¹).val *ᵥ w) h0
        simpa [Matrix.mulVec_mulVec, ← Units.val_mul] using this)
      by_contra hlt
      refine hsh ⟨_, hv', hl', ?_⟩
      have e1 : X.scaleFreeLength z (γ.val *ᵥ v) = X.scaleFreeLength z' v := by
        show X.columnLength z.1 _ * X.m z ^ _ = X.columnLength z'.1 v * X.m z' ^ _
        rw [hz', ArtinGaloisProofs.z6quo.m_T, ← ArtinGaloisProofs.z4trunc.vector_length_act_mulVec X γ (ArtinGaloisProofs.z6quo.T X γ⁻¹ z).1 v]
        congr 2
        exact (congrArg Prod.fst (ArtinGaloisProofs.z6quo.T_inv' X γ z)).symm
      rw [e1]
      exact not_le.1 hlt)
  refine ⟨δ * γ⁻¹, x, Set.mem_biUnion hg hx, a, Finset.mem_biUnion.2 ⟨g, hg, ha⟩, ?_⟩
  exact (ArtinGaloisProofs.z6quo.T_mul X δ γ⁻¹ z).trans he
