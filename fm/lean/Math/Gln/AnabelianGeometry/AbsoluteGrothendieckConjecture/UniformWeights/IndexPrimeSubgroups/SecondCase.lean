import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.IndexPrimeSubgroups.SecondCaseVectors
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.IndexPrimeSubgroups.CharacterExtension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.IndexPrimeSubgroups.LinearCombinations

namespace AbsoluteGrothendieck.UniformWeights.Core
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F]

theorem co_case2 (hNrm : Nrm_Cut p) (hp2 : p ≠ 2) {n : ℕ} {N : Subgroup F → Subgroup F} (hH : co_H p n N)
    (hn : 1 ≤ n) (hP : ProP p F) (χ : F →* Multiplicative (ZMod p)) (hχ : IsLocallyConstant χ)
    {y0 : F} (hy0N : y0 ∈ N ⊤) (hy0 : χ y0 ≠ 1) {x : F} (hx : χ x ≠ 1) (hxp : x ^ p ∈ N χ.ker) : False := by
  classical
  obtain ⟨hI, hWo⟩ := co_idx_ker p χ hχ hy0
  obtain ⟨_, hNW, -, -⟩ := hH.1 _ hWo
  have hWn : ∀ t y, t * y * t⁻¹ ∈ χ.ker ↔ y ∈ χ.ker := co_conj_ker p χ
  have hidx : (χ.ker).index = p := by rw [AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.index_eq_mul_of_idxP p ⊤ _ hI, Subgroup.index_top, mul_one]
  have hNV : ¬ N ⊤ ≤ χ.ker := fun h => hy0 (h hy0N)
  have hm : 1 ≤ (⊤ : Subgroup F).index * n := by rw [Subgroup.index_top, one_mul]; exact hn
  obtain ⟨hnorm, -⟩ := co_nrm p hNrm hp2 hH hP co_top_open hWo hI hm hNV trivial hx
  obtain ⟨l0, hl0, hl0f, y2, hy2, hy2p⟩ := co_c2_l0 p hH hn χ hχ hy0N hy0
  obtain ⟨l1, hl1, hl1N, ⟨y3, hy3, hy3p⟩, hl1D⟩ := co_c2_l1 p hNrm hp2 hH hn hP χ hχ hy0N hy0 hx hxp
  have hxpW : x ^ p ∈ χ.ker := hNW hxp
  have hp0 := co_p_ne p
  have hNm0 : ∀ y ∈ χ.ker, conjugationNorm p x l0 y = p * l0 y := fun y hy => conjugationNorm_of_fixed p hWn (fun z _ => hl0f x z) hy
  have hNmdiv : ∀ m : F → ℤ_[p], IsContinuousHomKilling p χ.ker (N χ.ker) m → (∀ y ∈ χ.ker, (p : ℤ_[p]) ∣ m y) →
      ∀ y ∈ χ.ker, ∃ t : ℤ_[p], conjugationNorm p x m y = p * (p * t) := by
    intro m hmQ hmd y hy
    obtain ⟨s, hs, hse⟩ := co_div p hmQ hmd
    obtain ⟨t, ht⟩ := hnorm s hs y hy
    refine ⟨t, ?_⟩
    simp only [conjugationNorm] at ht ⊢
    rw [Finset.sum_congr rfl fun j _ => hse _ ((hWn _ _).2 hy), ← Finset.mul_sum, ht]
  let lam : F → ZMod p := fun y => PadicInt.toZMod (l0 y + l1 y)
  have hlam_add : ∀ y ∈ χ.ker, ∀ z ∈ χ.ker, lam (y * z) = lam y + lam z := fun y hy z hz => by
    simp only [lam, hl0.1.2 y hy z hz, hl1.1.2 y hy z hz, map_add]; ring
  have hlam1 : lam 1 = 0 := by
    have := hlam_add 1 (χ.ker).one_mem 1 (χ.ker).one_mem
    rw [mul_one] at this; linear_combination -this
  have hlam_lc : IsLocallyConstant (fun w : χ.ker => lam w) :=
    (AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂.isLocallyConstant_toZMod₂ p).comp_continuous
      (continuousOn_iff_continuous_restrict.1 (hl0.1.1.add hl1.1.1))
  have hlam_inv : ∀ y ∈ χ.ker, lam (x * y * x⁻¹) = lam y := fun y hy => by
    have hD := (co_dvd_iff p _).1 (hl1D y hy)
    simp only [co_D, map_sub] at hD
    simp only [lam, map_add, hl0f]
    linear_combination hD
  have hlam_N : ∀ y ∈ N χ.ker, lam y = 0 := fun y hy => by simp [lam, hl0.2 y hy, hl1.2 y hy]
  have hy4 : ∃ y4 ∈ χ.ker, lam y4 ≠ 0 := by
    by_contra h
    push_neg at h
    obtain ⟨t, ht⟩ := hNmdiv (co_lin p 1 l0 1 l1) (homKilling_linear_combination p hl0 hl1 1 1)
      (fun y hy => (co_dvd_iff p _).2 (by simpa [co_lin, lam] using h y hy)) y2 hy2
    rw [conjugationNorm_linear_combination, hNm0 y2 hy2, hl1N y2 hy2, one_mul, one_mul, add_zero] at ht
    exact hy2p ⟨t, mul_left_cancel₀ hp0 ht⟩
  obtain ⟨y4, hy4W, hy4l⟩ := hy4
  let W' : Subgroup F :=
    { carrier := {y | y ∈ χ.ker ∧ lam y = 0}
      mul_mem' := fun {y z} hy hz => ⟨(χ.ker).mul_mem hy.1 hz.1, by rw [hlam_add _ hy.1 _ hz.1, hy.2, hz.2, add_zero]⟩
      one_mem' := ⟨(χ.ker).one_mem, hlam1⟩
      inv_mem' := fun {y} hy => ⟨(χ.ker).inv_mem hy.1, by rw [co_inv_add p hlam_add hy.1, hy.2, neg_zero]⟩ }
  have hW'W : W' ≤ χ.ker := fun y hy => hy.1
  have hW'o : IsOpen (W' : Set F) := by
    have hset : (W' : Set F) = Subtype.val '' {w : χ.ker | lam w = 0} := by
      ext y; constructor
      · intro hy; exact ⟨⟨y, hy.1⟩, hy.2, rfl⟩
      · rintro ⟨w, hw, rfl⟩; exact ⟨w.2, hw⟩
    rw [hset]
    exact hWo.isOpenEmbedding_subtypeVal.isOpenMap _ (hlam_lc.isOpen_fiber 0)
  let chW : χ.ker →* Multiplicative (ZMod p) :=
    { toFun := fun w => Multiplicative.ofAdd (lam w)
      map_one' := by simp [hlam1]
      map_mul' := fun w v => by simp [hlam_add _ w.2 _ v.2] }
  have hIW' : OpenSubgroupsFreeSurfaceProP.IsIndexPKernel p χ.ker W' := by
    refine ⟨hW'W, chW, (hlam_lc.comp (Multiplicative.ofAdd : ZMod p → Multiplicative (ZMod p)) :), co_surj p chW (y0 := ⟨y4, hy4W⟩) (by simpa [chW] using hy4l),
      fun w => ⟨fun h => by simp [chW, h.2], fun h => ⟨w.2, by simpa [chW] using h⟩⟩⟩
  have hKW' : N χ.ker ≤ W' := fun y hy => ⟨hNW hy, hlam_N y hy⟩
  have hNW' : N W' = N χ.ker := subgroupFamily_eq_of_le_of_le p hH hW'o hWo hKW' hW'W
  have hLt := co_Lt_add p χ hx hlam_add hlam_inv hNW hxp hlam_N
  let V' := (co_toHom p (co_Lt p χ x lam) hLt).ker
  have hmemV : ∀ y, y ∈ V' ↔ co_Lt p χ x lam y = 0 := fun y => by
    show Multiplicative.ofAdd _ = 1 ↔ _
    exact ofAdd_eq_one
  have hW'V' : W' ≤ V' := fun y hy => (hmemV y).2 (by rw [co_Lt_W p χ x lam hy.1]; exact hy.2)
  have hV'o : IsOpen (V' : Set F) := Subgroup.isOpen_mono hW'V' hW'o
  have hxV' : x ∈ V' := (hmemV x).2 (co_Lt_x p χ hx hlam1)
  have hxW' : x ∉ W' := fun h => hx h.1
  have hIV : OpenSubgroupsFreeSurfaceProP.IsIndexPKernel p V' W' := by
    refine ⟨hW'V', χ.comp V'.subtype, hχ.comp_continuous continuous_subtype_val,
      co_surj p _ (y0 := ⟨x, hxV'⟩) hx, fun v => ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩⟩
    have h' : (v : F) ∈ χ.ker := h
    have := (hmemV v).1 v.2
    rwa [co_Lt_W p χ x lam h'] at this
  have hiW' : W'.index = p * p := by rw [AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.index_eq_mul_of_idxP p χ.ker W' hIW', hidx]
  have hiV' : V'.index = p := by
    have := AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.index_eq_mul_of_idxP p V' W' hIV
    rw [hiW'] at this
    exact (Nat.eq_of_mul_eq_mul_left (Fact.out : p.Prime).pos this).symm
  have hp2le : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hNV' : ¬ N V' ≤ W' := by
    intro h
    have e1 : N W' = N V' := subgroupFamily_eq_of_le_of_le p hH hW'o hV'o h hW'V'
    have hSV := (hH.1 V' hV'o).2.2.2
    let e : F → ZMod p := fun y => Multiplicative.toAdd (χ y)
    have he : IsLocallyConstantCharacter₂ p V' e := ⟨(hχ.comp_continuous continuous_subtype_val).comp _,
      fun y _ z _ => by simp [e, map_mul]⟩
    obtain ⟨M, hM, hMe⟩ := co_lift p hV'o hSV (by rw [hiV']; nlinarith) e he
      (fun y _ hy => by
        rw [← e1, hNW'] at hy
        have : χ y = 1 := hNW hy
        simp [e, this])
    have hx0 : M (x ^ p) = 0 := hM.2 _ (by rw [← e1, hNW']; exact hxp)
    rw [co_hom_pow p hM.1 hxV'] at hx0
    have hMx : M x = 0 := (mul_eq_zero.1 hx0).resolve_left hp0
    have := hMe x hxV'
    rw [hMx, map_zero] at this
    exact hx (by
      have h2 : χ x = Multiplicative.ofAdd (e x) := rfl
      rw [h2, ← this]; rfl)
  have hm' : 1 ≤ V'.index * n := by rw [hiV']; nlinarith
  obtain ⟨hnorm', -⟩ := co_nrm p hNrm hp2 hH hP hV'o hW'o hIV hm' hNV' hxV' hxW'
  rw [hNW'] at hnorm'
  have hlam_pow : ∀ j : ℕ, ∀ y ∈ χ.ker, lam (x ^ j * y * (x ^ j)⁻¹) = lam y := fun j => by
    induction j with
    | zero => intro y _; simp
    | succ j ih =>
      intro y hy
      rw [← co_conj_pow', hlam_inv _ ((hWn _ _).2 hy), ih y hy]
  have hconjW' : ∀ j : ℕ, ∀ y ∈ W', x ^ j * y * (x ^ j)⁻¹ ∈ W' := fun j y hy =>
    ⟨(hWn _ _).2 hy.1, by rw [hlam_pow j y hy.1]; exact hy.2⟩
  have hmQ' : IsContinuousHomKilling p W' (N χ.ker) (co_lin p 1 l0 1 l1) := homKilling_mono p (homKilling_linear_combination p hl0 hl1 1 1) hW'W
  obtain ⟨m', hm'Q, hm'e⟩ := co_div p hmQ' (fun y hy => (co_dvd_iff p _).2 (by simpa [co_lin, lam] using hy.2))
  have hr0 : ∀ y ∈ χ.ker, lam y = 0 → PadicInt.toZMod (l0 y) = 0 := by
    intro y hyW hyl
    have hy : y ∈ W' := ⟨hyW, hyl⟩
    obtain ⟨t, ht⟩ := hnorm' m' hm'Q y hy
    have e2 : conjugationNorm p x (co_lin p 1 l0 1 l1) y = p * ∑ j ∈ Finset.range p, m' (x ^ j * y * (x ^ j)⁻¹) := by
      simp only [conjugationNorm]
      rw [Finset.sum_congr rfl fun j _ => hm'e _ (hconjW' j y hy), ← Finset.mul_sum]
    rw [conjugationNorm_linear_combination, hNm0 y hyW, hl1N y hyW, one_mul, one_mul, add_zero, ht] at e2
    have := mul_left_cancel₀ hp0 e2
    rw [this, map_mul, map_natCast, ZMod.natCast_self, zero_mul]
  have hl0modAdd : ∀ y ∈ χ.ker, ∀ z ∈ χ.ker, PadicInt.toZMod (l0 (y * z)) = PadicInt.toZMod (l0 y) + PadicInt.toZMod (l0 z) :=
    fun y hy z hz => by rw [hl0.1.2 y hy z hz, map_add]
  obtain ⟨c, hc⟩ := co_prop p hl0modAdd hlam_add hy4W hy4l hr0
  set ct : ℤ_[p] := (c.val : ℤ_[p])
  have hct : PadicInt.toZMod ct = c := by simp [ct]
  obtain ⟨t, ht⟩ := hNmdiv (co_lin p (1 - ct) l0 (-ct) l1) (homKilling_linear_combination p hl0 hl1 _ _)
    (fun y hy => (co_dvd_iff p _).2 (by
      have hcy := hc y hy
      have hl : lam y = PadicInt.toZMod (l0 y) + PadicInt.toZMod (l1 y) := map_add _ _ _
      rw [hl] at hcy
      show PadicInt.toZMod ((1 - ct) * l0 y + (-ct) * l1 y) = 0
      rw [map_add, map_mul, map_mul, map_sub, map_neg, map_one, hct]
      linear_combination hcy)) y2 hy2
  rw [conjugationNorm_linear_combination, hNm0 y2 hy2, hl1N y2 hy2, mul_zero, add_zero] at ht
  have ht2 : (1 - ct) * l0 y2 = p * t := by
    apply mul_left_cancel₀ hp0; rw [← ht]; ring
  have hc1 : c = 1 := by
    have := congrArg PadicInt.toZMod ht2
    rw [map_mul, map_mul, map_sub, map_one, hct, map_natCast, ZMod.natCast_self, zero_mul] at this
    have h2 : PadicInt.toZMod (l0 y2) ≠ 0 := fun h => hy2p ((co_dvd_iff p _).2 h)
    have := (mul_eq_zero.1 this).resolve_right h2
    linear_combination -this
  apply hy3p
  rw [co_dvd_iff]
  have := hc y3 hy3
  have hl : lam y3 = PadicInt.toZMod (l0 y3) + PadicInt.toZMod (l1 y3) := map_add _ _ _
  rw [hc1, one_mul, hl] at this
  linear_combination -this

end

end
end AbsoluteGrothendieck.UniformWeights.Core
