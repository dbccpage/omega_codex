import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.ProcyclicSubgroups.FiniteLevels

namespace AbsoluteGrothendieck.ProcyclicUniformWeights.MalnormalProcyclic
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.SenOperatorClosedSurface.FrattiniAutomorphisms
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  [T2Space F] [TotallyDisconnectedSpace F]

theorem isHom_map_zpow {W : Subgroup F} {lam : F → ℤ_[p]} (h : IsHom p W lam) {x : F}
    (hx : x ∈ W) (k : ℤ) : lam (x ^ k) = k * lam x := by
  cases k with
  | ofNat n => simp [AbsoluteGrothendieck.SecondMomentDistributions.MM.isHom_map_pow₂ p h hx n]
  | negSucc n =>
    rw [zpow_negSucc, AbsoluteGrothendieck.SecondMomentDistributions.MM.isHom_map_inv₃ p h (W.pow_mem hx _),
      AbsoluteGrothendieck.SecondMomentDistributions.MM.isHom_map_pow₂ p h hx]
    push_cast; ring

theorem isHom_mono_of_le {V W : Subgroup F} (hWV : W ≤ V) {lam : F → ℤ_[p]} (h : IsHom p V lam) :
    IsHom p W lam :=
  ⟨h.1.mono hWV, fun a ha b hb => h.2 a (hWV ha) b (hWV hb)⟩

theorem isHom_map_conj {V : Subgroup F} {lam : F → ℤ_[p]} (h : IsHom p V lam) {g x : F}
    (hg : g ∈ V) (hx : x ∈ V) : lam (g * x * g⁻¹) = lam x := by
  rw [h.2 _ (V.mul_mem hg hx) _ (V.inv_mem hg), h.2 _ hg _ hx, AbsoluteGrothendieck.SecondMomentDistributions.MM.isHom_map_inv₃ p h hg]
  ring

theorem isHom_proportional_on_cyc {W : Subgroup F} (hW : IsClosed (W : Set F)) {x : F} (hx : x ∈ W)
    {lam lam0 : F → ℤ_[p]} (h : IsHom p W lam) (h0 : IsHom p W lam0) {z : F} (hz : z ∈ Cyc x) :
    lam z * lam0 x = lam0 z * lam x := by
  let f : F → ℤ_[p] := fun w => lam w * lam0 x - lam0 w * lam x
  have hf : ContinuousOn f W :=
    (h.1.mul continuousOn_const).sub (h0.1.mul continuousOn_const)
  have hT := hf.preimage_isClosed_of_isClosed hW (isClosed_singleton (x := (0 : ℤ_[p])))
  have hsub : ((Subgroup.zpowers x : Subgroup F) : Set F) ⊆ (W : Set F) ∩ f ⁻¹' {0} := by
    rintro w ⟨k, rfl⟩
    refine ⟨W.zpow_mem hx k, ?_⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, f]
    rw [isHom_map_zpow p h hx, isHom_map_zpow p h0 hx]
    ring
  have hcl := closure_minimal hsub hT
  have hz' : z ∈ closure ((Subgroup.zpowers x : Subgroup F) : Set F) := by
    rw [← Subgroup.topologicalClosure_coe]; exact hz
  have := (hcl hz').2
  simp only [Set.mem_preimage, Set.mem_singleton_iff, f] at this
  exact sub_eq_zero.1 this

theorem cyc_le_of_isClosed₂ {x : F} {W : Subgroup F} (hW : IsClosed (W : Set F)) (hx : x ∈ W) :
    Cyc x ≤ W :=
  Subgroup.topologicalClosure_minimal _ (by rwa [Subgroup.zpowers_le]) hW

theorem eq_one_of_mem_cyc_of_isHom_eq_zero (hP : ProP p F) {V : Subgroup F} (hVo : IsOpen (V : Set F)) (hAb : HasAbelianisationCoordinates p V)
    {lam0 : F → ℤ_[p]} (h0 : IsHom p V lam0) {x : F} (hx : x ∈ V) (hx0 : lam0 x ≠ 0) {z : F}
    (hz : z ∈ Cyc x) (hz0 : lam0 z = 0) : z = 1 := by
  apply eq_one_of_mem_open_normal
  intro N' hN'o hN'n
  obtain ⟨m, hm⟩ := hP N' hN'o hN'n
  set v := (lam0 x).valuation with hv
  obtain ⟨K, hK, hKo⟩ := AbsoluteGrothendieck.SecondMomentDistributions.MM.exists_isOpen_subgroup_eq_levelSubgroup p hVo hAb (m + v)
  have hU : IsOpen ((K : Set F) ∩ (N' : Set F)) := hKo.inter hN'o
  obtain ⟨H, hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hU
    ⟨K.one_mem, N'.one_mem⟩
  have hHn : H.toSubgroup.Normal := H.isNormal'
  have hzc : z ∈ Subgroup.closure ({x} ∪ (H.toSubgroup : Set F)) :=
    cyc_le_closure_singleton_union H.toSubgroup H.isOpen' x hz
  obtain ⟨k, hk⟩ := AbsoluteGrothendieck.SecondMomentDistributions.MM.exists_zpow_mk_eq_of_mem_closure H.toSubgroup x hzc
  have hn : (x ^ k)⁻¹ * z ∈ H.toSubgroup := QuotientGroup.eq.1 (by simpa using hk)
  have hnK := (hH hn).1
  have hnN' := (hH hn).2
  rw [hK] at hnK
  have hzV : z ∈ V := cyc_le_of_isClosed₂ (Subgroup.isClosed_of_isOpen _ hVo) hx hz
  have hval : lam0 ((x ^ k)⁻¹ * z) = -(k * lam0 x) := by
    rw [h0.2 _ (V.inv_mem (V.zpow_mem hx k)) _ hzV, AbsoluteGrothendieck.SecondMomentDistributions.MM.isHom_map_inv₃ p h0 (V.zpow_mem hx k),
      isHom_map_zpow p h0 hx, hz0, add_zero]
  have hb := hnK.2 lam0 h0
  rw [hval, norm_neg, norm_mul, PadicInt.norm_eq_zpow_neg_valuation hx0, ← hv] at hb
  have hpos : (0 : ℝ) < (p : ℝ) ^ (-(v : ℤ)) :=
    zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  have hk' : ‖(k : ℤ_[p])‖ ≤ (p : ℝ) ^ (-(m : ℤ)) := by
    have he : (p : ℝ) ^ (-((m + v : ℕ) : ℤ)) = (p : ℝ) ^ (-(m : ℤ)) * (p : ℝ) ^ (-(v : ℤ)) := by
      rw [← zpow_add₀ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)]
      congr 1; push_cast; ring
    rw [he] at hb
    exact le_of_mul_le_mul_right hb hpos
  have hdvd : ((p : ℤ) ^ m) ∣ k := PadicInt.norm_int_le_pow_iff_dvd.1 hk'
  obtain ⟨j, rfl⟩ := hdvd
  have hxp : x ^ (p ^ m) ∈ N' := by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, ← hm]
    exact pow_card_eq_one'
  have hxk : x ^ ((p : ℤ) ^ m * j) ∈ N' := by
    rw [zpow_mul]
    exact N'.zpow_mem (by exact_mod_cast hxp) j
  have : z = x ^ ((p : ℤ) ^ m * j) * ((x ^ ((p : ℤ) ^ m * j))⁻¹ * z) := by group
  rw [this]
  exact N'.mul_mem hxk hnN'

def ConjFixesPrimitiveElementOnHoms (x g : F) : Prop :=
  ∀ V : Subgroup F, IsOpen (V : Set F) → x ∈ V → g ∈ V → x ∉ NN p 1 V →
    ∀ lam, IsHom p (Subgroup.closure ({x} ∪ NN p 1 V)) lam → lam (g * x * g⁻¹) = lam x

theorem isOpen_closure_le_and_exists_isHom_ne_zero {g : ℕ} {a b : Fin g → (⊤ : Subgroup F)} (hP : ProP p F)
    (hS : SurfSys p ⊤ g a b) {V : Subgroup F} (hVo : IsOpen (V : Set F)) {x : F} (hx : x ∈ V)
    (hxN : x ∉ NN p 1 V) :
    HasAbelianisationCoordinates p V ∧ IsClosed ((Subgroup.closure ({x} ∪ NN p 1 V) : Subgroup F) : Set F) ∧
      Subgroup.closure ({x} ∪ NN p 1 V) ≤ V ∧ ∃ lam0, IsHom p V lam0 ∧ lam0 x ≠ 0 := by
  have hAb := (ab_and_fr_of_isOpen p hP hS V hVo).1
  obtain ⟨K, hK, hKo⟩ := AbsoluteGrothendieck.SecondMomentDistributions.MM.exists_isOpen_subgroup_eq_levelSubgroup p hVo hAb 1
  refine ⟨hAb, ?_, ?_, ?_⟩
  · apply Subgroup.isClosed_of_isOpen
    refine Subgroup.isOpen_mono ?_ hKo
    intro y hy
    rw [← SetLike.mem_coe, hK] at hy
    exact Subgroup.subset_closure (Or.inr hy)
  · rw [Subgroup.closure_le]
    rintro y (hy | hy)
    · rw [Set.mem_singleton_iff] at hy; rw [hy]; exact hx
    · exact hy.1
  · by_contra hc
    apply hxN
    refine ⟨hx, fun lam hlam => ?_⟩
    by_contra hl
    apply hc
    refine ⟨lam, hlam, fun h0 => hl ?_⟩
    rw [h0, norm_zero]; positivity

theorem conjFixesPrimitiveHoms_of_conj_mem_cyc {g0 : ℕ} {a b : Fin g0 → (⊤ : Subgroup F)} (hP : ProP p F)
    (hS : SurfSys p ⊤ g0 a b) {x g : F} (hgx : g * x * g⁻¹ ∈ Cyc x) : ConjFixesPrimitiveElementOnHoms p x g := by
  intro V hVo hx hg hxN lam hlam
  obtain ⟨-, hWc, hWV, lam0, h0, hx0⟩ := isOpen_closure_le_and_exists_isHom_ne_zero p hP hS hVo hx hxN
  have hxW : x ∈ Subgroup.closure ({x} ∪ NN p 1 V) := Subgroup.subset_closure (Or.inl rfl)
  have hr := isHom_proportional_on_cyc p hWc hxW hlam (isHom_mono_of_le p hWV h0) hgx
  rw [isHom_map_conj p h0 hg hx] at hr
  have : (lam (g * x * g⁻¹) - lam x) * lam0 x = 0 := by rw [sub_mul, hr]; ring
  exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hx0)

theorem conjFixesPrimitiveHoms_of_common_power {g0 : ℕ} {a b : Fin g0 → (⊤ : Subgroup F)} (hP : ProP p F)
    (hS : SurfSys p ⊤ g0 a b) {x g z : F} (hz1 : z ≠ 1) (hzx : z ∈ Cyc x) (hzg : z ∈ Cyc g) :
    ConjFixesPrimitiveElementOnHoms p x g := by
  intro V hVo hx hg hxN lam hlam
  obtain ⟨hAb, hWc, hWV, lam0, h0, hx0⟩ := isOpen_closure_le_and_exists_isHom_ne_zero p hP hS hVo hx hxN
  set W := Subgroup.closure ({x} ∪ NN p 1 V) with hWdef
  have hxW : x ∈ W := Subgroup.subset_closure (Or.inl rfl)
  have hx'W : g * x * g⁻¹ ∈ W := by
    have hd : x⁻¹ * (g * x * g⁻¹) ∈ NN p 1 V := by
      refine ⟨V.mul_mem (V.inv_mem hx) (V.mul_mem (V.mul_mem hg hx) (V.inv_mem hg)),
        fun mu hmu => ?_⟩
      rw [hmu.2 _ (V.inv_mem hx) _ (V.mul_mem (V.mul_mem hg hx) (V.inv_mem hg)),
        isHom_map_conj p hmu hg hx, AbsoluteGrothendieck.SecondMomentDistributions.MM.isHom_map_inv₃ p hmu hx, neg_add_cancel, norm_zero]
      positivity
    have : g * x * g⁻¹ = x * (x⁻¹ * (g * x * g⁻¹)) := by group
    rw [this]
    exact W.mul_mem hxW (Subgroup.subset_closure (Or.inr hd))
  have hzc : g * z * g⁻¹ = z := by
    have := comm_of_mem_cyc hzg
    rw [← this]; group
  have hzx' : z ∈ Cyc (g * x * g⁻¹) := by
    have := conj_mem_cyc_conj₄ g hzx
    rwa [hzc] at this
  have h0W := isHom_mono_of_le p hWV h0
  have r1 := isHom_proportional_on_cyc p hWc hxW hlam h0W hzx
  have r2 := isHom_proportional_on_cyc p hWc hx'W hlam h0W hzx'
  rw [isHom_map_conj p h0 hg hx] at r2
  have hz0 : lam0 z ≠ 0 := fun h => hz1 (eq_one_of_mem_cyc_of_isHom_eq_zero p hP hVo hAb h0 hx hx0 hzx h)
  have : lam0 z * (lam (g * x * g⁻¹) - lam x) = 0 := by rw [mul_sub, ← r1, ← r2]; ring
  exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hz0)

end
end
end AbsoluteGrothendieck.ProcyclicUniformWeights.MalnormalProcyclic
