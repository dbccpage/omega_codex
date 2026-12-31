import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.SupportOnEigenvectors.HomomorphismsFromGenerators

namespace AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.GenusZeroStructure
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
open AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.SecondMomentDistributions.MM AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F]

def z0_L {l : F → ℤ_[p]} (hl : IsHom p ⊤ l) : F →* Multiplicative ℤ_[p] where
  toFun z := Multiplicative.ofAdd (l z)
  map_one' := by simp [isHom_map_one₂ p hl]
  map_mul' y y' := by rw [hl.2 y trivial y' trivial, ofAdd_add]

theorem z0_cont {l : F → ℤ_[p]} (hl : IsHom p ⊤ l) : Continuous l := by
  have := hl.1
  rwa [Subgroup.coe_top, continuousOn_univ] at this

theorem z0_zpow {l : F → ℤ_[p]} (hl : IsHom p ⊤ l) (c : F) (k : ℤ) : l (c ^ k) = k * l c := by
  have := map_zpow (z0_L p hl) c k
  have h2 := congrArg Multiplicative.toAdd this
  rw [toAdd_zpow] at h2
  simpa [z0_L] using h2

theorem z0_conj {l : F → ℤ_[p]} (hl : IsHom p ⊤ l) (t y : F) : l (t * y * t⁻¹) = l y := by
  rw [hl.2 _ trivial _ trivial, hl.2 _ trivial _ trivial, isHom_map_inv₃ p hl trivial]; ring

theorem z0_comp {E : Type} [Group E] [TopologicalSpace E] {l : E → ℤ_[p]} (hl : IsHom p ⊤ l)
    (π : F →* E) (hπ : Continuous π) : IsHom p ⊤ (fun z => l (π z)) :=
  ⟨((z0_cont p hl).comp hπ).continuousOn, fun y _ y' _ => by
    simp only [map_mul]; exact hl.2 _ trivial _ trivial⟩

theorem z0_lin {l l' : F → ℤ_[p]} (hl : IsHom p ⊤ l) (hl' : IsHom p ⊤ l') (a b : ℤ_[p]) :
    IsHom p ⊤ (fun z => a * l z + b * l' z) :=
  ⟨((continuous_const.mul (z0_cont p hl)).add (continuous_const.mul (z0_cont p hl'))).continuousOn,
    fun y _ y' _ => by
      simp only [hl.2 y trivial y' trivial, hl'.2 y trivial y' trivial]; ring⟩

theorem z0_lc_toZMod : IsLocallyConstant (PadicInt.toZMod : ℤ_[p] → ZMod p) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  filter_upwards [Metric.ball_mem_nhds x one_pos] with y hy
  rw [Metric.mem_ball, dist_eq_norm] at hy
  have h1 : y - x ∈ RingHom.ker (PadicInt.toZMod : ℤ_[p] →+* ZMod p) := by
    rw [PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits]; exact hy
  rw [RingHom.mem_ker, map_sub, sub_eq_zero] at h1
  exact h1

theorem z0_red {l : F → ℤ_[p]} (hl : IsHom p ⊤ l) :
    (fun z => PadicInt.toZMod (l z)) ∈ locallyConstantHomsZMod p F :=
  ⟨(z0_lc_toZMod p).comp_continuous (z0_cont p hl), fun y y' => by
    simp only [hl.2 y trivial y' trivial, map_add]⟩

theorem z0_cnt_comp {E : Type} [Group E] [TopologicalSpace E] {χ : E → ZMod p}
    (hχ : χ ∈ locallyConstantHomsZMod p E) (π : F →* E) (hπ : Continuous π) :
    (fun z => χ (π z)) ∈ locallyConstantHomsZMod p F :=
  ⟨hχ.1.comp_continuous hπ, fun y y' => by simp only [map_mul]; exact hχ.2 _ _⟩

variable [IsTopologicalGroup F]

theorem z0_ker {l : F → ℤ_[p]} (hl : IsHom p ⊤ l) {c d : F} (hc : l c = 0) (hd : d ∈ Cyc c) :
    l d = 0 := by
  have hcl : IsClosed (((z0_L p hl).ker : Subgroup F) : Set F) := by
    have : (((z0_L p hl).ker : Subgroup F) : Set F) = {z | l z = 0} := by
      ext z
      simp only [SetLike.mem_coe, MonoidHom.mem_ker, Set.mem_ofPred_eq]
      exact ⟨fun h => by simpa [z0_L] using congrArg Multiplicative.toAdd h,
        fun h => by simp [z0_L, h]⟩
    rw [this]
    exact isClosed_eq (z0_cont p hl) continuous_const
  have hle : Cyc c ≤ (z0_L p hl).ker :=
    Subgroup.topologicalClosure_minimal _ ((Subgroup.zpowers_le).mpr (by
      rw [MonoidHom.mem_ker]; simp [z0_L, hc])) hcl
  have := hle hd
  rw [MonoidHom.mem_ker] at this
  simpa [z0_L] using congrArg Multiplicative.toAdd this

theorem z0_ker' {l : F → ℤ_[p]} (hl : IsHom p ⊤ l) {c d t : F} (hc : l c = 0)
    (hd : d ∈ Cyc (t * c * t⁻¹)) : l d = 0 :=
  z0_ker p hl (by rw [z0_conj p hl, hc]) hd

variable [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]

theorem z0_inj (hP : ProP p F) {lam : F → ℤ_[p]} (hl : IsHom p ⊤ lam) {c z : F} (hc : lam c ≠ 0)
    (hz : z ∈ Cyc c) (h0 : lam z = 0) : z = 1 := by
  by_contra hz1
  obtain ⟨N, hNo, hNn, hzN⟩ := AbsoluteGrothendieck.ProcyclicUniformWeights.MalnormalProcyclic.exists_open_normal_not_mem_of_ne_one hz1
  obtain ⟨s, hs⟩ := hP N hNo hNn
  have hpos : (0 : ℝ) < ‖lam c‖ * (p : ℝ) ^ (-(s : ℤ)) :=
    mul_pos (norm_pos_iff.2 hc) (zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _)
  have ho : IsOpen ({y | z⁻¹ * y ∈ N} ∩ {y | ‖lam y‖ < ‖lam c‖ * (p : ℝ) ^ (-(s : ℤ))}) :=
    (hNo.preimage (continuous_const.mul continuous_id)).inter
      (isOpen_lt (z0_cont p hl).norm continuous_const)
  have hzo : z ∈ ({y | z⁻¹ * y ∈ N} ∩ {y | ‖lam y‖ < ‖lam c‖ * (p : ℝ) ^ (-(s : ℤ))}) :=
    ⟨by simp [N.one_mem], by show ‖lam z‖ < _; rw [h0, norm_zero]; exact hpos⟩
  obtain ⟨y, ⟨hy1, hy2⟩, k, rfl⟩ := mem_closure_iff.1 hz _ ho hzo
  simp only [Set.mem_ofPred_eq] at hy1 hy2
  rw [z0_zpow p hl, norm_mul, mul_comm] at hy2
  have hk : ‖(k : ℤ_[p])‖ ≤ (p : ℝ) ^ (-(s : ℤ)) := (lt_of_mul_lt_mul_left hy2 (norm_nonneg _)).le
  rw [PadicInt.norm_int_le_pow_iff_dvd] at hk
  obtain ⟨j, rfl⟩ := hk
  have hcN : c ^ ((p : ℤ) ^ s * j) ∈ N := by
    rw [zpow_mul]
    apply N.zpow_mem
    have := N.pow_index_mem c
    rw [hs] at this
    exact_mod_cast this
  apply hzN
  have := N.mul_mem hcN (N.inv_mem hy1)
  simpa using this

theorem z0_prop (hP : ProP p F) {lam l : F → ℤ_[p]} (hlam : IsHom p ⊤ lam) (hl : IsHom p ⊤ l)
    {c d : F} (hc : lam c ≠ 0) (hd : d ∈ Cyc c) (hd1 : d ≠ 1) (h0 : l d = 0) : l c = 0 := by
  have h1 := z0_ker p (z0_lin p hl hlam (lam c) (-(l c))) (c := c) (by ring) hd
  simp only [h0, mul_zero, zero_add] at h1
  rcases mul_eq_zero.1 h1 with h | h
  · exact neg_eq_zero.1 h
  · exact absurd (z0_inj p hP hlam hc hd h) hd1
end

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] {n : ℕ} {α β : Fin 0 → F}
  {x : Fin n → F}

theorem sum_hom_cusps_eq_zero (hM : MarkSys p α β x) {A : Type} [AddCommGroup A] (ψ : F →* Multiplicative A) :
    ∑ c, Multiplicative.toAdd (ψ (x c)) = 0 := by
  have h := congrArg ψ hM.2.2.1
  rw [AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspWeights.map_rel₂, map_one] at h
  simp only [rel, List.ofFn_zero, List.prod_nil, one_mul, List.prod_ofFn] at h
  have h2 := congrArg Multiplicative.toAdd h
  rwa [toAdd_prod, toAdd_one] at h2

theorem z0_sum (hM : MarkSys p α β x) {l : F → ℤ_[p]} (hl : IsHom p ⊤ l) : ∑ c, l (x c) = 0 :=
  sum_hom_cusps_eq_zero p hM (z0_L p hl)

theorem z0_uniq (hM : MarkSys p α β x) {P : Type} [Group P] [Finite P] (hP : IsPGroup p P)
    {t t' : F →* P} (ht : IsLocallyConstant t) (ht' : IsLocallyConstant t')
    (h : ∀ c, t (x c) = t' (x c)) : t = t' := by
  obtain ⟨u, -, hu⟩ := hM.2.2.2 P hP (fun i => t (α i)) (fun i => t (β i)) (fun c => t (x c))
    (by rw [← AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspWeights.map_rel₂, hM.2.2.1, map_one])
  rw [hu t ⟨ht, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩,
    hu t' ⟨ht', fun i => i.elim0, fun i => i.elim0, fun c => (h c).symm⟩]

def z0_e (x : Fin n → F) (b0 : Fin n) : {b // b ≠ b0} → (⊤ : Subgroup F) := fun b => ⟨x b, trivial⟩

theorem z0_gen (hM : MarkSys p α β x) (b0 : Fin n) : isAbelianPPowerBasis p ⊤ (z0_e x b0) := by
  classical
  intro m a
  obtain ⟨ψ, hψ, hx⟩ := AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspWeights.exists_character_cusp_values p hM m
    (fun c => if h : c = b0 then -∑ b, a b else a ⟨c, h⟩) (by
      rw [Fintype.sum_eq_add_sum_subtype_ne _ b0, dif_pos rfl]
      have : ∀ i : {i // i ≠ b0}, (if h : (i : Fin n) = b0 then -∑ b, a b else a ⟨i, h⟩) = a i :=
        fun i => dif_neg i.2
      simp only [this]; ring)
  refine ⟨ψ.comp (⊤ : Subgroup F).subtype, ⟨hψ.comp_continuous continuous_subtype_val,
    fun i => ?_⟩, fun t' ⟨ht', hx'⟩ => ?_⟩
  · show ψ (x i) = _
    rw [hx, dif_neg i.2]
  · let ψ' : F →* Multiplicative (ZMod (p ^ m)) := t'.comp Subgroup.topEquiv.symm.toMonoidHom
    have hψ' : IsLocallyConstant ψ' :=
      ht'.comp_continuous (Continuous.subtype_mk continuous_id _)
    have hne : ∀ i : {b // b ≠ b0}, ψ' (x i) = ψ (x i) := fun i => by
      rw [hx, dif_neg i.2]; exact hx' i
    have s1 := sum_hom_cusps_eq_zero p hM ψ'
    have s2 := sum_hom_cusps_eq_zero p hM ψ
    rw [Fintype.sum_eq_add_sum_subtype_ne _ b0] at s1 s2
    simp only [hne] at s1
    have hb0 : ψ' (x b0) = ψ (x b0) := by
      apply Multiplicative.toAdd.injective
      linear_combination s1 - s2
    have := z0_uniq p hM (isPGroup_multiplicative_zmod_pow₃ p m) hψ' hψ (fun c => by
      by_cases h : c = b0
      · rw [h, hb0]
      · exact hne ⟨c, h⟩)
    ext z
    have h2 := DFunLike.congr_fun this (z : F)
    exact congrArg _ h2

theorem z0_ext (hM : MarkSys p α β x) {l l' : F → ℤ_[p]} (hl : IsHom p ⊤ l) (hl' : IsHom p ⊤ l')
    (h : ∀ c, l (x c) = l' (x c)) (z : F) : l z = l' z :=
  isHom_ext_of_isAbelianPPowerBasis p (z0_gen p hM ⟨0, hM.1⟩) hl hl' (fun i => h i) z trivial

theorem z0_ex (hM : MarkSys p α β x) (v : Fin n → ℤ_[p]) (hv : ∑ c, v c = 0) :
    ∃ l : F → ℤ_[p], IsHom p ⊤ l ∧ ∀ c, l (x c) = v c := by
  classical
  obtain ⟨l, hl, hx⟩ := exists_isHom_of_isAbelianPPowerBasis p (z0_gen p hM ⟨0, hM.1⟩) (fun i => v i)
  have hx' : ∀ i : {b : Fin n // b ≠ ⟨0, hM.1⟩}, l (x i) = v i := hx
  refine ⟨l, hl, fun c => ?_⟩
  by_cases h : c = ⟨0, hM.1⟩
  · have s1 := z0_sum p hM hl
    rw [Fintype.sum_eq_add_sum_subtype_ne _ (⟨0, hM.1⟩ : Fin n)] at s1 hv
    simp only [hx'] at s1
    rw [h]
    linear_combination s1 - hv
  · exact hx' ⟨c, h⟩

theorem z0_cls (hM : MarkSys p α β x) (b0 : Fin n) (c : F) :
    ∃ a : Fin n → ℤ_[p], a b0 = 0 ∧ ∀ l, IsHom p ⊤ l → l c = ∑ b, a b * l (x b) := by
  classical
  obtain ⟨π, -, -, hrep⟩ := exists_dual_homs p (z0_gen p hM b0)
  refine ⟨fun b => if h : b = b0 then 0 else π ⟨b, h⟩ c, dif_pos rfl, fun l hl => ?_⟩
  rw [hrep l hl c trivial, Fintype.sum_eq_add_sum_subtype_ne _ b0]
  dsimp only
  rw [dif_pos rfl, zero_mul, zero_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dif_neg i.2, mul_comm]
  rfl

theorem z0_lift (hM : MarkSys p α β x) {χ : F → ZMod p} (hχ : χ ∈ locallyConstantHomsZMod p F) :
    ∃ l : F → ℤ_[p], IsHom p ⊤ l ∧ ∀ z, χ z = PadicInt.toZMod (l z) := by
  classical
  let X : F →* Multiplicative (ZMod p) :=
    { toFun := fun z => Multiplicative.ofAdd (χ z)
      map_one' := by
        have := hχ.2 1 1
        simp only [mul_one] at this
        have h0 : χ 1 = 0 := by linear_combination -this
        simp [h0]
      map_mul' := fun y y' => by rw [hχ.2, ofAdd_add] }
  have sX : ∑ c, χ (x c) = 0 := sum_hom_cusps_eq_zero p hM X
  set b0 : Fin n := ⟨0, hM.1⟩ with hb0
  obtain ⟨l, hl, hx⟩ := z0_ex p hM
    (fun c => if c = b0 then -∑ b : {b // b ≠ b0}, ((χ (x b)).val : ℤ_[p]) else ((χ (x c)).val : ℤ_[p]))
    (by
      rw [Fintype.sum_eq_add_sum_subtype_ne _ b0, if_pos rfl]
      have : ∀ i : {i // i ≠ b0}, (if (i : Fin n) = b0 then
          -∑ b : {b // b ≠ b0}, ((χ (x b)).val : ℤ_[p]) else ((χ (x i)).val : ℤ_[p])) =
          ((χ (x i)).val : ℤ_[p]) := fun i => if_neg i.2
      simp only [this]; ring)
  refine ⟨l, hl, fun z => ?_⟩
  let Y : F →* Multiplicative (ZMod p) :=
    { toFun := fun z => Multiplicative.ofAdd (PadicInt.toZMod (l z))
      map_one' := by simp [isHom_map_one₂ p hl]
      map_mul' := fun y y' => by rw [hl.2 y trivial y' trivial, map_add, ofAdd_add] }
  have hne : ∀ c, c ≠ b0 → PadicInt.toZMod (l (x c)) = χ (x c) := fun c hc => by
    rw [hx, if_neg hc, map_natCast, ZMod.natCast_zmod_val]
  have sY : ∑ c, PadicInt.toZMod (l (x c)) = 0 := sum_hom_cusps_eq_zero p hM Y
  rw [Fintype.sum_eq_add_sum_subtype_ne _ b0] at sX sY
  have hne' : ∀ i : {i // i ≠ b0}, PadicInt.toZMod (l (x i)) = χ (x i) := fun i => hne i i.2
  simp only [hne'] at sY
  have h0 : PadicInt.toZMod (l (x b0)) = χ (x b0) := by linear_combination sY - sX
  have hPp : IsPGroup p (Multiplicative (ZMod p)) := IsPGroup.of_card (n := 1) (by simp)
  have := z0_uniq p hM hPp (t := X) (t' := Y) (show IsLocallyConstant (Multiplicative.ofAdd ∘ χ) from hχ.1.comp _)
    (show IsLocallyConstant (Multiplicative.ofAdd ∘ fun z => PadicInt.toZMod (l z)) from
      (z0_red p hl).1.comp _) (fun c => by
    show Multiplicative.ofAdd (χ (x c)) = Multiplicative.ofAdd (PadicInt.toZMod (l (x c)))
    by_cases h : c = b0
    · rw [h, h0]
    · rw [hne c h])
  exact Multiplicative.ofAdd.injective (DFunLike.congr_fun this z)
end
end
end AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.GenusZeroStructure
