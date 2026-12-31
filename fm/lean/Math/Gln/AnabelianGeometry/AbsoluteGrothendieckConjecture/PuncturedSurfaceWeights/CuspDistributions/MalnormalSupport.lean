import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CuspGroups.Heis
import Mathlib.Topology.Algebra.ClopenNhdofOne

namespace AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspDistribution
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  [T2Space F] [TotallyDisconnectedSpace F]

theorem kap_desc {X : Type} [TopologicalSpace X] [CompactSpace X] (π : X → F) (hπ : Continuous π)
    (v : X → ℂ_[p]) (hv : IsLocallyConstant v) (hwd : ∀ u u', π u = π u' → v u = v u') :
    ∃ f : LocallyConstant F ℂ_[p], ∀ u, f (π u) = v u := by
  classical
  let S : Set (X × X) := {w | decide (v w.1 = v w.2) = false}
  have hS : IsClosed S := by
    have hg : IsLocallyConstant (fun w : X × X => decide (v w.1 = v w.2)) :=
      (hv.comp_continuous continuous_fst).comp₂ (hv.comp_continuous continuous_snd)
        (fun a b => decide (a = b))
    exact hg.isClosed_fiber false
  let B : Set F := (fun w : X × X => (π w.1)⁻¹ * π w.2) '' S
  have hB : IsClosed B :=
    (hS.isCompact.image ((hπ.comp continuous_fst).inv.mul (hπ.comp continuous_snd))).isClosed
  have h1B : (1 : F) ∉ B := by
    rintro ⟨w, hw, h1⟩
    have h2 : π w.1 = π w.2 := inv_mul_eq_one.1 h1
    simp only [S, Set.mem_ofPred_eq, decide_eq_false_iff_not] at hw
    exact hw (hwd _ _ h2)
  obtain ⟨H, hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hB.isOpen_compl h1B
  let N : Subgroup F := H.toSubgroup
  have hNo : IsOpen (N : Set F) := H.isOpen'
  have key : ∀ u u', (π u)⁻¹ * π u' ∈ N → v u = v u' := by
    intro u u' hm
    by_contra hne
    exact hH hm ⟨(u, u'), by simp [S, hne], rfl⟩
  let fz : F → ℂ_[p] := fun z => if hz : ∃ u, z⁻¹ * π u ∈ N then v hz.choose else 0
  have hfz : ∀ z u, z⁻¹ * π u ∈ N → fz z = v u := by
    intro z u hu
    have hz : ∃ u, z⁻¹ * π u ∈ N := ⟨u, hu⟩
    simp only [fz, dif_pos hz]
    apply key
    have e1 : (π hz.choose)⁻¹ * π u = (z⁻¹ * π hz.choose)⁻¹ * (z⁻¹ * π u) := by group
    rw [e1]
    exact N.mul_mem (N.inv_mem hz.choose_spec) hu
  have hloc : IsLocallyConstant fz := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro z
    have hU : IsOpen {y : F | z⁻¹ * y ∈ N} := hNo.preimage (continuous_const.mul continuous_id)
    have hzU : z ∈ {y : F | z⁻¹ * y ∈ N} := by
      show z⁻¹ * z ∈ N
      rw [inv_mul_cancel]; exact N.one_mem
    filter_upwards [hU.mem_nhds hzU] with y hy
    have hy' : z⁻¹ * y ∈ N := hy
    by_cases hz : ∃ u, z⁻¹ * π u ∈ N
    · obtain ⟨u, hu⟩ := hz
      have hyu : y⁻¹ * π u ∈ N := by
        have e1 : y⁻¹ * π u = (z⁻¹ * y)⁻¹ * (z⁻¹ * π u) := by group
        rw [e1]
        exact N.mul_mem (N.inv_mem hy') hu
      rw [hfz z u hu, hfz y u hyu]
    · have hy2 : ¬ ∃ u, y⁻¹ * π u ∈ N := by
        rintro ⟨u, hu⟩
        apply hz
        refine ⟨u, ?_⟩
        have e1 : z⁻¹ * π u = (z⁻¹ * y) * (y⁻¹ * π u) := by group
        rw [e1]
        exact N.mul_mem hy' hu
      simp only [fz, dif_neg hz, dif_neg hy2]
  refine ⟨⟨fz, hloc⟩, fun u => ?_⟩
  show fz (π u) = v u
  apply hfz
  rw [inv_mul_cancel]
  exact N.one_mem

theorem kap_range (e : Multiplicative ℤ_[p] →* F) (he : Continuous e) (y : F) :
    y ∈ Cyc (e (Multiplicative.ofAdd 1)) ↔ ∃ a : ℤ_[p], e (Multiplicative.ofAdd a) = y := by
  constructor
  · intro hy
    have hK : IsClosed (Set.range fun a : ℤ_[p] => e (Multiplicative.ofAdd a)) :=
      (isCompact_range (he.comp continuous_ofAdd)).isClosed
    have hsub : ((Subgroup.zpowers (e (Multiplicative.ofAdd 1)) : Subgroup F) : Set F) ⊆
        Set.range fun a : ℤ_[p] => e (Multiplicative.ofAdd a) := by
      intro z hz
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
      refine ⟨(k : ℤ_[p]), ?_⟩
      have hk : Multiplicative.ofAdd (k : ℤ_[p]) = Multiplicative.ofAdd (1 : ℤ_[p]) ^ k := by
        rw [← ofAdd_zsmul, zsmul_one]
      show e (Multiplicative.ofAdd (k : ℤ_[p])) = _
      rw [hk, map_zpow]
    have hy' : y ∈ closure ((Subgroup.zpowers (e (Multiplicative.ofAdd 1)) : Subgroup F) : Set F) := by
      rw [← Subgroup.topologicalClosure_coe]; exact hy
    exact (hK.closure_subset_iff.mpr hsub) hy'
  · rintro ⟨a, rfl⟩
    exact AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.padicInt_hom_mem_cyc p e he _

theorem kap_cusp {n : ℕ} (x : Fin n → F) (e : Fin n → Multiplicative ℤ_[p] →* F)
    (hec : ∀ c, Continuous (e c)) (he1 : ∀ c, e c (Multiplicative.ofAdd 1) = x c) {d : F}
    (hd : d ∈ Cusp x) : ∃ c s a, d = s * e c (Multiplicative.ofAdd a) * s⁻¹ := by
  obtain ⟨c, t, hdt⟩ := hd
  let φ : F →* F :=
    { toFun := fun y => t * y * t⁻¹
      map_one' := by group
      map_mul' := by intro a b; group }
  have hφ : Continuous φ := by
    show Continuous fun y => t * y * t⁻¹
    exact (continuous_const.mul continuous_id).mul continuous_const
  have hmap := AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.grp_cyc_map φ hφ (x c)
  have hφx : φ (x c) = t * x c * t⁻¹ := rfl
  rw [← hφx, hmap] at hdt
  obtain ⟨y, hy, rfl⟩ := Subgroup.mem_map.1 hdt
  rw [← he1 c] at hy
  obtain ⟨a, rfl⟩ := (kap_range p (e c) (hec c) y).1 hy
  exact ⟨c, t, a, rfl⟩

theorem kap_wd {n : ℕ} (x : Fin n → F) (e : Fin n → Multiplicative ℤ_[p] →* F)
    (hec : ∀ c, Continuous (e c)) (he1 : ∀ c, e c (Multiplicative.ofAdd 1) = x c)
    (hinj : ∀ c, Function.Injective (e c))
    (hmal : ∀ c c' (s z : F), z ≠ 1 → z ∈ Cyc (x c) → s * z * s⁻¹ ∈ Cyc (x c') →
      c = c' ∧ s ∈ Cyc (x c))
    (c c' : Fin n) (s s' : F) (a a' : ℤ_[p])
    (h : s * e c (Multiplicative.ofAdd a) * s⁻¹ = s' * e c' (Multiplicative.ofAdd a') * s'⁻¹) :
    (c = c' ∧ a = a') ∨ (a = 0 ∧ a' = 0) := by
  have hz2 : e c' (Multiplicative.ofAdd a') =
      (s'⁻¹ * s) * e c (Multiplicative.ofAdd a) * (s'⁻¹ * s)⁻¹ := by
    have e1 : e c' (Multiplicative.ofAdd a') =
        s'⁻¹ * (s' * e c' (Multiplicative.ofAdd a') * s'⁻¹) * s' := by group
    rw [e1, ← h]; group
  have hzero : ∀ c0 (b : ℤ_[p]), e c0 (Multiplicative.ofAdd b) = 1 → b = 0 := by
    intro c0 b hb
    exact ofAdd_eq_one.1 (hinj c0 (hb.trans (map_one _).symm))
  by_cases hz : e c (Multiplicative.ofAdd a) = 1
  · right
    refine ⟨hzero c a hz, hzero c' a' ?_⟩
    rw [hz2, hz]; group
  · left
    have hzC : e c (Multiplicative.ofAdd a) ∈ Cyc (x c) := by
      rw [← he1 c]; exact (kap_range p (e c) (hec c) _).2 ⟨a, rfl⟩
    have hz2C : (s'⁻¹ * s) * e c (Multiplicative.ofAdd a) * (s'⁻¹ * s)⁻¹ ∈ Cyc (x c') := by
      rw [← hz2, ← he1 c']; exact (kap_range p (e c') (hec c') _).2 ⟨a', rfl⟩
    obtain ⟨rfl, ht⟩ := hmal c c' _ _ hz hzC hz2C
    refine ⟨rfl, ?_⟩
    have hcomm := AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.grp_cyc_comm ht hzC
    have e2 : e c (Multiplicative.ofAdd a') = e c (Multiplicative.ofAdd a) := by
      rw [hz2, hcomm, mul_inv_cancel_right]
    exact (Multiplicative.ofAdd.injective (hinj c e2)).symm

theorem kap_ext {n : ℕ} (x : Fin n → F) (e : Fin n → Multiplicative ℤ_[p] →* F)
    (hec : ∀ c, Continuous (e c)) (he1 : ∀ c, e c (Multiplicative.ofAdd 1) = x c)
    (hinj : ∀ c, Function.Injective (e c))
    (hmal : ∀ c c' (s z : F), z ≠ 1 → z ∈ Cyc (x c) → s * z * s⁻¹ ∈ Cyc (x c') →
      c = c' ∧ s ∈ Cyc (x c))
    (c : Fin n) (h : LocallyConstant ℤ_[p] ℂ_[p]) :
    ∃ f : LocallyConstant F ℂ_[p], ∀ c' s a, f (s * e c' (Multiplicative.ofAdd a) * s⁻¹) =
      if c' = c then h a - h 0 else 0 := by
  classical
  let π : Fin n × F × ℤ_[p] → F := fun w => w.2.1 * e w.1 (Multiplicative.ofAdd w.2.2) * w.2.1⁻¹
  have hπ : Continuous π := by
    refine continuous_prod_of_discrete_left.mpr (fun c' => ?_)
    show Continuous fun q : F × ℤ_[p] => q.1 * e c' (Multiplicative.ofAdd q.2) * q.1⁻¹
    exact (continuous_fst.mul ((hec c').comp (continuous_ofAdd.comp continuous_snd))).mul
      continuous_fst.inv
  let v : Fin n × F × ℤ_[p] → ℂ_[p] := fun w => if w.1 = c then h w.2.2 - h 0 else 0
  have hv : IsLocallyConstant v := by
    have h1 : IsLocallyConstant (fun w : Fin n × F × ℤ_[p] => w.1) :=
      (IsLocallyConstant.of_discrete (fun c' : Fin n => c')).comp_continuous continuous_fst
    have h2 : IsLocallyConstant (fun w : Fin n × F × ℤ_[p] => h w.2.2) :=
      h.isLocallyConstant.comp_continuous (continuous_snd.comp continuous_snd)
    exact h1.comp₂ h2 (fun c' y => if c' = c then y - h 0 else 0)
  obtain ⟨f, hf⟩ := kap_desc p π hπ v hv (by
    rintro ⟨c1, s1, a1⟩ ⟨c2, s2, a2⟩ heq
    rcases kap_wd p x e hec he1 hinj hmal c1 c2 s1 s2 a1 a2 heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · simp [v])
  exact ⟨f, fun c' s a => hf (c', s, a)⟩

theorem kap_gen {n : ℕ} (x : Fin n → F) (e : Fin n → Multiplicative ℤ_[p] →* F)
    (hec : ∀ c, Continuous (e c)) (he1 : ∀ c, e c (Multiplicative.ofAdd 1) = x c)
    (hinj : ∀ c, Function.Injective (e c))
    (hmal : ∀ c c' (s z : F), z ≠ 1 → z ∈ Cyc (x c) → s * z * s⁻¹ ∈ Cyc (x c') →
      c = c' ∧ s ∈ Cyc (x c))
    (Q : Dist p F) (hQ : ∀ f : LocallyConstant F ℂ_[p], (∀ d ∈ Cusp x, f d = 0) → Q f = 0) :
    ∃ κ : Fin n → Dist p ℤ_[p], (∀ c, κ c 1 = 0) ∧ ∀ (f : LocallyConstant F ℂ_[p])
      (h : Fin n → LocallyConstant ℤ_[p] ℂ_[p]), (∀ s z, f (s * z * s⁻¹) = f z) →
      (∀ c a, h c a = f (e c (Multiplicative.ofAdd a))) → Q f = f 1 * Q 1 + ∑ c, κ c (h c) := by
  classical
  choose E hE using fun c h => kap_ext p x e hec he1 hinj hmal c h
  have hvan : ∀ f : LocallyConstant F ℂ_[p],
      (∀ c' s a, f (s * e c' (Multiplicative.ofAdd a) * s⁻¹) = 0) → Q f = 0 := by
    intro f hf
    apply hQ
    intro d hd
    obtain ⟨c', s, a, rfl⟩ := kap_cusp p x e hec he1 hd
    exact hf c' s a
  let κ : Fin n → Dist p ℤ_[p] := fun c =>
    { toFun := fun h => Q (E c h)
      map_add' := by
        intro h1 h2
        have h3 := hvan (E c (h1 + h2) - E c h1 - E c h2) (by
          intro c' s a
          simp only [LocallyConstant.sub_apply, hE, LocallyConstant.add_apply]
          by_cases hc : c' = c
          · simp only [hc, if_true]; ring
          · simp only [hc, if_false]; ring)
        rw [map_sub, map_sub] at h3
        linear_combination h3
      map_smul' := by
        intro r h1
        have h3 := hvan (E c (r • h1) - r • E c h1) (by
          intro c' s a
          simp only [LocallyConstant.sub_apply, LocallyConstant.smul_apply, hE, smul_eq_mul]
          by_cases hc : c' = c
          · simp only [hc, if_true]; ring
          · simp only [hc, if_false]; ring)
        rw [map_sub, map_smul] at h3
        simp only [RingHom.id_apply, smul_eq_mul] at h3 ⊢
        linear_combination h3 }
  have hκ : ∀ c h, κ c h = Q (E c h) := fun _ _ => rfl
  refine ⟨κ, fun c => ?_, ?_⟩
  · rw [hκ]
    apply hvan
    intro c' s a
    rw [hE]
    simp
  · intro f h hf hh
    have h0 : ∀ c, h c 0 = f 1 := by
      intro c
      rw [hh, ofAdd_zero, map_one]
    have hsum : ∀ d, (∑ c, E c (h c) : LocallyConstant F ℂ_[p]) d = ∑ c, E c (h c) d := by
      intro d
      have := map_sum (LocallyConstant.coeFnAddMonoidHom (X := F) (Y := ℂ_[p]))
        (fun c => E c (h c)) Finset.univ
      simpa using congrFun this d
    have h3 := hvan (f - f 1 • 1 - ∑ c, E c (h c)) (by
      intro c' s a
      rw [LocallyConstant.sub_apply, LocallyConstant.sub_apply, hsum, LocallyConstant.smul_apply]
      simp only [hE, hf, Finset.sum_ite_eq, Finset.mem_univ, if_true, LocallyConstant.one_apply,
        smul_eq_mul, mul_one, h0, hh]
      ring)
    rw [map_sub, map_sub, map_smul, map_sum] at h3
    simp only [hκ, smul_eq_mul] at h3 ⊢
    linear_combination h3

end
end
end AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspDistribution
