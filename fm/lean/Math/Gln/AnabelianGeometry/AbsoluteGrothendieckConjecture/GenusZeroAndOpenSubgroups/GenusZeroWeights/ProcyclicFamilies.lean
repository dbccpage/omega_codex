import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Main

namespace AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.LaminarFamilyFunctions
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  [T2Space F] [TotallyDisconnectedSpace F] {g n : ℕ} {α β : Fin g → F} {x : Fin n → F}

theorem malnormal_of_maximal_procyclic_family (hP : ProP p F) (hM : MarkSys p α β x) {N : ℕ} (y : Fin N → F)
    (hmax0 : ∀ c, MaxCyc (y c)) (hnc : ∀ c c', c ≠ c' → ¬ ConjCyc (y c) (y c'))
    (c c' : Fin N) (s z : F) (hz : z ≠ 1) (hzc : z ∈ Cyc (y c)) (hsz : s * z * s⁻¹ ∈ Cyc (y c')) :
    c = c' ∧ s ∈ Cyc (y c) := by
  obtain ⟨D, _, _, _, _, _, _, A, B, i, i', r, t, c0, hD, -⟩ := SurfaceGroupDouble.dbl_main p F g n α β x hP hM
  have hPD : ProP p D := hD.1
  have hSD := hD.2.1
  have hi : Continuous i := hD.2.2.1
  have hr : Continuous r := hD.2.2.2.2.1
  have hri : ∀ z, r (i z) = z := hD.2.2.2.2.2.1
  have hmal := AbsoluteGrothendieck.ProcyclicUniformWeights.MalnormalProcyclic.procyclicSubgroupProperties_holds p
  have hMeet := hmal.2.2.2.2.1
  have hSelf := hmal.2.2.2.2.2.1
  have hmax : ∀ c, MaxCyc (i (y c)) := fun c =>
    CuspGroups₂.grp_max p hPD ⟨_, A, B, hSD⟩ i r hi hr hri (hmax0 c)
  have hinj : Function.Injective i := fun a b h => by rw [← hri a, ← hri b, h]
  obtain ⟨w, hw⟩ : ∃ w, w = i (s * z * s⁻¹) := ⟨_, rfl⟩
  have hw1 : w ≠ 1 := by
    intro h
    have h2 : s * z * s⁻¹ = 1 := by
      have := congrArg r h
      rwa [hw, hri, map_one] at this
    apply hz
    calc z = s⁻¹ * (s * z * s⁻¹) * s := by group
      _ = 1 := by rw [h2]; group
  have hw' : w ∈ Cyc (i (y c')) := by rw [hw]; exact CuspGroups₂.grp_map_mem i hi hsz
  have hwc : w ∈ Cyc (i s * i (y c) * (i s)⁻¹) := by
    rw [hw, map_mul, map_mul, map_inv]
    exact AbsoluteGrothendieck.ProcyclicUniformWeights.MalnormalProcyclic.conj_mem_cyc_conj₄ (i s) (CuspGroups₂.grp_map_mem i hi hzc)
  have hcc : c = c' := by
    by_contra hne
    apply hnc c c' hne
    apply CuspGroups₂.grp_conj i r hr hri
    exact ⟨i s, hMeet D _ A B hPD hSD _ _ _ _ (hmax c') (hmax c) hw1 hw' hwc⟩
  subst hcc
  refine ⟨rfl, ?_⟩
  by_contra hsn
  have his : i s ∉ Cyc (i (y c)) := by
    intro h
    rw [CuspGroups₂.grp_cyc_map i hi] at h
    obtain ⟨a, ha, hai⟩ := h
    exact hsn (hinj hai ▸ ha)
  have hbot := hSelf D _ A B hPD hSD _ _ (hmax c) his
  have hmem : w ∈ Cyc (i (y c)) ⊓ Cyc (i s * i (y c) * (i s)⁻¹) := ⟨hw', hwc⟩
  rw [hbot] at hmem
  exact hw1 ((Subgroup.mem_bot).1 hmem)

theorem fin0_hom (hM : MarkSys p α β x) (t : Fin n → ℤ_[p]) (ht : ∑ b, t b = 0) :
    ∃ T : F →* Multiplicative ℤ_[p], Continuous T ∧ ∀ b, T (x b) = Multiplicative.ofAdd (t b) := by
  obtain ⟨T, hT, -, -, hx⟩ := SurfaceGroupDouble.dbl_markLim p α β x hM (Multiplicative ℤ_[p]) (ActionOnDouble.proP_multiplicative_padicInt p)
    (fun _ => 1) (fun _ => 1) (fun b => Multiplicative.ofAdd (t b)) (by
      simp only [rel, List.prod_ofFn, ← ofAdd_sum, ht]
      simp)
  exact ⟨T, hT, hx⟩

theorem fin0_list {l : F → ℤ_[p]} (hl : IsHom p ⊤ l) (L : List F) : l L.prod = (L.map l).sum := by
  induction L with
  | nil => simpa using AbsoluteGrothendieck.SecondMomentDistributions.MM.isHom_map_one₂ p hl
  | cons a L ih =>
    rw [List.prod_cons, hl.2 _ (Subgroup.mem_top _) _ (Subgroup.mem_top _), ih, List.map_cons,
      List.sum_cons]

theorem fin0_sum (hM : MarkSys p α β x) (hg : g = 0) {l : F → ℤ_[p]} (hl : IsHom p ⊤ l) :
    ∑ b, l (x b) = 0 := by
  subst hg
  have h1 := hM.2.2.1
  simp only [rel, List.ofFn_zero, List.prod_nil, one_mul] at h1
  have h2 := fin0_list p hl (List.ofFn x)
  rw [h1, AbsoluteGrothendieck.SecondMomentDistributions.MM.isHom_map_one₂ p hl, List.map_ofFn, List.sum_ofFn] at h2
  exact h2.symm

variable (b0 : Fin n) {N : ℕ} (y : Fin N → F) (J : Fin N → Finset (Fin n)) (u : Fin N → ℤ_[p]ˣ)

theorem exists_isHom_coordinate_eq_ite (hM : MarkSys p α β x)
    (hcl : ∀ c l, IsHom p ⊤ l → l (y c) = (u c : ℤ_[p]) * ∑ b ∈ J c, l (x b))
    (hJ0 : ∀ c, b0 ∉ J c) (i : Fin n) :
    ∃ l, IsHom p (⊤ : Subgroup F) l ∧ ∀ c, l (y c) = if i ∈ J c then (u c : ℤ_[p]) else 0 := by
  classical
  obtain ⟨T, hT, hx⟩ := fin0_hom p hM (Pi.single i 1 - Pi.single b0 1) (by
    simp only [Pi.sub_apply, Finset.sum_sub_distrib, Finset.sum_pi_single', Finset.mem_univ,
      if_true, sub_self])
  refine ⟨_, ActionOnDouble.phi_homOf p T hT, fun c => ?_⟩
  rw [hcl c _ (ActionOnDouble.phi_homOf p T hT)]
  simp only [hx, toAdd_ofAdd, Pi.sub_apply, Finset.sum_sub_distrib, Finset.sum_pi_single',
    if_neg (hJ0 c), sub_zero]
  split_ifs <;> simp

theorem not_conjCyc_of_injective_cusp_sets (hM : MarkSys p α β x)
    (hcl : ∀ c l, IsHom p ⊤ l → l (y c) = (u c : ℤ_[p]) * ∑ b ∈ J c, l (x b))
    (hJ0 : ∀ c, b0 ∉ J c) (hJn : ∀ c, (J c).Nonempty) (hJi : Function.Injective J)
    (c c' : Fin N) (hcc : c ≠ c') : ¬ ConjCyc (y c) (y c') := by
  rintro ⟨t, ht⟩
  have hz : y c' ∈ Cyc (t * y c * t⁻¹) := ht ▸ CuspGroups₂.grp_self (y c')
  have hrat : ∀ l l0, IsHom p (⊤ : Subgroup F) l → IsHom p (⊤ : Subgroup F) l0 →
      l (y c') * l0 (y c) = l0 (y c') * l (y c) := by
    intro l l0 hl hl0
    have := AbsoluteGrothendieck.ProcyclicUniformWeights.MalnormalProcyclic.isHom_proportional_on_cyc p (W := (⊤ : Subgroup F)) isClosed_univ
      (Subgroup.mem_top _) hl hl0 hz
    rwa [ActionOnDouble.phi_conj p hl0, ActionOnDouble.phi_conj p hl] at this
  obtain ⟨i, hi⟩ : ∃ i, ¬ (i ∈ J c ↔ i ∈ J c') := by
    by_contra h
    push Not at h
    exact hcc (hJi (Finset.ext h))
  by_cases hic : i ∈ J c
  · have hic' : i ∉ J c' := fun h => hi ⟨fun _ => h, fun _ => hic⟩
    obtain ⟨i', hi'⟩ := hJn c'
    obtain ⟨l, hl, hlv⟩ := exists_isHom_coordinate_eq_ite p b0 y J u hM hcl hJ0 i'
    obtain ⟨l0, hl0, hl0v⟩ := exists_isHom_coordinate_eq_ite p b0 y J u hM hcl hJ0 i
    have := hrat l l0 hl hl0
    rw [hlv, hl0v, hl0v, if_pos hi', if_pos hic, if_neg hic', zero_mul] at this
    exact (mul_ne_zero (u c').ne_zero (u c).ne_zero) this
  · have hic' : i ∈ J c' := by
      by_contra h
      exact hi ⟨fun h' => absurd h' hic, fun h' => absurd h' h⟩
    obtain ⟨i', hi'⟩ := hJn c
    obtain ⟨l, hl, hlv⟩ := exists_isHom_coordinate_eq_ite p b0 y J u hM hcl hJ0 i
    obtain ⟨l0, hl0, hl0v⟩ := exists_isHom_coordinate_eq_ite p b0 y J u hM hcl hJ0 i'
    have := hrat l l0 hl hl0
    rw [hlv, hl0v, hlv, if_pos hi', if_pos hic', if_neg hic, mul_zero] at this
    exact (mul_ne_zero (u c').ne_zero (u c).ne_zero) this

theorem fin0_inj (hM : MarkSys p α β x)
    (hcl : ∀ c l, IsHom p ⊤ l → l (y c) = (u c : ℤ_[p]) * ∑ b ∈ J c, l (x b))
    (hJ0 : ∀ c, b0 ∉ J c) (hJn : ∀ c, (J c).Nonempty) (c : Fin N)
    (e : Multiplicative ℤ_[p] →* F) (he : Continuous e) (he1 : e (Multiplicative.ofAdd 1) = y c) :
    Function.Injective e := by
  refine (injective_iff_map_eq_one e).2 fun a ha => ?_
  obtain ⟨i, hi⟩ := hJn c
  obtain ⟨l, hl, hlv⟩ := exists_isHom_coordinate_eq_ite p b0 y J u hM hcl hJ0 i
  have h1 := ActionOnDouble.phi_lin p hl e he (Multiplicative.toAdd a)
  rw [ofAdd_toAdd, ha, AbsoluteGrothendieck.SecondMomentDistributions.MM.isHom_map_one₂ p hl, he1, hlv, if_pos hi] at h1
  have h2 := (mul_eq_zero.1 h1.symm).resolve_right (u c).ne_zero
  rw [← ofAdd_toAdd a, h2, ofAdd_zero]

end
end
end AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.LaminarFamilyFunctions
