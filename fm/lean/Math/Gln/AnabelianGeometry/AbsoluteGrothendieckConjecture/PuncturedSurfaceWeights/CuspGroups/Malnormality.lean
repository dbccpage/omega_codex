import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CuspGroups.SectionRetraction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CuspGroups.Heis

namespace AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  [T2Space F] [TotallyDisconnectedSpace F]

theorem grp_max_of_exp (hP : ProP p F) {P : Type} [Group P] (T : F →* P)
    (hexp : ∀ y : P, y ^ p = 1) {x : F} (hx : T x ≠ 1) : MaxCyc x := by
  have hx1 : x ≠ 1 := by rintro rfl; exact hx (map_one T)
  refine ⟨hx1, fun c' hle => ?_⟩
  have hxc : x ∈ Cyc c' := hle (grp_self x)
  obtain ⟨e, hec, he1, hr⟩ := exists_padicInt_hom_range_cyc p hP c'
  obtain ⟨u, hu⟩ := (hr x).1 hxc
  by_cases hunit : IsUnit (Multiplicative.toAdd u)
  · obtain ⟨w', hw'⟩ := hunit.exists_left_inv
    let e2 : Multiplicative ℤ_[p] →* F := e.comp (padicMulHom p (Multiplicative.toAdd u))
    have he2 : Continuous e2 := hec.comp (padicMulHom_cont p _)
    have h1 : e2 (Multiplicative.ofAdd 1) = x := by
      show e (padicMulHom p (Multiplicative.toAdd u) (Multiplicative.ofAdd 1)) = x
      rw [padicMulHom_apply₂, toAdd_ofAdd, mul_one, ofAdd_toAdd, hu]
    have h2 := padicInt_hom_mem_cyc p e2 he2 (Multiplicative.ofAdd w')
    rw [h1] at h2
    have h3 : e2 (Multiplicative.ofAdd w') = c' := by
      show e (padicMulHom p (Multiplicative.toAdd u) (Multiplicative.ofAdd w')) = c'
      rw [padicMulHom_apply₂, toAdd_ofAdd, mul_comm, hw', he1]
    rw [h3] at h2
    exact grp_le_of_mem h2
  · exfalso
    have hn : ‖Multiplicative.toAdd u‖ < 1 := lt_of_le_of_ne (PadicInt.norm_le_one _)
      (fun h => hunit (PadicInt.isUnit_iff.2 h))
    obtain ⟨v, hv⟩ := (PadicInt.norm_lt_one_iff_dvd _).1 hn
    apply hx
    have hu' : u = (Multiplicative.ofAdd v) ^ p := by
      rw [← ofAdd_toAdd u, hv, ← ofAdd_nsmul, nsmul_eq_mul]
    rw [← hu, hu', map_pow, map_pow, hexp]

theorem not_conjCyc_of_hom_eq_one {P : Type} [Group P] (T : F →* P) (hT : IsLocallyConstant T) {x y : F}
    (h1 : T x = 1) (h2 : T y ≠ 1) : ¬ ConjCyc x y := by
  rintro ⟨t, ht⟩
  apply h2
  have hk : IsClosed ((T.ker : Subgroup F) : Set F) := by
    have : ((T.ker : Subgroup F) : Set F) = {z | T z = 1} := by ext; simp
    rw [this]; exact (hT.isClopen_fiber 1).isClosed
  have hle : Cyc (t * x * t⁻¹) ≤ T.ker := by
    apply Subgroup.topologicalClosure_minimal _ _ hk
    rw [Subgroup.zpowers_le, MonoidHom.mem_ker, map_mul, map_mul, map_inv, h1]
    simp
  have hy : y ∈ Cyc (t * x * t⁻¹) := by rw [← ht]; exact grp_self y
  exact (MonoidHom.mem_ker).1 (hle hy)

theorem grp_zmod_exp (y : Multiplicative (ZMod p)) : y ^ p = 1 := by
  rw [← ofAdd_toAdd y, ← ofAdd_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, ofAdd_zero]

theorem grp_zmod_pgroup : IsPGroup p (Multiplicative (ZMod p)) := by
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  exact IsPGroup.of_card (n := 1) (by rw [pow_one]; exact Nat.card_zmod p)

theorem grp_heis_c_ne : (⟨0, 0, -1⟩ : grp_Heis p) ≠ 1 := by
  intro h
  have := congrArg grp_Heis.c h
  rw [grp_heis_one] at this
  exact neg_ne_zero.2 one_ne_zero this

variable {g n : ℕ} {α β : Fin g → F} {x : Fin n → F}

theorem grp_zmod_hom (hM : MarkSys p α β x) (d : Fin n → ZMod p) (hd : ∑ j, d j = 0) :
    ∃ T : F →* Multiplicative (ZMod p), IsLocallyConstant T ∧
      ∀ j, T (x j) = Multiplicative.ofAdd (d j) := by
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hrel : rel (fun _ : Fin g => (1 : Multiplicative (ZMod p))) (fun _ => 1)
      (fun j => Multiplicative.ofAdd (d j)) = 1 := by
    simp only [rel, mul_one, inv_one, List.ofFn_const, List.prod_replicate, one_pow, one_mul]
    rw [List.prod_ofFn, ← ofAdd_sum, hd, ofAdd_zero]
  obtain ⟨T, ⟨hT, -, -, hTx⟩, -⟩ := hM.2.2.2 (Multiplicative (ZMod p)) (grp_zmod_pgroup p) _ _ _ hrel
  exact ⟨T, hT, hTx⟩

theorem grp_heis_hom (hM : MarkSys p α β x) (hg : 1 ≤ g) (c' : Fin n) :
    ∃ T : F →* grp_Heis p, IsLocallyConstant T ∧ T (x c') = ⟨0, 0, -1⟩ ∧
      ∀ j, j ≠ c' → T (x j) = 1 := by
  haveI := grp_heis_finite p
  let j0 : Fin g := ⟨0, hg⟩
  let a : Fin g → grp_Heis p := fun j => if j = j0 then ⟨1, 0, 0⟩ else 1
  let b : Fin g → grp_Heis p := fun j => if j = j0 then ⟨0, 1, 0⟩ else 1
  let ξ : Fin n → grp_Heis p := fun j => if j = c' then ⟨0, 0, -1⟩ else 1
  have h1 : (List.ofFn fun i => a i * b i * (a i)⁻¹ * (b i)⁻¹).prod = ⟨0, 0, 1⟩ := by
    rw [grp_list_single _ j0]
    · simp only [a, b, if_pos rfl]; exact grp_heis_comm p
    · intro j hj; simp [a, b, if_neg hj]
  have h2 : (List.ofFn ξ).prod = ⟨0, 0, -1⟩ := by
    rw [grp_list_single _ c']
    · simp [ξ]
    · intro j hj; simp [ξ, if_neg hj]
  have hrel : rel a b ξ = 1 := by
    simp only [rel]
    rw [h1, h2, grp_heis_mul, grp_heis_one]
    ext <;> simp
  obtain ⟨T, ⟨hT, -, -, hTx⟩, -⟩ := hM.2.2.2 (grp_Heis p) (grp_heis_pgroup p) _ _ _ hrel
  refine ⟨T, hT, by rw [hTx]; simp [ξ], fun j hj => by rw [hTx]; simp [ξ, if_neg hj]⟩

theorem grp_cusp_max (hp : p ≠ 2) (hP : ProP p F) (hM : MarkSys p α β x) (c : Fin n) :
    MaxCyc (x c) := by
  have hn1 := hM.1
  have h3 := hM.2.1
  by_cases hn : 2 ≤ n
  · obtain ⟨c'', hc''⟩ : ∃ c'' : Fin n, c'' ≠ c := by
      by_contra h
      push Not at h
      have : Fintype.card (Fin n) ≤ 1 := Fintype.card_le_one_iff.2 (fun a b => (h a).trans (h b).symm)
      simp at this; omega
    obtain ⟨T, -, hTx⟩ := grp_zmod_hom p hM (fun j => (if j = c then 1 else 0) - (if j = c'' then 1 else 0))
      (by simp [Finset.sum_sub_distrib])
    refine grp_max_of_exp p hP T (grp_zmod_exp p) ?_
    rw [hTx]
    simp [Ne.symm hc'']
  · obtain ⟨T, -, hTc, -⟩ := grp_heis_hom p hM (by omega) c
    exact grp_max_of_exp p hP T (grp_heis_exp p hp) (by rw [hTc]; exact grp_heis_c_ne p)

theorem not_conjCyc_cusp_of_ne (hp : p ≠ 2) (hM : MarkSys p α β x) (c c' : Fin n) (hcc : c ≠ c') :
    ¬ ConjCyc (x c) (x c') := by
  have h3 := hM.2.1
  by_cases hn : 3 ≤ n
  · obtain ⟨c'', h1, h2⟩ : ∃ c'' : Fin n, c'' ≠ c ∧ c'' ≠ c' := by
      by_contra h
      push Not at h
      have hsub : (Finset.univ : Finset (Fin n)) ⊆ {c, c'} := by
        intro j _
        by_cases hj : j = c
        · simp [hj]
        · simp [h j hj]
      have := Finset.card_le_card hsub
      simp only [Finset.card_univ, Fintype.card_fin] at this
      have := this.trans Finset.card_le_two
      omega
    obtain ⟨T, hT, hTx⟩ := grp_zmod_hom p hM (fun j => (if j = c' then 1 else 0) - (if j = c'' then 1 else 0))
      (by simp [Finset.sum_sub_distrib])
    refine not_conjCyc_of_hom_eq_one T hT ?_ ?_
    · rw [hTx]; simp [hcc, Ne.symm h1]
    · rw [hTx]; simp [Ne.symm h2]
  · have hn2 : n = 2 := by
      have : 2 ≤ n := by
        by_contra h
        have : n ≤ 1 := by omega
        exact hcc (Fin.ext (by omega))
      omega
    obtain ⟨T, hT, hTc, hTo⟩ := grp_heis_hom p hM (by omega) c'
    exact not_conjCyc_of_hom_eq_one T hT (hTo c hcc) (by rw [hTc]; exact grp_heis_c_ne p)

theorem cusp_malnormal₂ (hDBL : ExistsSurfaceDouble p) (hp : p ≠ 2) (hP : ProP p F) (hM : MarkSys p α β x)
    (c c' : Fin n) (s z : F) (hz : z ≠ 1) (hzc : z ∈ Cyc (x c)) (hsz : s * z * s⁻¹ ∈ Cyc (x c')) :
    c = c' ∧ s ∈ Cyc (x c) := by
  obtain ⟨D, _, _, _, _, _, _, A, B, i, i', r, t, c0, hD, -⟩ := hDBL F g n α β x hP hM
  have hPD : ProP p D := hD.1
  have hSD := hD.2.1
  have hi : Continuous i := hD.2.2.1
  have hr : Continuous r := hD.2.2.2.2.1
  have hri : ∀ z, r (i z) = z := hD.2.2.2.2.2.1
  have hmal := AbsoluteGrothendieck.ProcyclicUniformWeights.MalnormalProcyclic.procyclicSubgroupProperties_holds p
  have hMeet := hmal.2.2.2.2.1
  have hSelf := hmal.2.2.2.2.2.1
  have hmax : ∀ c, MaxCyc (i (x c)) := fun c =>
    grp_max p hPD ⟨_, A, B, hSD⟩ i r hi hr hri (grp_cusp_max p hp hP hM c)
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
  have hw' : w ∈ Cyc (i (x c')) := by rw [hw]; exact grp_map_mem i hi hsz
  have hwc : w ∈ Cyc (i s * i (x c) * (i s)⁻¹) := by
    rw [hw, map_mul, map_mul, map_inv]
    exact AbsoluteGrothendieck.ProcyclicUniformWeights.MalnormalProcyclic.conj_mem_cyc_conj₄ (i s) (grp_map_mem i hi hzc)
  have hcc : c = c' := by
    by_contra hne
    apply not_conjCyc_cusp_of_ne p hp hM c c' hne
    apply grp_conj i r hr hri
    exact ⟨i s, hMeet D _ A B hPD hSD _ _ _ _ (hmax c') (hmax c) hw1 hw' hwc⟩
  subst hcc
  refine ⟨rfl, ?_⟩
  by_contra hsn
  have his : i s ∉ Cyc (i (x c)) := by
    intro h
    rw [grp_cyc_map i hi] at h
    obtain ⟨a, ha, hai⟩ := h
    exact hsn (hinj hai ▸ ha)
  have hbot := hSelf D _ A B hPD hSD _ _ (hmax c) his
  have hmem : w ∈ Cyc (i (x c)) ⊓ Cyc (i s * i (x c) * (i s)⁻¹) := ⟨hw', hwc⟩
  rw [hbot] at hmem
  exact hw1 ((Subgroup.mem_bot).1 hmem)
end

theorem cusp_main_of (hDBL : ExistsSurfaceDouble p) : CuspProperties p := by
  intro hp F _ _ _ _ _ _ g n α β x hP hM
  exact ⟨grp_cusp_max p hp hP hM, not_conjCyc_cusp_of_ne p hp hM,
    fun c c' s z hz hzc hsz => cusp_malnormal₂ p hDBL hp hP hM c c' s z hz hzc hsz⟩

end
end AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂
