import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CuspGroups.Malnormality
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.IntermediateStatements

namespace AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights

noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  [T2Space F] [TotallyDisconnectedSpace F]
variable {g n : ℕ} {α β : Fin g → F} {x : Fin n → F}

@[ext] structure cuspGroupsDef1 where
  a : ZMod (p ^ 2)
  b : ZMod (p ^ 2)
  c : ZMod (p ^ 2)

instance cuspGroupsInstance3 : Mul (cuspGroupsDef1 p) := ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.c + y.c + x.a * y.b⟩⟩

instance cuspGroupsInstance4 : One (cuspGroupsDef1 p) := ⟨⟨0, 0, 0⟩⟩

instance cuspGroupsInstance2 : Inv (cuspGroupsDef1 p) := ⟨fun x => ⟨-x.a, -x.b, -x.c + x.a * x.b⟩⟩

theorem cuspGroups_lemma7 (x y : cuspGroupsDef1 p) : x * y = ⟨x.a + y.a, x.b + y.b, x.c + y.c + x.a * y.b⟩ := rfl

instance cuspGroupsInstance1 : Group (cuspGroupsDef1 p) :=
  Group.ofLeftAxioms
    (fun x y z => by simp only [cuspGroups_lemma7]; ext <;> dsimp only <;> ring)
    (fun x => by
      show (⟨0 + x.a, 0 + x.b, 0 + x.c + 0 * x.b⟩ : cuspGroupsDef1 p) = x
      ext <;> dsimp only <;> ring)
    (fun x => by
      show (⟨-x.a + x.a, -x.b + x.b, -x.c + x.a * x.b + x.c + -x.a * x.b⟩ : cuspGroupsDef1 p) = ⟨0, 0, 0⟩
      ext <;> dsimp only <;> ring)

def cuspGroupsDef2 : cuspGroupsDef1 p ≃ ZMod (p ^ 2) × ZMod (p ^ 2) × ZMod (p ^ 2) where
  toFun x := (x.a, x.b, x.c)
  invFun q := ⟨q.1, q.2.1, q.2.2⟩
  left_inv x := rfl
  right_inv q := rfl

theorem cuspGroups_lemma8 (x y : cuspGroupsDef1 p) : x * y = ⟨x.a + y.a, x.b + y.b, x.c + y.c + x.a * y.b⟩ := rfl

theorem cm_one_atEveryPrime : (1 : cuspGroupsDef1 p) = ⟨0, 0, 0⟩ := rfl

theorem cuspGroups_lemma5 (x : cuspGroupsDef1 p) : x⁻¹ = ⟨-x.a, -x.b, -x.c + x.a * x.b⟩ := rfl

theorem cuspGroups_lemma1 : Nat.card (cuspGroupsDef1 p) = p ^ 6 := by
  rw [Nat.card_congr (cuspGroupsDef2 p), Nat.card_prod, Nat.card_prod, Nat.card_zmod]
  ring

theorem cuspGroups_lemma3 : Finite (cuspGroupsDef1 p) := by
  have h := cuspGroups_lemma1 p
  have hp := (Fact.out : p.Prime).pos
  exact Nat.finite_of_card_ne_zero (by rw [h]; positivity)

theorem cuspGroups_lemma9 : IsPGroup p (cuspGroupsDef1 p) :=
  IsPGroup.of_card (cuspGroups_lemma1 p)

theorem cuspGroups_lemma10 (y : cuspGroupsDef1 p) (k : ℕ) :
    y ^ k = ⟨k * y.a, k * y.b, k * y.c + (k.choose 2 : ℕ) * (y.a * y.b)⟩ := by
  induction k with
  | zero => ext <;> simp [cm_one_atEveryPrime]
  | succ k ih =>
    rw [pow_succ, ih, cuspGroups_lemma8, Nat.choose_succ_succ']
    ext <;> simp <;> push_cast <;> ring

theorem cuspGroups_lemma2 :
    (⟨1, 0, 0⟩ : cuspGroupsDef1 p) * ⟨0, 1, 0⟩ * (⟨1, 0, 0⟩ : cuspGroupsDef1 p)⁻¹ * (⟨0, 1, 0⟩ : cuspGroupsDef1 p)⁻¹ =
      ⟨0, 0, 1⟩ := by
  simp only [cuspGroups_lemma8, cuspGroups_lemma5]
  ext <;> simp

theorem cuspGroups_lemma6 (hP : ProP p F) {P : Type} [Group P] (T : F →* P)
    {x : F} (hx : ∀ y : P, T x ≠ y ^ p) : MaxCyc x := by
  have hx1 : x ≠ 1 := by rintro rfl; exact hx 1 (by simp)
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
    apply hx (T (e (Multiplicative.ofAdd v)))
    have hu' : u = (Multiplicative.ofAdd v) ^ p := by
      rw [← ofAdd_toAdd u, hv, ← ofAdd_nsmul, nsmul_eq_mul]
    rw [← hu, hu', map_pow, map_pow]

theorem cuspGroups_lemma4 (hM : MarkSys p α β x) (hg : 1 ≤ g) (c' : Fin n) :
    ∃ T : F →* cuspGroupsDef1 p, IsLocallyConstant T ∧ T (x c') = ⟨0, 0, -1⟩ ∧
      ∀ j, j ≠ c' → T (x j) = 1 := by
  haveI := cuspGroups_lemma3 p
  let j0 : Fin g := ⟨0, hg⟩
  let a : Fin g → cuspGroupsDef1 p := fun j => if j = j0 then ⟨1, 0, 0⟩ else 1
  let b : Fin g → cuspGroupsDef1 p := fun j => if j = j0 then ⟨0, 1, 0⟩ else 1
  let ξ : Fin n → cuspGroupsDef1 p := fun j => if j = c' then ⟨0, 0, -1⟩ else 1
  have h1 : (List.ofFn fun i => a i * b i * (a i)⁻¹ * (b i)⁻¹).prod = ⟨0, 0, 1⟩ := by
    rw [grp_list_single _ j0]
    · simp only [a, b, if_pos rfl]; exact cuspGroups_lemma2 p
    · intro j hj; simp [a, b, if_neg hj]
  have h2 : (List.ofFn ξ).prod = ⟨0, 0, -1⟩ := by
    rw [grp_list_single _ c']
    · simp [ξ]
    · intro j hj; simp [ξ, if_neg hj]
  have hrel : rel a b ξ = 1 := by
    simp only [rel]
    rw [h1, h2, cuspGroups_lemma8, cm_one_atEveryPrime]
    ext <;> simp
  obtain ⟨T, ⟨hT, -, -, hTx⟩, -⟩ := hM.2.2.2 (cuspGroupsDef1 p) (cuspGroups_lemma9 p) _ _ _ hrel
  refine ⟨T, hT, by rw [hTx]; simp [ξ], fun j hj => by rw [hTx]; simp [ξ, if_neg hj]⟩

theorem grp_cusp_max_atEveryPrime (hp : 2 ≤ p) (hP : ProP p F) (hM : MarkSys p α β x) (c : Fin n) :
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
  · obtain ⟨T, -, hTc, -⟩ := cuspGroups_lemma4 p hM (by omega) c
    refine cuspGroups_lemma6 p hP T fun y e => ?_
    rw [hTc, cuspGroups_lemma10] at e
    let π := ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p)
    have e1 : (0 : ZMod (p ^ 2)) = p * y.a := congrArg cuspGroupsDef1.a e
    have e2 := congrArg π (show (-1 : ZMod (p ^ 2)) = p * y.c + (p.choose 2 : ℕ) * (y.a * y.b) from congrArg cuspGroupsDef1.c e)
    have e3 : π y.a = 0 := by
      obtain ⟨z, hz⟩ := ZMod.intCast_surjective y.a
      rw [← hz, ← Int.cast_natCast, ← Int.cast_mul, eq_comm, ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow, sq] at e1
      rw [← hz, map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact Int.dvd_of_mul_dvd_mul_left (by exact_mod_cast (Fact.out : p.Prime).ne_zero) e1
    rw [map_neg, map_one, map_add, map_mul, map_mul, map_mul, e3, map_natCast, ZMod.natCast_self] at e2
    simp at e2

theorem not_conjCyc_cusp_of_ne_atEveryPrime (hp : 2 ≤ p) (hM : MarkSys p α β x) (c c' : Fin n) (hcc : c ≠ c') :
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

theorem cusp_malnormal₂_atEveryPrime (hDBL : ExistsSurfaceDouble p) (hp : 2 ≤ p) (hP : ProP p F) (hM : MarkSys p α β x)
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
    grp_max p hPD ⟨_, A, B, hSD⟩ i r hi hr hri (grp_cusp_max_atEveryPrime p hp hP hM c)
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
    apply not_conjCyc_cusp_of_ne_atEveryPrime p hp hM c c' hne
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

theorem cusp_main_of_atEveryPrime (hDBL : ExistsSurfaceDouble p) : CuspPropertiesAtEveryPrime p := by
  intro hp F _ _ _ _ _ _ g n α β x hP hM
  exact ⟨grp_cusp_max_atEveryPrime p hp hP hM, not_conjCyc_cusp_of_ne_atEveryPrime p hp hM,
    fun c c' s z hz hzc hsz => cusp_malnormal₂_atEveryPrime p hDBL hp hP hM c c' s z hz hzc hsz⟩

end

end AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂
