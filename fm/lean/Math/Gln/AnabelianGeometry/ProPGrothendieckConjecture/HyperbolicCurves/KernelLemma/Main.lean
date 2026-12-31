import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.UnramifiedMap
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.BoundedFunctions

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower ProPGrothendieck.SurfaceActionLimitTower.J
open scoped Pointwise Matrix
theorem d1_top {k E I : Type} [Field k] [AddCommGroup E] [Module k E] [Nonempty I] (S : I → Submodule k E) (d : ∀ i j, ∃ m, S i ≤ S m ∧ S j ≤ S m)
    (h : ∀ i (v : Fin 3 → S i), ¬ LinearIndependent k v) : ∃ N, ∀ i, S i ≤ S N := by
  have r : ∀ i, Module.rank k (S i) < (3 : ℕ) := fun i => not_le.1 fun a => by
    obtain ⟨v, hv⟩ := Module.le_rank_iff.1 a
    exact h i v hv
  have f : ∀ i, Module.Finite k (S i) := fun i => Module.rank_lt_aleph0_iff.1 ((r i).trans (Cardinal.natCast_lt_aleph0))
  have b : BddAbove (Set.range fun i => Module.finrank k (S i)) := ⟨3, by
    rintro _ ⟨i, rfl⟩
    exact Module.finrank_le_of_rank_le (r i).le⟩
  obtain ⟨N, hN⟩ := Nat.sSup_mem (Set.range_nonempty _) b
  refine ⟨N, fun i => ?_⟩
  obtain ⟨m, m1, m2⟩ := d i N
  have : S N = S m := Submodule.eq_of_le_of_finrank_le m2 (by rw [show Module.finrank k (S N) = _ from hN]; exact le_csSup b ⟨m, rfl⟩)
  exact this ▸ m1
section
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q]
theorem d1_mono {O N : Subgroup Q} (h : N ≤ O) {ψ c ψ' : Q → ℂ_[p]} (z : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c) (e : ∀ u ∈ N, ψ' u = ψ u) : NodalCurveWithGroup.IsCharacterCocyclePair N ψ' c :=
  ⟨(z.1.mono h).congr e, z.2.1.mono h, (e 1 N.one_mem).trans z.2.2.1, fun a ha b hb => by
    rw [e a ha, e b hb, e _ (mul_mem ha hb)]; exact z.2.2.2 a (h ha) b (h hb)⟩
theorem d1_lin {O : Subgroup Q} {ψ c c' : Q → ℂ_[p]} (a : ℂ_[p]) (z : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c) (z' : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c') : NodalCurveWithGroup.IsCharacterCocyclePair O ψ (a • c + c') :=
  ⟨z.1, (z.2.1.const_smul a).add z'.2.1, z.2.2.1, fun u hu v hv => ⟨(z.2.2.2 u hu v hv).1, by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, (z.2.2.2 u hu v hv).2, (z'.2.2.2 u hu v hv).2]; ring⟩⟩
theorem d1_zero (O : Subgroup Q) : NodalCurveWithGroup.IsCharacterCocyclePair (p := p) O 1 0 := ⟨continuousOn_const, continuousOn_const, rfl, fun _ _ _ _ => by simp⟩
theorem d1_conj {O : Subgroup Q} {ψ c : Q → ℂ_[p]} (z : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c) {q u : Q} (hq : q ∈ O) (hu : u ∈ O) (e : ψ u = 1) : c (q⁻¹ * u * q) = ψ q⁻¹ * c u := by
  have o : c 1 = 0 := by simpa [z.2.2.1] using (z.2.2.2 1 O.one_mem 1 O.one_mem).2
  have i := (z.2.2.2 _ (inv_mem hq) _ hq).2
  rw [inv_mul_cancel, o] at i
  obtain ⟨a, b⟩ := z.2.2.2 _ (inv_mem hq) _ hu
  rw [(z.2.2.2 _ (mul_mem (inv_mem hq) hu) _ hq).2, a, b, e]
  linear_combination -i
theorem d1_ker [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q] (O : OpenSubgroup Q) {ψ c : Q → ℂ_[p]} (z : NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup ψ c) {m : ℕ}
    (h : ∀ u ∈ O, ψ u ^ p ^ m = 1) : ∃ K : OpenNormalSubgroup Q, ∀ u ∈ K, u ∈ O ∧ ψ u = 1 := by
  have f : ({x : ℂ_[p] | x ^ p ^ m = 1} \ {1}).Finite := by
    classical
    refine Set.Finite.sdiff (((Polynomial.nthRoots (p ^ m) (1 : ℂ_[p])).toFinset.finite_toSet).subset fun x hx => ?_)
    simpa [Polynomial.mem_nthRoots (pow_pos (Fact.out : p.Prime).pos m)] using hx
  have o := z.1.isOpen_inter_preimage O.isOpen f.isClosed.isOpen_compl
  obtain ⟨K, hK⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one o ⟨O.one_mem, by simp [z.2.2.1]⟩
  refine ⟨K, fun u hu => ⟨(hK hu).1, ?_⟩⟩
  by_contra n
  exact (hK hu).2 ⟨h u (hK hu).1, n⟩
end
theorem d1_of (co : ProPGrothendieck.HyperbolicCurves.RestrictionCompositionFormRules) : ProPGrothendieck.HyperbolicCurves.D1 := by
  intro p _ X hp t B J Q _ _ _ _ _ _ π mp n y r3
  have C := fun O => (co p X hp t B J Q π mp O).2
  have b0 : CocycleForm X t B π 1 0 = 0 := by
    have := (C ⊤ 1 0 (d1_zero _)).2.1 1 0 (d1_zero _)
    simpa using this
  let S : OpenNormalSubgroup Q → Submodule ℂ_[p] (X.PP t Bᶜ → ℂ_[p]) := fun O =>
    Submodule.ofLinearComb {b | ∃ l, KillsConjugatePowers O.toSubgroup y l ∧ CocycleForm X t B π 1 l = b} ⟨0, 0, ⟨d1_zero _, fun _ _ _ _ => rfl⟩, b0⟩ (by
      rintro _ ⟨l, hl, rfl⟩ _ ⟨l', hl', rfl⟩ a a'
      have z := d1_lin a' hl'.1 (d1_zero _)
      refine ⟨a • l + (a' • l' + 0), ⟨d1_lin a hl.1 z, fun i u k hk => by simp [hl.2 i u k hk, hl'.2 i u k hk]⟩, ?_⟩
      rw [(C O.toOpenSubgroup 1 l hl.1).2.1 a _ z, (C O.toOpenSubgroup 1 l' hl'.1).2.1 a' _ (d1_zero _), b0, add_zero])
  have mo : ∀ O O' : OpenNormalSubgroup Q, O'.toSubgroup ≤ O.toSubgroup → S O ≤ S O' := fun O O' h => by
    rintro _ ⟨l, hl, rfl⟩
    exact ⟨l, ⟨d1_mono h hl.1 fun _ _ => rfl, fun i u k hk => hl.2 i u k (h hk)⟩, rfl⟩
  have : Nonempty (OpenNormalSubgroup Q) := ⟨⟨⊤, Subgroup.normal_top⟩⟩
  obtain ⟨N, hN⟩ := d1_top S (fun O O' => ⟨O ⊓ O', mo _ _ fun _ h => h.1, mo _ _ fun _ h => h.2⟩) fun O v hv => r3 (by
    choose l h1 h2 using fun i => (v i).2
    exact ⟨O, l, h1, by simp only [h2]; exact hv.map' (S O).subtype (Submodule.ker_subtype _)⟩)
  refine ⟨N.toOpenSubgroup, fun O le ψ c m z hm ⟨s, hs, so, s1⟩ hy => ?_⟩
  obtain ⟨K, hK⟩ := d1_ker O.toOpenSubgroup z hm
  have KO : K.toSubgroup ≤ O.toSubgroup := fun u hu => (hK u hu).1
  have zk : NodalCurveWithGroup.IsCharacterCocyclePair K.toSubgroup 1 c := d1_mono KO z fun u hu => (hK u hu).2.symm
  rw [← (C K.toOpenSubgroup 1 c zk).1 ψ c (fun u hu => (hK u hu).2.symm) fun _ _ => rfl]
  obtain ⟨l, hl, e⟩ : CocycleForm X t B π 1 c ∈ S N := hN K ⟨c, ⟨zk, fun i u k hk => by
    obtain ⟨j, j1, j2⟩ := hy i u
    have a := (z.2.2.2 _ (KO hk) _ j1).2
    have b := (z.2.2.2 _ j1 _ (KO hk)).2
    rw [show u * y i ^ k * u⁻¹ * (u * y i ^ j * u⁻¹) = u * y i ^ j * u⁻¹ * (u * y i ^ k * u⁻¹) by group, b, (hK _ hk).2] at a
    exact (mul_eq_zero.1 (show (ψ (u * y i ^ j * u⁻¹) - 1) * c (u * y i ^ k * u⁻¹) = 0 by linear_combination a)).resolve_left (sub_ne_zero.2 j2)⟩, rfl⟩
  funext V
  let W : X.PP t Bᶜ := ⟨s • V.1, smul_mem_PP_of_mem_Fx_insert_Cs (mem_Fx_insert_Cs_iff.2 ⟨mem_Fx_iff_forall_apply_eq.1 (mp.ft hs) t rfl, fun a => mem_Fx_iff_forall_apply_eq.1 (mp.rc.2.2.1 hs) _ ⟨a, rfl⟩⟩) V.2⟩
  have e1 : CocycleForm X t B π 1 (fun u => l ((π s)⁻¹ * u * π s)) W = _ := (C N.toOpenSubgroup 1 l hl.1).2.2.2 s hs V W rfl
  rw [← (C N.toOpenSubgroup 1 l hl.1).1 1 (fun u => l ((π s)⁻¹ * u * π s)) (fun _ _ => rfl) (fun u hu => by simpa using (d1_conj hl.1 (le so) hu rfl).symm), e] at e1
  have e2 : CocycleForm X t B π 1 (fun u => c ((π s)⁻¹ * u * π s)) W = _ := (C K.toOpenSubgroup 1 c zk).2.2.2 s hs V W rfl
  rw [← (C K.toOpenSubgroup 1 _ (d1_lin (ψ (π s)⁻¹) zk (d1_zero _))).1 1 (fun u => c ((π s)⁻¹ * u * π s)) (fun _ _ => rfl) (fun u hu => by simpa using (d1_conj z so (KO hu) (hK u hu).2).symm),
    (C K.toOpenSubgroup 1 c zk).2.1 _ _ (d1_zero _), b0, add_zero, Pi.smul_apply, smul_eq_mul, e1] at e2
  have i := (z.2.2.2 _ so _ (inv_mem so)).1
  rw [mul_inv_cancel, z.2.2.1] at i
  refine (mul_eq_zero.1 (show (ψ (π s) - 1) * CocycleForm X t B π 1 c V = 0 by linear_combination (-ψ (π s)) * e2 - CocycleForm X t B π 1 c V * i)).resolve_left (sub_ne_zero.2 s1)
end ProPGrothendieck.HyperbolicCurves
