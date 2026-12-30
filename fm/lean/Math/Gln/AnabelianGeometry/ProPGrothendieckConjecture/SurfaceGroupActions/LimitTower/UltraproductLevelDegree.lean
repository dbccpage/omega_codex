import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.LimitTower.PoleCount

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.C
open Filter AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res IntermediateField
variable {k K Q : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field K] [CharZero K] [IsAlgClosed K]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]

theorem exists_level_powerProductsIndependent_dN_le (hK : DegreesAndPolesOnLevel k Q) (T : BranchedGaloisCover k Q) (N : OpenSubgroup Q) {n D : ℕ} (hn : IsFunctionFieldOfGenus k (fx k T.af N) n) (hD : D ≠ 0) (f : T.KK) :
    ∃ w : Fin D → T.KK, f ∈ fx k T.af N ∧ dN k T.af N f = D →
      (∀ i, w i ∈ fx k T.af N ∧ dN k T.af N (w i) ≤ D * (2 * n + 1) + D * (2 * n + 2)) ∧ ∀ m, powerProductsIndependent k f w m := by
  by_cases hf : f ∈ fx k T.af N ∧ dN k T.af N f = D
  swap
  · exact ⟨0, fun h => absurd h hf⟩
  obtain ⟨h1, h2, -, -, -, -, u, hu, v, hv, du, dv, huv⟩ := hK T.KK T.af N n T.lin hn
  have hp : ∀ z ∈ fx k T.af N, ∀ a, dN k T.af N (z ^ a) ≤ a * dN k T.af N z := fun z hz a => by
    induction a with
    | zero => rw [pow_zero, (h2 1 (one_mem _)).1.2 ⟨1, map_one _⟩, zero_mul]
    | succ a ih =>
      rw [pow_succ, add_mul, one_mul]
      exact (h1 _ (pow_mem hz a) z hz).2.trans (Nat.add_le_add_right ih _)
  have ht : Transcendental k (⟨f, hf.1⟩ : fx k T.af N) := transcendental_of_not_exists_algebraMap_eq fun ⟨c, hc⟩ => hD (hf.2.symm.trans ((h2 f hf.1).1.2 ⟨c, congrArg Subtype.val hc⟩))
  obtain ⟨w, hw, hw'⟩ := exists_monomial_powerProductsIndependent (u := ⟨u, hu⟩) (v := ⟨v, hv⟩) ht ((relfinrank_adjoin_eq_finrank _ ⟨f, hf.1⟩).symm.trans hf.2) hD (lift_injective _ (by
    rw [lift_adjoin, IntermediateField.lift_top, Set.image_pair]
    exact huv))
  refine ⟨fun i => (w i).1, fun _ => ⟨fun i => ⟨(w i).2, ?_⟩, fun m => (powerProductsIndependent_iff_val _ ⟨f, hf.1⟩ w m).1 (hw' m)⟩⟩
  obtain ⟨a, ha, b, hb, e⟩ := hw i
  have e' : (w i).1 = u ^ a * v ^ b := congrArg Subtype.val e
  simp only [e']
  refine (h1 _ (pow_mem hu a) _ (pow_mem hv b)).2.trans (add_le_add ((hp u hu a).trans ?_) ((hp v hv b).trans ?_))
  · exact Nat.mul_le_mul ha du.le
  · exact Nat.mul_le_mul hb dv.le

variable {U : Ultrafilter ℕ} {μ : (ℕ → k) →+* K} {T : ℕ → BranchedGaloisCover k Q} {L : Type} [Field L] [Algebra K L] {af : Q →* RingAut L}
  {B : Subring (∀ l, (T l).KK)} {ν : B →+* L} (h : U0 U μ T af B ν) (hs : Function.Surjective μ) (h0 : ∀ f, μ f = 0 ↔ ∀ᶠ l in U, f l = 0)
  (hc : ∀ c : ℕ → k, (fun l => algebraMap k (T l).KK (c l)) ∈ B)
include h hc
omit [CharZero K] [IsAlgClosed K] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] in
theorem sum_smul_eq_zero_iff_eventually {ι : Type} [Fintype ι] (w : ι → B) (c : ι → ℕ → k) :
    ∑ i, μ (c i) • ν (w i) = 0 ↔ ∀ᶠ l in U, ∑ i, c i l • (w i).1 l = 0 := by
  have := h.ker (∑ i, ⟨_, hc (c i)⟩ * w i)
  simp only [map_sum, map_mul, fun i => h.cst ⟨_, hc (c i)⟩ (c i) fun _ => rfl, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply,
    MulMemClass.coe_mul, Pi.mul_apply, ← Algebra.smul_def] at this
  exact this
include hs h0
omit [CharZero K] [IsAlgClosed K] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] in
theorem linearIndependent_iff_eventually {ι : Type} [Fintype ι] (w : ι → B) :
    LinearIndependent K (fun i => ν (w i)) ↔ ∀ᶠ l in U, LinearIndependent k fun i => (w i).1 l := by
  refine ⟨fun hl => by_contra fun hn => ?_, fun hl => Fintype.linearIndependent_iff.2 fun g hg i => ?_⟩
  · have h1 : ∀ l, ∃ c : ι → k, (¬ LinearIndependent k fun i => (w i).1 l) → ∑ i, c i • (w i).1 l = 0 ∧ ∃ i, c i ≠ 0 := fun l => by
      by_cases hl : LinearIndependent k fun i => (w i).1 l
      · exact ⟨0, fun h => absurd hl h⟩
      · obtain ⟨c, hc⟩ := Fintype.not_linearIndependent_iff.1 hl
        exact ⟨c, fun _ => hc⟩
    choose c hc' using h1
    rw [← Ultrafilter.eventually_not] at hn
    have h2 := Fintype.linearIndependent_iff.1 hl (fun i => μ (c · i)) ((sum_smul_eq_zero_iff_eventually h hc w fun i l => c l i).2 (hn.mono fun l hl => (hc' l hl).1))
    obtain ⟨l, h3, h4⟩ := (hn.and (eventually_all.2 fun i => (h0 _).1 (h2 i))).exists
    obtain ⟨i, hi⟩ := (hc' l h3).2
    exact hi (h4 i)
  · choose c hc' using fun i => hs (g i)
    simp only [← hc'] at hg ⊢
    exact (h0 _).2 ((hl.and ((sum_smul_eq_zero_iff_eventually h hc w c).1 hg)).mono fun l hl => Fintype.linearIndependent_iff.1 hl.1 (c · l) hl.2 i)
omit [CharZero K] [IsAlgClosed K] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] in
theorem powerProductsIndependent_iff_eventually {ι : Type} [Fintype ι] (f : B) (w : ι → B) (m : ℕ) :
    powerProductsIndependent K (ν f) (fun i => ν (w i)) m ↔ ∀ᶠ l in U, powerProductsIndependent k (f.1 l) (fun i => (w i).1 l) m := by
  have := linearIndependent_iff_eventually h hs h0 hc fun p : Fin m × ι => f ^ p.1.1 * w p.2
  simp only [map_mul, map_pow] at this
  exact this
omit [CharZero K] in
theorem exists_transcendental_finrank_level_eq (hK : DegreesAndPolesOnLevel k Q) (N : OpenSubgroup Q) {n D : ℕ} (hn : ∀ l, IsFunctionFieldOfGenus k (fx k (T l).af N) n) (hD : D ≠ 0) (f : B)
    (hf : ∀ᶠ l in U, f.1 l ∈ fx k (T l).af N ∧ dN k (T l).af N (f.1 l) = D) :
    ∃ x : fx K af N, x.1 = ν f ∧ Transcendental K x ∧ Module.finrank K⟮x⟯ (fx K af N) = D := by
  have hm : ν f ∈ fx K af N := (h.lev f N).2 ⟨D, hf.mono fun l hl => ⟨hl.1, hl.2.le⟩⟩
  have ht : Transcendental K (⟨ν f, hm⟩ : fx K af N) := transcendental_of_not_exists_algebraMap_eq fun ⟨c, e⟩ => by
    obtain ⟨c, rfl⟩ := hs c
    have e' : algebraMap K L (μ c) = ν f := congrArg Subtype.val e
    have h1 := (h.ker (⟨_, hc c⟩ - f)).1 (by rw [map_sub, h.cst _ c fun _ => rfl, e', sub_self])
    obtain ⟨l, h2, h3⟩ := (hf.and h1).exists
    exact hD (h2.2.symm.trans (((hK _ _ N n (T l).lin (hn l)).2.1 _ h2.1).1.2 ⟨c l, sub_eq_zero.1 h3⟩))
  choose w hw using fun l => exists_level_powerProductsIndependent_dN_le hK (T l) N (hn l) hD (f.1 l)
  have hb := fun i => hf.mono fun l hl => (hw l hl).1 i
  let w' : Fin D → B := fun i => ⟨(w · i), (h.mem _).2 ⟨N, _, hb i⟩⟩
  refine ⟨⟨ν f, hm⟩, rfl, ht, finrank_eq_of_powerProductsIndependent ht (fun y => ?_) (fun i => ⟨ν (w' i), (h.lev _ N).2 ⟨_, hb i⟩⟩) fun m => (powerProductsIndependent_iff_val _ _ _ m).2
    ((powerProductsIndependent_iff_eventually h hs h0 hc f w' m).2 (hf.mono fun l hl => (hw l hl).2 m))⟩
  choose z hz using fun i => h.sur (y i).1
  choose d hd using fun i => (h.lev (z i) N).1 (by rw [hz]; exact (y i).2)
  refine ⟨(D + 1) * Finset.univ.sup d + 2, fun hP => ?_⟩
  rw [powerProductsIndependent_iff_val] at hP
  simp only [← hz] at hP
  obtain ⟨l, ⟨h1, h2⟩, h3⟩ := ((hf.and (eventually_all.2 hd)).and ((powerProductsIndependent_iff_eventually h hs h0 hc f z _).1 hP)).exists
  exact not_powerProductsIndependent_of_finrank_le (hn l) (x := ⟨_, h1.1⟩) ((relfinrank_adjoin_eq_finrank _ ⟨_, h1.1⟩).symm.trans h1.2).le (fun i => ⟨_, (h2 i).1⟩)
    (fun i => (relfinrank_adjoin_eq_finrank _ ⟨_, (h2 i).1⟩).symm.le.trans ((h2 i).2.trans (Finset.le_sup (f := d) (Finset.mem_univ i)))) ((powerProductsIndependent_iff_val _ _ _ _).2 h3)
end ProPGrothendieck.SurfaceActionLimitTower.C
namespace ProPGrothendieck.SurfaceActionLimitTower.C
open Filter
theorem allUltraproductLevelDegree_of : allTowerSecondProperty → allUltraproductLevelDegree := by
  intro hK p _ k _ _ _ K _ _ _ Q _ _ _ _ _ _ g a b hS U μ T hs h0 hT L _ _ af B ν h
  have hn := fun (N : OpenSubgroup Q) l => mem_lev (T := T l) (hT l) hS.2.2.1 N N.isOpen
  have hk := fun (N : OpenSubgroup Q) l => hK k Q _ _ N _ (T l).lin (hn N l)
  have hc : ∀ c : ℕ → k, (fun l => algebraMap k (T l).KK (c l)) ∈ B := fun c => (h.mem _).2 ⟨⊤, 0, .of_forall fun l =>
    ⟨algebraMap_mem _ _, (((hk ⊤ l).2.1 _ (algebraMap_mem _ _)).1.2 ⟨_, rfl⟩).le⟩⟩
  have hG : ∀ N : OpenSubgroup Q, ∃ n, IsFunctionFieldOfGenus K (fx K af N) n := fun N => by
    choose u hu v hv du _ using fun l => (hk N l).2.2.2.2.2.2
    obtain ⟨x, -, h1, h2⟩ := exists_transcendental_finrank_level_eq h hs h0 hc (hK k Q) N (hn N) (Nat.succ_ne_zero _)
      ⟨u, (h.mem _).2 ⟨N, _, .of_forall fun l => ⟨hu l, (du l).le⟩⟩⟩ (.of_forall fun l => ⟨hu l, du l⟩)
    exact exists_gn_of_finrank_ne_zero h1 (h2 ▸ Nat.succ_ne_zero _)
  refine ⟨fun f N D hf => ?_, hG⟩
  rcases eq_or_ne D 0 with rfl | hD
  · obtain ⟨n, hn'⟩ := hG N
    have h1 : ∀ l, ∃ c : k, f.1 l ∈ fx k (T l).af N ∧ dN k (T l).af N (f.1 l) = 0 → algebraMap k _ c = f.1 l := fun l => by
      by_cases hl : f.1 l ∈ fx k (T l).af N ∧ dN k (T l).af N (f.1 l) = 0
      · obtain ⟨c, e⟩ := ((hk N l).2.1 _ hl.1).1.1 hl.2
        exact ⟨c, fun _ => e⟩
      · exact ⟨0, fun h => absurd h hl⟩
    choose c hc' using h1
    have h2 := (h.ker (⟨_, hc c⟩ - f)).2 (hf.mono fun l hl => sub_eq_zero.2 (hc' l hl))
    rw [map_sub, h.cst _ c fun _ => rfl, sub_eq_zero] at h2
    exact ((hK K Q L af N n h.lin hn').2.1 _ (h2 ▸ algebraMap_mem _ _)).1.2 ⟨_, h2⟩
  · obtain ⟨x, e, -, h2⟩ := exists_transcendental_finrank_level_eq h hs h0 hc (hK k Q) N (hn N) hD f hf
    rw [← e, relfinrank_adjoin_eq_finrank, h2]
end ProPGrothendieck.SurfaceActionLimitTower.C
