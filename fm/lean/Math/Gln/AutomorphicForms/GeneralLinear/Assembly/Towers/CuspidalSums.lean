import Gln.AutomorphicForms.GeneralLinear.Assembly.Towers.CuspidalSumLemmas

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix Topology
open scoped Classical ComplexConjugate

namespace GeneralLinearForms.LanglandsGroupStatements
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletMeans GeneralLinearForms.Main.Top

theorem cuspidalSumRulesImplication_holds : CuspidalSumRulesImplication := by
  intro mn ch k _ _
  have M := mn k
  have twC : ∀ S (γ : Sys k) e, Chr e → IsUnimodularCuspidalOff S γ → IsUnimodularCuspidalOff S (tw γ e) := fun S γ e he ⟨⟨f, hf⟩, h⟩ => by
    obtain ⟨θ, hθ⟩ := id he
    have := (numberFieldPlaces_residueCard_holds k).2.1
    obtain ⟨g, hg⟩ := twists_and_conjugates_twist k f θ (hθ (Classical.arbitrary _) (by simp)).1.symm
    refine ⟨⟨g, fun v hv => hg v _ _ (hf v hv) (hθ v (by simp))⟩, fun v hv z hz => ?_⟩
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hz
    rw [norm_mul, h v hv y hy, (ch k).norm e he, one_mul]
  have tmp : AllRanksTemperedAE k → ∀ (f : Form k) (c : Sys k), (∀ᶠ v in cofinite, Sat v f.φ (c v)) → ∃ S, Par f S c ∧ IsUnimodularCuspidalOff S c := fun fl f c h =>
    exists_par_cus_of_eventually_sat ((h.and (fl _ f rfl (h.mono fun v hv => ⟨_, hv⟩))).mono fun v ⟨h1, a, h2, h3⟩ => ⟨h1, satake_uniqueness k f v _ _ h2 h1 ▸ h3⟩)
  refine ⟨fun S c h => ⟨h.wa, ?_⟩, fun _ _ => IsWeaklyAutomorphic.congr, fun _ => IsWeaklyAutomorphic.sum, fun S γ e he => ⟨fun ⟨T, m, a, b⟩ => ?_, twC S γ e he⟩, fun γ h => ?_,
    fun fl Y γ h h1 => ?_, fun γ h => ?_, fun fl f h => ?_⟩
  · simpa [EqOff] using h.ip M h
  · refine ⟨T, m.map (tw · e), fun c hc => ?_, fun v hv => ?_⟩
    · obtain ⟨d, hd, rfl⟩ := Multiset.mem_map.1 hc
      exact twC T d e he (a d hd)
    · simp only [tw, b v hv, Multiset.map_bind, Multiset.bind_map]
  · obtain ⟨S, r, c, a, b⟩ := h.fam
    choose f hf using fun i => (a i).1
    refine ⟨∑ i, (f i).n, (ev_notMem S).mono fun v hv => ?_⟩
    rw [b v hv]
    refine ⟨by rw [Multiset.card_sum]; exact Finset.sum_congr rfl fun i _ => (hf i v hv).1, fun z hz => ?_⟩
    obtain ⟨i, -, hi⟩ := Multiset.mem_sum.1 hz
    exact (a i).2 v hv z hi
  · choose! b hb using fun v (hv : Y.HasIsobaricSatakeParameters v (γ v)) => hv
    choose S hS using fun i => tmp fl (Y.f i) (fun v => b v i) (h.mono fun v hv => (hb v hv).1 i)
    have x0 : ∀ i, Y.x i = 0 := fun i => by
      obtain ⟨v, n1, hv, hs⟩ := (h1.and_eventually (h.and (ev_notMem (S i)))).exists
      obtain ⟨z, hz⟩ := Multiset.card_pos_iff_exists_mem.1 (((hb v hv).1 i).1.symm ▸ (Y.f i).pos : 0 < (b v i).card)
      have hq : (1 : ℝ) < q v := one_lt_two.trans_le ((numberFieldPlaces_residueCard_holds k).1 v)
      have := n1 _ ((hb v hv).2 ▸ Multiset.mem_sum.2 ⟨i, Finset.mem_univ _, Multiset.mem_map_of_mem _ hz⟩)
      rw [norm_mul, (hS i).2.2 v hs z hz, one_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), ← Real.rpow_zero (q v),
        Real.rpow_right_inj (by linarith) hq.ne'] at this
      exact neg_eq_zero.1 this
    refine (IsWeaklyAutomorphic.sum Finset.univ _ fun i _ => (hS i).2.wa).congr (h.mono fun v hv => ?_)
    rw [(hb v hv).2]
    simp [x0]
  · obtain ⟨S, r, c, a, b⟩ := h.fam
    choose f hf using fun i => (a i).1
    exact ⟨⟨r, f, 0⟩, (ev_notMem S).mono fun v hv => ⟨fun i => c i v, fun i => hf i v hv, by simp [b v hv]⟩⟩
  · choose! c hc using fun v (hv : ∃ a, Sat v f.φ a) => hv
    obtain ⟨S, hS⟩ := tmp fl f c (h.mono hc)
    exact ⟨S, c, hS⟩

end GeneralLinearForms.LanglandsGroupStatements
