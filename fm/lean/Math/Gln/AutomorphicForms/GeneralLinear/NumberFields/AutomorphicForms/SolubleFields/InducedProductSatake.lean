import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.DescentSteps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.InductionLemmas
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Parts.Footing

open NumberField Filter Complex RamanujanSelberg IsDedekindDomain
open scoped Classical ComplexConjugate
noncomputable section
namespace GeneralLinearForms.OneLevel.Level
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Soluble GeneralLinearForms.Descent GeneralLinearForms.Main.Top GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Cuspidal.Mem
open GeneralLinearForms.Local (lr Has)
open GeneralLinearForms.LocalZetaFunction (HasLevelAlong)
open GeneralLinearForms.WhittakerRays (InCuspidalClass IsUnramifiedCharacterOff)
open GeneralLinearForms.NoTransfers (IsCuspidalSystemOfRank)
open GeneralLinearForms.ProductsFromTransfers (tn)
open Module (finrank)
variable {k : Type} [Field k] [NumberField k]
open GeneralLinearForms.LanglandsGroupStatements.Pair
variable {b τ : Sys k} {r : ℕ}

theorem members {Y : RealIsobaricSum k} (u : Y.Unitary) {v a} (h : Y.HasIsobaricSatakeParameters v a) : (∀ i, Sat v (Y.f i).φ (FunctorialLifts₂.sat (Y.f i) v)) ∧ a = ∑ i, FunctorialLifts₂.sat (Y.f i) v := by
  obtain ⟨c, s, rfl⟩ := h
  exact ⟨fun i => (FunctorialLifts₂.sat_eq (s i)).symm ▸ s i, Finset.sum_congr rfl fun i _ => by simp [u i, FunctorialLifts₂.sat_eq (s i)]⟩

theorem no_char {R : Sys k → Prop} (rg : LanglandsGroupStatements.Ring R) (hb : R b) (hτ : R τ) (u : HasTraceNormOne b) (u' : HasTraceNormOne τ) (cb : ∀ᶠ v in cofinite, (b v).card = r + 1)
    (cτ : ∀ᶠ v in cofinite, (τ v).card = r) {c δ : Sys ℚ} {S} (hc : IsCuspidalSystemOfRank S 1 c) (hδ : IsWeaklyAutomorphic δ) (e : inductionToRat (tn b τ) =ᶠ[cofinite] c + δ) : False := by
  have M := auxiliary_assembly_step_holds k
  have bd {a} (h : R a) := M.tm _ (rg.tm a h)
  have bq {a} (h : IsWeaklyAutomorphic a) := (auxiliary_assembly_step_holds ℚ).tm _ ((was ℚ).tm a h)
  obtain ⟨wc, c1⟩ := (was ℚ).cuspCondition₂ _ _ hc.cuspCondition₂
  have rc := rg.res c wc
  have hβ := rg.tn _ _ (rg.cj _ hτ) rc
  have one : ∀ᶠ w : Pl k in cofinite, (res k c w).card = 1 ∧ ∀ z ∈ res k c w, ‖z‖ = 1 := (ev_up (ev_notMem S)).mono fun w h => NoTransfers.res_at (hc.card _ h)
  have tc (v) : tr (cj τ) v = conj (tr τ v) := (map_multiset_sum conj _).symm
  have same := same_rep rg hb hβ u (M.ae _ _ _ (bounded_mul_conj (bd hτ) (bd hτ)) (one.mono fun w ⟨h1, h2⟩ => by
    obtain ⟨z, hz⟩ := Multiset.card_eq_one.1 h1
    have n : z * conj z = 1 := by rw [mul_conj', h2 z (by simp [hz])]; simp
    have t : tr (res k c) w = z := by simp [tr, hz]
    simp only [NoTransfers.trace_tensorSystem, tc, t, map_mul, conj_conj]
    linear_combination (-tr τ w * conj (tr τ w)) * n) u') fun h => ?_
  · obtain ⟨v, -, h1, h2, h3, h4⟩ := ((degs k).inf.and_eventually (same.and (cb.and (cτ.and one)))).exists
    rw [h1, tn, NoTransfers.card_tensorMultiset, h4.1, cj, Multiset.card_map, h3] at h2
    omega
  have i : HasMeanInnerProduct (tr (inductionToRat (tn b τ))) (tr c) 0 := by
    rw [HasMeanInnerProduct, ← mean_pushforward_iff (K := ℚ) (bounded_mul_conj (bd hb) (bd hβ))] at h
    refine (congrArg (HasDirichletMean₂ · _) (funext fun v => ?_)).mp h
    rw [show tr (inductionToRat (tn b τ)) = _ from trace_automorphicInduction (tn b τ)]
    simp only [pf, Finset.sum_mul]
    refine Finset.sum_congr rfl fun w hw => ?_
    split_ifs with h
    · simp [NoTransfers.trace_tensorSystem, tc, tr_res c h, mem_fib.1 hw, mul_assoc]
    · simp
  obtain ⟨n, j⟩ := (waP ℚ δ c hδ wc).1
  have := unique (congr (auxiliary_assembly_step_holds ℚ) (bq (rg.ind _ (rg.tn _ _ hb hτ))) (bq wc) ((tr_congr e).trans (.of_eq (tr_add c δ))) .rfl i) (add_l (auxiliary_assembly_step_holds ℚ) (bq wc) (bq hδ) (bq wc) c1 j)
  exact Nat.succ_ne_zero n (by exact_mod_cast (add_comm _ _).trans this.symm)

theorem factors [Footing] {R : Systems} (rg : LanglandsGroupStatements.Ring (R k)) (F : Factors R) (hb : R k b) {n} (cb : ∀ᶠ v in cofinite, (b v).card = n) (S : Finset (Pl k)) :
    ∀ᶠ p in cofinite, ∀ τ, IsCuspidalSystemOfRank S r τ → R k τ →
      lr (inductionToRat (tn b τ)) p = inductionToRat (tn b τ) p ∧ (inductionToRat (tn b τ) p).card = n * r * finrank ℚ k ∧ ∀ z ∈ inductionToRat (tn b τ) p, ‖z‖ = 1 := by
  obtain ⟨e, he⟩ := B.places
  obtain ⟨P, hP⟩ := NoTransfers.ind_card k
  obtain ⟨_, tm⟩ := rg.tm b hb
  filter_upwards [e.injective.tendsto_cofinite.eventually ((F k).2 b hb), ev_notMem P, ev_down (K := ℚ) (cb.and (tm.and (ev_notMem S)))] with p h1 h2 h3 τ rk hτ
  have c := hP p h2 (n * r) (tn b τ) fun w hw =>
    ⟨by rw [tn, NoTransfers.card_tensorMultiset, (h3 w hw).1, (rk.card w (h3 w hw).2.2).1], NoTransfers.norm_eq_one_of_mem_ten (h3 w hw).2.1.2 (rk.card w (h3 w hw).2.2).2⟩
  obtain ⟨_, _, _, ⟨_, z0⟩, -⟩ := epsilonFactors_base_rat.2.2 _ (rg.ind _ (rg.tn _ _ hb hτ))
  refine ⟨vandermonde_moment_uniqueness.2 _ _ (fun h => (Multiset.mem_add.1 h).elim (fun h => ((z0 p).2 0 h).1 rfl) fun h => by simpa using c.2 0 h) fun j hj => ?_, c⟩
  have := (h1 S τ rk.cuspCondition₂ hτ ⟨j, hj⟩).trans ((Local.inverseRootsTwistInduction_holds k).1 _ _ ⟨j, hj⟩).symm
  rwa [(he p).2, (he p).2, show inductionToRat (tn b (lr τ)) p = inductionToRat (tn b τ) p from
    (s_InducedParameters_St_prj ℚ k p _).2.2.2.1 _ fun w hw => by rw [tn, tn, rk.lr w (h3 w hw).2.2]] at this

theorem full {γ : Sys k} (h : IsWeaklyAutomorphic γ) {T : Finset (Pl k)} {D} (c : ∀ p ∉ T, lr γ p = γ p ∧ (γ p).card = D ∧ ∀ z ∈ γ p, ‖z‖ = 1) :
    ∃ Y, Has Y γ ∧ Y.rank = D ∧ ∀ p ∉ T, Y.HasIsobaricSatakeParameters p (γ p) := by
  obtain ⟨Y, hY, s⟩ := (api k).full γ h
  obtain ⟨v, -, h1, h2⟩ := ((degs k).inf.and_eventually (hY.2.and (ev_notMem T))).exists
  have m := members hY.1 h1
  have e : Y.rank = D := by rw [← (c v h2).2.1, m.2, Multiset.card_sum]; exact Finset.sum_congr rfl fun i _ => (m.1 i).1.symm
  refine ⟨Y, hY, e, fun p hp => ?_⟩
  have := (s p).2
  rw [(c p hp).1, e] at this
  exact this (c p hp).2.1 (c p hp).2.2

end GeneralLinearForms.OneLevel.Level
