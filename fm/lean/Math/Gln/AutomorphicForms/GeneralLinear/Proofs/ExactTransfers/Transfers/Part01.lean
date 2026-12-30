import Gln.AutomorphicForms.GeneralLinear.ExactTransfers.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.SolubleTowerLemmas.InducedEigenforms
import Gln.AutomorphicForms.GeneralLinear.InducedParameters.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ExactTransfers_c1F
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.ExactTransfers

theorem cnt (f : ℕ) (hf : 0 < f) (z : ℂ) (a : Multiset ℂ) (h0 : (0 : ℂ) ∉ a) : (a.bind (nthRoots f)).count z = a.count (z ^ f) := by
  induction a using Multiset.induction_on with
  | empty => simp
  | cons y a ih =>
    have hy : y ≠ 0 := fun e => h0 (by simp [e])
    rw [Multiset.cons_bind, Multiset.count_add, ih fun h => h0 (Multiset.mem_cons_of_mem h), Multiset.count_cons, add_comm]
    congr 1
    rw [Multiset.count_eq_of_nodup ((Complex.isPrimitiveRoot_exp f hf.ne').nthRoots_nodup hy)]
    simp only [mem_nthRoots hf]

theorem up {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] {p : Pl K → Prop} (h : ∀ᶠ w in cofinite, p w) :
    ∀ᶠ v : Pl k in cofinite, ∀ w : Pl K, w.under (𝓞 k) = v → p w := by
  have hfin : {w : Pl K | ¬ p w}.Finite := h
  refine (hfin.image fun w : Pl K => w.under (𝓞 k)).subset ?_
  intro v hv
  simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_forall] at hv
  obtain ⟨w, h1, h2⟩ := hv
  exact ⟨w, h2, h1⟩

theorem unit (ui : GodementJacquet.WeakInductionHasNoShift) {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] (f : Form K) (Y : RealIsobaricSum k) (h : WeakTransferTowers.IsWeakInduction f Y) : Y.Unitary := by
  obtain ⟨a, ha, hY⟩ := h
  have hb : ∀ v, ∃ b : Fin Y.r → Multiset ℂ, Y.HasIsobaricSatakeParameters v (GodementJacquet.ind k a v) → (∀ i, Sat v (Y.f i).φ (b i)) ∧ GodementJacquet.ind k a v = ∑ i, (b i).map fun z : ℂ => z * (q v ^ (-Y.x i) : ℝ) := fun v => by
    by_cases h : Y.HasIsobaricSatakeParameters v (GodementJacquet.ind k a v)
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨fun _ => 0, fun h' => absurd h' h⟩
  choose b hb using hb
  have hYf : {v | ¬ Y.HasIsobaricSatakeParameters v (GodementJacquet.ind k a v)}.Finite := hY
  have haf : {w | ¬ Sat w f.φ (a w)}.Finite := ha
  have h0 := ui k K f haf.toFinset a (Finset.univ.val.map fun i => (-Y.x i, Y.f i, fun v => b v i)) hYf.toFinset
    (fun w hw => not_not.1 fun h => hw (haf.mem_toFinset.2 h)) (fun x hx => by
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hx
    exact fun v hv => (hb v (not_not.1 fun h => hv (hYf.mem_toFinset.2 h))).1 i) (hY.mono fun v hv => by
    rw [(hb v hv).2, shiftedSatakeUnion, Multiset.bind_map]; rfl)
  exact fun i => neg_eq_zero.1 (h0 _ (Multiset.mem_map.2 ⟨i, Finset.mem_univ_val i, rfl⟩))

theorem card_sat {k : Type} [Field k] [NumberField k] (Y : RealIsobaricSum k) (v : Pl k) (a : Multiset ℂ) (h : Y.HasIsobaricSatakeParameters v a) : a.card = Y.rank := by
  obtain ⟨c, h2, rfl⟩ := h
  rw [Multiset.card_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [Multiset.card_map, (h2 i).1]

theorem rank (hq : NumberFieldPlaces.St_q1) (prj : InducedParameters.St_prj) {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] (f : Form K) (Y : RealIsobaricSum k) (h : WeakTransferTowers.IsWeakInduction f Y) :
    Y.rank = f.n * Module.finrank k K := by
  obtain ⟨a, ha, hY⟩ := h
  have : Infinite (Pl k) := (hq k).2.1
  have hd : ∀ᶠ v : Pl k in cofinite, (discr K : 𝓞 k) ∉ v.asIdeal := by
    have hne : Ideal.span {(discr K : 𝓞 k)} ≠ 0 := by
      rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
      exact_mod_cast discr_ne_zero K
    refine (Ideal.finite_factors hne).subset fun v hv => ?_
    exact Ideal.dvd_span_singleton.2 (not_not.1 hv)
  obtain ⟨v, h1, h2, h3⟩ := (hY.and ((up (k := k) ha).and hd)).exists
  rw [← card_sat Y v _ h1, mul_comm]
  exact ((prj k K v a).2.2.2.2 f.n fun w hw => (h2 w hw).1).2.2 h3

theorem main : AdelicAnalysis.AdelesLocallyCompact → NumberFieldPlaces.St_q1 → NumberFieldPlaces.St_up → GodementJacquet.St_fib → GodementJacquet.WeakInductionHasNoShift → InducedParameters.St_prj → WhittakerRays.St_o0 → WhittakerRays.St_o3 → WhittakerRays.St_o4 → SphericalZetaIntegral.UnramifiedEigenformOrderedSatake → ComplexPlaces.SignedRootCountBalance → SolubleTowerLemmas.WeakInductionPoleOrderSum → ExactTransfers.WeakInductionLocalParameters := by
  intro hadl hq1 hup fib ui prj ho0 ho3 ho4 sph hbal hind k K _ _ _ _ _ e Y hW
  haveI := hadl k
  haveI := hadl K
  have hx := unit ui e Y hW
  have hr := rank hq1 prj e Y hW
  refine ⟨hx, hr, fun v b hb => ?_⟩
  have he : Eigen e := by
    obtain ⟨a, ha, -⟩ := hW
    exact ha.mono fun w h => ⟨_, h⟩
  obtain ⟨V, hV, hs, -, hi⟩ := fib k K v
  have hα : ∀ w : Pl K, ∃ α : List ℂ, w ∈ V → HasIwahoriExponents w e α ∧ (α : Multiset ℂ) = b w := fun w => by
    by_cases h : w ∈ V
    · obtain ⟨α, h⟩ := sph K w e _ he (hb w ((hV w).1 h)).2
      exact ⟨α, fun _ => h⟩
    · exact ⟨[], fun h' => absurd h' h⟩
  choose α hα using hα
  choose o ho using fun w : Pl K => ho0 K w e he
  choose o' ho' using fun i => ho0 k v (Y.f i) (SolubleInducedEigenforms.eig e Y hW i)
  have h1 := hind k K v e Y o o' he hW (fun w _ => ho w) ho'
  choose A P hA0 hP0 hAl hAx hAo using fun i => ho4 k v (Y.f i) (o' i) (ho' i) (SolubleInducedEigenforms.eig e Y hW i)
  have hset : {w : Pl K | w.under (𝓞 k) = v} = (V : Set (Pl K)) := by
    ext w
    simp [hV w]
  have hQ : (1 : ℝ) < q v := by linarith [(hq1 k).1 v]
  have hb0 : ∀ w ∈ V, (0 : ℂ) ∉ b w := fun w hw => by rw [← (hα w hw).2]; simpa using (hα w hw).1.2.1
  have hf := fun w => ((hup k K).2.2 w).1
  obtain ⟨-, hc, hcard⟩ := hbal (Fin Y.r) (Pl K) Finset.univ V (q v) (fun _ => 1) (fun w => w.asIdeal.inertiaDeg (𝓞 k)) (fun i => (A i : Multiset ℂ)) P b hQ
    (fun i _ => ⟨one_pos, by simpa using hA0 i, hP0 i⟩) (fun w hw => ⟨hf w, hb0 w hw⟩) (by
      intro z hz
      have h2 := h1 z hz
      rw [hset, finsum_mem_coe_finset] at h2
      simp only [pow_one, Multiset.coe_count]
      calc _ = ∑ i, o' i (z * ((q v ^ Y.x i : ℝ) : ℂ)) := Finset.sum_congr rfl fun i _ => by
            rw [hx i, Real.rpow_zero, Complex.ofReal_one, mul_one, hAo i z hz]
        _ = ∑ w ∈ V, o w (z ^ w.asIdeal.inertiaDeg (𝓞 k)) := h2
        _ = _ := Finset.sum_congr rfl fun w hw => by
            rw [ho3 K w e (o w) (α w) (ho w) (hα w hw).1 _ (pow_ne_zero _ hz), ((hup k K).2.2 w).2, (hV w).1 hw, ← (hα w hw).2, Multiset.coe_count, Multiset.coe_count])
  have hl : ∑ i, (A i).length = ∑ i, (Y.f i).n := by
    have e1 : ∑ w ∈ V, w.asIdeal.inertiaDeg (𝓞 k) * (b w).card = Module.finrank k K * e.n := by
      rw [← hs, Finset.sum_mul]
      exact Finset.sum_congr rfl fun w hw => by rw [(hb w ((hV w).1 hw)).1, (hb w ((hV w).1 hw)).2.1, one_mul]
    rw [e1, mul_comm, ← hr] at hcard
    simpa [RealIsobaricSum.rank] using hcard
  refine ⟨A, fun i => hAx i ((Finset.sum_eq_sum_iff_of_le (fun i _ => hAl i)).1 hl i (Finset.mem_univ i)), ?_⟩
  refine Eq.trans ?_ (hi b).symm
  ext z
  rw [Multiset.count_sum', Multiset.count_sum', Finset.sum_congr rfl fun w hw => cnt _ (hf w) z (b w) (hb0 w hw)]
  by_cases hz : z = 0
  · subst hz
    rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
    · intro w hw
      rw [zero_pow (hf w).ne']
      exact Multiset.count_eq_zero_of_notMem (hb0 w hw)
    · intro i _
      exact Multiset.count_eq_zero_of_notMem (by simpa using hA0 i)
  · simpa using hc z hz

end GeneralLinearForms.Proofs₂.ExactTransfers_c1F
